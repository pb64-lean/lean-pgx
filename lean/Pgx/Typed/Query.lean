module

public import Pgx.Typed.Catalog

public section

/-!
# Checked prepared-query execution

Every path verifies Parse/Describe metadata before binding and verifies the
portal RowDescription again before any generated decoder sees bytes.
-/

namespace Pgx.Typed

open Std.Async

private def executionFailure (error : Pg.Error) : Error :=
  match error with
  | .server fields =>
    if fields.sqlState? == some "0A000" &&
        (fields.message?.map (·.contains "cached plan")).getD false then
      .queryDrift (fields.message?.getD "cached plan changed its result type")
    else
      .postgres error
  | _ => .postgres error

private def acceptCachedPlan (conn : CheckedConnection db)
    (identity : Preparation.Identity) (spec : QuerySpec db Params Row cardinality)
    (receipt : Preparation.Receipt conn.raw conn.catalog) :
    Except Error (Preparation.For conn.raw conn.catalog identity) := do
  verifyPreparedQueryIdentity receipt.plan identity.cacheKey spec.contractHash spec.params.size
    spec.columns.size spec.resultFormats.size
  if same : receipt.identity = identity then pure ⟨receipt, same⟩
  else throw (.queryDrift "prepared query cache identity aliases different SQL or descriptors")

private def prepareChecked (db : DatabaseDesc)
    (spec : QuerySpec db Params Row cardinality) (conn : CheckedConnection db) :
    Async (Except Error (Preparation.For conn.raw conn.catalog (.ofSpec spec))) := do
  let identity := Preparation.Identity.ofSpec spec
  let key := identity.cacheKey
  match ← Internal.beginPrepare conn key with
  | .ready receipt => pure (acceptCachedPlan conn identity spec receipt)
  | .failed error => pure (.error error)
  | .wait completion => do
    let result ← await completion
    pure <| result.bind (acceptCachedPlan conn identity spec)
  | .owner =>
    match ← Preparation.run conn.raw conn.catalog identity with
    | .error failure =>
      Internal.completePrepare conn key (.error failure.error) failure.installed
      pure (.error failure.error)
    | .ok receipt =>
      Internal.completePrepare conn key (.ok receipt.val) true
      pure (.ok receipt)

private def validateEncodedParams (expected : Nat) (encoded : @& EncodedParams) :
    Except Error Unit := do
  unless encoded.values.size == expected do
    throw (.encode
      s!"generated encoder returned {encoded.values.size} values for {expected} parameters")
  unless encoded.formats.size == expected do
    throw (.encode
      s!"generated encoder returned {encoded.formats.size} formats for {expected} parameters")
  match encoded.formats.find? (fun format => !(format == 0 || format == 1)) with
  | some format =>
    throw (.encode s!"unsupported PostgreSQL parameter format {format}")
  | none => pure ()

/-- The Bind payload has exactly the declared parameter arity and uses only
PostgreSQL's text or binary format codes. Value meaning is supplied separately
by the selected parameter codec's law. -/
def EncodedParams.WellFormed (expected : Nat) (encoded : EncodedParams) : Prop :=
  encoded.values.size = expected ∧ encoded.formats.size = expected ∧
    ∀ format ∈ encoded.formats, format = 0 ∨ format = 1

private theorem validateEncodedParams_success {expected : Nat} {encoded : EncodedParams}
    (accepted : validateEncodedParams expected encoded = .ok ()) :
    encoded.WellFormed expected := by
  simp only [validateEncodedParams, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at accepted
  split at accepted
  · rename_i values
    split at accepted
    · rename_i formats
      cases validFormats : encoded.formats.find? (fun format => !(format == 0 || format == 1)) with
      | some format => simp only [validFormats] at accepted; contradiction
      | none =>
        refine ⟨by simpa using values, by simpa using formats, ?_⟩
        have valid := Array.find?_eq_none.mp validFormats
        intro format member
        by_cases zero : format = 0
        · exact .inl zero
        · exact .inr (by simpa [zero] using valid format member)
    · contradiction
  · contradiction

namespace ParameterValidationBenchmark

/-- Exact production validation seam for the focused differential benchmark. -/
@[noinline] def validateCandidate (expected : Nat) (encoded : @& EncodedParams) :
    Except Error Unit :=
  validateEncodedParams expected encoded

end ParameterValidationBenchmark

@[noinline] private def executePreparedSpans (conn : Pg.Connection)
    (plan : @& PreparedQueryPlan db) (encoded : @& EncodedParams) :=
  Pg.Connection.executeSpansUtf8 conn plan.statementNameUtf8 encoded.values
    encoded.formats plan.resultFormats

private def decodeRowReference (spec : QuerySpec db Params Row cardinality)
    (plan : PreparedQueryPlan db)
    (catalog : ResolvedCatalog db) (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) : Except Error Row :=
  if values.size = spec.columns.size then
    match spec.preparedSpanDecoderBundle with
    | some bundle => bundle.row plan.resolve plan.results columns values
    | none =>
      match spec.preparedSpanDecode with
      | some decode => decode plan.resolve plan.results columns values
      | none =>
        let materialized := values.materialize
        match spec.preparedDecode with
        | some decode => decode plan.resolve plan.results columns materialized
        | none => spec.decode catalog columns materialized
  else
    throw (dataRowArityError values.size spec.columns.size)

/-- Keep lower-priority callback projections outside prepared bundle dispatch.
This helper is deliberately not inlined so each successful branch retains only
the callback and prepared-plan fields that it actually consumes. -/
@[noinline] private def decodeRowWithoutBundle
    (spec : QuerySpec db Params Row cardinality)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) : Except Error Row :=
  match spec.preparedSpanDecode with
  | some decode => decode plan.resolve plan.results columns values
  | none =>
    match spec.preparedDecode with
    | some decode =>
      let materialized := values.materialize
      decode plan.resolve plan.results columns materialized
    | none =>
      let materialized := values.materialize
      spec.decode catalog columns materialized

/-- Stage the single-row arity and prepared-bundle decisions before projecting
callbacks that cannot be selected. -/
private def decodeRowCandidate (spec : QuerySpec db Params Row cardinality)
    (plan : PreparedQueryPlan db)
    (catalog : ResolvedCatalog db) (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) : Except Error Row :=
  if values.size = spec.columns.size then
    match spec.preparedSpanDecoderBundle with
    | some bundle => bundle.row plan.resolve plan.results columns values
    | none => decodeRowWithoutBundle spec plan catalog columns values
  else
    throw (dataRowArityError values.size spec.columns.size)

private theorem decodeRowCandidate_eq_reference
    (spec : QuerySpec db Params Row cardinality) (plan : PreparedQueryPlan db)
    (catalog : ResolvedCatalog db) (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) :
    decodeRowCandidate spec plan catalog columns values =
      decodeRowReference spec plan catalog columns values := by
  by_cases hValues : values.size = spec.columns.size
  · simp [decodeRowCandidate, decodeRowReference, decodeRowWithoutBundle,
      hValues]
  · simp [decodeRowCandidate, decodeRowReference, hValues]

/-- Logical production retains the former eager single-row dispatcher; native
production uses the proved staged dispatcher. -/
@[implemented_by decodeRowCandidate]
private def decodeRow (spec : QuerySpec db Params Row cardinality)
    (plan : PreparedQueryPlan db)
    (catalog : ResolvedCatalog db) (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) : Except Error Row :=
  decodeRowReference spec plan catalog columns values

private def decodeManyRowsReference (spec : QuerySpec db Params Row .many)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) : Except Error (Array Row) :=
  rows.mapM (decodeRowReference spec plan catalog columns)

/-- Keep legacy decoder projections outside the generated-bundle fast path.
This helper is deliberately not inlined: a specification with a matching
bundle must not retain callbacks that cannot be selected. -/
@[noinline] private def decodeManyRowsWithoutBundle
    (expectedColumns : Nat) (spec : QuerySpec db Params Row .many)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) : Except Error (Array Row) :=
  match spec.preparedSpanDecode with
  | some decode =>
    guardedPreparedSpanRows expectedColumns decode
      plan.resolve plan.results columns rows
  | none =>
    match spec.preparedDecode with
    | some decode =>
      rows.mapM fun values =>
        if values.size = expectedColumns then
          let materialized := values.materialize
          decode plan.resolve plan.results columns materialized
        else
          throw (dataRowArityError values.size expectedColumns)
    | none =>
      let decode := spec.decode
      rows.mapM fun values =>
        if values.size = expectedColumns then
          let materialized := values.materialize
          decode catalog columns materialized
        else
          throw (dataRowArityError values.size expectedColumns)

/-- Keep the compatible row callback outside the matching-bundle fast path.
The specification width, rather than the mismatched bundle width, continues
to guard every row before the callback runs. -/
@[noinline] private def decodeManyRowsBundleWidthMismatch
    (expectedColumns : Nat) (bundle : PreparedSpanDecoderBundle Row)
    (plan : PreparedQueryPlan db) (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) : Except Error (Array Row) :=
  guardedPreparedSpanRows expectedColumns bundle.row
    plan.resolve plan.results columns rows

/-- Select the generated prepared decoder once for a complete result batch.
The row-arity guard deliberately remains inside each specialized map so a
malformed row has the same error and left-to-right precedence as `decodeRow`.
The fallback branches retain the same per-row materialization behavior.  The
staged helpers also keep unused legacy and row callbacks out of the matching
generated-bundle ownership path. -/
private def decodeManyRowsCandidate (spec : QuerySpec db Params Row .many)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) : Except Error (Array Row) :=
  let expectedColumns := spec.columns.size
  match spec.preparedSpanDecoderBundle with
  | some bundle =>
    if bundle.expectedColumns = expectedColumns then
      bundle.many plan.resolve plan.results columns rows
    else
      decodeManyRowsBundleWidthMismatch expectedColumns bundle plan columns rows
  | none =>
    decodeManyRowsWithoutBundle expectedColumns spec plan catalog columns rows

private theorem decodeManyRowsCandidate_eq_reference
    (spec : QuerySpec db Params Row .many) (plan : PreparedQueryPlan db)
    (catalog : ResolvedCatalog db) (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) :
    decodeManyRowsCandidate spec plan catalog columns rows =
      decodeManyRowsReference spec plan catalog columns rows := by
  cases bundleCase : spec.preparedSpanDecoderBundle with
  | some bundle =>
    by_cases expectedCase : bundle.expectedColumns = spec.columns.size
    · simp only [decodeManyRowsCandidate, bundleCase, expectedCase, ↓reduceIte]
      rw [bundle.many_eq_guardedRow, expectedCase]
      unfold guardedPreparedSpanRows decodeManyRowsReference
      apply congrArg (fun decode => rows.mapM decode)
      funext values
      simp [decodeRowReference, bundleCase]
    · simp only [decodeManyRowsCandidate, bundleCase, expectedCase, ↓reduceIte]
      unfold decodeManyRowsBundleWidthMismatch
      unfold guardedPreparedSpanRows decodeManyRowsReference
      apply congrArg (fun decode => rows.mapM decode)
      funext values
      simp [decodeRowReference, bundleCase]
  | none =>
    simp only [decodeManyRowsCandidate, decodeManyRowsReference, bundleCase]
    unfold decodeManyRowsWithoutBundle
    split <;> rename_i spanCase
    · unfold guardedPreparedSpanRows
      apply congrArg (fun decode => rows.mapM decode)
      funext values
      simp [decodeRowReference, bundleCase, spanCase]
    · split <;> rename_i preparedCase
      · apply congrArg (fun decode => rows.mapM decode)
        funext values
        simp [decodeRowReference, bundleCase, spanCase, preparedCase]
      · apply congrArg (fun decode => rows.mapM decode)
        funext values
        simp [decodeRowReference, bundleCase, spanCase, preparedCase]

namespace PreparedRowDispatchBenchmark

/-- Exact former per-row decoder dispatch for semantic and counter checks. -/
@[noinline] def decodeReference (spec : QuerySpec db Params Row .many)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) : Except Error (Array Row) :=
  decodeManyRowsReference spec plan catalog columns rows

/-- Exact selected-once production candidate for semantic and counter checks. -/
@[noinline] def decodeCandidate (spec : QuerySpec db Params Row .many)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) : Except Error (Array Row) :=
  decodeManyRowsCandidate spec plan catalog columns rows

/-- Hoisting decoder selection preserves every result and first error. -/
theorem decodeCandidate_eq_decodeReference
    (spec : QuerySpec db Params Row .many) (plan : PreparedQueryPlan db)
    (catalog : ResolvedCatalog db) (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) :
    decodeCandidate spec plan catalog columns rows =
      decodeReference spec plan catalog columns rows := by
  exact decodeManyRowsCandidate_eq_reference spec plan catalog columns rows

end PreparedRowDispatchBenchmark

namespace PreparedSingleRowDispatchBenchmark

/-- Exact former eager single-row decoder for semantic checks. -/
@[noinline] def decodeReference
    (spec : QuerySpec db Params Row cardinality)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) : Except Error Row :=
  decodeRowReference spec plan catalog columns values

/-- Exact staged single-row decoder for semantic and counter checks. -/
@[noinline] def decodeCandidate
    (spec : QuerySpec db Params Row cardinality)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) : Except Error Row :=
  decodeRowCandidate spec plan catalog columns values

/-- Staging callback ownership preserves every result and exact error. -/
theorem decodeCandidate_eq_decodeReference
    (spec : QuerySpec db Params Row cardinality)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) :
    decodeCandidate spec plan catalog columns values =
      decodeReference spec plan catalog columns values := by
  exact decodeRowCandidate_eq_reference spec plan catalog columns values

/-- Exact compiled single-row decoder seam for semantic and counter checks. -/
@[noinline] def decodeProduction
    (spec : QuerySpec db Params Row cardinality)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) : Except Error Row :=
  decodeRow spec plan catalog columns values

end PreparedSingleRowDispatchBenchmark

/-- Logical production keeps the former per-row dispatch; compiled production
uses the proved selected-once batch dispatcher. -/
@[implemented_by decodeManyRowsCandidate]
private def decodeManyRows (spec : QuerySpec db Params Row .many)
    (plan : PreparedQueryPlan db) (catalog : ResolvedCatalog db)
    (columns : Array Pg.Protocol.ColumnDesc)
    (rows : Array Pg.Protocol.DataRowSpans) : Except Error (Array Row) :=
  decodeManyRowsReference spec plan catalog columns rows

namespace CheckedQuery

/-- Exactly the selected codec callback, without the adapter's arity guard.
Codec observation laws concern this leaf, not checked query execution. -/
def decodeValues (spec : QuerySpec db Params Row cardinality)
    (catalog : ResolvedCatalog db) (plan : PreparedQueryPlan db)
    (columns : Array Pg.Protocol.ColumnDesc) (values : Pg.Protocol.DataRowSpans) :
    Except Error Row :=
  match spec.preparedSpanDecoderBundle with
  | some bundle => bundle.row plan.resolve plan.results columns values
  | none =>
    match spec.preparedSpanDecode with
    | some decode => decode plan.resolve plan.results columns values
    | none =>
      match spec.preparedDecode with
      | some decode => decode plan.resolve plan.results columns values.materialize
      | none => spec.decode catalog columns values.materialize

private theorem decodeRow_success {spec : QuerySpec db Params Row cardinality}
    {catalog : ResolvedCatalog db} {plan : PreparedQueryPlan db}
    {columns : Array Pg.Protocol.ColumnDesc} {values : Pg.Protocol.DataRowSpans} {row : Row}
    (decoded : decodeRow spec plan catalog columns values = .ok row) :
    values.size = spec.columns.size ∧ decodeValues spec catalog plan columns values = .ok row := by
  unfold decodeRow decodeRowReference at decoded
  split at decoded
  · exact ⟨‹_›, decoded⟩
  · contradiction

/-- An order- and multiplicity-preserving correspondence. -/
inductive Corresponds (relation : α → β → Prop) : List α → List β → Prop where
  | nil : Corresponds relation [] []
  | cons : relation x y → Corresponds relation xs ys → Corresponds relation (x :: xs) (y :: ys)

theorem Corresponds.imp {relation other : α → β → Prop}
    (rows : Corresponds relation xs ys) (step : ∀ x y, relation x y → other x y) :
    Corresponds other xs ys := by
  induction rows with
  | nil => exact .nil
  | cons head _ ih => exact .cons (step _ _ head) ih

private theorem list_mapM_success {f : α → Except ε β} {xs : List α} {ys : List β}
    (mapped : xs.mapM f = .ok ys) : Corresponds (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj mapped; exact .nil
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Except.bind] at mapped
    cases head : f x with
    | error error => simp [head] at mapped
    | ok value =>
      cases tail : xs.mapM f with
      | error error => simp [head, tail] at mapped
      | ok rest =>
        simp only [head, tail, pure, Except.pure, Except.ok.injEq] at mapped
        subst ys
        exact .cons head (ih tail)

def encodeParams (spec : QuerySpec db Params Row cardinality)
    (catalog : ResolvedCatalog db) (plan : PreparedQueryPlan db) (params : Params) :
    Except Error EncodedParams :=
  match spec.preparedEncode with
  | some encode => encode plan.resolve plan.params params
  | none => spec.encode catalog params

/-- Cardinality and decoding are selected only after portal verification. -/
def finish (spec : QuerySpec db Params Row cardinality)
    (catalog : ResolvedCatalog db) (plan : PreparedQueryPlan db) (rows : Pg.SpanRows) :
    Except Error (QueryResult cardinality Row) :=
  match cardinality with
  | .execute =>
      if rows.rows.isEmpty then .ok { tag := rows.tag }
      else .error (.queryDrift
        s!"execute query unexpectedly returned {rows.rows.size} data rows")
  | .exactlyOne =>
      if one : rows.rows.size = 1 then
        decodeRow spec plan catalog rows.columns rows.rows[0]
      else .error (.cardinality "exactly one row" s!"{rows.rows.size} rows")
  | .zeroOrOne =>
      if rows.rows.isEmpty then .ok none
      else if one : rows.rows.size = 1 then
        some <$> decodeRow spec plan catalog rows.columns rows.rows[0]
      else .error (.cardinality "zero or one row" s!"{rows.rows.size} rows")
  | .many => decodeManyRows spec plan catalog rows.columns rows.rows

/-- The observed row count and decoder correspondence, preserving row order
and duplicates. Each decoded row has the declared field arity. -/
@[expose] def Finishes (spec : QuerySpec db Params Row cardinality)
    (catalog : ResolvedCatalog db) (plan : PreparedQueryPlan db) (rows : Pg.SpanRows)
    (result : QueryResult cardinality Row) : Prop :=
  match cardinality with
  | .execute => rows.rows = #[] ∧ result.tag = rows.tag
  | .exactlyOne => ∃ values, rows.rows = #[values] ∧ values.size = spec.columns.size ∧
      decodeValues spec catalog plan rows.columns values = .ok result
  | .zeroOrOne =>
      (rows.rows = #[] ∧ result = none) ∨
      ∃ values value, rows.rows = #[values] ∧ result = some value ∧
        values.size = spec.columns.size ∧
        decodeValues spec catalog plan rows.columns values = .ok value
  | .many => Corresponds
      (fun values value => values.size = spec.columns.size ∧
        decodeValues spec catalog plan rows.columns values = .ok value)
      rows.rows.toList result.toList

theorem finish_success {spec : QuerySpec db Params Row cardinality}
    {catalog : ResolvedCatalog db} {plan : PreparedQueryPlan db} {rows : Pg.SpanRows}
    {result : QueryResult cardinality Row}
    (finished : finish spec catalog plan rows = .ok result) :
    Finishes spec catalog plan rows result := by
  cases cardinality with
  | execute =>
    simp only [finish] at finished
    split at finished
    · cases Except.ok.inj finished
      exact ⟨by simpa using ‹rows.rows.isEmpty = true›, rfl⟩
    · contradiction
  | exactlyOne =>
    simp only [finish] at finished
    split at finished
    · rename_i one
      obtain ⟨values, shape⟩ := Array.size_eq_one_iff.mp one
      refine ⟨values, shape, ?_⟩
      simp only [shape, Array.getElem_singleton] at finished
      exact decodeRow_success (spec := spec) finished
    · contradiction
  | zeroOrOne =>
    simp only [finish] at finished
    split at finished
    · exact .inl ⟨by simpa using ‹rows.rows.isEmpty = true›, (Except.ok.inj finished).symm⟩
    · split at finished
      · rename_i one
        obtain ⟨values, shape⟩ := Array.size_eq_one_iff.mp one
        simp only [shape, Array.getElem_singleton] at finished
        cases decoded : decodeRow spec plan catalog rows.columns values with
        | error error => simp [decoded, Functor.map, Except.map] at finished
        | ok value =>
          simp only [decoded, Functor.map, Except.map, Except.ok.injEq] at finished
          exact .inr ⟨values, value, shape, finished.symm, decodeRow_success decoded⟩
      · contradiction
  | many =>
    have mapped : rows.rows.toList.mapM (decodeRowReference spec plan catalog rows.columns) =
        .ok result.toList := by
      rw [← Array.toList_mapM]
      simpa only [finish, decodeManyRows, decodeManyRowsReference, Functor.map, Except.map] using
        congrArg (Functor.map Array.toList) finished
    exact (list_mapM_success mapped).imp fun _ _ decoded => decodeRow_success decoded

inductive Command (conn : CheckedConnection db) (spec : QuerySpec db Params Row cardinality) where
  | prepare
  | execute (receipt : Preparation.For conn.raw conn.catalog (.ofSpec spec))
      (encoded : EncodedParams)
  | markDrift (key : String) (error : Error)

@[expose] def Outcome (conn : CheckedConnection db) (spec : QuerySpec db Params Row cardinality) :
    Command conn spec → Type
  | .prepare => Except Error (Preparation.For conn.raw conn.catalog (.ofSpec spec))
  | .execute _ _ => Except Pg.Error Pg.SpanRows
  | .markDrift _ _ => Unit

def program (conn : CheckedConnection db) (spec : QuerySpec db Params Row cardinality)
    (params : Params) : Execution.Program (Command conn spec) (Outcome conn spec)
      (Except Error (QueryResult cardinality Row)) :=
  .call .prepare fun
    | .error error => .done (.error error)
    | .ok receipt =>
        let plan := receipt.val.plan
        match encodeParams spec conn.catalog plan params with
        | .error error => .done (.error error)
        | .ok encoded =>
            match validateEncodedParams spec.params.size encoded with
            | .error error => .done (.error error)
            | .ok () => .call (.execute receipt encoded) fun
                | .error error =>
                    let failure := executionFailure error
                    .call (.markDrift plan.cacheKey failure) fun () => .done (.error failure)
                | .ok rows =>
                    match verifyPreparedResultColumns plan rows.columns with
                    | .error error =>
                        .call (.markDrift plan.cacheKey error) fun () => .done (.error error)
                    | .ok () => .done (finish spec conn.catalog plan rows)

/-- Successful checked execution binds the actual encoded values through an
exact connection/catalog/query preparation receipt, checks portal descriptors,
and applies cardinality/decoding to those exact returned rows. -/
theorem success_trace {conn : CheckedConnection db}
    {spec : QuerySpec db Params Row cardinality} {params : Params}
    {trace : List (Execution.Event (Command conn spec) (Outcome conn spec))}
    {result : QueryResult cardinality Row}
    (executed : Execution.Executes (program conn spec params) trace (.ok result)) :
    ∃ receipt encoded rows,
      trace = [⟨.prepare, .ok receipt⟩, ⟨.execute receipt encoded, .ok rows⟩] ∧
      encodeParams spec conn.catalog receipt.val.plan params = .ok encoded ∧
      encoded.WellFormed spec.params.size ∧
      verifyPreparedResultColumns receipt.val.plan rows.columns = .ok () ∧
      finish spec conn.catalog receipt.val.plan rows = .ok result := by
  cases executed with
  | call executed =>
    rename_i preparation
    cases preparation with
    | error error => cases executed
    | ok receipt =>
      cases encoding : encodeParams spec conn.catalog receipt.val.plan params with
      | error error => simp only [encoding] at executed; cases executed
      | ok encoded =>
        simp only [encoding] at executed
        cases valid : validateEncodedParams spec.params.size encoded with
        | error error => simp only [valid] at executed; cases executed
        | ok acceptedParams =>
          cases acceptedParams
          simp only [valid] at executed
          cases executed with
          | call executed =>
            rename_i execution
            cases execution with
            | error error => cases executed with | call executed => cases executed
            | ok rows =>
              cases columns : verifyPreparedResultColumns receipt.val.plan rows.columns with
              | error error =>
                simp only [columns] at executed
                cases executed with | call executed => cases executed
              | ok acceptedColumns =>
                cases acceptedColumns
                simp only [columns] at executed
                obtain ⟨rfl, returned⟩ := Execution.executes_done_iff.mp executed
                exact ⟨receipt, encoded, rows, rfl, encoding,
                  validateEncodedParams_success valid, columns, returned.symm⟩

private def invoke (conn : CheckedConnection db) (spec : QuerySpec db Params Row cardinality) :
    (command : Command conn spec) → Async (Outcome conn spec command)
  | .prepare => prepareChecked db spec conn
  | .execute receipt encoded => executePreparedSpans conn.raw receipt.val.plan encoded
  | .markDrift key error => Internal.markPreparedDrift conn key error

/-- The public cardinality APIs all interpret this certified program. -/
def run (conn : CheckedConnection db) (spec : QuerySpec db Params Row cardinality)
    (params : Params) : Async (Except Error (QueryResult cardinality Row)) :=
  (program conn spec params).interpretWith (invoke conn spec) fun result _ => result

end CheckedQuery

/-- Execute a checked command that has no result columns. -/
def execute (spec : QuerySpec db Params Row .execute)
    (conn : CheckedConnection db) (params : Params) : Async (Except Error CommandResult) :=
  CheckedQuery.run conn spec params

/-- Execute a checked query whose application contract requires one row. -/
def fetchOne (spec : QuerySpec db Params Row .exactlyOne)
    (conn : CheckedConnection db) (params : Params) : Async (Except Error Row) :=
  CheckedQuery.run conn spec params

/-- Execute a checked query whose application contract permits at most one row. -/
def fetchOptional (spec : QuerySpec db Params Row .zeroOrOne)
    (conn : CheckedConnection db) (params : Params) : Async (Except Error (Option Row)) :=
  CheckedQuery.run conn spec params

/-- Execute a checked query returning all buffered rows in server order. -/
def fetchMany (spec : QuerySpec db Params Row .many)
    (conn : CheckedConnection db) (params : Params) : Async (Except Error (Array Row)) :=
  CheckedQuery.run conn spec params

end Pgx.Typed
