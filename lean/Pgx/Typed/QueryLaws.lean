module

public import Pgx.Typed.Query
public import Pgx.Typed.PreparedLaws
public import Pgx.Typed.SessionLaws

public section

namespace Pgx.Typed

namespace Attachment

structure Transcript where
  types : Array LiveType
  relations : Array LiveRelation
  indexes : Array LiveIndex
  constraints : Array Pgx.ConstraintIR
  views : Array Pgx.ViewIR
  routines : Array Pgx.RoutineIR
  extensions : Array (String × String)
  ownership : Array Internal.ExtensionTypeOwnership

def Transcript.observed (t : Transcript) : CatalogContract.Observation :=
  observation t.types t.relations t.indexes t.constraints t.views t.routines t.extensions t.ownership

def Transcript.events (t : Transcript) (db : DatabaseDesc) (connection : Pg.Connection) (major : Nat) :
    List (Execution.Event (Command connection) (Outcome connection)) := [
  ⟨.types, .ok t.types⟩, ⟨.relations, .ok t.relations⟩,
  ⟨.indexes (relevantRelations db t.relations) t.types, .ok t.indexes⟩,
  ⟨.constraints major (relevantRelations db t.relations) t.types t.indexes, .ok t.constraints⟩,
  ⟨.views (metadataSchemas db), .ok t.views⟩,
  ⟨.routines (metadataSchemas db) t.types, .ok t.routines⟩,
  ⟨.extensions, .ok t.extensions⟩, ⟨.ownership t.types, .ok t.ownership⟩]

theorem Receipt.catalog_agrees (receipt : Receipt db connection major) :
    ∃ transcript : Transcript,
      Execution.Executes (program db connection major) (transcript.events db connection major) (.ok receipt.catalog) ∧
      CatalogContract.Agrees db transcript.observed receipt.catalog := by
  obtain ⟨trace, executed⟩ := receipt.accepted
  obtain ⟨types, relations, indexes, constraints, views, routines, extensions, ownership, traceEq, agrees⟩ :=
    success_trace executed
  refine ⟨⟨types, relations, indexes, constraints, views, routines, extensions, ownership⟩, ?_, agrees⟩
  simpa only [Transcript.events, traceEq] using executed

end Attachment

/-- Actual ordered setup evidence on one physical connection. SQL execution,
catalog-row decoding/normalization and continued connection-generation,
session/schema and named-statement ownership are the external boundaries. -/
def CheckedConnection.Attached (conn : CheckedConnection db) : Prop :=
  ∃ (session : Session.Receipt db conn.raw)
    (catalog : Attachment.Receipt db conn.raw session.serverMajor)
    (sessionTranscript : Session.Transcript) (settings : Session.Readback)
    (catalogTranscript : Attachment.Transcript),
    Execution.Executes (AttachFlow.program db conn.raw)
      [⟨.session, .ok session⟩, ⟨.catalog session, .ok catalog⟩] (.ok conn.catalog) ∧
    catalog.catalog = conn.catalog ∧
    Execution.Executes (Session.program db conn.raw) (sessionTranscript.events db conn.raw) (.ok session.serverMajor) ∧
    sessionTranscript.Decodes settings ∧ settings.Agrees db session.serverMajor ∧
    Execution.Executes (Attachment.program db conn.raw session.serverMajor)
      (catalogTranscript.events db conn.raw session.serverMajor) (.ok conn.catalog) ∧
    CatalogContract.Agrees db catalogTranscript.observed conn.catalog

theorem CheckedConnection.attachment_contract (conn : CheckedConnection db) : conn.Attached := by
  obtain ⟨trace, executed⟩ := conn.attached
  obtain ⟨session, receipt, traceEq, catalogEq⟩ := AttachFlow.success_trace executed
  obtain ⟨sessionTranscript, settings, sessionRan, decoded, sessionAgrees⟩ := session.session_agrees
  obtain ⟨catalogTranscript, catalogRan, catalogAgrees⟩ := receipt.catalog_agrees
  refine ⟨session, receipt, sessionTranscript, settings, catalogTranscript,
    traceEq ▸ executed, catalogEq.symm, sessionRan, decoded, sessionAgrees, ?_, ?_⟩
  · simpa only [catalogEq] using catalogRan
  · simpa only [catalogEq] using catalogAgrees

namespace Preparation

theorem Receipt.column_count {connection : Pg.Connection} {catalog : ResolvedCatalog db}
    (receipt : Receipt connection catalog) : receipt.plan.columns.size = receipt.identity.columns.size := by
  obtain ⟨trace, prepared⟩ := receipt.prepared
  obtain ⟨resolved, statement, _, _, created⟩ := success_trace prepared
  obtain ⟨_, _, _, _, _, _, _, _, formats, resolutions, _, resolvedOk, _, columns⟩ :=
    createPreparedQueryPlan_postcondition catalog receipt.identity.cacheKey receipt.identity.contractHash
      receipt.identity.params resolved receipt.identity.columns receipt.identity.resultFormats statement receipt.plan created
  have size := (PreparedResults.resolve_success catalog receipt.identity.columns formats resolutions resolvedOk).1
  simp only [columns, Array.size_map, size]

/-- A managed cache receipt binds exact SQL/descriptors to actual preparation
on its indexed connection; no cache-key hash injectivity assumption is used. -/
theorem Receipt.checked {connection : Pg.Connection} {catalog : ResolvedCatalog db}
    {identity : Identity} (receipt : For connection catalog identity)
    (representable : identity.columns.size < USize.size) :
    ∃ resolved statement,
      resolvePreparedParams catalog identity.params = .ok resolved ∧
      Execution.Executes (program connection catalog identity)
        [⟨.prepare connection identity.statementName identity.sql (resolved.map (·.oid)), .ok statement⟩]
        (.ok receipt.val.plan) ∧
      receipt.val.plan.statement = statement ∧
      PreparedParams.Agree identity.params receipt.val.plan.params statement.paramTypes ∧
      PreparedColumns.Agree receipt.val.plan.columns statement.columns false ∧
      receipt.val.plan.results.size = identity.columns.size ∧
      receipt.val.plan.columns.size = identity.columns.size ∧
      ∃ formats, PreparedResults.expandFormats identity.columns.size identity.resultFormats = .ok formats ∧
        ∀ i, i < identity.columns.size →
          PreparedResults.Matches catalog identity.columns[i]! formats[i]!
            receipt.val.plan.results[i]! receipt.val.plan.columns[i]! := by
  obtain ⟨trace, prepared⟩ := receipt.val.prepared
  rw [receipt.property] at prepared
  obtain ⟨resolved, statement, paramsOk, traceEq, created⟩ := success_trace prepared
  have size : receipt.val.plan.columns.size = identity.columns.size := by
    simpa only [receipt.property] using receipt.val.column_count
  have checked := createPreparedQueryPlan_checked catalog identity.cacheKey identity.contractHash
    identity.params resolved identity.columns identity.resultFormats statement receipt.val.plan
    (by omega) created
  exact ⟨resolved, statement, paramsOk, traceEq ▸ prepared, checked⟩

end Preparation

namespace CheckedQuery

/-- Nullable cell observation is exact: SQL NULL corresponds only to `none`.
The non-NULL relation is the primitive text/binary codec law for the named type. -/
def NullableCell (observe : Pgx.TypeRef → UInt16 → ByteArray → Scalar → Prop)
    (ty : Pgx.TypeRef) (format : UInt16) : Option ByteArray → Option Scalar → Prop
  | none, none => True
  | some bytes, some value => observe ty format bytes value
  | _, _ => False

structure Scalarization (Params Row Scalar : Type) where
  parameter : Params → Nat → Option Scalar
  field : Row → Nat → Option Scalar
  observe : Pgx.TypeRef → UInt16 → ByteArray → Scalar → Prop

def Scalarization.Parameters (meaning : Scalarization Params Row Scalar)
    (spec : QuerySpec db Params Row cardinality) (params : Params) (encoded : EncodedParams) : Prop :=
  ∀ i, i < spec.params.size →
    NullableCell meaning.observe spec.params[i]!.ty encoded.formats[i]! encoded.values[i]!
      (meaning.parameter params i) ∧
    (spec.params[i]!.nullable = false → meaning.parameter params i ≠ none)

def Scalarization.RowFields (meaning : Scalarization Params Row Scalar)
    (spec : QuerySpec db Params Row cardinality) (columns : Array Pg.Protocol.ColumnDesc)
    (values : Pg.Protocol.DataRowSpans) (row : Row) : Prop :=
  values.size = spec.columns.size ∧ ∀ i, i < spec.columns.size →
    ∃ bytes, values.cell? i = some bytes ∧
      NullableCell meaning.observe spec.columns[i]!.ty columns[i]!.format bytes (meaning.field row i) ∧
      (spec.columns[i]!.nullable = false → meaning.field row i ≠ none)

/-- Leaf laws for the selected user/generated codecs. They describe individual
nullable fields and scalarizations, not attachment, preparation, execution, or
cardinality. For source CHECK proofs, choose nullable SourceMeaning atoms and
the generated environment's exact field scalarizations. -/
structure CodecLaws (conn : CheckedConnection db) (spec : QuerySpec db Params Row cardinality)
    (meaning : Scalarization Params Row Scalar) : Prop where
  encode : ∀ (receipt : Preparation.For conn.raw conn.catalog (.ofSpec spec)) params encoded,
    encodeParams spec conn.catalog receipt.val.plan params = .ok encoded →
    encoded.WellFormed spec.params.size → meaning.Parameters spec params encoded
  decode : ∀ (receipt : Preparation.For conn.raw conn.catalog (.ofSpec spec)) columns values row,
    values.size = spec.columns.size →
    PreparedColumns.Agree receipt.val.plan.columns columns true →
    decodeValues spec conn.catalog receipt.val.plan columns values = .ok row →
    meaning.RowFields spec columns values row

/-- Observation of the exact returned row sequence, preserving cardinality,
order, duplicates, NULLs, and command tags. -/
@[expose] def ObservedResult (meaning : Scalarization Params Row Scalar)
    (spec : QuerySpec db Params Row cardinality) (rows : Pg.SpanRows)
    (result : QueryResult cardinality Row) : Prop :=
  match cardinality with
  | .execute => rows.rows = #[] ∧ result.tag = rows.tag
  | .exactlyOne => ∃ values, rows.rows = #[values] ∧ meaning.RowFields spec rows.columns values result
  | .zeroOrOne => (rows.rows = #[] ∧ result = none) ∨
      ∃ values value, rows.rows = #[values] ∧ result = some value ∧ meaning.RowFields spec rows.columns values value
  | .many => Corresponds (meaning.RowFields spec rows.columns) rows.rows.toList result.toList

theorem finishes_observed {conn : CheckedConnection db}
    {spec : QuerySpec db Params Row cardinality} {meaning : Scalarization Params Row Scalar}
    (laws : CodecLaws conn spec meaning)
    (receipt : Preparation.For conn.raw conn.catalog (.ofSpec spec))
    {rows : Pg.SpanRows} {result : QueryResult cardinality Row}
    (portal : PreparedColumns.Agree receipt.val.plan.columns rows.columns true)
    (finished : Finishes spec conn.catalog receipt.val.plan rows result) :
    ObservedResult meaning spec rows result := by
  unfold Finishes at finished
  cases cardinality with
  | execute => exact finished
  | exactlyOne =>
    obtain ⟨values, shape, width, decoded⟩ := finished
    exact ⟨values, shape, laws.decode receipt rows.columns values result width portal decoded⟩
  | zeroOrOne =>
    rcases finished with empty | ⟨values, value, shape, resultEq, width, decoded⟩
    · exact .inl empty
    · exact .inr ⟨values, value, shape, resultEq,
        laws.decode receipt rows.columns values value width portal decoded⟩
  | many =>
    exact finished.imp fun values value decoded =>
      laws.decode receipt rows.columns values value decoded.1 portal decoded.2

/-- Full successful execution contract. Its receipt includes the exact
preparation trace; its second event binds those exact encoded values through
that statement on the same checked connection. -/
def Succeeds (conn : CheckedConnection db) (spec : QuerySpec db Params Row cardinality)
    (params : Params) (trace : List (Execution.Event (Command conn spec) (Outcome conn spec)))
    (result : QueryResult cardinality Row) : Prop :=
  ∃ (receipt : Preparation.For conn.raw conn.catalog (.ofSpec spec)) (encoded : EncodedParams) (rows : Pg.SpanRows),
    trace = [⟨.prepare, .ok receipt⟩, ⟨.execute receipt encoded, .ok rows⟩] ∧
    encodeParams spec conn.catalog receipt.val.plan params = .ok encoded ∧
    encoded.WellFormed spec.params.size ∧
    PreparedParams.Agree spec.params receipt.val.plan.params receipt.val.plan.statement.paramTypes ∧
    PreparedColumns.Agree receipt.val.plan.columns receipt.val.plan.statement.columns false ∧
    PreparedColumns.Agree receipt.val.plan.columns rows.columns true ∧
    receipt.val.plan.results.size = spec.columns.size ∧
    receipt.val.plan.columns.size = spec.columns.size ∧
    (∃ formats, PreparedResults.expandFormats spec.columns.size spec.resultFormats = .ok formats ∧
      ∀ i, i < spec.columns.size → PreparedResults.Matches conn.catalog spec.columns[i]! formats[i]!
        receipt.val.plan.results[i]! receipt.val.plan.columns[i]!) ∧
    Finishes spec conn.catalog receipt.val.plan rows result

theorem success_contract {conn : CheckedConnection db}
    {spec : QuerySpec db Params Row cardinality} {params : Params}
    {trace : List (Execution.Event (Command conn spec) (Outcome conn spec))}
    {result : QueryResult cardinality Row}
    (representable : spec.columns.size < USize.size)
    (executed : Execution.Executes (program conn spec params) trace (.ok result)) :
    Succeeds conn spec params trace result := by
  obtain ⟨receipt, encoded, rows, traceEq, encoding, wellFormed, columns, finished⟩ := success_trace executed
  obtain ⟨resolved, statement, _, _, retained, paramsAgree, described, resultsSize, columnsSize, formats⟩ :=
    Preparation.Receipt.checked receipt (by exact representable)
  have size : receipt.val.plan.columns.size = spec.columns.size := columnsSize
  have portal := (verifyPreparedResultColumns_success_iff receipt.val.plan rows.columns (by omega)).mp columns
  refine ⟨receipt, encoded, rows, traceEq, encoding, wellFormed, ?_, ?_, portal,
    resultsSize, columnsSize, formats, finish_success finished⟩
  · simpa only [retained, Preparation.Identity.ofSpec] using paramsAgree
  · simpa only [retained] using described

/-- Composes actual checked execution with field-level codec meaning. The
PostgreSQL/channel leaf must preserve the named statement and Bind bytes on
this live connection generation; raw session/schema mutation or DEALLOCATE is
outside that leaf contract. No whole-query correctness premise is used. -/
theorem success_observations {conn : CheckedConnection db}
    {spec : QuerySpec db Params Row cardinality} {params : Params}
    {trace : List (Execution.Event (Command conn spec) (Outcome conn spec))}
    {result : QueryResult cardinality Row} {meaning : Scalarization Params Row Scalar}
    (laws : CodecLaws conn spec meaning) (representable : spec.columns.size < USize.size)
    (executed : Execution.Executes (program conn spec params) trace (.ok result)) :
    ∃ (receipt : Preparation.For conn.raw conn.catalog (.ofSpec spec)) (encoded : EncodedParams) (rows : Pg.SpanRows),
      trace = [⟨.prepare, .ok receipt⟩, ⟨.execute receipt encoded, .ok rows⟩] ∧
      meaning.Parameters spec params encoded ∧ ObservedResult meaning spec rows result := by
  obtain ⟨receipt, encoded, rows, traceEq, encoding, wellFormed, _, _, portal,
    _, _, _, finished⟩ := success_contract representable executed
  exact ⟨receipt, encoded, rows, traceEq, laws.encode receipt params encoded encoding wellFormed,
    finishes_observed laws receipt portal finished⟩

/-- The defining adapter guarantee: checked setup, exact preparation and Bind
inputs, verified result descriptors, and cardinality/decoder fidelity compose
on the same managed connection and catalog. -/
theorem checked_execution {conn : CheckedConnection db}
    {spec : QuerySpec db Params Row cardinality} {params : Params}
    {trace : List (Execution.Event (Command conn spec) (Outcome conn spec))}
    {result : QueryResult cardinality Row}
    (representable : spec.columns.size < USize.size)
    (executed : Execution.Executes (program conn spec params) trace (.ok result)) :
    conn.Attached ∧ Succeeds conn spec params trace result :=
  ⟨conn.attachment_contract, success_contract representable executed⟩

end CheckedQuery
end Pgx.Typed
