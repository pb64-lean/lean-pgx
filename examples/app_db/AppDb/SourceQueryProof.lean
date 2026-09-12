module

public meta import AppDb
public meta import Pgx.Typed.QueryLaws

public meta section

namespace AppDb.SourceQueryProof

open Pgx.Typed Pgx.Typed.CheckedQuery Pgx.Constraint
open AppDb.Queries.ListConstraintCases

/-- Exact physical-column scalarization of the generated refined result. -/
def field (row : Row) : Nat → Option SourceMeaning.Atom
  | 0 => some (.integer row.val.id.toInt)
  | 1 => some (.integer (AppDb.Types.AppBoundedSmallint.toBase row.val.smallAlias).toInt)
  | 2 => (row.val.mediumAlias.map (fun value => value.toInt)).map .integer
  | 3 => (row.val.enabledAlias.map (fun value => value)).map .boolean
  | 4 => some (.text row.val.textAlias)
  | _ => none

/-- The external codec relation concerns one named scalar and its exact bytes;
it includes PostgreSQL text representability, not a whole-query premise. -/
def scalarization (observe : Pgx.TypeRef → UInt16 → ByteArray → SourceMeaning.Atom → Prop) :
    Scalarization Params Row SourceMeaning.Atom where
  parameter _ _ := none
  field := field
  observe ty format bytes atom := observe ty format bytes atom ∧
    match atom with
    | .text text => SourceMeaning.LegalText text
    | _ => True

/-- Nonidentity SQL aliases are pulled back to the same per-index scalars
whose byte-level interpretation is supplied by `CodecLaws`. -/
theorem projected_fields (row : Row) :
    sourceEnvironment0 row.val (.column "medium_value") = field row 2 ∧
    sourceEnvironment1 row.val (.column "enabled") = field row 3 ∧
    sourceEnvironment1 row.val (.column "medium_value") = field row 2 ∧
    sourceEnvironment2 row.val (.column "text_value") = field row 4 ∧
    sourceEnvironment3 row.val (.column "small_value") = field row 1 ∧
    sourceEnvironment3 row.val (.column "enabled") = field row 3 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def SourceChecks (row : Row) : Prop :=
  ∃ (d0 : SourceMeaning.Denotation sourceContext0 sourceText0 sourceValidated0)
    (d1 : SourceMeaning.Denotation sourceContext1 sourceText1 sourceValidated1)
    (d2 : SourceMeaning.Denotation sourceContext2 sourceText2 sourceValidated2)
    (d3 : SourceMeaning.Denotation sourceContext3 sourceText3 sourceValidated3),
    SourceMeaning.accepts (d0.meaning.eval (sourceEnvironment0 row.val)) ∧
    SourceMeaning.accepts (d1.meaning.eval (sourceEnvironment1 row.val)) ∧
    SourceMeaning.accepts (d2.meaning.eval (sourceEnvironment2 row.val)) ∧
    SourceMeaning.accepts (d3.meaning.eval (sourceEnvironment3 row.val))

theorem sourceChecks (row : Row) : SourceChecks row := by
  obtain ⟨d0, d1, d2, d3, accepted⟩ := validPred_source row.val
  exact ⟨d0, d1, d2, d3, accepted.mp row.property⟩

/-- Actual checked execution preserves the ordered span/result relation and
all original source CHECK meanings at those exact decoded field scalars.
Preparation, attachment and Bind are supplied by the production-linked
execution theorem; only individual codec/PG scalar observations are assumed. -/
theorem execution_source_contract
    {conn : CheckedConnection AppDb.database}
    {trace : List (Execution.Event (Command conn spec) (Outcome conn spec))}
    {result : Array Row}
    (observe : Pgx.TypeRef → UInt16 → ByteArray → SourceMeaning.Atom → Prop)
    (laws : CodecLaws conn spec (scalarization observe))
    (representable : spec.columns.size < USize.size)
    (executed : Execution.Executes (program conn spec {}) trace (.ok result)) :
    conn.Attached ∧ Succeeds conn spec {} trace result ∧
    ∃ (receipt : Preparation.For conn.raw conn.catalog (.ofSpec spec))
      (encoded : EncodedParams) (rows : Pg.SpanRows),
      trace = [⟨.prepare, .ok receipt⟩, ⟨.execute receipt encoded, .ok rows⟩] ∧
      Corresponds (fun spans row =>
        (scalarization observe).RowFields spec rows.columns spans row ∧ SourceChecks row)
        rows.rows.toList result.toList := by
  obtain ⟨receipt, encoded, rows, traceEq, _, fields⟩ :=
    success_observations laws representable executed
  refine ⟨conn.attachment_contract, success_contract representable executed,
    receipt, encoded, rows, traceEq, ?_⟩
  exact Corresponds.imp fields fun _ row observed => ⟨observed, sourceChecks row⟩

end AppDb.SourceQueryProof
