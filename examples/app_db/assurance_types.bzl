"""Exact statements for actual emitted CHECK artifacts, including renamed fields."""

def _denotation(namespace, index):
    return "Pgx.Constraint.SourceMeaning.Denotation {0}.sourceContext{1} {0}.sourceText{1} {0}.sourceValidated{1}".format(namespace, index)

def _acceptance(namespace, index, environment):
    return "Pgx.Constraint.resultPasses ({0}.evaluateCheck{1} value) ↔ Pgx.Constraint.SourceMeaning.accepts (denotation.meaning.eval {2})".format(namespace, index, environment)

def _source_types(namespace, data, indices):
    result = {}
    for index in indices:
        result["{}.evaluateCheck{}_source".format(namespace, index)] = "∀ (value : {0}.{1}), ∃ denotation : {2}, {3}".format(namespace, data, _denotation(namespace, index), _acceptance(namespace, index, "({}.sourceEnvironment{} value)".format(namespace, index)))
        result["{}.evaluateCheck{}_observed".format(namespace, index)] = "∀ (value : {0}.{1}) (observed : Pgx.Constraint.SourceMeaning.Environment), {0}.sourceContext{2}.Observes observed → {0}.sourceEnvironment{2} value = observed → ∃ denotation : {3}, {4}".format(namespace, data, index, _denotation(namespace, index), _acceptance(namespace, index, "observed"))
    return result

def _aggregate_type(namespace, data, indices):
    binders = " ".join(["∃ denotation{0} : {1},".format(index, _denotation(namespace, index)) for index in indices])
    predicates = " ∧ ".join(["Pgx.Constraint.SourceMeaning.accepts (denotation{1}.meaning.eval ({0}.sourceEnvironment{1} value))".format(namespace, index) for index in indices])
    return "∀ (value : {0}.{1}), {2} {0}.ValidPred value ↔ {3}".format(namespace, data, binders, predicates)

# The email source covers text primitives/domain nulls; the bounded integer
# domain covers merged native bounds. Table and renamed query declarations
# cover nullable native ranges, booleans, NULL/UNKNOWN, btrim/POSITION and <>.
def _all_types():
    result = {}
    for namespace, data, indices in [
        ("AppDb.Types.AppEmailAddress", "Data", [0, 1]),
        ("AppDb.Types.AppBoundedSmallint", "Data", [0]),
        ("AppDb.Types.AppPositiveNullable", "Data", [0]),
        ("AppDb.Schema.App.ConstraintProofCases", "Data", [0, 1, 2, 3]),
        ("AppDb.Queries.ListConstraintCases", "RowData", [0, 1, 2, 3]),
    ]:
        result.update(_source_types(namespace, data, indices))
        result[namespace + ".validPred_source"] = _aggregate_type(namespace, data, indices)
    result.update(_source_types("AppDb.Schema.App.Users", "Data", [0, 1, 2]))
    result["AppDb.SourceQueryProof.sourceChecks"] = "∀ (row : AppDb.Queries.ListConstraintCases.Row), AppDb.SourceQueryProof.SourceChecks row"
    result["AppDb.SourceQueryProof.projected_fields"] = "∀ (row : AppDb.Queries.ListConstraintCases.Row), AppDb.Queries.ListConstraintCases.sourceEnvironment0 row.val (Pgx.Constraint.SourceMeaning.Input.column \"medium_value\") = AppDb.SourceQueryProof.field row 2 ∧ AppDb.Queries.ListConstraintCases.sourceEnvironment1 row.val (Pgx.Constraint.SourceMeaning.Input.column \"enabled\") = AppDb.SourceQueryProof.field row 3 ∧ AppDb.Queries.ListConstraintCases.sourceEnvironment1 row.val (Pgx.Constraint.SourceMeaning.Input.column \"medium_value\") = AppDb.SourceQueryProof.field row 2 ∧ AppDb.Queries.ListConstraintCases.sourceEnvironment2 row.val (Pgx.Constraint.SourceMeaning.Input.column \"text_value\") = AppDb.SourceQueryProof.field row 4 ∧ AppDb.Queries.ListConstraintCases.sourceEnvironment3 row.val (Pgx.Constraint.SourceMeaning.Input.column \"small_value\") = AppDb.SourceQueryProof.field row 1 ∧ AppDb.Queries.ListConstraintCases.sourceEnvironment3 row.val (Pgx.Constraint.SourceMeaning.Input.column \"enabled\") = AppDb.SourceQueryProof.field row 3"
    result["AppDb.SourceQueryProof.execution_source_contract"] = "∀ {conn : Pgx.Typed.CheckedConnection AppDb.database} {trace : List (Pgx.Typed.Execution.Event (Pgx.Typed.CheckedQuery.Command conn AppDb.Queries.ListConstraintCases.spec) (Pgx.Typed.CheckedQuery.Outcome conn AppDb.Queries.ListConstraintCases.spec))} {result : Array AppDb.Queries.ListConstraintCases.Row} (observe : Pgx.TypeRef → UInt16 → ByteArray → Pgx.Constraint.SourceMeaning.Atom → Prop), Pgx.Typed.CheckedQuery.CodecLaws conn AppDb.Queries.ListConstraintCases.spec (AppDb.SourceQueryProof.scalarization observe) → AppDb.Queries.ListConstraintCases.spec.columns.size < USize.size → Pgx.Typed.Execution.Executes (Pgx.Typed.CheckedQuery.program conn AppDb.Queries.ListConstraintCases.spec {}) trace (Except.ok result) → conn.Attached ∧ Pgx.Typed.CheckedQuery.Succeeds conn AppDb.Queries.ListConstraintCases.spec {} trace result ∧ ∃ (receipt : Pgx.Typed.Preparation.For conn.raw conn.catalog (Pgx.Typed.Preparation.Identity.ofSpec AppDb.Queries.ListConstraintCases.spec)) (encoded : Pgx.Typed.EncodedParams) (rows : Pg.SpanRows), trace = [⟨Pgx.Typed.CheckedQuery.Command.prepare, Except.ok receipt⟩, ⟨Pgx.Typed.CheckedQuery.Command.execute receipt encoded, Except.ok rows⟩] ∧ Pgx.Typed.CheckedQuery.Corresponds (fun spans row => (AppDb.SourceQueryProof.scalarization observe).RowFields AppDb.Queries.ListConstraintCases.spec rows.columns spans row ∧ AppDb.SourceQueryProof.SourceChecks row) rows.rows.toList result.toList"
    return result

GENERATED_SOURCE_TYPES = _all_types()
