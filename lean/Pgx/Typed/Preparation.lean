module

public import Pgx.Typed.Descriptors
public import Pgx.Typed.Execution
public import Pg.Connection

public section

namespace Pgx.Typed.Preparation

/-- Exact query contract retained with a connection-local prepared statement.
Hashes select cache slots; they do not establish contract equality. -/
structure Identity where
  cacheKey : String
  contractHash : String
  sql : String
  params : Array ParamSpec
  columns : Array ColumnSpec
  resultFormats : Array UInt16
  deriving DecidableEq

@[expose] def Identity.ofSpec (spec : QuerySpec db Params Row cardinality) : Identity := {
  cacheKey := if spec.cacheKey.isEmpty then
    queryCacheKey db.contractHash spec.contractHash spec.sql else spec.cacheKey
  contractHash := spec.contractHash
  sql := spec.sql
  params := spec.params
  columns := spec.columns
  resultFormats := spec.resultFormats
}

def Identity.statementName (identity : Identity) : String :=
  "pgx_" ++ String.ofList (identity.cacheKey.toList.take 48)

structure Failure where
  error : Error
  /-- Parse/Describe succeeded, so the server already owns this name. -/
  installed : Bool

inductive Command where
  | prepare (connection : Pg.Connection) (name sql : String) (oids : Array UInt32)

@[expose] def Outcome (_ : Command) := Except Pg.Error Pg.Statement

def program (connection : Pg.Connection) (catalog : ResolvedCatalog db)
    (identity : Identity) :
    Execution.Program Command Outcome (Except Failure (PreparedQueryPlan db)) :=
  match resolvePreparedParams catalog identity.params with
  | .error error => .done (.error ⟨error, false⟩)
  | .ok resolved =>
      .call (.prepare connection identity.statementName identity.sql (resolved.map (·.oid))) fun
        | .error error => .done (.error ⟨.postgres error, false⟩)
        | .ok statement => .done <|
            (createPreparedQueryPlan catalog identity.cacheKey identity.contractHash
              identity.params resolved identity.columns identity.resultFormats statement).mapError
                (fun error => ⟨error, true⟩)

/-- A successful preparation records the exact connection, SQL, OID vector,
returned statement, and successful descriptor-plan construction. -/
theorem success_trace {connection : Pg.Connection} {catalog : ResolvedCatalog db}
    {identity : Identity} {plan : PreparedQueryPlan db}
    {trace : List (Execution.Event Command Outcome)}
    (executed : Execution.Executes (program connection catalog identity) trace (.ok plan)) :
    ∃ resolved statement,
      resolvePreparedParams catalog identity.params = .ok resolved ∧
      trace = [⟨.prepare connection identity.statementName identity.sql (resolved.map (·.oid)),
        .ok statement⟩] ∧
      createPreparedQueryPlan catalog identity.cacheKey identity.contractHash
        identity.params resolved identity.columns identity.resultFormats statement = .ok plan := by
  unfold program at executed
  split at executed
  · cases executed
  · rename_i resolved resolution
    cases executed with
    | call executed =>
      rename_i outcome
      cases outcome with
      | error error => cases executed
      | ok statement =>
        cases created : createPreparedQueryPlan catalog identity.cacheKey identity.contractHash
            identity.params resolved identity.columns identity.resultFormats statement with
        | error error => simp only [created, Except.mapError] at executed; cases executed
        | ok found =>
          simp only [created, Except.mapError] at executed
          cases executed
          exact ⟨resolved, statement, resolution, rfl, created⟩

/-- Cache payload indexed by the physical connection and its attached catalog.
Only production interpretation constructs managed preparation receipts. -/
structure Receipt (connection : Pg.Connection) (catalog : ResolvedCatalog db) where
  private mk ::
  identity : Identity
  plan : PreparedQueryPlan db
  prepared : ∃ trace, Execution.Executes (program connection catalog identity) trace (.ok plan)

@[expose] def For (connection : Pg.Connection) (catalog : ResolvedCatalog db) (identity : Identity) :=
  { receipt : Receipt connection catalog // receipt.identity = identity }

private def invoke : (command : Command) → Std.Async.Async (Outcome command)
  | .prepare connection name sql oids => Pg.Connection.prepare connection name sql oids

def run (connection : Pg.Connection) (catalog : ResolvedCatalog db) (identity : Identity) :
    Std.Async.Async (Except Failure (For connection catalog identity)) :=
  (program connection catalog identity).interpretWith invoke fun result evidence =>
    match result with
    | .error error => .error error
    | .ok plan => .ok ⟨⟨identity, plan, evidence⟩, rfl⟩

end Pgx.Typed.Preparation
