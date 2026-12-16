import Pgx.Cli
import Pgx.Codegen.Probe
import Pgx.Typed.Catalog

/-! Live generation cases that cannot be shared by the PG17/18 query set. -/

namespace Pgx.Test.LiveProbe

open Std.Async Pgx.Codegen.Probe

private def config : Config := {
  schemas := #["app"]
  session := { searchPath := #["app", "pg_catalog"] }
}

private def fail (message : String) : Async α := throw (IO.userError message)

private def exec (conn : Pg.Connection) (sql : String) : Async Unit := do
  if let .error error ← conn.exec sql then fail s!"{sql}: {error}"

private def checkRows (conn : Pg.Connection) (sql : String)
    (expected : Array (Array (Option ByteArray))) : Async Unit := do
  match ← conn.query sql with
  | .ok #[rows] => unless rows.rows == expected do fail s!"unexpected rows for {sql}"
  | .ok _ => fail s!"expected exactly one result set for {sql}"
  | .error error => fail s!"{sql}: {error}"

private def checkCopy (conn : Pg.Connection) : Async Unit := do
  for sql in #["-- import\nCOPY app.target (id) FROM /* stream */ STDIN;",
      "DO LANGUAGE E'plpgsql' 'BEGIN NULL; END; --\\'; COPY (SELECT 1) TO STDOUT;",
      "/* export */ COPY (SELECT id FROM app.target) TO STDOUT;"] do
    let query : QueryInput := { name := "Copy", sql, cardinality := .execute }
    match ← probeDatabase conn { config with queries := #[query] } with
    | .error (.invalidQuery "Copy" message) =>
      unless message.contains "client COPY" do fail message
    | .error error => fail s!"wrong client COPY diagnostic: {error}"
    | .ok _ => fail s!"admitted client COPY: {sql}"
    let migration := "INSERT INTO app.target VALUES (1);\n" ++ sql
    match ← Pgx.Cli.replayMigration conn "copy.sql" migration with
    | .error message =>
      unless message.contains "copy.sql" && message.contains "client COPY" do fail message
    | .ok _ => fail s!"replayed client COPY: {sql}"
    -- No earlier statements ran and the connection still accepts queries.
    checkRows conn "SELECT id FROM app.target" #[]
  exec conn "SET LOCAL standard_conforming_strings = off"
  match ← Pgx.Cli.replayMigration conn "legacy.sql" "SELECT '\\''; COPY app.target FROM STDIN" with
  | .error message => unless message.contains "client COPY" do fail message
  | .ok _ => fail "missed COPY following an escaped quote"
  exec conn "SET LOCAL standard_conforming_strings = on"

private def checkReturning (conn : Pg.Connection) (major : Nat) : Async Unit := do
  let check (sql : String) (row : Array (Option String)) (widenAll := false) : Async Unit := do
    let query : QueryInput := { name := "Returning", sql, cardinality := .exactlyOne }
    match ← probeDatabase conn { config with queries := #[query] } with
    | .error error => fail s!"{sql}: {error}"
    | .ok db =>
      let #[result] := db.queries | fail s!"missing query for {sql}"
      let nullable := row.map fun value => widenAll || value.isNone
      unless result.columns.map (·.nullable) == nullable &&
          result.columns.map (·.nullWidened) == nullable && result.rowPreservedRelations.isEmpty do
        fail s!"unexpected RETURNING metadata for {sql}: {repr result.columns}"
    checkRows conn sql #[row.map fun value => value.map String.toUTF8]
  check "INSERT INTO app.target VALUES (1) RETURNING id" #[some "1"]
  check "UPDATE app.target SET id = 2 RETURNING id" #[some "2"]
  check "DELETE FROM app.target RETURNING id" #[some "2"]
  if major == 18 then
    check "INSERT INTO app.target VALUES (1) RETURNING id, old.id AS before_id, new.id AS after_id"
      #[some "1", none, some "1"]
    check "UPDATE app.target SET id = 2 RETURNING id, old.id AS before_id, new.id AS after_id"
      #[some "2", some "1", some "2"]
    check "DELETE FROM app.target RETURNING id, old.id AS before_id, new.id AS after_id"
      #[some "2", some "2", none]
    check "INSERT INTO app.target AS t VALUES (1) RETURNING WITH (OLD AS o, NEW AS n) \
      o.id AS before_id, n.id AS after_id, t.id" #[none, some "1", some "1"]
    check "DELETE FROM app.target RETURNING WITH (NEW AS old, OLD AS new) \
      old.id AS after_id, new.id AS before_id" #[none, some "1"]
    let merge := "MERGE INTO app.target t USING (VALUES (1)) s(id) ON t.id = s.id \
      WHEN MATCHED THEN DELETE WHEN NOT MATCHED THEN INSERT VALUES (s.id) \
      RETURNING old.id AS before_id, new.id AS after_id"
    check merge #[none, some "1"] true
    check merge #[some "1", none] true

    exec conn "CREATE TABLE app.parent(id int NOT NULL NO INHERIT); \
      CREATE TABLE app.child() INHERITS (app.parent); INSERT INTO app.child VALUES (NULL)"
    check "UPDATE app.parent SET id = id RETURNING old.id AS before_id, new.id AS after_id"
      #[none, none]
    check "MERGE INTO app.parent p USING (VALUES (1)) s(id) ON p.id IS NULL \
      WHEN MATCHED THEN UPDATE SET id = p.id RETURNING old.id AS before_id, new.id AS after_id"
      #[none, none]
    check "INSERT INTO app.parent VALUES (1) RETURNING new.id" #[some "1"] true

private def checkQuotedDomain (conn : Pg.Connection) : Async Unit := do
  let checked := "CREATE DOMAIN app.\"integer\" AS integer CHECK (VALUE > 0); "
  let referring := "CREATE DOMAIN app.d AS integer; "
  for setup in #[referring ++ checked, checked ++ referring] do
    exec conn ("SAVEPOINT domain_order; " ++ setup ++
      "ALTER DOMAIN app.d ADD CHECK (VALUE::app.\"integer\" IS NOT NULL)")
    match ← probeDatabase conn config with
    | .error (.unsupportedConstraint "app.d (domain)" _ _ diagnostic) =>
      unless diagnostic.category == .unsafeCast do fail s!"wrong domain cast diagnostic: {diagnostic}"
    | .error error => fail s!"wrong domain order diagnostic: {error}"
    | .ok _ => fail s!"admitted a constrained cast after {setup}"
    exec conn "ROLLBACK TO domain_order; RELEASE domain_order"

  let shadowed := { config with session := { searchPath := #["public", "app", "pg_catalog"] } }
  exec conn "SAVEPOINT shadowing; CREATE DOMAIN app.\"integer\" AS integer; \
    CREATE TABLE app.cast_test (x int CONSTRAINT cast_check CHECK (x::\"integer\" IS NOT NULL))"
  let ir ← match ← probeDatabase conn shadowed with
    | .ok ir => pure ir
    | .error error => fail s!"probe before shadowing: {error}"
  let #[target] := ir.domains | fail "expected only the app domain"
  let some check := ir.constraints.find? (·.name == "cast_check") | fail "missing cast_check"
  let some source := check.expression | fail "missing CHECK definition"
  unless source.contains "::\"integer\"" && check.typeDependencies == #[target.key] do
    fail s!"unexpected cast target for {source}: {repr check.typeDependencies}"
  let db : Pgx.Typed.DatabaseDesc := {
    canonicalMajor := ir.serverMajor, serverMajors := ir.supportedServerMajors, session := ir.session
    types := #[{ key := target.base.key }, { key := target.key, base := some target.base }]
    relations := ir.relations.map fun r => {
      key := r.key, kind := r.kind, columns := r.columns.map fun c =>
        { name := c.name, ordinal := c.ordinal, ty := c.ty, nullable := c.nullable }
    }
    constraints := ir.constraints, indexes := ir.indexes
    contractHash := ir.contractHash, schemaHash := ir.contractHash
  }
  if let .error error ← Pgx.Typed.attach db conn then fail s!"attach before shadowing: {error}"
  exec conn "CREATE DOMAIN public.\"integer\" AS integer CHECK (VALUE > 0); \
    ALTER TABLE app.cast_test DROP CONSTRAINT cast_check, \
      ADD CONSTRAINT cast_check CHECK (x::\"integer\" IS NOT NULL)"
  checkRows conn "SELECT pg_catalog.pg_get_constraintdef(oid, true) FROM pg_catalog.pg_constraint \
    WHERE conrelid = 'app.cast_test'::regclass AND conname = 'cast_check'" #[#[some source.toUTF8]]
  match ← Pgx.Typed.attach db conn with
  | .error (.schemaDrift message) =>
    unless message.contains "constraint metadata drift for app.cast_test.cast_check" do fail message
  | .error error => fail s!"wrong shadowing error: {error}"
  | .ok _ => fail "attached after CHECK cast changed from app.integer to public.integer"
  match ← probeDatabase conn shadowed with
  | .error (.unsupportedConstraint "app.cast_test" _ source diagnostic) =>
    unless source.contains "::\"integer\"" && diagnostic.category == .unsupportedType &&
        diagnostic.message.contains "public.integer" do
      fail s!"incorrect resolution for {source}: {diagnostic}"
  | .error error => fail s!"wrong shadowed domain diagnostic: {error}"
  | .ok _ => fail "resolved the visible public domain to the hidden app domain"
  exec conn "ROLLBACK TO shadowing; RELEASE shadowing"

  exec conn "CREATE DOMAIN app.\"integer\" AS integer CHECK (VALUE > 0); \
    CREATE TABLE app.cast_test (x int CHECK (x::\"integer\" IS NOT NULL))"
  match ← probeDatabase conn config with
  | .error (.unsupportedConstraint "app.cast_test" _ _ diagnostic) =>
    unless diagnostic.message == "cast into domain app.integer (domain) may enforce CHECK constraints" do
      fail s!"unexpected quoted domain diagnostic: {diagnostic}"
  | .error error => fail s!"wrong quoted domain diagnostic: {error}"
  | .ok _ => fail "accepted a cast to a quoted constrained domain"

/-- Run in a disposable transaction before the application migrations. -/
def exercise (conn : Pg.Connection) : Async Unit := do
  exec conn "BEGIN; CREATE SCHEMA app; CREATE TABLE app.target (id integer PRIMARY KEY)"
  let major ← match ← probeDatabase conn config with
    | .ok db => pure db.serverMajor
    | .error error => fail s!"probe test setup: {error}"
  checkCopy conn
  checkReturning conn major
  checkQuotedDomain conn
  exec conn "ROLLBACK"

end Pgx.Test.LiveProbe
