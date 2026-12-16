import InheritanceDb
import Pgx.Cli

open Std.Async

private def typed! (result : Except Pgx.Typed.Error α) : Async α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

def main (args : List String) : IO Unit := Async.block do
  let ["--url", url, "--migration", path] := args
    | throw (IO.userError "expected --url URL --migration PATH")
  Pgx.Cli.withConnection (← Pgx.Cli.readConfig url) fun raw => do
    if let .error error ← Pgx.Cli.replayMigrations raw #[path] then throw (IO.userError error)
    let checked ← typed! (← InheritanceDb.attach raw)
    -- Both columns report app.p, but lo and hi come from different rows.
    let mixed ← typed! (← InheritanceDb.Queries.MixInherited.run checked {})
    unless mixed.val.lo == some 3 && mixed.val.hi == some 2 do
      throw (IO.userError "expected (3, 2) from the parent and child scans")
    if let .error error ← raw.exec "DELETE FROM ONLY app.p" then throw (IO.userError (toString error))
    let selected ← typed! (← InheritanceDb.Queries.SelectInherited.run checked {})
    let deleted ← typed! (← InheritanceDb.Queries.DeleteInherited.run checked {})
    unless selected.val.id.isNone && deleted.val.id.isNone do
      throw (IO.userError "expected none for the inherited id in SELECT and RETURNING OLD")
    let inserted ← typed! (← InheritanceDb.Queries.InsertAsOld.run checked {})
    let removed ← typed! (← InheritanceDb.Queries.DeleteAsNew.run checked {})
    let prev ← typed! (← InheritanceDb.Queries.InsertReturningPrev.run checked {})
    let both (ids : Array Int32) := ids.size == 2 && ids.contains 1 && ids.contains 2
    unless both (inserted.map (·.val.id)) && both (removed.map (·.val.id)) &&
        (prev.val.id : Option Int32).isNone do
      throw (IO.userError "expected present target ids 1 and 2 and a null explicit OLD id")
