import Pgx.Codegen.Sql
import Pg.Connection

/-! Connection handling shared by the generator and live example executables. -/

namespace Pgx.Cli

open Std.Async

-- parseUri defaults to .disable, so the parsed mode alone cannot tell us
-- whether the URL explicitly requested sslmode=disable.
open Pg.ConnectConfig in
private def urlHasSslMode (url : String) : Bool :=
  (splitFirstChar '?' url).any fun (_, query) =>
    (splitAllChar '&' query).any fun field =>
      (splitFirstChar '=' field).any fun (key, _) => percentDecode key == "sslmode"

/-- URI components can contain credentials even when parsing fails. -/
def parseConfig (url : String) (envRootCert : Option String := none)
    (envSslMode : Option String := none) : Except String Pg.ConnectConfig := do
  let mut config ← (Pg.ConnectConfig.parseUri url).mapError fun _ => "invalid PostgreSQL URL"
  if let some mode := envSslMode then
    unless urlHasSslMode url do
      config ← (config.applyQueryParam "sslmode" mode).mapError fun _ => "invalid PGSSLMODE"
  if config.sslMode != .verifyFull then
    if config.sslRootCert.isSome then
      throw "sslrootcert requires sslmode=verify-full"
    if envRootCert.any (!·.isEmpty) then
      throw "PGSSLROOTCERT requires sslmode=verify-full"
  pure config

/-- With `--url -`, read one line from stdin to keep credentials out of argv. -/
def readConfig (arg : String) : IO Pg.ConnectConfig := do
  let url ← if arg == "-" then do
    pure (← (← IO.getStdin).getLine).trimAsciiEnd.toString
  else pure arg
  IO.ofExcept (parseConfig url (← IO.getEnv "PGSSLROOTCERT") (← IO.getEnv "PGSSLMODE"))

def withConnection (config : Pg.ConnectConfig)
    (body : Pg.Connection → Async α) : Async α := do
  let conn ← Pg.connect config
  try
    body conn
  finally
    conn.close

/-- Check the entire file before sending any of its commands over the
simple query protocol, which has no client COPY stream here. -/
def replayMigration (conn : Pg.Connection) (path sql : String) :
    Async (Except String Unit) := do
  -- Earlier migration files may have changed string-literal handling.
  let standard := (← conn.parameter? "standard_conforming_strings") != some "off"
  if let .error error := Pgx.Codegen.validateSql sql (migration := true) (standardStrings := standard) then
    return .error s!"migration {path}: {error}"
  match ← conn.exec sql with
  | .ok _ => pure (.ok ())
  | .error error => pure (.error s!"migration {path}: {error}")

def replayMigrations (conn : Pg.Connection) (paths : Array String) :
    Async (Except String Unit) := do
  for path in paths do
    let sql ← try
      IO.FS.readFile path
    catch error =>
      return .error s!"read migration {path}: {error}"
    match ← replayMigration conn path sql with
    | .ok () => pure ()
    | .error error => return .error error
  pure (.ok ())

end Pgx.Cli
