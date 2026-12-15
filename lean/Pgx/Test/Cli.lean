import Pgx.Cli

open Pgx.Cli

private def expectFailure (url expected : String) (envRootCert : Option String := none)
    (envSslMode : Option String := none) : IO Unit := do
  match parseConfig url envRootCert envSslMode with
  | .ok _ => throw (IO.userError "unexpectedly accepted a malformed or insecure URL")
  | .error message =>
    unless message == expected do
      throw (IO.userError "unexpected PostgreSQL URL diagnostic")

private def expectMode (url : String) (expected : Pg.SslMode) (envRootCert : Option String := none)
    (envSslMode : Option String := none) : IO Unit := do
  let config ← IO.ofExcept (parseConfig url envRootCert envSslMode)
  unless config.sslMode == expected do
    throw (IO.userError s!"expected {repr expected}, got {repr config.sslMode}")

def main : IO Unit := do
  expectFailure "postgres://alice:SENTINEL/db" "invalid PostgreSQL URL"
  expectFailure "postgres://alice@localhost/db?sslmode=SENTINEL" "invalid PostgreSQL URL"
  let db := "postgres://alice@localhost/db"
  let base := db ++ "?"
  let verifyFull := some "verify-full"
  expectMode db .disable
  for (value, mode) in [("disable", Pg.SslMode.disable), ("allow", .allow), ("prefer", .prefer),
      ("require", .require), ("verify-ca", .verifyCa), ("verify-full", .verifyFull)] do
    expectMode db mode none (some value)
  for invalid in ["", "SENTINEL", "disable&sslmode=verify-full"] do
    expectFailure db "invalid PGSSLMODE" none (some invalid)
  expectMode (base ++ "sslmode=verify-full") .verifyFull none (some "SENTINEL")
  expectMode (base ++ "application_name=sslmode=disable") .verifyFull none verifyFull
  expectMode (base ++ "user=alice&%73slmode=disable") .disable none verifyFull
  for root in ["system", "%2Fprivate%2FSENTINEL"] do
    let url := base ++ "sslrootcert=" ++ root
    for mode in ["", "&sslmode=disable", "&sslmode=allow", "&sslmode=prefer",
        "&sslmode=require", "&sslmode=verify-ca", "&sslmode=verify-full&sslmode=disable"] do
      expectFailure (url ++ mode) "sslrootcert requires sslmode=verify-full"
    let config ← IO.ofExcept (parseConfig (url ++ "&sslmode=verify-full"))
    unless config.sslRootCert.isSome && config.sslMode == .verifyFull do
      throw (IO.userError "lost TLS verification options")
    expectMode url .verifyFull none verifyFull
    expectFailure url "sslrootcert requires sslmode=verify-full" none (some "verify-ca")
  discard <| IO.ofExcept (parseConfig (base ++ "sslmode=disable"))
  discard <| IO.ofExcept (parseConfig (base ++ "sslmode=disable") (some ""))
  for root in ["system", "/private/SENTINEL"] do
    for mode in ["", "sslmode=disable", "sslmode=verify-ca"] do
      expectFailure (base ++ mode) "PGSSLROOTCERT requires sslmode=verify-full" (some root)
    discard <| IO.ofExcept (parseConfig (base ++ "sslmode=verify-full") (some root))
    expectMode db .verifyFull (some root) verifyFull
    for envMode in [verifyFull, some "disable"] do
      expectMode (base ++ "sslmode=verify-full") .verifyFull (some root) envMode
    for mode in ["disable", "verify-ca"] do
      expectFailure (base ++ "sslmode=" ++ mode) "PGSSLROOTCERT requires sslmode=verify-full"
        (some root) verifyFull
