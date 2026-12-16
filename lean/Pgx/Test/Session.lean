import Pgx.Typed.Session

open Pgx.Typed

private def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private abbrev Raw := Except Pg.Error (Array Pg.Rows)

private def scalar (value : String) : Raw :=
  .ok #[{ rows := #[#[some value.toUTF8]] }]

private def database : DatabaseDesc := {
  (default : DatabaseDesc) with
  serverMajors := #[17, 18]
  session := { searchPath := #["app", "public"] }
}

def main : IO Unit := do
  expect (Session.sqlLiteral "a\\b'c" == "E'a\\\\b''c'") "session literal escaping"
  expect (Session.sqlIdentifier "a\"b" == "\"a\"\"b\"") "session identifier escaping"
  expect (Session.searchPath database == "\"app\", \"public\"") "session search path rendering"
  expect (Session.stringsSetting database == "on") "standard string setting"
  expect (Session.stringsSetting { database with session.standardConformingStrings := false } == "off")
    "nonstandard string setting"
  for version in ["170000", "170012", "180000", "180004"] do
    expect (Session.serverMajor database version |>.isOk) s!"supported server version {version}"
  for version in ["160000", "190000", "invalid", "-170000"] do
    expect (!(Session.serverMajor database version).isOk) s!"invalid server version {version}"
  expect (!(Session.serverMajor { database with serverMajors := #[17] } "180000").isOk)
    "descriptor server restriction"
  expect ((Session.setting "TimeZone" (scalar "UTC")).toOption == some "UTC") "setting value"
  expect ((Session.installed "TimeZone" (scalar "UTC")).isOk) "setting installation"
  for invalid in [
      (.ok #[] : Raw),
      .ok #[{}, {}],
      .ok #[{}],
      .ok #[{ rows := #[#[]] }],
      .ok #[{ rows := #[#[none]] }],
      .ok #[{ rows := #[#[some (ByteArray.mk #[255])]] }],
      .ok #[{ rows := #[#[some "UTC".toUTF8], #[some "UTC".toUTF8]] }]] do
    expect (!(Session.setting "TimeZone" invalid).isOk) "malformed setting response"
  let formats := #[some "ISO, MDY".toUTF8, some "postgres".toUTF8, some "hex".toUTF8, some "1".toUTF8]
  let readback := fun (nulls : String) (oid : Option ByteArray) =>
    Session.environment (.ok #[{ rows := #[(formats.push (some nulls.toUTF8)).push oid] }])
  expect ((readback "on" (some "0".toUTF8)).toOption == some Session.expectedEnvironment)
    "compatible text formats and no temporary schema"
  expect ((readback "off" (some "0".toUTF8)).toOption != some Session.expectedEnvironment)
    "array_nulls off would treat unquoted NULL as a literal"
  expect ((readback "on" (some "123".toUTF8)).toOption != some Session.expectedEnvironment)
    "active temporary schema"
  expect (!(readback "on" none).isOk) "NULL temporary schema OID"
  expect (!(Session.environment (.ok #[{ rows := #[formats.push (some "on".toUTF8)] }])).isOk)
    "missing temporary schema OID"
  let path : Raw := .ok #[{ rows := #[#[some "app".toUTF8], #[some "public".toUTF8]] }]
  expect ((Session.effectivePath path).toOption == some #["app", "public"]) "ordered effective path"
  expect ((Session.effectivePath (.ok #[{}])).toOption == some #[]) "empty effective path"
  expect (!(Session.effectivePath (.ok #[{ rows := #[#[none]] }])).isOk) "null effective schema"
  for value in ["t", "true", "on"] do
    expect ((Session.parseBool value).toOption == some true) s!"true setting {value}"
  for value in ["f", "false", "off"] do
    expect ((Session.parseBool value).toOption == some false) s!"false setting {value}"
  expect (!(Session.parseBool "invalid").isOk) "invalid boolean setting"
