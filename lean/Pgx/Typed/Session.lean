module

public import Pgx.Typed.Descriptors
public import Pgx.Typed.Execution
public import Pg.Connection

public section

namespace Pgx.Typed.Session

@[expose] def sqlLiteral (value : String) : String :=
  "E'" ++ (value.replace "\\" "\\\\").replace "'" "''" ++ "'"

@[expose] def sqlIdentifier (value : String) : String :=
  "\"" ++ value.replace "\"" "\"\"" ++ "\""

@[expose] def renderPath (session : SessionContract) : String :=
  String.intercalate ", " (session.searchPath.map sqlIdentifier).toList

@[expose] def renderStrings (session : SessionContract) : String :=
  if session.standardConformingStrings then "on" else "off"

@[expose] def searchPath (db : DatabaseDesc) : String := renderPath db.session

@[expose] def stringsSetting (db : DatabaseDesc) : String := renderStrings db.session

structure Environment where
  dateStyle : String
  intervalStyle : String
  byteaOutput : String
  extraFloatDigits : String
  arrayNulls : String
  tempSchema : String
  deriving Repr, DecidableEq

/-- Fixed text codec formats. Array input must interpret an unquoted NULL
as a missing element. A temporary namespace can silently precede
the entire configured path and is invisible to `current_schemas(false)`. -/
@[expose] def expectedEnvironment : Environment :=
  { dateStyle := "ISO, MDY", intervalStyle := "postgres", byteaOutput := "hex",
    extraFloatDigits := "1", arrayNulls := "on", tempSchema := "0" }

inductive Command where
  | currentSetting (connection : Pg.Connection) (name : String)
  | setConfig (connection : Pg.Connection) (name value : String)
  | installFormats (connection : Pg.Connection)
  | readEnvironment (connection : Pg.Connection)
  | effectiveSearchPath (connection : Pg.Connection)

@[expose] def Command.connection : Command → Pg.Connection
  | .currentSetting connection _ | .setConfig connection _ _ | .installFormats connection
  | .readEnvironment connection | .effectiveSearchPath connection => connection

@[expose] def Command.sql : Command → String
  | .currentSetting _ name => s!"SELECT pg_catalog.current_setting({sqlLiteral name})"
  | .setConfig _ name value => s!"SELECT pg_catalog.set_config({sqlLiteral name}, {sqlLiteral value}, false)"
  | .installFormats _ =>
      s!"SELECT pg_catalog.set_config('DateStyle', {sqlLiteral expectedEnvironment.dateStyle}, false), \
         pg_catalog.set_config('IntervalStyle', {sqlLiteral expectedEnvironment.intervalStyle}, false), \
         pg_catalog.set_config('bytea_output', {sqlLiteral expectedEnvironment.byteaOutput}, false), \
         pg_catalog.set_config('extra_float_digits', {sqlLiteral expectedEnvironment.extraFloatDigits}, false), \
         pg_catalog.set_config('array_nulls', {sqlLiteral expectedEnvironment.arrayNulls}, false)"
  | .readEnvironment _ =>
      "SELECT pg_catalog.current_setting('DateStyle'), pg_catalog.current_setting('IntervalStyle'), \
       pg_catalog.current_setting('bytea_output'), pg_catalog.current_setting('extra_float_digits'), \
       pg_catalog.current_setting('array_nulls'), pg_catalog.pg_my_temp_schema()"
  | .effectiveSearchPath _ =>
      "SELECT schema_name FROM pg_catalog.unnest(pg_catalog.current_schemas(false)) \
       WITH ORDINALITY AS path(schema_name, ordinal) ORDER BY ordinal"

@[expose] def Outcome (_ : Command) := Except Pg.Error (Array Pg.Rows)

@[expose] def oneResult (context : String) (result : Except Pg.Error (Array Pg.Rows)) :
    Except Error Pg.Rows := do
  let results ← result.mapError Error.postgres
  if results.size = 1 then pure results[0]!
  else throw (.schemaDrift s!"{context}: expected one result set, received {results.size}")

@[expose] def cellAt (context : String) (row : Array (Option ByteArray)) (index : Nat) :
    Except Error String := do
  let some value := row[index]?
    | throw (.schemaDrift s!"{context}: result row has no column {index}")
  let some bytes := value
    | throw (.schemaDrift s!"{context}: result column {index} is NULL")
  let some value := String.fromUTF8? bytes
    | throw (.schemaDrift s!"{context}: result column {index} is not UTF-8")
  pure value

@[expose] def cell (context : String) (row : Array (Option ByteArray)) : Except Error String :=
  cellAt context row 0

@[expose] def environment (result : Except Pg.Error (Array Pg.Rows)) :
    Except Error Environment := do
  let context := "read session environment"
  let rows ← oneResult context result
  let #[row] := rows.rows
    | throw (.schemaDrift s!"{context}: expected one row, received {rows.rows.size}")
  pure {
    dateStyle := ← cellAt context row 0
    intervalStyle := ← cellAt context row 1
    byteaOutput := ← cellAt context row 2
    extraFloatDigits := ← cellAt context row 3
    arrayNulls := ← cellAt context row 4
    tempSchema := ← cellAt context row 5
  }

@[expose] def setting (name : String) (result : Except Pg.Error (Array Pg.Rows)) :
    Except Error String := do
  let context := s!"read session setting {name}"
  let rows ← oneResult context result
  let some row := rows.rows[0]?
    | throw (.schemaDrift s!"{context}: no row returned")
  unless rows.rows.size == 1 do
    throw (.schemaDrift s!"{context}: expected one row, received {rows.rows.size}")
  cell context row

@[expose] def installed (name : String) (result : Except Pg.Error (Array Pg.Rows)) :
    Except Error Unit := do
  let context := s!"install session setting {name}"
  let rows ← oneResult context result
  if rows.rows.size = 1 then pure ()
  else throw (.schemaDrift s!"{context}: expected one row, received {rows.rows.size}")

@[expose] def effectivePath (result : Except Pg.Error (Array Pg.Rows)) : Except Error (Array String) := do
  let rows ← oneResult "read effective search_path" result
  rows.rows.mapM (cell "read effective search_path")

@[expose] def parseBool (value : String) : Except Error Bool :=
  match value with
  | "t" | "true" | "on" => .ok true
  | "f" | "false" | "off" => .ok false
  | _ => .error (.schemaDrift
      s!"standard_conforming_strings: expected a boolean, received {value}")

@[expose] def serverMajor (db : DatabaseDesc) (version : String) : Except Error Nat := do
  let some number := version.toNat?
    | throw (.schemaDrift s!"server_version_num: expected an unsigned integer, received {version}")
  let major := number / 10000
  if major != 17 && major != 18 then
    throw (.schemaDrift
      s!"unsupported PostgreSQL server major {major}; this runtime understands only 17 and 18")
  else if db.serverMajors.contains major then pure major
  else throw (.schemaDrift
    s!"unsupported PostgreSQL server major {major}; expected one of {repr db.serverMajors}")

@[expose] def call (command : Command) (decode : Outcome command → Except Error α)
    (next : α → Execution.Program Command Outcome (Except Error β)) :
    Execution.Program Command Outcome (Except Error β) :=
  .call command fun result =>
    match decode result with
    | .error error => .done (.error error)
    | .ok value => next value

@[expose] def require (condition : Bool) (error : Error)
    (next : Execution.Program Command Outcome (Except Error α)) :
    Execution.Program Command Outcome (Except Error α) :=
  if condition then next else .done (.error error)

/-- Generation and attachment run the same session writes and readbacks. -/
@[expose] def setup (session : SessionContract) (connection : Pg.Connection) (result : α) :
    Execution.Program Command Outcome (Except Error α) :=
  require (session.encoding.toUpper == "UTF8")
    (.schemaDrift s!"unsupported client encoding in generated contract: {session.encoding}") <|
  call (.setConfig connection "search_path" (renderPath session)) (installed "search_path") fun _ =>
  call (.setConfig connection "TimeZone" session.timezone) (installed "TimeZone") fun _ =>
  call (.setConfig connection "client_encoding" session.encoding) (installed "client_encoding") fun _ =>
  call (.setConfig connection "standard_conforming_strings" (renderStrings session))
    (installed "standard_conforming_strings") fun _ =>
  call (.installFormats connection) (installed "text formats") fun _ =>
  call (.currentSetting connection "TimeZone") (setting "TimeZone") fun timezone =>
  require (timezone == session.timezone)
    (.schemaDrift s!"session TimeZone drift: expected {session.timezone}, received {timezone}") <|
  call (.currentSetting connection "client_encoding") (setting "client_encoding") fun encoding =>
  require (encoding.toUpper == session.encoding.toUpper)
    (.schemaDrift s!"session client_encoding drift: expected {session.encoding}, received {encoding}") <|
  call (.currentSetting connection "standard_conforming_strings") (setting "standard_conforming_strings") fun strings =>
  match parseBool strings with
  | .error error => .done (.error error)
  | .ok standard =>
    require (standard == session.standardConformingStrings)
      (.schemaDrift s!"session standard_conforming_strings drift: expected \
        {session.standardConformingStrings}, received {strings}") <|
    call (.readEnvironment connection) environment fun actual =>
    require (decide (actual = expectedEnvironment))
      (.schemaDrift (if actual.tempSchema != "0" then
        "active temporary schema can shadow the checked search_path"
      else s!"session format drift: expected {repr expectedEnvironment}, received {repr actual}")) <|
    call (.effectiveSearchPath connection) effectivePath fun path =>
    require (path == session.searchPath)
      (.schemaDrift s!"effective search_path drift: expected {repr session.searchPath}, received {repr path}") <|
    .done (.ok result)

@[expose] def program (db : DatabaseDesc) (connection : Pg.Connection) :
    Execution.Program Command Outcome (Except Error Nat) :=
  call (.currentSetting connection "server_version_num") (setting "server_version_num") fun version =>
  match serverMajor db version with
  | .error error => .done (.error error)
  | .ok major => setup db.session connection major

structure Receipt (db : DatabaseDesc) (connection : Pg.Connection) where
  private mk ::
  serverMajor : Nat
  accepted : ∃ trace, Execution.Executes (program db connection) trace (.ok serverMajor)

private def invoke (command : Command) : Std.Async.Async (Outcome command) :=
  Pg.Connection.query command.connection command.sql

def configure (session : SessionContract) (connection : Pg.Connection) :
    Std.Async.Async (Except Error Unit) :=
  (setup session connection ()).interpretWith invoke fun result _ => result

def run (db : DatabaseDesc) (connection : Pg.Connection) :
    Std.Async.Async (Except Error (Receipt db connection)) :=
  (program db connection).interpretWith invoke fun result evidence =>
    match result with
    | .error error => .error error
    | .ok major => .ok ⟨major, evidence⟩

end Pgx.Typed.Session
