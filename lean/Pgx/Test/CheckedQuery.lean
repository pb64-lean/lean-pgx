import Pgx.Typed.Query

open Pgx.Typed

private def db : DatabaseDesc := {
  canonicalMajor := 18, serverMajors := #[17, 18], session := { searchPath := #[] }
  types := #[{ key := { schema := "pg_catalog", name := "int4", kind := .base } }]
  relations := #[], schemaHash := "test", contractHash := "test"
}

private def spec (cardinality : Pgx.Cardinality) : QuerySpec db Unit Int32 cardinality := {
  name := "finish", sql := "SELECT 42::int4 AS value", contractHash := "finish"
  params := #[]
  columns := #[{ name := "value", ty := { key := db.types[0]!.key }, nullable := false }]
  encode := fun _ _ => .ok { values := #[], formats := #[] }
  decode := fun catalog columns values =>
    decodeBuiltin catalog { key := db.types[0]!.key } columns[0]!.format values[0]!
}

private def okEq [BEq α] (result : Except Error α) (value : α) : Bool :=
  match result with | .ok actual => actual == value | .error _ => false

private def kindIs (result : Except Error α) (kind : ErrorKind) : Bool :=
  match result with | .error error => error.kind == kind | .ok _ => false

def main : IO UInt32 := do
  let catalog ← match ResolvedCatalog.create db #[{ expected := db.types[0]!, oid := 23 }] #[] with
    | .ok catalog => pure catalog
    | .error error => throw (IO.userError s!"{error}")
  let columns : Array Pg.Protocol.ColumnDesc := #[{
    name := "value", tableOid := 0, attnum := 0, typeOid := 23, typeSize := 4, typeMod := -1, format := 0
  }]
  let plan ← match createPreparedQueryPlan catalog "finish" "finish" #[] #[] (spec .many).columns #[]
      { name := "finish", paramTypes := #[], columns } with
    | .ok plan => pure plan
    | .error error => throw (IO.userError s!"{error}")
  let row42 := Pg.Protocol.DataRowSpans.ofCells #[some "42".toUTF8]
  let row7 := Pg.Protocol.DataRowSpans.ofCells #[some "7".toUTF8]
  let rows : Pg.SpanRows := { columns, rows := #[row42], tag := "SELECT 1" }
  assert! okEq (α := Int32) (CheckedQuery.finish (spec .exactlyOne) catalog plan rows) 42
  assert! kindIs (CheckedQuery.finish (spec .exactlyOne) catalog plan { rows with rows := #[] }) .cardinality
  assert! kindIs (CheckedQuery.finish (spec .exactlyOne) catalog plan { rows with rows := #[row42, row7] }) .cardinality
  assert! okEq (α := Option Int32) (CheckedQuery.finish (spec .zeroOrOne) catalog plan { rows with rows := #[] }) none
  assert! okEq (α := Option Int32) (CheckedQuery.finish (spec .zeroOrOne) catalog plan rows) (some 42)
  assert! kindIs (CheckedQuery.finish (spec .zeroOrOne) catalog plan { rows with rows := #[row42, row7] }) .cardinality
  assert! okEq (α := Array Int32) (CheckedQuery.finish (spec .many) catalog plan { rows with rows := #[row42, row7, row42] }) #[42, 7, 42]
  assert! okEq (α := Array Int32) (CheckedQuery.finish (spec .many) catalog plan { rows with rows := #[] }) #[]
  let command ← match CheckedQuery.finish (spec .execute) catalog plan { rows with rows := #[], tag := "UPDATE 3" } with
    | .ok command => pure command
    | .error error => throw (IO.userError s!"{error}")
  assert! command.tag == "UPDATE 3"
  let empty := { rows with rows := #[], tag := "EMPTY" }
  assert! kindIs (CheckedQuery.finish (spec .execute) catalog plan empty) .queryDrift
  assert! kindIs (CheckedQuery.finish (spec .many) catalog plan empty) .queryDrift
  assert! kindIs (CheckedQuery.finish (spec .execute) catalog plan rows) .queryDrift
  let wrongWidth := { rows with rows := #[Pg.Protocol.DataRowSpans.ofCells #[]] }
  assert! kindIs (CheckedQuery.finish (spec .exactlyOne) catalog plan wrongWidth) .queryDrift
  let failed : QuerySpec db Unit Int32 .many :=
    { (spec .many) with decode := fun _ _ _ => .error (.decode "codec failure") }
  assert! kindIs (CheckedQuery.finish failed catalog plan rows) .decode
  let nullRow := { rows with rows := #[Pg.Protocol.DataRowSpans.ofCells #[none]] }
  assert! kindIs (CheckedQuery.finish (spec .zeroOrOne) catalog plan nullRow) .decode
  pure 0
