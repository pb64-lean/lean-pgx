import Pgx.Codegen.Sql

open Pgx.Codegen

def main : IO Unit := do
  for sql in #[
      "; /* outer /* nested */ */ cOpY \"to\" (a, b) FROM -- data\rStDiN;",
      "COPY app.from (id) FROM STDIN", "COPY app.to TO STDOUT",
      "COPY\x0bt FROM\x0cSTDIN",
      "DO LANGUAGE E'plpgsql' 'BEGIN NULL; END; --\\'; COPY (SELECT 1) TO STDOUT;",
      "DO LANGUAGE E'plpgsql' /*\n*/ 'BEGIN NULL; END; --\\'; COPY (SELECT 1) TO STDOUT;",
      "SELECT 'a'\n'\\'; COPY t FROM stdin",
      "COPY (SELECT E'a'\n'\\'' AS label) TO STDOUT",
      "COPY BINARY app.t FROM/**/stdin WITH (FORMAT binary)",
      "COPY (SELECT ');' FROM stdin WHERE id IN (1, 2)) TO STDOUT",
      "COPY app.t TO/* destination */STDOUT WITH CSV HEADER"] do
    for (text, migration) in #[(sql, false),
        ("DO $body$ BEGIN PERFORM ';'; END $body$; SELECT 1; " ++ sql, true)] do
      match validateSql text migration with
      | .error message => assert! message.contains "client COPY"
      | .ok _ => panic! s!"accepted client COPY in {repr text}"

  for sql in #[
      "-- COPY t FROM STDIN\nSELECT 1",
      "SELECT 'a''; COPY t FROM stdin', E'\\'; COPY t TO stdout'",
      "SELECT E'a' -- first\r'b'\n'\\'; COPY t TO stdout'",
      "SELECT \"col\"\"; COPY t FROM stdin\" FROM t",
      "DO $$ BEGIN RAISE NOTICE '; COPY t FROM stdin'; END $$",
      "DO $tag$ BEGIN PERFORM $$; COPY t TO stdout;$$; END $tag$",
      "COPY (SELECT * FROM stdin) TO '/tmp/file'",
      "COPY app.t FROM '/tmp/file' WHERE value IS DISTINCT FROM stdin",
      "COPY app.t FROM 'stdin'", "COPY app.t TO PROGRAM 'stdout'",
      "SELECT copy FROM stdin", "COPYRIGHT"] do
    if let .error message := validateSql sql then
      panic! s!"unexpected rejection for {repr sql}: {message}"
  assert! !(validateSql "COPY (SELECT '\\'') TO STDOUT" (standardStrings := false)).isOk
  assert! (validateSql "/* empty */ ;" (migration := true)).isOk
  assert! !(validateSql "/* empty */ ;").isOk
