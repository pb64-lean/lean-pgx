namespace Pgx.Codegen

/-- Parse accepts an empty query and Describe then reports no columns, just as
for an executable command. Skip only leading separators and comments (including
nested block comments), leaving all statement syntax to PostgreSQL. -/
def hasSqlToken (sql : String) : Bool :=
  let rec scan : List Char → Nat → Bool → Bool
    | [], _, _ => false
    | c :: rest, _, true => scan rest 0 (c != '\n' && c != '\r')
    | '/' :: '*' :: rest, depth, false => scan rest (depth + 1) false
    | '*' :: '/' :: rest, depth + 1, false => scan rest depth false
    | _ :: rest, depth + 1, false => scan rest (depth + 1) false
    | '-' :: '-' :: rest, 0, false => scan rest 0 true
    | c :: rest, 0, false =>
      if c.isWhitespace || c == '\x0b' || c == '\x0c' || c == ';' then scan rest 0 false
      else true
  scan sql.toList 0 false

end Pgx.Codegen
