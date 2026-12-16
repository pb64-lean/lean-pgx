namespace Pgx.Codegen

private def sqlSpace (c : Char) : Bool :=
  c.isWhitespace || c == '\x0b' || c == '\x0c'

private def skipTrivia : List Char → Nat → Bool → List Char
  | [], _, _ => []
  | c :: rest, _, true => skipTrivia rest 0 (c != '\n' && c != '\r')
  | '/' :: '*' :: rest, depth, false => skipTrivia rest (depth + 1) false
  | '*' :: '/' :: rest, depth + 1, false => skipTrivia rest depth false
  | _ :: rest, depth + 1, false => skipTrivia rest (depth + 1) false
  | '-' :: '-' :: rest, 0, false => skipTrivia rest 0 true
  | c :: rest, 0, false => if sqlSpace c then skipTrivia rest 0 false else c :: rest

-- PostgreSQL scan.l's quotecontinue requires a newline and allows only
-- whitespace and line comments between quotes. Block comments end the token.
private def quoteContinuation? : List Char → Bool → Bool → Option (List Char)
  | '\n' :: rest, _, _ | '\r' :: rest, _, _ => quoteContinuation? rest true false
  | _ :: rest, _, true | '-' :: '-' :: rest, _, false => quoteContinuation? rest false true
  | '\'' :: rest, true, false => some rest
  | c :: rest, newline, false =>
    if sqlSpace c then quoteContinuation? rest newline false else none
  | [], _, _ => none

private def identStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || c.toNat >= 128

private def skipQuoted (quote : Char) (escapes : Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == quote then
      match rest with
      | d :: tail => if d == quote then skipQuoted quote escapes tail else rest
      | [] => []
    else if escapes && c == '\\' then
      match rest with
      | _ :: tail => skipQuoted quote escapes tail
      | [] => []
    else skipQuoted quote escapes rest

private def skipDollarBody (delimiter : List Char) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == '$' && delimiter.isPrefixOf rest then rest.drop delimiter.length
    else skipDollarBody delimiter rest

/-- Only unquoted words and statement punctuation matter here. Quoted
identifiers, strings and dollar-quoted bodies are single opaque tokens. -/
private def sqlToken (c : Char) (rest : List Char) (standardStrings : Bool) :
    String × List Char := Id.run do
  if c == '"' then return ("", skipQuoted c false rest)
  let escapeString := (c == 'E' || c == 'e') && rest.head? == some '\''
  if escapeString || c == '\'' then
    let escapes := escapeString || !standardStrings
    let mut tail := skipQuoted '\'' escapes (if escapeString then rest.tail else rest)
    while let some more := quoteContinuation? tail false false do
      tail := skipQuoted '\'' escapes more
    return ("", tail)
  if c == '$' && rest.head?.any (fun d => d == '$' || identStart d) then
    let (tag, suffix) := rest.span (fun d => identStart d || d.isDigit)
    if let '$' :: body := suffix then return ("", skipDollarBody (tag ++ ['$']) body)
  if identStart c then
    let (word, tail) := rest.span (fun d => identStart d || d.isDigit || d == '$')
    return ((String.ofList (c :: word)).toLower, tail)
  return (String.singleton c, rest)

/-- EXPLAIN prints OLD/NEW using their SQL aliases, without indicating which
version an alias denotes. A missing version name means its default was taken.
Multiple RETURNING clauses, unusual syntax or truncated names cannot prove a version. -/
def returningAliases? (sql : String) (standardStrings : Bool) (targetAlias : String) :
    Option (Option String × Option String) := do
  let mut rest := sql.toList
  let mut found := false
  let mut tokens := #[]
  while !rest.isEmpty do
    let c :: tail := skipTrivia rest 0 false | break
    let (token, remaining) := sqlToken c tail standardStrings
    rest := remaining
    if token == "returning" then
      guard (!found)
      found := true
    else if found && tokens.size < 10 then
      -- Preserve case and doubled quotes in delimited alias names.
      let token := if c == '"' then
          (String.ofList (tail.take (tail.length - remaining.length - 1))).replace "\"\"" "\""
        else token
      tokens := tokens.push token
  guard found
  let (oldName, newName) ← match tokens.toList with
    | "with" :: "(" :: "old" :: "as" :: o :: "," :: "new" :: "as" :: n :: ")" :: _ =>
      some (some o, some n)
    | "with" :: "(" :: "new" :: "as" :: n :: "," :: "old" :: "as" :: o :: ")" :: _ =>
      some (some o, some n)
    | "with" :: "(" :: "old" :: "as" :: o :: ")" :: _ => some (some o, none)
    | "with" :: "(" :: "new" :: "as" :: n :: ")" :: _ => some (none, some n)
    | "with" :: _ | [] => none
    | _ => some (none, none)
  guard (oldName.isNone || oldName != newName)
  for name in [oldName, newName] do
    if let some alias := name then guard (alias != targetAlias && alias.utf8ByteSize ≤ 63)
  -- PostgreSQL installs implicit names only after the target and explicit aliases.
  let fallback (name : String) := do
    guard (name != targetAlias && some name != oldName && some name != newName)
    some name
  pure (oldName <|> fallback "old", newName <|> fallback "new")

private inductive CommandState where
  | start
  | copy (depth : Nat) (afterDirection : Bool)
  | other

/-- PostgreSQL describes both an empty command and client COPY as zero-column
statements. Reject these before admission. Scan every command in a migration
before replay, ignoring directions inside COPY's query or column list.
PostgreSQL remains responsible for parsing the statement itself. -/
def validateSql (sql : String) (migration : Bool := false)
    (standardStrings : Bool := true) : Except String Unit := do
  let mut rest := sql.toList
  let mut empty := true
  let mut state := CommandState.start
  while !rest.isEmpty do
    let c :: tail := skipTrivia rest 0 false | break
    let (token, remaining) := sqlToken c tail standardStrings
    rest := remaining
    if token == ";" then
      state := .start
      continue
    empty := false
    match state with
    | .start => state := if token == "copy" then .copy 0 false else .other
    | .copy depth afterDirection =>
      if afterDirection && (token == "stdin" || token == "stdout") then
        throw "client COPY (FROM STDIN or TO STDOUT) is unsupported"
      -- A file or PROGRAM ends the endpoint clause. Its WHERE expression
      -- can itself contain words such as IS DISTINCT FROM stdin.
      if afterDirection && (token == "" || token == "program") then state := .other
      else if token == "(" then state := .copy (depth + 1) false
      else if token == ")" then state := .copy (depth - 1) false
      else state := .copy depth (depth == 0 && (token == "from" || token == "to"))
    | .other => pure ()
  if empty && !migration then throw "SQL source is empty"

end Pgx.Codegen
