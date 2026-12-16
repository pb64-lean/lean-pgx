module

@[expose] public section

/-!
# Normalized SQL source grammar

This reference recognizer checks a proposed syntax tree against the original
normalized CHECK text. It does not call the code generator's recursive-descent
parser. Recognition is total, checks precedence and associativity, and retains
quoted identifier spelling. Its finite fuel is an execution bound, not a
semantic assumption: success carries the exact recognition proposition.
-/

namespace Pgx.Constraint.SourceSyntax

inductive Token where
  | word (value : String) (quoted : Bool)
  | string (value : String)
  | number (value : String)
  | symbol (value : String)
  deriving Repr, BEq, DecidableEq

inductive Unary where
  | plus | minus | not
  deriving Repr, BEq, DecidableEq

inductive Binary where
  | add | sub | eq | ne | lt | le | gt | ge | and | or
  deriving Repr, BEq, DecidableEq

/-- A quoted type identifier never denotes a SQL keyword, even when its
spelling is identical to one. -/
structure TypePart where
  value : String
  quoted : Bool
  deriving Repr, BEq, DecidableEq

instance : Coe String TypePart := ⟨fun value => ⟨value, false⟩⟩

structure TypeName where
  parts : List TypePart
  modifiers : List String := []
  deriving Repr, BEq, DecidableEq

inductive Expr where
  | identifier (parts : List String)
  | string (value : String)
  | number (value : String)
  | null
  | boolean (value : Bool)
  | call (name : List String) (arguments : List Expr)
  | cast (value : Expr) (target : TypeName)
  | unary (operator : Unary) (value : Expr)
  | binary (operator : Binary) (left right : Expr)
  | isNull (negated : Bool) (value : Expr)
  deriving Repr, BEq

def quoted (delimiter : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | char :: rest =>
      if char == delimiter then
        match rest with
        | next :: tail =>
            if next == delimiter then
              (quoted delimiter tail).map fun (value, suffix) => (delimiter :: value, suffix)
            else some ([], rest)
        | [] => some ([], [])
      else
        (quoted delimiter rest).map fun (value, suffix) => (char :: value, suffix)

def numberTail (chars : List Char) : List Char × List Char := Id.run do
  let (integral, rest) := chars.span Char.isDigit
  let (decimal, rest) := match rest with
    | '.' :: digit :: tail =>
        if digit.isDigit then
          let (digits, suffix) := (digit :: tail).span Char.isDigit
          ('.' :: digits, suffix)
        else ([], rest)
    | _ => ([], rest)
  let (exponent, rest) := match rest with
    | marker :: tail =>
        if marker == 'e' || marker == 'E' then
          let (sign, digits) := match tail with
            | sign :: digits => if sign == '+' || sign == '-' then ([sign], digits) else ([], tail)
            | [] => ([], [])
          let (digits, suffix) := digits.span Char.isDigit
          if digits.isEmpty then ([], rest) else (marker :: (sign ++ digits), suffix)
        else ([], rest)
    | [] => ([], [])
  return (integral ++ decimal ++ exponent, rest)

def lex : Nat → List Char → Option (List Token)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, char :: rest => do
      if char.isWhitespace then return ← lex fuel rest
      if char == '"' || char == '\'' then
        let (value, suffix) ← quoted char rest
        let token := if char == '"' then Token.word (String.ofList value) true
          else Token.string (String.ofList value)
        return token :: (← lex fuel suffix)
      if char.isAlpha || char == '_' then
        let (tail, suffix) := rest.span fun c => c.isAlphanum || c == '_' || c == '$'
        return .word (String.ofList ((char :: tail).map Char.toLower)) false :: (← lex fuel suffix)
      if char.isDigit then
        let (digits, suffix) := numberTail (char :: rest)
        return .number (String.ofList digits) :: (← lex fuel suffix)
      let pair := String.ofList ([char] ++ rest.take 1)
      if ["::", "<=", ">=", "<>", "!="].contains pair then
        return .symbol pair :: (← lex fuel (rest.drop 1))
      if ['(', ')', ',', '.', '+', '-', '=', '<', '>'].contains char then
        return .symbol (String.singleton char) :: (← lex fuel rest)
      none

/-- Lexical interpretation of normalized UTF-8 SQL, with standard strings.
Comments, escape strings, dollar quoting and custom operators are outside this
fragment. PostgreSQL observation laws concern this explicitly delimited lexer,
not the production parser's correctness. -/
def tokenize (source : String) : Option (List Token) :=
  lex (source.length + 1) source.toList

def symbol (value : String) : List Token → Option (List Token)
  | .symbol actual :: rest => if actual = value then some rest else none
  | _ => none

def keyword (value : String) : List Token → Option (List Token)
  | .word actual false :: rest => if actual = value then some rest else none
  | _ => none

def name : List String → List Token → Option (List Token)
  | [], _ => none
  | [part], .word actual _ :: rest => if actual = part then some rest else none
  | part :: next :: parts, .word actual _ :: .symbol "." :: rest =>
      if actual = part then name (next :: parts) rest else none
  | _, _ => none

def modifiers : List String → List Token → Option (List Token)
  | [], tokens => some tokens
  | first :: rest, tokens => do
      let tokens ← symbol "(" tokens
      let rec body : List String → List Token → Option (List Token)
        | [], tokens => symbol ")" tokens
        | [value], .number actual :: tail =>
            if value = actual then symbol ")" tail else none
        | value :: next :: values, .number actual :: .symbol "," :: tail =>
            if value = actual then body (next :: values) tail else none
        | _, _ => none
      body (first :: rest) tokens

def typeParts : List TypePart → List Token → Option (List Token)
  | part :: parts, .word actual quoted :: rest => do
      guard (part = ⟨actual, quoted⟩)
      if parts.isEmpty then some rest else typeParts parts (← symbol "." rest)
  | _, _ => none

def typeName (target : TypeName) (tokens : List Token) : Option (List Token) := do
  let direct := typeParts target.parts tokens
  let alias := match target.parts with
    | [⟨"pg_catalog", false⟩, ⟨"varchar", false⟩] => keyword "character" tokens >>= keyword "varying"
    | [⟨"pg_catalog", false⟩, ⟨"bpchar", false⟩] => keyword "character" tokens
    | [⟨"pg_catalog", false⟩, ⟨"float8", false⟩] => keyword "double" tokens >>= keyword "precision"
    | _ => none
  modifiers target.modifiers (← direct.or alias)

def Binary.precedence : Binary → Nat
  | .or => 1
  | .and => 2
  | .eq | .ne | .lt | .le | .gt | .ge => 4
  | .add | .sub => 5

def binaryToken : Binary → List Token → Option (List Token)
  | .or => keyword "or"
  | .and => keyword "and"
  | .add => symbol "+"
  | .sub => symbol "-"
  | .eq => symbol "="
  | .ne => fun tokens => (symbol "<>" tokens).or (symbol "!=" tokens)
  | .lt => symbol "<"
  | .le => symbol "<="
  | .gt => symbol ">"
  | .ge => symbol ">="

/-- Recognize a supplied tree in a precedence context. Parentheses may reset
that context. Binary comparisons are nonassociative; AND, OR, + and - are
left-associative. A wrong tree cannot be admitted merely because its leaves
occur in the source. -/
def recognize (fuel : Nat) (expression : Expr) (minimum : Nat)
    (tokens : List Token) : Option (List Token) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let parenthesized := do
      let inside ← symbol "(" tokens
      let rest ← recognize fuel expression 0 inside
      symbol ")" rest
    let direct := match expression with
      | .identifier parts => name parts tokens
      | .string value => match tokens with
          | .string actual :: rest => if actual = value then some rest else none
          | _ => none
      | .number value => match tokens with
          | .number actual :: rest => if actual = value then some rest else none
          | _ => none
      | .null => keyword "null" tokens
      | .boolean value => keyword (if value then "true" else "false") tokens
      | .unary operator value => do
          let precedence := if operator = .not then 3 else 6
          if precedence < minimum then none else do
            let rest ← match operator with
              | .plus => symbol "+" tokens
              | .minus => symbol "-" tokens
              | .not => keyword "not" tokens
            recognize fuel value precedence rest
      | .binary operator left right => do
          let precedence := operator.precedence
          if precedence < minimum then none else do
            let leftMinimum := if precedence = 4 then 5 else precedence
            let rest ← recognize fuel left leftMinimum tokens
            let rest ← binaryToken operator rest
            recognize fuel right (precedence + 1) rest
      | .isNull negated value => do
          if 4 < minimum then none else do
            let rest ← recognize fuel value 5 tokens
            let rest ← keyword "is" rest
            let rest ← if negated then keyword "not" rest else some rest
            keyword "null" rest
      | .cast value target => do
          if 7 < minimum then none else do
            let rest ← recognize fuel value 7 tokens
            let rest ← symbol "::" rest
            typeName target rest
      | .call function arguments => do
          let rest ← name function tokens
          let rest ← symbol "(" rest
          if function = ["position"] ∨ function = ["pg_catalog", "position"] then
            match arguments with
            | [needle, haystack] => do
                let rest ← recognize fuel needle 0 rest
                let rest ← keyword "in" rest
                let rest ← recognize fuel haystack 0 rest
                symbol ")" rest
            | _ => none
          else
            let (_, rest) ← arguments.foldlM (init := (true, rest)) fun (first, rest) argument => do
              let rest ← if first then some rest else symbol "," rest
              pure (false, ← recognize fuel argument 0 rest)
            symbol ")" rest
    parenthesized.or direct
termination_by structural fuel

/-- The standalone normalized CHECK grammar, including the catalog's
validation suffix. The source length bounds all syntactic recursion. -/
def recognizes (source : String) (expression : Expr) (validated : Bool) : Bool :=
  let result := do
    let tokens ← tokenize source
    let tokens ← keyword "check" tokens
    let tokens ← symbol "(" tokens
    let tokens ← recognize (source.length + 1) expression 0 tokens
    let tokens ← symbol ")" tokens
    let tokens ← if validated then some tokens else keyword "not" tokens >>= keyword "valid"
    pure tokens.isEmpty
  result.getD false

/-- Kernel-checked source recognition; proof fields erase from generation. -/
structure Certificate (source : String) (expression : Expr) (validated : Bool) : Type where
  recognized : recognizes source expression validated = true

def certify (source : String) (expression : Expr) (validated : Bool) :
    Option (Certificate source expression validated) :=
  if recognized : recognizes source expression validated = true then some ⟨recognized⟩ else none

theorem certify_success (source : String) (expression : Expr) (validated : Bool)
    (certificate : Certificate source expression validated)
    (_success : certify source expression validated = some certificate) :
    recognizes source expression validated = true := certificate.recognized

theorem certify_exists_iff (source : String) (expression : Expr) (validated : Bool) :
    (∃ certificate, certify source expression validated = some certificate) ↔
      recognizes source expression validated = true := by
  constructor
  · rintro ⟨certificate, _⟩
    exact certificate.recognized
  · intro recognized
    exact ⟨⟨recognized⟩, by simp [certify, recognized]⟩

end Pgx.Constraint.SourceSyntax
