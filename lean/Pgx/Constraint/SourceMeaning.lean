module

public import Pgx.Constraint.SourceSyntax
public import Pgx.IR

@[expose] public section

/-!
# Denotation of the admitted scalar SQL fragment

The source language uses nullable SQL atoms and three-valued Booleans, not
generated Lean field types. Integer atoms are mathematical values of observed
int2/int4/int8 data. Storage representability is an observation obligation;
typmod admission is a separate, lossless-storage contract. There are no
arithmetic expressions in this fragment. Cast admission below checks that an
explicit cast cannot narrow, round, pad, or run a domain constraint.
-/

namespace Pgx.Constraint.SourceMeaning

inductive Atom where
  | boolean (value : Bool)
  | integer (value : Int)
  | text (value : String)
  deriving Repr, BEq, DecidableEq

inductive Input where
  | column (name : String)
  | domain
  deriving Repr, BEq, DecidableEq

inductive Value where
  | input (key : Input)
  | literal (value : Option Atom)
  | charLength (value : Value)
  | btrim (value : Value)
  | position (needle haystack : Value)
  deriving Repr, BEq, DecidableEq

inductive Order where
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, DecidableEq

inductive Truth where
  | constant (value : Option Bool)
  | boolean (value : Value)
  | compare (operator : Order) (left right : Value)
  | isNull (negated : Bool) (value : Value)
  | and (left right : Truth)
  | or (left right : Truth)
  | not (value : Truth)
  deriving Repr, BEq, DecidableEq

inductive Fault where
  | invalidOperand
  deriving Repr, BEq, DecidableEq

abbrev Environment := Input → Option Atom

def trimSpaces (value : String) : String :=
  String.ofList ((value.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

def search (needle : List Char) : List Char → Nat → Nat
  | [], _ => 0
  | haystack@(_ :: tail), position =>
      if needle.isPrefixOf haystack then position else search needle tail (position + 1)

def textPosition (needle haystack : String) : Int :=
  if needle.isEmpty then 1 else Int.ofNat (search needle.toList haystack.toList 1)

def Value.eval (environment : Environment) : Value → Except Fault (Option Atom)
  | .input key => .ok (environment key)
  | .literal value => .ok value
  | .charLength value => do
      match ← value.eval environment with
      | none => pure none
      | some (.text value) => pure (some (.integer value.length))
      | _ => .error .invalidOperand
  | .btrim value => do
      match ← value.eval environment with
      | none => pure none
      | some (.text value) => pure (some (.text (trimSpaces value)))
      | _ => .error .invalidOperand
  | .position needle haystack => do
      let needle ← needle.eval environment
      let haystack ← haystack.eval environment
      match needle, haystack with
      | none, _ | _, none => pure none
      | some (.text needle), some (.text haystack) =>
          pure (some (.integer (textPosition needle haystack)))
      | _, _ => .error .invalidOperand

def conjunction : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, right => right
  | left, some true => left
  | none, none => none

def disjunction : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, right => right
  | left, some false => left
  | none, none => none

def compareAtoms (operator : Order) (left right : Atom) : Except Fault Bool :=
  match operator with
  | .eq => pure (decide (left = right))
  | .ne => pure (decide (left ≠ right))
  | operator => match left, right with
      | .integer left, .integer right => pure <| match operator with
          | .lt => decide (left < right)
          | .le => decide (left ≤ right)
          | .gt => decide (left > right)
          | .ge => decide (left ≥ right)
          | _ => false
      | _, _ => .error .invalidOperand

def Truth.eval (environment : Environment) : Truth → Except Fault (Option Bool)
  | .constant value => .ok value
  | .boolean value => do
      match ← value.eval environment with
      | none => pure none
      | some (.boolean value) => pure (some value)
      | _ => .error .invalidOperand
  | .compare operator left right => do
      let left ← left.eval environment
      let right ← right.eval environment
      match left, right with
      | none, _ | _, none => pure none
      | some left, some right => pure (some (← compareAtoms operator left right))
  | .isNull negated value => do
      let value ← value.eval environment
      pure (some (if negated then value.isSome else value.isNone))
  | .and left right => do
      pure (conjunction (← left.eval environment) (← right.eval environment))
  | .or left right => do
      pure (disjunction (← left.eval environment) (← right.eval environment))
  | .not value => do pure ((← value.eval environment).map Bool.not)

/-- PostgreSQL CHECK admission: false rejects; unknown passes; failure cannot
certify a row. Expression scheduling does not affect admitted, well-typed,
representable pure scalars, which cannot raise an operand fault. -/
def accepts : Except Fault (Option Bool) → Prop
  | .ok value => value ≠ some false
  | .error _ => False

/-- Identity projections change input names, never scalar operations. -/
def renameColumns (columns : List (String × String)) : Input → Input
  | .domain => .domain
  | .column name => .column ((columns.find? fun pair => pair.1 == name).map Prod.snd |>.getD name)

def Value.rename (rename : Input → Input) : Value → Value
  | .input key => .input (rename key)
  | .literal value => .literal value
  | .charLength value => .charLength (value.rename rename)
  | .btrim value => .btrim (value.rename rename)
  | .position needle haystack => .position (needle.rename rename) (haystack.rename rename)

def Truth.rename (rename : Input → Input) : Truth → Truth
  | .constant value => .constant value
  | .boolean value => .boolean (value.rename rename)
  | .compare operator left right => .compare operator (left.rename rename) (right.rename rename)
  | .isNull negated value => .isNull negated (value.rename rename)
  | .and left right => .and (left.rename rename) (right.rename rename)
  | .or left right => .or (left.rename rename) (right.rename rename)
  | .not value => .not (value.rename rename)

theorem Value.eval_rename (rename : Input → Input) (environment : Environment) (value : Value) :
    (value.rename rename).eval environment = value.eval (fun key => environment (rename key)) := by
  induction value <;> simp_all [Value.rename, Value.eval]

theorem Truth.eval_rename (rename : Input → Input) (environment : Environment) (value : Truth) :
    (value.rename rename).eval environment = value.eval (fun key => environment (rename key)) := by
  induction value <;> simp_all [Truth.rename, Truth.eval, Value.eval_rename]

inductive Scalar where
  | boolean
  | integer (bits : Nat)
  | text
  | enumeration (key : Pgx.TypeKey) (labels : List String)
  deriving Repr, BEq, DecidableEq

structure TypeInfo where
  scalar : Scalar
  /-- Every domain traversed by an explicit cast is unconstrained and has no
  base typmod. Unwrapping an already observed domain does not need this flag. -/
  freeCastTarget : Bool := true
  deterministic : Bool := true
  collation : Option Pgx.CollationKey := none
  deriving Repr, BEq, DecidableEq

structure DomainMetadata where
  key : Pgx.TypeKey
  base : Pgx.TypeRef
  notNull : Bool
  hasChecks : Bool
  collationDeterministic : Bool
  collation : Option Pgx.CollationKey
  deriving Repr

def DomainMetadata.ofIR (domain : Pgx.DomainIR) : DomainMetadata := {
  key := domain.key
  base := domain.base
  notNull := domain.notNull
  hasChecks := domain.hasChecks
  collationDeterministic := domain.collationDeterministic
  collation := domain.collation
}

structure Context where
  columns : List (String × Pgx.TypeRef × Bool × Option Pgx.CollationKey) := []
  relation : Option Pgx.RelationKey := none
  domain : Option Pgx.TypeRef := none
  enums : List Pgx.EnumIR := []
  domains : List DomainMetadata := []
  visibleTypes : Option (Array Pgx.TypeKey) := none
  deterministicEquality : Bool := false
  deriving Repr

def typeInfo (context : Context) (fuel : Nat) (ref : Pgx.TypeRef) : Option TypeInfo :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
      match ref.key.kind with
      | .base =>
          if ref.key.schema ≠ "pg_catalog" then none else
          match ref.key.name with
          | "bool" => some ⟨.boolean, ref.typmod.isNone, true, none⟩
          | "int2" => some ⟨.integer 16, ref.typmod.isNone, true, none⟩
          | "int4" => some ⟨.integer 32, ref.typmod.isNone, true, none⟩
          | "int8" => some ⟨.integer 64, ref.typmod.isNone, true, none⟩
          | "text" | "varchar" => some ⟨.text, ref.typmod.isNone, true, none⟩
          | _ => none
      | .enum =>
          let value ← context.enums.find? (·.key == ref.key)
          pure ⟨.enumeration ref.key value.labels.toList, ref.typmod.isNone, true, none⟩
      | .domain =>
          let domain ← context.domains.find? (·.key == ref.key)
          let base ← typeInfo context fuel domain.base
          pure { base with
            freeCastTarget := base.freeCastTarget && !domain.notNull &&
              !domain.hasChecks && domain.base.typmod.isNone && ref.typmod.isNone
            deterministic := domain.collationDeterministic
            collation := domain.collation }
      | _ => none
termination_by structural fuel

def lookupType (context : Context) (ref : Pgx.TypeRef) : Option TypeInfo :=
  typeInfo context (context.domains.length + 1) ref

def targetType (context : Context) (target : SourceSyntax.TypeName) :
    Option (TypeInfo × Bool) := do
  if !target.modifiers.isEmpty then none else do
    let parts : List String := match target.parts with
      | [⟨"boolean", false⟩] => ["pg_catalog", "bool"]
      | [⟨"smallint", false⟩] => ["pg_catalog", "int2"]
      | [⟨"integer", false⟩] | [⟨"int", false⟩] => ["pg_catalog", "int4"]
      | [⟨"bigint", false⟩] => ["pg_catalog", "int8"]
      | [⟨"decimal", false⟩] | [⟨"numeric", false⟩] => ["pg_catalog", "numeric"]
      | [⟨"character", false⟩] => ["pg_catalog", "bpchar"]
      | [⟨"varchar", false⟩] => ["pg_catalog", "varchar"]
      | _ => target.parts.map SourceSyntax.TypePart.value
    let keys : List Pgx.TypeKey := context.enums.map (·.key) ++ context.domains.map (·.key)
    let candidates : List Pgx.TypeKey := match parts with
      | ["pg_catalog", name] => [{ schema := "pg_catalog", name, kind := Pgx.TypeKind.base }]
      | [schema, name] => keys.filter fun key => key.schema == schema && key.name == name
      | [name] =>
          if let some visible := context.visibleTypes then
            visible.toList.filter (·.name == name)
          else
            let matchesName := keys.filter fun key => key.name == name
            if target.parts == [SourceSyntax.TypePart.mk name false] &&
                ["bool", "int2", "int4", "int8", "text"].contains name then
              { schema := "pg_catalog", name, kind := .base } :: matchesName
            else matchesName
      | _ => []
    match candidates with
    | [key] => pure (← lookupType context { key }, key.kind == .domain)
    | _ => none

structure ResolvedValue where
  meaning : Value
  info : TypeInfo
  deriving Repr, BEq, DecidableEq

def integerFits (bits : Nat) (value : Int) : Bool :=
  decide (-(2 ^ (bits - 1) : Int) ≤ value ∧ value < (2 ^ (bits - 1) : Int))

/-- PostgreSQL UTF-8 text excludes NUL and is bounded by its varlena storage
limit. In particular, `char_length` and one-based `POSITION` fit int4. -/
def LegalText (text : String) : Prop :=
  (∀ character ∈ text.toList, character ≠ '\x00') ∧ text.utf8ByteSize < 1073741824

/-- Mathematical observations of a PostgreSQL scalar, before any generated
domain wrappers or enum constructors. NULL is handled by `Context.Observes`. -/
def Scalar.Observes : Scalar → Atom → Prop
  | .boolean, .boolean _ => True
  | .integer bits, .integer value => integerFits bits value = true
  | .text, .text value => LegalText value
  | .enumeration _ labels, .text value => value ∈ labels ∧ LegalText value
  | _, _ => False

def Context.inputType (context : Context) : Input → Option TypeInfo
  | .domain => context.domain >>= lookupType context
  | .column name => do
      let (_, ref, deterministic, collation) ← context.columns.find? (fun column => column.1 == name)
      let info ← lookupType context ref
      pure { info with deterministic, collation }

/-- The trusted row/codec boundary observes each declared SQL input with its
exact scalar value. Source elaboration separately checks identifier binding,
effective collations, overloads and value-preserving casts. A nullable input
may be NULL; generated non-null fields always produce `some` observations. -/
def Context.Observes (context : Context) (environment : Environment) : Prop :=
  ∀ input info, context.inputType input = some info →
    ∀ value, environment input = some value → info.scalar.Observes value

def decimalNatural (digits : List Char) : Option Nat :=
  if digits.isEmpty then none else digits.foldlM (init := 0) fun value digit =>
    if digit.isDigit then some (10 * value + (digit.toNat - 48)) else none

def decimalInteger (text : String) : Option Int :=
  match text.toList with
  | '-' :: digits => (decimalNatural digits).map fun value => -(Int.ofNat value)
  | '+' :: digits => (decimalNatural digits).map Int.ofNat
  | digits => (decimalNatural digits).map Int.ofNat

def integralLiteral (value : String) (expected : Option TypeInfo) : Option ResolvedValue := do
  let integer ← decimalInteger value
  let bits := if integerFits 32 integer then 32 else 64
  if !integerFits bits integer then none else do
    let info := match expected with
      | some info@⟨.integer expectedBits, _, _, _⟩ =>
          if integerFits expectedBits integer then info else ⟨.integer bits, true, true, none⟩
      | _ => ⟨.integer bits, true, true, none⟩
    pure ⟨.literal (some (.integer integer)), info⟩

def textLiteral (value : String) (expected : Option TypeInfo) : Option ResolvedValue :=
  match expected with
  | none => some ⟨.literal (some (.text value)), ⟨.text, true, true, none⟩⟩
  | some info => match info.scalar with
      | .text => some ⟨.literal (some (.text value)), info⟩
      | .enumeration _ labels =>
          if labels.contains value then some ⟨.literal (some (.text value)), info⟩ else none
      | _ => none

def preserving (source target : TypeInfo) : Bool :=
  target.freeCastTarget && match source.scalar, target.scalar with
    | .integer source, .integer target => source ≤ target
    | left, right => left == right

def implicitCollation : Option Pgx.CollationKey → Option Pgx.CollationKey
  | some { schema := "pg_catalog", name := "default" } => none
  | other => other

def compatibleCollations (left right : TypeInfo) : Bool :=
  let left := implicitCollation left.collation
  let right := implicitCollation right.collation
  left.isNone || right.isNone || left == right

def column (context : Context) (parts : List String) : Option ResolvedValue := do
  let name ← match parts, context.relation with
    | [name], _ => some name
    | [table, name], some relation => if table = relation.name then some name else none
    | [schema, table, name], some relation =>
        if schema = relation.schema ∧ table = relation.name then some name else none
    | _, _ => none
  let candidates := context.columns.filter fun item => item.1 == name
  match candidates with
  | [(name, ref, deterministic, collation)] =>
      let info ← lookupType context ref
      pure ⟨.input (.column name), { info with deterministic, collation }⟩
  | _ => none

def valueMeaning (context : Context) (fuel : Nat) (expression : SourceSyntax.Expr)
    (expected : Option TypeInfo) : Option ResolvedValue :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    match expression with
    | .identifier ["value"] =>
        match context.domain with
        | some ref => pure ⟨.input .domain, ← lookupType context ref⟩
        | none => column context ["value"]
    | .identifier parts => column context parts
    | .string value => textLiteral value expected
    | .number value => integralLiteral value expected
    | .null => pure ⟨.literal none, ← expected⟩
    | .boolean value => pure ⟨.literal (some (.boolean value)), ⟨.boolean, true, true, none⟩⟩
    | .cast value target =>
        let (target, domainCast) ← targetType context target
        if !target.freeCastTarget then none else
        match value, target.scalar with
        | .string label, .enumeration _ _ => textLiteral label (some target)
        | .string numeral, .integer bits =>
            let integer ← decimalInteger numeral
            if integerFits bits integer then
              pure ⟨.literal (some (.integer integer)), target⟩
            else none
        | _, _ =>
            let source ← valueMeaning context fuel value (some target)
            if preserving source.info target then
              pure ⟨source.meaning, { target with
                deterministic := if domainCast then target.deterministic else source.info.deterministic
                collation := if domainCast then target.collation else source.info.collation }⟩
            else none
    | .unary .plus value =>
        let value ← valueMeaning context fuel value expected
        match value.info.scalar with
        | .integer _ => pure value
        | _ => none
    | .unary .minus (.number value) => integralLiteral ("-" ++ value) expected
    | .call function arguments =>
        let name ← match function with
          | [name] | ["pg_catalog", name] => some name
          | _ => none
        match name, arguments with
        | "char_length", [value] | "btrim", [value] =>
            let value ← valueMeaning context fuel value (some ⟨.text, true, true, none⟩)
            if value.info.scalar ≠ .text then none else
            if name = "char_length" then
              pure ⟨.charLength value.meaning, ⟨.integer 32, true, true, none⟩⟩
            else pure ⟨.btrim value.meaning, { value.info with freeCastTarget := true }⟩
        | "position", [needle, haystack] =>
            let needle ← valueMeaning context fuel needle (some ⟨.text, true, true, none⟩)
            let haystack ← valueMeaning context fuel haystack (some ⟨.text, true, true, none⟩)
            if needle.info.scalar = .text ∧ haystack.info.scalar = .text ∧
                needle.info.deterministic ∧ haystack.info.deterministic ∧
                compatibleCollations needle.info haystack.info then
              pure ⟨.position needle.meaning haystack.meaning, ⟨.integer 32, true, true, none⟩⟩
            else none
        | _, _ => none
    | _ => none
termination_by structural fuel

def order : SourceSyntax.Binary → Option Order
  | .eq => some .eq | .ne => some .ne | .lt => some .lt
  | .le => some .le | .gt => some .gt | .ge => some .ge
  | _ => none

def comparable (context : Context) (operator : Order) (left right : TypeInfo) : Bool :=
  match left.scalar, right.scalar with
  | .integer _, .integer _ => true
  | .text, .text =>
      (operator == .eq || operator == .ne) && context.deterministicEquality &&
        left.deterministic && right.deterministic && compatibleCollations left right
  | left, right => left == right && (operator == .eq || operator == .ne)

def truthMeaning (context : Context) (fuel : Nat) (expression : SourceSyntax.Expr) :
    Option Truth :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    match expression with
    | .null => pure (.constant none)
    | .boolean value => pure (.constant (some value))
    | .unary .not value => pure (.not (← truthMeaning context fuel value))
    | .binary .and left right =>
        pure (.and (← truthMeaning context fuel left) (← truthMeaning context fuel right))
    | .binary .or left right =>
        pure (.or (← truthMeaning context fuel left) (← truthMeaning context fuel right))
    | .binary operator left right =>
        let operator ← order operator
        let operands := do
          let left ← valueMeaning context fuel left none
          let right ← valueMeaning context fuel right (some left.info)
          pure (left, right)
        let (left, right) ← operands.or (do
          let right ← valueMeaning context fuel right none
          let left ← valueMeaning context fuel left (some right.info)
          pure (left, right))
        if comparable context operator left.info right.info then
          pure (.compare operator left.meaning right.meaning)
        else none
    | .isNull negated value =>
        let value ← valueMeaning context fuel value none
        pure (.isNull negated value.meaning)
    | value =>
        let value ← valueMeaning context fuel value (some ⟨.boolean, true, true, none⟩)
        if value.info.scalar = .boolean then pure (.boolean value.meaning) else none
termination_by structural fuel

/-- A context-indexed denotation of recognized normalized SQL. -/
structure Denotation (context : Context) (source : String) (validated : Bool) where
  sourceTree : SourceSyntax.Expr
  recognized : SourceSyntax.recognizes source sourceTree validated = true
  meaning : Truth
  elaborated : truthMeaning context (source.length + 1) sourceTree = some meaning

/-- Lower the typed IR independently of source interpretation. No generator
string, range optimization, supplied evaluator, or parser is consulted. -/
def lowerValue : Pgx.Constraint.ValueExpr → Option Value
  | .column name _ _ => some (.input (.column name))
  | .domainValue _ _ => some (.input .domain)
  | .literal .null _ => some (.literal none)
  | .literal (.boolean value) _ => some (.literal (some (.boolean value)))
  | .literal (.integer value) _ => some (.literal (some (.integer value)))
  | .literal (.text value) _ | .literal (.enumeration _ value) _ =>
      some (.literal (some (.text value)))
  | .literal (.numeric _) _ => none
  | .cast preservation value _ =>
      if preservation = .exactNumeric then none else lowerValue value
  | .charLength value _ => (lowerValue value).map .charLength
  | .btrim value _ => (lowerValue value).map .btrim
  | .position needle haystack _ => do
      pure (.position (← lowerValue needle) (← lowerValue haystack))
  | .neg .. | .add .. | .sub .. => none

def lowerOrder : Pgx.Constraint.Comparison → Order
  | .eq => .eq | .ne => .ne | .lt => .lt
  | .le => .le | .gt => .gt | .ge => .ge

def lowerTruth : Pgx.Constraint.TruthExpr → Option Truth
  | .constant value => some (.constant value)
  | .fromBoolean value => (lowerValue value).map .boolean
  | .compare operator left right => do
      pure (.compare (lowerOrder operator) (← lowerValue left) (← lowerValue right))
  | .isNull value => (lowerValue value).map (.isNull false)
  | .isNotNull value => (lowerValue value).map (.isNull true)
  | .and left right => do pure (.and (← lowerTruth left) (← lowerTruth right))
  | .or left right => do pure (.or (← lowerTruth left) (← lowerTruth right))
  | .not value => (lowerTruth value).map .not

/-- Agreement includes the actual original source, not only two interpreters
of the generator IR. All equality decisions here use structural DecidableEq. -/
structure Translation (context : Context) (source : String) (validated : Bool)
    (expression : Pgx.Constraint.TruthExpr) where
  denotation : Denotation context source validated
  lowered : lowerTruth expression = some denotation.meaning

def certifyTranslation (context : Context) (source : String) (validated : Bool)
    (sourceTree : SourceSyntax.Expr)
    (recognized : SourceSyntax.recognizes source sourceTree validated = true)
    (expression : Pgx.Constraint.TruthExpr) : Option (Translation context source validated expression) := do
  let some meaning := truthMeaning context (source.length + 1) sourceTree | none
  if elaborated : truthMeaning context (source.length + 1) sourceTree = some meaning then
    if lowered : lowerTruth expression = some meaning then
      some ⟨⟨sourceTree, recognized, meaning, elaborated⟩, lowered⟩
    else none
  else none

/-- Checked source/IR agreement gives the same result, including failure and
SQL unknown, for every scalar observation environment. This is a compiler
boundary lemma; emission must additionally establish its evaluator's equality
to this denotation. -/
theorem Translation.evaluation (context : Context) (source : String) (validated : Bool)
    (expression : Pgx.Constraint.TruthExpr)
    (translation : Translation context source validated expression)
    (environment : Environment) :
    (lowerTruth expression).map (Truth.eval environment) =
      some (translation.denotation.meaning.eval environment) := by
  rw [translation.lowered]
  rfl

theorem Translation.acceptance (context : Context) (source : String) (validated : Bool)
    (expression : Pgx.Constraint.TruthExpr)
    (translation : Translation context source validated expression)
    (meaning : Truth) (lowered : lowerTruth expression = some meaning)
    (environment : Environment) :
    accepts (meaning.eval environment) ↔
      accepts (translation.denotation.meaning.eval environment) := by
  have agreement : meaning = translation.denotation.meaning :=
    Option.some.inj (lowered.symm.trans translation.lowered)
  rw [agreement]

def Context.forTable (relation : Pgx.RelationIR) (enums : Array Pgx.EnumIR)
    (domains : Array Pgx.DomainIR) (deterministicEquality : Bool := false)
    (visibleTypes : Option (Array Pgx.TypeKey) := none) : Context := {
  columns := relation.columns.toList.map fun column =>
    (column.name, column.ty, column.collationDeterministic, column.collation)
  relation := some relation.key
  enums := enums.toList
  domains := domains.toList.map DomainMetadata.ofIR
  visibleTypes
  deterministicEquality
}

def Context.forDomain (domain : Pgx.DomainIR) (enums : Array Pgx.EnumIR)
    (domains : Array Pgx.DomainIR) (deterministicEquality : Bool := false)
    (visibleTypes : Option (Array Pgx.TypeKey) := none) : Context := {
  domain := some { key := domain.key }
  enums := enums.toList
  domains := domains.toList.map DomainMetadata.ofIR
  visibleTypes
  deterministicEquality
}

end Pgx.Constraint.SourceMeaning
