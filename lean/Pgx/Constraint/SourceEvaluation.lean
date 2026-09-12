module

public import Pgx.Constraint.Semantics
public import Pgx.Constraint.SourceMeaning

public section

/-!
# Proof-producing scalar evaluation

Certificates compose the production scalar operations with the independent
SQL denotation. Source trees and observation environments occur only in
indices and proofs. They do not add source parsing or catalog metadata to the
runtime evaluator. Generated declarations select these constructors for their
actual expression, and the kernel checks the indexed result.
-/

namespace Pgx.Constraint.SourceEvaluation

open SourceMeaning

@[local simp] theorem bind_ok (value : α) (next : α → Except ε β) :
    ((Except.ok value : Except ε α) >>= next) = next value := rfl

@[local simp] theorem map_ok (value : α) (next : α → β) :
    next <$> (Except.ok value : Except ε α) = Except.ok (next value) := rfl

@[local simp] theorem pure_ok (value : α) :
    (pure value : Except ε α) = Except.ok value := rfl

structure Scalar (meaning : Value) (environment : Environment)
    (α : Type) (embed : α → Atom) where
  value : Option α
  correct : meaning.eval environment = .ok (value.map embed)

abbrev Boolean (meaning : Value) (environment : Environment) :=
  Scalar meaning environment Bool Atom.boolean
abbrev Integer (meaning : Value) (environment : Environment) :=
  Scalar meaning environment Int Atom.integer
abbrev Text (meaning : Value) (environment : Environment) :=
  Scalar meaning environment String Atom.text

structure Evaluation (meaning : Truth) (environment : Environment) where
  value : Option Bool
  correct : meaning.eval environment = .ok value

@[expose] def input (key : Input) (environment : Environment) (value : Option α)
    (embed : α → Atom) (observed : environment key = value.map embed) :
    Scalar (.input key) environment α embed :=
  ⟨value, by simp [Value.eval, observed]⟩

@[expose] def literal (environment : Environment) (value : Option α) (embed : α → Atom) :
    Scalar (.literal (value.map embed)) environment α embed :=
  ⟨value, rfl⟩

private theorem trimSpaces_eq (value : String) :
    SourceMeaning.trimSpaces value = Pgx.Constraint.btrim value := rfl

private theorem search_eq (needle haystack : List Char) (index : Nat) :
    SourceMeaning.search needle haystack index = Pgx.Constraint.positionChars needle haystack index := by
  induction haystack generalizing index with
  | nil => rfl
  | cons head tail ih =>
      simp only [SourceMeaning.search, Pgx.Constraint.positionChars]
      split
      · rfl
      · exact ih (index + 1)

private theorem textPosition_eq (needle haystack : String) :
    SourceMeaning.textPosition needle haystack = Pgx.Constraint.position needle haystack := by
  simp [SourceMeaning.textPosition, Pgx.Constraint.position, search_eq]

@[expose] def charLength (value : Text meaning environment) :
    Integer (.charLength meaning) environment := {
  value := value.value.map Pgx.Constraint.charLength
  correct := by
    simp only [Value.eval, value.correct]
    cases value.value <;> rfl
}

@[expose] def btrim (value : Text meaning environment) : Text (.btrim meaning) environment := {
  value := value.value.map Pgx.Constraint.btrim
  correct := by
    simp only [Value.eval, value.correct]
    cases value.value with
    | none => rfl
    | some text => simp [trimSpaces_eq]
}

@[expose] def position (needle : Text needleMeaning environment)
    (haystack : Text haystackMeaning environment) :
    Integer (.position needleMeaning haystackMeaning) environment := {
  value := match needle.value, haystack.value with
    | some needle, some haystack => some (Pgx.Constraint.position needle haystack)
    | _, _ => none
  correct := by
    simp only [Value.eval, needle.correct, haystack.correct]
    cases needle.value <;> cases haystack.value <;> simp [textPosition_eq]
}

@[expose] def constant (environment : Environment) (value : Option Bool) :
    Evaluation (.constant value) environment := ⟨value, rfl⟩

@[expose] def boolean (value : Boolean meaning environment) :
    Evaluation (.boolean meaning) environment := {
  value := value.value
  correct := by
    simp only [Truth.eval, value.correct]
    cases value.value <;> rfl
}

@[expose] def equalValues [DecidableEq α] (left right : Option α) : Option Bool :=
  match left, right with
  | some left, some right => some (decide (left = right))
  | _, _ => none

@[expose] def equalBoolean (left : Boolean leftMeaning environment)
    (right : Boolean rightMeaning environment) :
    Evaluation (.compare .eq leftMeaning rightMeaning) environment := {
  value := equalValues left.value right.value
  correct := by
    simp only [Truth.eval, left.correct, right.correct]
    cases left.value <;> cases right.value <;> simp [equalValues, compareAtoms]
}

@[expose] def equalInteger (left : Integer leftMeaning environment)
    (right : Integer rightMeaning environment) :
    Evaluation (.compare .eq leftMeaning rightMeaning) environment := {
  value := equalValues left.value right.value
  correct := by
    simp only [Truth.eval, left.correct, right.correct]
    cases left.value <;> cases right.value <;> simp [equalValues, compareAtoms]
}

@[expose] def equalText (left : Text leftMeaning environment)
    (right : Text rightMeaning environment) :
    Evaluation (.compare .eq leftMeaning rightMeaning) environment := {
  value := equalValues left.value right.value
  correct := by
    simp only [Truth.eval, left.correct, right.correct]
    cases left.value <;> cases right.value <;> simp [equalValues, compareAtoms]
}

@[expose] def integerOrder (operator : Order) (left right : Int) : Bool :=
  match operator with
  | .eq => decide (left = right)
  | .ne => decide (left ≠ right)
  | .lt => decide (left < right)
  | .le => decide (left ≤ right)
  | .gt => decide (left > right)
  | .ge => decide (left ≥ right)

@[expose] def compareInteger (operator : Order) (left : Integer leftMeaning environment)
    (right : Integer rightMeaning environment) :
    Evaluation (.compare operator leftMeaning rightMeaning) environment := {
  value := match left.value, right.value with
    | some left, some right => some (integerOrder operator left right)
    | _, _ => none
  correct := by
    simp only [Truth.eval, left.correct, right.correct]
    cases left.value <;> cases right.value <;> cases operator <;>
      simp [integerOrder, compareAtoms]
}

@[expose] def notEqualBoolean (left : Boolean leftMeaning environment)
    (right : Boolean rightMeaning environment) :
    Evaluation (.compare .ne leftMeaning rightMeaning) environment := {
  value := (equalValues left.value right.value).map Bool.not
  correct := by
    simp only [Truth.eval, left.correct, right.correct]
    cases left.value <;> cases right.value <;> simp [equalValues, compareAtoms]
}

@[expose] def notEqualText (left : Text leftMeaning environment)
    (right : Text rightMeaning environment) :
    Evaluation (.compare .ne leftMeaning rightMeaning) environment := {
  value := (equalValues left.value right.value).map Bool.not
  correct := by
    simp only [Truth.eval, left.correct, right.correct]
    cases left.value <;> cases right.value <;> simp [equalValues, compareAtoms]
}

@[expose] def isNull (negated : Bool) (value : Scalar meaning environment α embed) :
    Evaluation (.isNull negated meaning) environment := {
  value := some (if negated then value.value.isSome else value.value.isNone)
  correct := by
    simp only [Truth.eval, value.correct]
    cases value.value <;> cases negated <;> rfl
}

private theorem conjunction_eq (left right : Option Bool) :
    SourceMeaning.conjunction left right =
      ((SqlTruth.ofOptionBool left).conjunction (SqlTruth.ofOptionBool right)).toOptionBool := by
  cases left with
  | none => cases right with
    | none => rfl
    | some right => cases right <;> rfl
  | some left => cases left <;> cases right with
    | none => rfl
    | some right => cases right <;> rfl

private theorem disjunction_eq (left right : Option Bool) :
    SourceMeaning.disjunction left right =
      ((SqlTruth.ofOptionBool left).disjunction (SqlTruth.ofOptionBool right)).toOptionBool := by
  cases left with
  | none => cases right with
    | none => rfl
    | some right => cases right <;> rfl
  | some left => cases left <;> cases right with
    | none => rfl
    | some right => cases right <;> rfl

@[expose] def and (left : Evaluation leftMeaning environment) (right : Evaluation rightMeaning environment) :
    Evaluation (.and leftMeaning rightMeaning) environment := {
  value := ((SqlTruth.ofOptionBool left.value).conjunction
    (SqlTruth.ofOptionBool right.value)).toOptionBool
  correct := by simp [Truth.eval, left.correct, right.correct, conjunction_eq]
}

@[expose] def or (left : Evaluation leftMeaning environment) (right : Evaluation rightMeaning environment) :
    Evaluation (.or leftMeaning rightMeaning) environment := {
  value := ((SqlTruth.ofOptionBool left.value).disjunction
    (SqlTruth.ofOptionBool right.value)).toOptionBool
  correct := by simp [Truth.eval, left.correct, right.correct, disjunction_eq]
}

@[expose] def not (value : Evaluation meaning environment) : Evaluation (.not meaning) environment := {
  value := value.value.map Bool.not
  correct := by simp [Truth.eval, value.correct]
}

@[expose] def Evaluation.result (evaluation : Evaluation meaning environment) :
    Except Pgx.Constraint.EvaluationError SqlTruth :=
  .ok (SqlTruth.ofOptionBool evaluation.value)

theorem ofOptionBool_toOptionBool (truth : SqlTruth) :
    SqlTruth.ofOptionBool truth.toOptionBool = truth := by cases truth <;> rfl

theorem ofOptionBool_not (value : Option Bool) :
    SqlTruth.ofOptionBool (value.map Bool.not) = (SqlTruth.ofOptionBool value).negate := by
  cases value with
  | none => rfl
  | some value => cases value <;> rfl

theorem checkPasses_conjunction (left right : SqlTruth) :
    (left.conjunction right).checkPasses ↔ left.checkPasses ∧ right.checkPasses := by
  cases left <;> cases right <;> simp [SqlTruth.conjunction, SqlTruth.checkPasses]

theorem checkPasses_disjunction (left right : SqlTruth) :
    (left.disjunction right).checkPasses ↔ left.checkPasses ∨ right.checkPasses := by
  cases left <;> cases right <;> simp [SqlTruth.disjunction, SqlTruth.checkPasses]

theorem checkPasses_some (value : Bool) :
    (SqlTruth.ofOptionBool (some value)).checkPasses ↔ value = true := by
  cases value <;> simp [SqlTruth.ofOptionBool, SqlTruth.checkPasses]

theorem checkPasses_true : SqlTruth.true.checkPasses ↔ True := Iff.rfl
theorem checkPasses_false : SqlTruth.false.checkPasses ↔ False := Iff.rfl
theorem checkPasses_unknown : SqlTruth.unknown.checkPasses ↔ True := Iff.rfl
theorem checkPasses_none : (SqlTruth.ofOptionBool none).checkPasses ↔ True := Iff.rfl

theorem resultPasses_ok (value : SqlTruth) :
    Pgx.Constraint.resultPasses (.ok value) ↔ value.checkPasses := Iff.rfl

theorem checkPasses_negate_some (value : Bool) :
    (SqlTruth.ofOptionBool (some value)).negate.checkPasses ↔ value = false := by
  cases value <;> simp [SqlTruth.ofOptionBool, SqlTruth.negate, SqlTruth.checkPasses]

theorem int16_compare (left right : Int16) :
    compare left right = compare left.toInt right.toInt := by
  simp only [compare, compareOfLessAndEq, Int16.lt_iff_toInt_lt, ← Int16.toInt_inj]

theorem int32_compare (left right : Int32) :
    compare left right = compare left.toInt right.toInt := by
  simp only [compare, compareOfLessAndEq, Int32.lt_iff_toInt_lt, ← Int32.toInt_inj]

theorem int64_compare (left right : Int64) :
    compare left right = compare left.toInt right.toInt := by
  simp only [compare, compareOfLessAndEq, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj]

theorem compareNullable_integer (operator : Pgx.Constraint.Comparison)
    (left right : Option Int) :
    Pgx.Constraint.compareNullable operator left right = SqlTruth.ofOptionBool
      (match left, right with
       | some left, some right => some (integerOrder (SourceMeaning.lowerOrder operator) left right)
       | _, _ => none) := by
  cases left with
  | none => cases right <;> rfl
  | some left => cases right with
    | none => rfl
    | some right =>
      by_cases lt : left < right <;> by_cases eq : left = right <;> cases operator <;>
        simp [Pgx.Constraint.compareNullable, Pgx.Constraint.orderingHolds,
          BEq.beq, instBEqComparison.beq, Comparison.ctorIdx,
          SourceMeaning.lowerOrder, integerOrder,
          compare, compareOfLessAndEq, lt, eq, SqlTruth.ofOptionBool] <;>
        split <;> simp_all <;> omega

theorem equalNullable_values [DecidableEq α] [BEq α] [LawfulBEq α]
    (left right : Option α) :
    Pgx.Constraint.equalNullable left right = SqlTruth.ofOptionBool (equalValues left right) := by
  cases left <;> cases right <;>
    simp [Pgx.Constraint.equalNullable, equalValues, SqlTruth.ofOptionBool, Bool.beq_eq_decide_eq]

theorem Evaluation.acceptance (evaluation : Evaluation meaning environment) :
    Pgx.Constraint.resultPasses evaluation.result ↔
      SourceMeaning.accepts (meaning.eval environment) := by
  rw [evaluation.correct]
  unfold Evaluation.result
  cases evaluation.value with
  | none => simp [SourceMeaning.accepts, Pgx.Constraint.resultPasses,
      SqlTruth.ofOptionBool, SqlTruth.checkPasses]
  | some value => cases value <;>
      simp [SourceMeaning.accepts, Pgx.Constraint.resultPasses,
        SqlTruth.ofOptionBool, SqlTruth.checkPasses]

end Pgx.Constraint.SourceEvaluation
