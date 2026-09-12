module

public import Pgx.Constraint.Semantics

public section

namespace Pgx.Constraint.Typmod

/-- Nullable local character admission, measured in Unicode scalar values. -/
def CharacterFits (limit : Option Nat) (value : Option String) : Prop :=
  ∀ text, value = some text → ∀ n, limit = some n → text.length ≤ n

theorem character_bound_iff (limit : Option Nat) (value : Option String) :
    (characterLengthBound limit value).checkPasses ↔ CharacterFits limit value := by
  cases value with
  | none => simp [characterLengthBound, CharacterFits, SqlTruth.checkPasses]
  | some text =>
    cases limit with
    | none => simp [characterLengthBound, CharacterFits, SqlTruth.checkPasses]
    | some n =>
      by_cases h : text.length ≤ n <;>
        simp [characterLengthBound, CharacterFits, h, SqlTruth.checkPasses]

theorem character_typmod_iff (raw : Option Int32) (value : Option String) :
    resultPasses (evaluateCharacterTypmod raw value) ↔
      ∃ limit, decodeCharacterTypmod raw = .ok limit ∧ CharacterFits limit value := by
  cases h : decodeCharacterTypmod raw <;>
    simp [evaluateCharacterTypmod, h, bind, Except.bind, pure, Except.pure,
      resultPasses, character_bound_iff]

/-- Exact representability in integer ticks at the declared decimal precision. -/
def Aligned (units : Nat) (precision : Option Nat) (value : Option Int) : Prop :=
  ∀ n, value = some n → precision.getD 6 ≤ 6 ∧
    ∃ ticks : Int, n = (10 : Int) ^ (units - precision.getD 6) * ticks

theorem tenPower_eq (n : Nat) : (tenPower n : Int) = (10 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tenPower, ih, Int.pow_succ, Int.mul_comm]

theorem temporal_bound_iff (precision : Option Nat) (value : Option Int) :
    (temporalNanosecondPrecisionBound precision value).checkPasses ↔
      Aligned 9 precision value := by
  cases value with
  | none => simp [temporalNanosecondPrecisionBound, Aligned, SqlTruth.checkPasses]
  | some n =>
    simp only [temporalNanosecondPrecisionBound, Aligned, Option.some.injEq]
    by_cases h : precision.getD 6 > 6
    · simp [h, SqlTruth.checkPasses]; omega
    · simp only [h, ↓reduceIte]
      split <;> simp_all [SqlTruth.checkPasses, ← Int.dvd_iff_emod_eq_zero, Dvd.dvd, tenPower_eq]

theorem interval_precision_bound_iff (precision : Option Nat) (value : Option Int) :
    (intervalMicrosecondPrecisionBound precision value).checkPasses ↔
      Aligned 6 precision value := by
  cases value with
  | none => simp [intervalMicrosecondPrecisionBound, Aligned, SqlTruth.checkPasses]
  | some n =>
    simp only [intervalMicrosecondPrecisionBound, Aligned, Option.some.injEq]
    by_cases h : precision.getD 6 > 6
    · simp [h, SqlTruth.checkPasses]; omega
    · simp only [h, ↓reduceIte]
      split <;> simp_all [SqlTruth.checkPasses, ← Int.dvd_iff_emod_eq_zero, Dvd.dvd, tenPower_eq]

theorem temporal_typmod_iff (raw : Option Int32) (value : Option Int) :
    resultPasses (evaluateTemporalPrecisionTypmod raw value) ↔
      ∃ precision, decodeTemporalPrecisionTypmod raw = .ok precision ∧
        Aligned 9 precision value := by
  cases h : decodeTemporalPrecisionTypmod raw <;>
    simp [evaluateTemporalPrecisionTypmod, h, bind, Except.bind, pure, Except.pure,
      resultPasses, temporal_bound_iff]

theorem interval_precision_typmod_iff (raw : Option Int32) (value : Option Int) :
    resultPasses (evaluateIntervalPrecisionTypmod raw value) ↔
      ∃ precision, decodeIntervalPrecisionTypmod raw = .ok precision ∧
        Aligned 6 precision value := by
  cases h : decodeIntervalPrecisionTypmod raw <;>
    simp [evaluateIntervalPrecisionTypmod, h, bind, Except.bind, pure, Except.pure,
      resultPasses, interval_precision_bound_iff]

/-- Field coercion preserves larger fields and truncates smaller ones. -/
def restrictIntervalFields (field : IntervalField) (value : Pg.PgInterval) : Pg.PgInterval :=
  match field with
  | .year => { months := value.months.tdiv 12 * 12 }
  | .month => { months := value.months }
  | .day => { value with micros := 0 }
  | .hour => { value with micros := value.micros.tdiv 3600000000 * 3600000000 }
  | .minute => { value with micros := value.micros.tdiv 60000000 * 60000000 }
  | .second => value

private theorem truncate_fixed (n q : Int) : n.tdiv q * q = n ↔ q ∣ n := by
  constructor
  · intro h; exact ⟨n.tdiv q, by simpa only [Int.mul_comm] using h.symm⟩
  · exact Int.tdiv_mul_cancel_of_dvd

theorem interval_field_bound_iff (field : IntervalField) (value : Pg.PgInterval) :
    (intervalFieldBound field value).checkPasses ↔ restrictIntervalFields field value = value := by
  have truth (b : Bool) : (if b then SqlTruth.true else .false).checkPasses ↔ b = true := by
    cases b <;> simp [SqlTruth.checkPasses]
  cases value with
  | mk months days micros =>
    cases field <;>
      simp only [intervalFieldBound, restrictIntervalFields] <;>
      (try rw [truth]) <;>
      simp only [Pg.PgInterval.mk.injEq, truncate_fixed, Int.dvd_iff_emod_eq_zero,
        Bool.and_eq_true, beq_iff_eq, true_and, ite_true, SqlTruth.checkPasses] <;> omega

private theorem conjunction_passes (a b : SqlTruth) :
    (a.conjunction b).checkPasses ↔ a.checkPasses ∧ b.checkPasses := by
  cases a <;> cases b <;> decide

theorem interval_typmod_iff (raw : Option Int32) (value : Option Pg.PgInterval) :
    resultPasses (evaluatePgIntervalPrecisionTypmod raw value) ↔
      value = none ∨ ∃ interval field precision, value = some interval ∧
        decodeIntervalField raw = .ok field ∧ decodeIntervalPrecisionTypmod raw = .ok precision ∧
        restrictIntervalFields field interval = interval ∧ Aligned 6 precision (some interval.micros) := by
  cases value with
  | none => simp [evaluatePgIntervalPrecisionTypmod, resultPasses, SqlTruth.checkPasses]
  | some value =>
    cases hf : decodeIntervalField raw <;> cases hp : decodeIntervalPrecisionTypmod raw <;>
      simp [evaluatePgIntervalPrecisionTypmod, evaluateIntervalPrecisionTypmod, hf, hp,
        bind, Except.bind, pure, Except.pure, resultPasses, conjunction_passes,
        interval_field_bound_iff, interval_precision_bound_iff]

/-- Positions of the nonzero base-ten digits in a base-10000 representation. -/
def DecimalSupport (weight : Int) : List UInt16 → Int → Prop
  | [], _ => False
  | digit :: rest, exponent =>
      (∃ offset : Nat, offset < 4 ∧ digit.toNat / 10 ^ offset % 10 ≠ 0 ∧
        exponent = 4 * weight + offset) ∨ DecimalSupport (weight - 1) rest exponent

def ValidDigits (digits : List UInt16) : Prop :=
  ∀ digit ∈ digits, digit.toNat < 10000

def DecimalBounds (weight : Int) (digits : List UInt16) (lower upper : Int) : Prop :=
  ∀ exponent, DecimalSupport weight digits exponent → lower ≤ exponent ∧ exponent < upper

private theorem group_bounds (raw : Nat) (weight lower upper : Int)
    (valid : raw < 10000) (nonzero : raw ≠ 0) :
    (∀ offset : Nat, offset < 4 → raw / 10 ^ offset % 10 ≠ 0 →
      lower ≤ 4 * weight + offset ∧ 4 * weight + offset < upper) ↔
    lower ≤ 4 * weight + lowestDigitOffset raw ∧
      4 * weight + highestDigitOffset raw < upper := by
  have finite : (∀ offset : Nat, offset < 4 → raw / 10 ^ offset % 10 ≠ 0 →
      lower ≤ 4 * weight + offset ∧ 4 * weight + offset < upper) ↔
      (raw % 10 ≠ 0 → lower ≤ 4 * weight ∧ 4 * weight < upper) ∧
      (raw / 10 % 10 ≠ 0 → lower ≤ 4 * weight + 1 ∧ 4 * weight + 1 < upper) ∧
      (raw / 100 % 10 ≠ 0 → lower ≤ 4 * weight + 2 ∧ 4 * weight + 2 < upper) ∧
      (raw / 1000 % 10 ≠ 0 → lower ≤ 4 * weight + 3 ∧ 4 * weight + 3 < upper) := by
    constructor
    · intro h
      exact ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega),
        by simpa using h 2 (by omega), by simpa using h 3 (by omega)⟩
    · rintro ⟨a, b, c, d⟩ offset bound
      have cases : offset = 0 ∨ offset = 1 ∨ offset = 2 ∨ offset = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> simpa using ‹_›
  rw [finite]
  clear finite
  have digit10 : raw / 10 / 10 = raw / 100 := by omega
  have digit100 : raw / 100 / 10 = raw / 1000 := by omega
  have digit1000 : raw / 1000 / 10 = 0 := by omega
  have lower100 : raw % 100 = raw % 10 + 10 * (raw / 10 % 10) := by omega
  have lower1000 : raw % 1000 = raw % 10 + 10 * (raw / 10 % 10) +
      100 * (raw / 100 % 10) := by omega
  have full : raw = raw % 10 + 10 * (raw / 10 % 10) +
      100 * (raw / 100 % 10) + 1000 * (raw / 1000 % 10) := by omega
  by_cases a : raw % 10 = 0 <;> by_cases b : raw % 100 = 0 <;>
    by_cases c : raw % 1000 = 0 <;> by_cases d : raw ≥ 1000 <;>
    by_cases e : raw ≥ 100 <;> by_cases f : raw ≥ 10 <;>
    simp only [lowestDigitOffset, highestDigitOffset, bne_iff_ne, ne_eq, a, b, c, d, e, f,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      true_implies, false_implies] <;> try omega
  all_goals
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      by_cases z1 : raw / 10 % 10 = 0 <;> by_cases z2 : raw / 100 % 10 = 0 <;>
        by_cases z3 : raw / 1000 % 10 = 0 <;>
        simp only [z1, z2, z3, not_true_eq_false, not_false_eq_true,
          true_implies, false_implies] at h1 h2 h3 <;> constructor <;> omega
    · rintro ⟨lo, hi⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | (intro present; constructor <;> omega)

def ExtentsWithin (extents : Option DecimalExtents) (lower upper : Int) : Prop :=
  match extents with
  | none => True
  | some e => lower ≤ e.lowest ∧ e.highest < upper

private theorem decimal_bounds_cons (weight : Int) (digit : UInt16) (rest : List UInt16)
    (lower upper : Int) :
    DecimalBounds weight (digit :: rest) lower upper ↔
      (∀ offset : Nat, offset < 4 → digit.toNat / 10 ^ offset % 10 ≠ 0 →
        lower ≤ 4 * weight + offset ∧ 4 * weight + offset < upper) ∧
      DecimalBounds (weight - 1) rest lower upper := by
  constructor
  · intro h
    exact ⟨fun offset bound present => h _ (.inl ⟨offset, bound, present, rfl⟩),
      fun exponent present => h exponent (.inr present)⟩
  · rintro ⟨head, tail⟩ exponent (⟨offset, bound, present, rfl⟩ | present)
    · exact head offset bound present
    · exact tail exponent present

theorem numeric_extents_spec (weight : Int) (digits : List UInt16) :
    match numericDecimalExtents weight digits with
    | .error _ => ¬ ValidDigits digits
    | .ok extents => ValidDigits digits ∧
        ∀ lower upper, ExtentsWithin extents lower upper ↔ DecimalBounds weight digits lower upper := by
  induction digits generalizing weight with
  | nil => simp [numericDecimalExtents, ValidDigits, ExtentsWithin, DecimalBounds, DecimalSupport]
  | cons digit rest ih =>
    by_cases invalid : digit.toNat ≥ 10000
    · have bad : ¬ ValidDigits (digit :: rest) := by
        intro h
        have bound := h digit (by simp)
        omega
      simpa [numericDecimalExtents, invalid, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] using bad
    · have valid : digit.toNat < 10000 := by omega
      specialize ih (weight - 1)
      cases tail : numericDecimalExtents (weight - 1) rest with
      | error error =>
        simp only [tail] at ih
        simp [numericDecimalExtents, invalid, tail, bind, Except.bind,
          ValidDigits] at *
        exact fun _ => ih
      | ok extents =>
        simp only [tail] at ih
        have good : ValidDigits (digit :: rest) := by simpa [ValidDigits] using And.intro valid ih.1
        by_cases zero : digit.toNat = 0
        · simp only [numericDecimalExtents, ↓reduceIte, tail, bind, Except.bind,
            zero, pure, Except.pure]
          refine ⟨good, ?_⟩
          intro lower upper
          simpa [decimal_bounds_cons, zero] using ih.2 lower upper
        · simp only [numericDecimalExtents, invalid, ↓reduceIte, tail, bind, Except.bind,
            zero, pure, Except.pure]
          cases extents <;> simp only
          all_goals
            refine ⟨good, ?_⟩
            intro lower upper
            rw [decimal_bounds_cons, group_bounds digit.toNat weight lower upper valid zero]
            rw [← ih.2 lower upper]
            simp [ExtentsWithin, Int.min_def, Int.max_def] <;> omega

/-- A finite numeric has legal base-10000 digits, no hidden display digits,
and all nonzero decimal positions fit the declared precision and scale. -/
def FiniteNumericFits (modifier : NumericTypmod) (value : Pg.PgNumeric) : Prop :=
  ValidDigits value.digits.toList ∧
    DecimalBounds value.weight value.digits.toList
      (max (-(value.dscale : Int)) (-modifier.scale)) ((modifier.precision : Int) - modifier.scale)

theorem finite_numeric_iff (modifier : NumericTypmod) (value : Pg.PgNumeric) :
    finiteNumericFits modifier value = .ok true ↔ FiniteNumericFits modifier value := by
  have spec := numeric_extents_spec value.weight value.digits.toList
  cases h : numericDecimalExtents value.weight value.digits.toList with
  | error error =>
    simp only [h] at spec
    simp [finiteNumericFits, h, bind, Except.bind, FiniteNumericFits, spec]
  | ok extents =>
    simp only [h] at spec
    simp only [FiniteNumericFits, spec.1, true_and, ← spec.2]
    cases extents with
    | none => simp [finiteNumericFits, h, bind, Except.bind, pure, Except.pure, ExtentsWithin]
    | some extents =>
      by_cases hidden : extents.lowest < -(value.dscale : Int)
      · simp [finiteNumericFits, h, bind, Except.bind, hidden, throw, throwThe,
          MonadExceptOf.throw, ExtentsWithin, Int.max_def] <;> omega
      · simp [finiteNumericFits, h, bind, Except.bind, hidden, pure, Except.pure,
          ExtentsWithin, Int.max_def] <;> omega

def NumericFits (modifier : Option NumericTypmod) (value : Option Pg.PgNumeric) : Prop :=
  match value, modifier with
  | none, _ | _, none => True
  | some value, some modifier =>
    match value.special with
    | some .nan => True
    | some .posInf | some .negInf => False
    | none => FiniteNumericFits modifier value

theorem numeric_bound_iff (modifier : Option NumericTypmod) (value : Option Pg.PgNumeric) :
    resultPasses (numericPrecisionScaleBound modifier value) ↔ NumericFits modifier value := by
  cases value with
  | none => simp [numericPrecisionScaleBound, NumericFits, resultPasses, SqlTruth.checkPasses]
  | some value =>
    cases modifier with
    | none => simp [numericPrecisionScaleBound, NumericFits, resultPasses, SqlTruth.checkPasses]
    | some modifier =>
      cases hs : value.special with
      | some tag =>
        cases tag <;>
          simp [numericPrecisionScaleBound, NumericFits, hs, resultPasses, SqlTruth.checkPasses]
      | none =>
        rw [NumericFits, hs, ← finite_numeric_iff]
        cases evaluated : finiteNumericFits modifier value with
        | error error =>
          simp [numericPrecisionScaleBound, hs, evaluated, bind, Except.bind, resultPasses]
        | ok truth =>
          cases truth <;> simp [numericPrecisionScaleBound, hs, evaluated, bind, Except.bind,
            pure, Except.pure, resultPasses, SqlTruth.checkPasses]

theorem numeric_typmod_iff (raw : Option Int32) (value : Option Pg.PgNumeric) :
    resultPasses (evaluateNumericTypmod raw value) ↔
      ∃ modifier, decodeNumericTypmod raw = .ok modifier ∧ NumericFits modifier value := by
  cases h : decodeNumericTypmod raw with
  | error error => simp [evaluateNumericTypmod, h, bind, Except.bind, resultPasses]
  | ok modifier => simpa [evaluateNumericTypmod, h, bind, Except.bind] using numeric_bound_iff modifier value

private theorem conjoin_results (left right : Except EvaluationError SqlTruth) :
    resultPasses (do let a ← left; let b ← right; pure (a.conjunction b)) ↔
      resultPasses left ∧ resultPasses right := by
  cases left <;> cases right <;>
    simp [bind, Except.bind, pure, Except.pure, resultPasses, conjunction_passes]

private theorem forIn_passes (evaluate : α → Except EvaluationError SqlTruth)
    (values : List α) (initial : SqlTruth) :
    resultPasses (forIn values initial (fun value state => do
      pure (.yield (state.conjunction (← evaluate value))))) ↔
      initial.checkPasses ∧ ∀ value ∈ values, resultPasses (evaluate value) := by
  induction values generalizing initial with
  | nil => simp [List.forIn_nil, pure, Except.pure, resultPasses]
  | cons value rest ih =>
    cases h : evaluate value with
    | error error => simp [List.forIn_cons, h, bind, Except.bind, resultPasses]
    | ok truth =>
      simp only [List.forIn_cons, h, bind, Except.bind, pure, Except.pure]
      have tail := ih (initial.conjunction truth)
      simp only [bind, Except.bind, pure, Except.pure] at tail
      rw [tail]
      simp [conjunction_passes, h, resultPasses, and_assoc]

/-- Null arrays and null elements retain SQL CHECK unknown semantics; every
non-null element must satisfy the chosen scalar refinement. -/
theorem array_elements_iff (evaluate : Option α → Except EvaluationError SqlTruth)
    (values : Option (Array (Option α))) :
    resultPasses (evaluateArrayElements evaluate values) ↔
      ∀ array, values = some array → ∀ value ∈ array, resultPasses (evaluate value) := by
  cases values with
  | none => simp [evaluateArrayElements, pure, Except.pure, resultPasses, SqlTruth.checkPasses]
  | some values =>
    simp only [evaluateArrayElements, bind_pure, pure_bind]
    rw [← Array.forIn_toList, forIn_passes]
    simp [SqlTruth.checkPasses]

def RangeFits (predicate : Option α → Prop) : Pgx.Typed.PgRange α → Prop
  | .empty => True
  | .span lower upper =>
    (∀ bound, lower = some bound → predicate (some bound.value)) ∧
    (∀ bound, upper = some bound → predicate (some bound.value))

theorem range_bounds_iff (evaluate : Option α → Except EvaluationError SqlTruth)
    (value : Pgx.Typed.PgRange α) :
    resultPasses (evaluateRangeBounds evaluate value) ↔ RangeFits (fun x => resultPasses (evaluate x)) value := by
  cases value with
  | empty => simp [evaluateRangeBounds, RangeFits, pure, Except.pure, resultPasses, SqlTruth.checkPasses]
  | span lower upper =>
    simp only [evaluateRangeBounds]
    cases lower <;> cases upper <;>
      rw [conjoin_results] <;>
      simp [RangeFits, pure, Except.pure, resultPasses, SqlTruth.checkPasses]

theorem multirange_bounds_iff (evaluate : Option α → Except EvaluationError SqlTruth)
    (values : Pgx.Typed.PgMultirange α) :
    resultPasses (evaluateMultirangeBounds evaluate values) ↔
      ∀ value ∈ values, RangeFits (fun x => resultPasses (evaluate x)) value := by
  simp only [evaluateMultirangeBounds, bind_pure, pure_bind]
  rw [← Array.forIn_toList, forIn_passes]
  simp [SqlTruth.checkPasses, range_bounds_iff]

theorem array_not_null_iff (values : Array (Option α)) :
    (arrayElementsNotNull values).checkPasses ↔ ∀ value ∈ values, value ≠ none := by
  unfold arrayElementsNotNull
  by_cases null : values.any Option.isNone = true
  · simp only [null, ↓reduceIte, SqlTruth.checkPasses, false_iff]
    rw [← Array.any_toList] at null
    simp only [List.any_eq_true] at null
    obtain ⟨value, member, absent⟩ := null
    intro all
    exact all value (by simpa using member) (by simpa using absent)
  · simp only [null, Bool.false_eq_true, ↓reduceIte, SqlTruth.checkPasses, true_iff]
    intro value member absent
    apply null
    rw [← Array.any_toList]
    simp only [List.any_eq_true]
    exact ⟨value, by simpa using member, by simp [absent]⟩

end Pgx.Constraint.Typmod
