module

public import Pgx.Typed.Descriptors

public section

namespace Pgx.Typed.PreparedColumns

def Matches (want : PreparedColumnPlan) (got : Pg.Protocol.ColumnDesc)
    (checkFormat : Bool) : Prop :=
  got.name = want.name ∧ got.typeOid = want.typeOid ∧ got.typeMod = want.typeMod ∧
    (∀ origin, want.origin = some origin →
      got.tableOid = origin.tableOid ∧ got.attnum = origin.attnum) ∧
    (checkFormat = true → got.format = want.format)

theorem verifyOne_success_iff (want : PreparedColumnPlan) (got : Pg.Protocol.ColumnDesc)
    (index : Nat) (checkFormat : Bool) :
    verifyOne want got index checkFormat = .ok () ↔ Matches want got checkFormat := by
  by_cases hn : got.name = want.name
  · by_cases ht : got.typeOid = want.typeOid
    · by_cases hm : got.typeMod = want.typeMod
      · cases ho : want.origin with
        | none =>
          cases checkFormat <;> by_cases hf : got.format = want.format <;>
            simp [verifyOne, Matches, hn, ht, hm, ho, hf, pure, Except.pure, throw, bind, Except.bind]
        | some origin =>
          by_cases htable : got.tableOid = origin.tableOid
          · by_cases hatt : got.attnum = origin.attnum
            · cases checkFormat <;> by_cases hf : got.format = want.format <;>
                simp [verifyOne, Matches, hn, ht, hm, ho, htable, hatt, hf,
                  pure, Except.pure, throw, bind, Except.bind]
            · cases checkFormat <;> simp [verifyOne, Matches, hn, ht, hm, ho, htable, hatt,
                pure, Except.pure, throw, bind, Except.bind]
          · cases checkFormat <;> simp [verifyOne, Matches, hn, ht, hm, ho, htable,
              pure, Except.pure, throw, bind, Except.bind]
      · simp [verifyOne, Matches, hn, ht, hm, pure, Except.pure, throw, bind, Except.bind]
    · simp [verifyOne, Matches, hn, ht, pure, Except.pure, throw, bind, Except.bind]
  · simp [verifyOne, Matches, hn, pure, Except.pure, throw, bind, Except.bind]

theorem verifyLoop_success_iff (expected : Array PreparedColumnPlan)
    (actual : Array Pg.Protocol.ColumnDesc) (checkFormat : Bool)
    (limit index : USize) (expectedBound : limit.toNat ≤ expected.size)
    (actualBound : limit.toNat ≤ actual.size) (indexBound : index ≤ limit) :
    verifyLoop expected actual checkFormat limit index expectedBound actualBound indexBound = .ok () ↔
      ∀ (i : Nat) (lo : index.toNat ≤ i) (hi : i < limit.toNat),
        Matches (expected[i]'(by omega)) (actual[i]'(by omega)) checkFormat := by
  rw [verifyLoop]
  split
  next atEnd =>
    simp only [atEnd]
    constructor
    · intro _ i lo hi
      omega
    · intro _
      rfl
  next atEnd =>
    have ilt : index.toNat < limit.toNat := by
      have := USize.le_iff_toNat_le.mp indexBound
      have ine : index.toNat ≠ limit.toNat := fun h => atEnd (USize.toNat_inj.mp h)
      omega
    have nextNat : (index + 1).toNat = index.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt]
      have := limit.toNat_lt_size
      simp only [USize.size] at this
      omega
    have nextBound : index + 1 ≤ limit := by
      rw [USize.le_iff_toNat_le, nextNat]
      omega
    have ih := verifyLoop_success_iff expected actual checkFormat limit (index + 1)
      expectedBound actualBound nextBound
    cases hcheck : verifyOne (expected.uget index (by omega)) (actual.uget index (by omega))
        index.toNat checkFormat with
    | error error =>
      simp only [hcheck, Except.bind, bind, reduceCtorEq, false_iff]
      intro all
      have point := all index.toNat (by omega) ilt
      have ok := (verifyOne_success_iff _ _ index.toNat checkFormat).mpr point
      simp only [Array.uget] at hcheck
      rw [hcheck] at ok
      contradiction
    | ok value =>
      cases value
      simp only [hcheck, Except.bind, bind]
      rw [ih]
      have point : Matches (expected[index.toNat]'(by omega)) (actual[index.toNat]'(by omega))
          checkFormat := (verifyOne_success_iff _ _ index.toNat checkFormat).mp hcheck
      constructor
      · intro rest i lo hi
        by_cases heq : i = index.toNat
        · subst i
          exact point
        · exact rest i (by omega) hi
      · intro all i lo hi
        exact all i (by omega) hi
termination_by limit.toNat - index.toNat
decreasing_by
  rw [nextNat]
  omega

def Agree (expected : Array PreparedColumnPlan) (actual : Array Pg.Protocol.ColumnDesc)
    (checkFormat : Bool) : Prop :=
  actual.size = expected.size ∧
    ∀ i, i < expected.size → Matches expected[i]! actual[i]! checkFormat

theorem verify_success_iff (expected : Array PreparedColumnPlan)
    (actual : Array Pg.Protocol.ColumnDesc) (checkFormat : Bool)
    (representable : expected.size < USize.size) :
    verify expected actual checkFormat = .ok () ↔ Agree expected actual checkFormat := by
  by_cases sizes : actual.size = expected.size
  · have limitNat : expected.usize.toNat = expected.size := by
      simpa only [Array.usize, Nat.toUSize_eq, USize.toNat_ofNat', USize.size] using
        Nat.mod_eq_of_lt representable
    simp only [verify, sizes, dif_pos]
    rw [verifyLoop_success_iff]
    simp only [limitNat, USize.toNat_zero, Nat.zero_le, forall_const, Agree, sizes, true_and]
    constructor
    · intro checked i bound
      have actualBound : i < actual.size := by omega
      simpa only [getElem!_pos expected i bound, getElem!_pos actual i actualBound] using checked i bound
    · intro checked i bound
      have actualBound : i < actual.size := by omega
      simpa only [getElem!_pos expected i bound, getElem!_pos actual i actualBound] using checked i bound
  · simp [verify, Agree, sizes]

end Pgx.Typed.PreparedColumns

namespace Pgx.Typed.PreparedParams

private theorem key_beq_iff (a b : Pgx.TypeKey) : (a == b) = true ↔ a = b := by
  cases a with
  | mk as an ak =>
    cases b with
    | mk bs bn bk => cases ak <;> cases bk <;>
        simp [BEq.beq, Pgx.instBEqTypeKey.beq, Pgx.instBEqTypeKind.beq, Pgx.TypeKind.ctorIdx]

def Matches (expected : ParamSpec) (resolved : ResolvedType) (actual : UInt32) : Prop :=
  resolved.expected.key = expected.ty.key ∧ actual = resolved.oid

theorem verifyOne_success_iff (expected : ParamSpec) (resolved : ResolvedType)
    (actual : UInt32) (index : Nat) :
    verifyOne expected resolved actual index = .ok () ↔ Matches expected resolved actual := by
  by_cases hkey : resolved.expected.key = expected.ty.key
  · by_cases hoid : actual = resolved.oid <;>
      simp [verifyOne, Matches, key_beq_iff, hkey, hoid, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [verifyOne, Matches, key_beq_iff, hkey, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem verifyLoop_success_iff (expected : Array ParamSpec) (resolved : Array ResolvedType)
    (actual : Array UInt32) (resolvedSize : resolved.size = expected.size)
    (actualSize : actual.size = expected.size) (index : Nat) :
    verifyLoop expected resolved actual resolvedSize actualSize index = .ok () ↔
      ∀ i, index ≤ i → i < expected.size → Matches expected[i]! resolved[i]! actual[i]! := by
  rw [verifyLoop]
  split
  next bound =>
    have hr : index < resolved.size := by omega
    have ha : index < actual.size := by omega
    cases hc : verifyOne expected[index] resolved[index] actual[index] index with
    | error error =>
      simp only [hc, bind, Except.bind, reduceCtorEq, false_iff]
      intro all
      have point := all index (by omega) bound
      simp only [getElem!_pos expected index bound, getElem!_pos resolved index hr,
        getElem!_pos actual index ha] at point
      have ok := (verifyOne_success_iff _ _ _ index).mpr point
      rw [hc] at ok
      contradiction
    | ok value =>
      cases value
      simp only [hc, bind, Except.bind]
      rw [verifyLoop_success_iff]
      have point := (verifyOne_success_iff _ _ _ index).mp hc
      constructor
      · intro rest i lo hi
        by_cases heq : i = index
        · subst i
          simpa only [getElem!_pos expected index bound, getElem!_pos resolved index hr,
            getElem!_pos actual index ha] using point
        · exact rest i (by omega) hi
      · intro all i lo hi
        exact all i (by omega) hi
  next bound =>
    simp only [pure, Except.pure, true_iff]
    intro i lo hi
    omega
termination_by expected.size - index

def Agree (expected : Array ParamSpec) (resolved : Array ResolvedType)
    (actual : Array UInt32) : Prop :=
  resolved.size = expected.size ∧ actual.size = expected.size ∧
    ∀ i, i < expected.size → Matches expected[i]! resolved[i]! actual[i]!

theorem verify_success_iff (expected : Array ParamSpec) (resolved : Array ResolvedType)
    (actual : Array UInt32) :
    verify expected resolved actual = .ok () ↔ Agree expected resolved actual := by
  by_cases hr : resolved.size = expected.size
  · by_cases ha : actual.size = expected.size
    · simp only [verify, hr, ha, dif_pos, verifyLoop_success_iff, Nat.zero_le, forall_const,
        Agree, true_and]
    · simp [verify, Agree, hr, ha, throw]
  · simp [verify, Agree, hr, throw]

end Pgx.Typed.PreparedParams

namespace Pgx.Typed

private theorem list_mapM_success {α β ε : Type} [Inhabited α] [Inhabited β]
    (f : α → Except ε β) (xs : List α) (ys : List β) (accepted : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ i, i < xs.length → f xs[i]! = .ok ys[i]! := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at accepted
    subst ys
    simp
  | cons a rest ih =>
    simp only [List.mapM_cons, bind, Except.bind] at accepted
    cases ha : f a with
    | error error => simp [ha] at accepted
    | ok value =>
      cases hr : rest.mapM f with
      | error error => simp [ha, hr] at accepted
      | ok values =>
        simp only [ha, hr, pure, Except.pure, Except.ok.injEq] at accepted
        subst ys
        have tail := ih values hr
        refine ⟨by simp [tail.1], ?_⟩
        intro i hi
        cases i with
        | zero => simpa using ha
        | succ i => simpa using tail.2 i (by simpa using hi)

private theorem array_mapM_success {α β ε : Type} [Inhabited α] [Inhabited β]
    (f : α → Except ε β) (xs : Array α) (ys : Array β) (accepted : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ i, i < xs.size → f xs[i]! = .ok ys[i]! := by
  have mapped : Array.toList <$> xs.mapM f = (Except.ok ys.toList : Except ε _) := by
    rw [accepted]
    rfl
  have source : xs.toList.mapM f = .ok ys.toList := by
    simpa only [Array.toList_mapM] using mapped
  have all := list_mapM_success f xs.toList ys.toList source
  refine ⟨by simpa using all.1, ?_⟩
  intro i hi
  have sizes : ys.size = xs.size := by simpa using all.1
  have hys : i < ys.size := by omega
  have point := all.2 i (by simpa using hi)
  simpa [getElem!_pos, hi, hys] using point

theorem PreparedResults.resolve_success (catalog : ResolvedCatalog db)
    (columns : Array ColumnSpec) (formats : Array UInt16) (result : Array PreparedResults.Resolution)
    (accepted : PreparedResults.resolve catalog columns formats = .ok result) :
    result.size = columns.size ∧ ∀ i, i < columns.size →
      PreparedResults.resolveOne catalog columns[i]! formats[i]! = .ok result[i]! := by
  have all := array_mapM_success (fun i => PreparedResults.resolveOne catalog columns[i]! formats[i]!)
    (Array.range columns.size) result accepted
  refine ⟨by simpa using all.1, ?_⟩
  intro i hi
  have point := all.2 i (by simpa using hi)
  simpa [getElem!_pos, hi] using point

theorem PreparedResults.resolveOne_success (catalog : ResolvedCatalog db) (column : ColumnSpec)
    (format : UInt16) (result : PreparedResults.Resolution)
    (accepted : PreparedResults.resolveOne catalog column format = .ok result) :
    catalog.resolveType column.ty.key = .ok result.resolved ∧
      column.origin.mapM (PreparedResults.resolveOrigin catalog column.name) = .ok result.column.origin ∧
      result.column.name = column.name ∧ result.column.typeOid = result.resolved.oid ∧
      result.column.typeMod = column.ty.typmod.getD (-1) ∧ result.column.format = format := by
  simp only [PreparedResults.resolveOne, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at accepted
  repeat first | contradiction | split at accepted
  all_goals try simp only [Except.ok.injEq] at accepted
  all_goals try subst result
  all_goals simp_all

theorem PreparedResults.expandFormats_success (count : Nat) (formats expanded : Array UInt16)
    (accepted : PreparedResults.expandFormats count formats = .ok expanded) :
    (formats.size = 0 ∨ formats.size = 1 ∨ formats.size = count) ∧
      (∀ format ∈ formats, format = 0 ∨ format = 1) ∧
      expanded.size = count ∧
      ∀ i, i < count → expanded[i]! =
        (if formats.isEmpty then (0 : UInt16) else if formats.size = 1 then formats[0]! else formats[i]!) := by
  simp only [PreparedResults.expandFormats, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at accepted
  split at accepted
  · rename_i shape
    cases found : formats.find? (fun format => !(format == 0 || format == 1)) with
    | some format => simp only [found] at accepted; contradiction
    | none =>
      have valid : ∀ format ∈ formats, format = 0 ∨ format = 1 := by
        have all := Array.find?_eq_none.mp found
        intro format hf
        have point := all format hf
        by_cases zero : format = 0
        · exact Or.inl zero
        · exact Or.inr (by simpa [zero] using point)
      simp only [found] at accepted
      split at accepted
      · rename_i empty
        simp only [Except.ok.injEq] at accepted
        subst expanded
        refine ⟨?_, valid, by simp, ?_⟩
        · simpa only [Array.isEmpty, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] using shape
        · intro i hi
          simp [empty, getElem!_pos, hi]
      · rename_i nonempty
        split at accepted
        · rename_i singleton
          have singleton' : formats.size = 1 := by simpa using singleton
          simp only [Except.ok.injEq] at accepted
          subst expanded
          refine ⟨?_, valid, by simp, ?_⟩
          · simpa only [Array.isEmpty, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] using shape
          · intro i hi
            simp [nonempty, singleton', getElem!_pos, hi]
        · rename_i multiple
          simp only [Except.ok.injEq] at accepted
          subst expanded
          have shape' : formats.size = 0 ∨ formats.size = 1 ∨ formats.size = count := by
            simpa only [Array.isEmpty, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] using shape
          have size : formats.size = count := by
            have : formats.size ≠ 0 := by simpa only [Array.isEmpty, beq_iff_eq, decide_eq_true_eq] using nonempty
            have : formats.size ≠ 1 := by simpa using multiple
            omega
          have multiple' : formats.size ≠ 1 := by simpa using multiple
          exact ⟨shape', valid, size, fun i _ => by simp [nonempty, multiple']⟩
  · contradiction

theorem verifyPreparedResultColumns_success_iff (plan : PreparedQueryPlan db)
    (actual : Array Pg.Protocol.ColumnDesc) (representable : plan.columns.size < USize.size) :
    verifyPreparedResultColumns plan actual = .ok () ↔ PreparedColumns.Agree plan.columns actual true :=
  PreparedColumns.verify_success_iff plan.columns actual true representable

def PreparedResults.Matches (catalog : ResolvedCatalog db) (column : ColumnSpec)
    (format : UInt16) (resolved : ResolvedType) (prepared : PreparedColumnPlan) : Prop :=
  catalog.resolveType column.ty.key = .ok resolved ∧
    column.origin.mapM (PreparedResults.resolveOrigin catalog column.name) = .ok prepared.origin ∧
    prepared.name = column.name ∧ prepared.typeOid = resolved.oid ∧
    prepared.typeMod = column.ty.typmod.getD (-1) ∧ prepared.format = format

theorem createPreparedQueryPlan_checked
    (catalog : ResolvedCatalog db) (cacheKey contractHash : String)
    (params : Array ParamSpec) (resolvedParams : Array ResolvedType)
    (columns : Array ColumnSpec) (resultFormats : Array UInt16)
    (statement : Pg.Statement) (plan : PreparedQueryPlan db)
    (representable : plan.columns.size < USize.size)
    (accepted : createPreparedQueryPlan catalog cacheKey contractHash params resolvedParams
      columns resultFormats statement = .ok plan) :
    plan.statement = statement ∧ PreparedParams.Agree params plan.params statement.paramTypes ∧
      PreparedColumns.Agree plan.columns statement.columns false ∧
      plan.results.size = columns.size ∧ plan.columns.size = columns.size ∧
      ∃ formats, PreparedResults.expandFormats columns.size resultFormats = .ok formats ∧
        ∀ i, i < columns.size → PreparedResults.Matches catalog columns[i]! formats[i]!
          plan.results[i]! plan.columns[i]! := by
  rcases createPreparedQueryPlan_postcondition catalog cacheKey contractHash params resolvedParams
    columns resultFormats statement plan accepted with
    ⟨_, _, retained, sameParams, _, _, paramsOk, columnsOk,
      formats, resolutions, formatsOk, resolutionsOk, resultMap, columnMap⟩
  have paramAgreement := (PreparedParams.verify_success_iff params resolvedParams statement.paramTypes).mp paramsOk
  have columnAgreement := (PreparedColumns.verify_success_iff plan.columns statement.columns false
    representable).mp columnsOk
  have resolutionsMatch := PreparedResults.resolve_success catalog columns formats resolutions resolutionsOk
  refine ⟨retained, by simpa only [sameParams] using paramAgreement, columnAgreement,
    by simp only [resultMap, Array.size_map, resolutionsMatch.1],
    by simp only [columnMap, Array.size_map, resolutionsMatch.1], formats, formatsOk, ?_⟩
  intro i hi
  have bound : i < resolutions.size := by omega
  have leaf := PreparedResults.resolveOne_success catalog columns[i]! formats[i]! resolutions[i]!
    (resolutionsMatch.2 i hi)
  simpa only [PreparedResults.Matches, resultMap, columnMap, getElem!_pos, Array.size_map,
    bound, Array.getElem_map] using leaf

end Pgx.Typed
