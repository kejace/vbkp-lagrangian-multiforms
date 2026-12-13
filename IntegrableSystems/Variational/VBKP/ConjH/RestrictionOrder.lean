module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionEntries
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The saved R minor's concrete row and column order

Columns are face-major, followed by degrees zero, one and two, followed by
`combinations_with_replacement` on the eight increasing local decimal masks.
Rows are the saved `restriction.row_keys` from the pinned packed JSON. Only
these keys are transcribed; no entries or inverse certificates are supplied.

The equivalence has an executable inverse: sort the local multiset and rank
its zero, one or two entries by the triangular-number formula. The small
finite check has only 45 cases, with no comparisons between ambient rows.
The list and exponent key APIs agree and base four has no carries through
degree three. In particular the keys can be used for later sparse lookup.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.RestrictionOrder

/-- An ordinary exponent counts every occurrence of a slot in a list. -/
def listExponent {n : ℕ} (xs : List (Fin n)) : Fin n →₀ ℕ :=
  (xs : Multiset (Fin n)).toFinsupp

@[simp] theorem listExponent_nil {n : ℕ} :
    listExponent ([] : List (Fin n)) = 0 := by simp [listExponent]

@[simp] theorem listExponent_cons {n : ℕ} (v : Fin n) (xs : List (Fin n)) :
    listExponent (v :: xs) = Finsupp.single v 1 + listExponent xs := by
  change Multiset.toFinsupp ({v} + (xs : Multiset (Fin n))) = _
  rw [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
  rfl

/-- List length is total degree, including repeated variables. -/
@[simp] theorem listExponent_degree {n : ℕ} (xs : List (Fin n)) :
    (listExponent xs).degree = xs.length := by
  exact Multiset.toFinsupp_sum_eq (xs : Multiset (Fin n))

/-- The entry at a vertex is its multiplicity in the slot list. -/
@[simp] theorem listExponent_apply {n : ℕ} (xs : List (Fin n)) (v : Fin n) :
    listExponent xs v = xs.count v := by
  simp [listExponent]

/-- Positional exponent key, with the vertex zero digit least significant. -/
def exponentKey {n : ℕ} (e : Fin n →₀ ℕ) : ℕ :=
  ∑ v : Fin n, e v * 4 ^ v.val

/-- A small natural key: sum one positional weight per occurrence. -/
def listKey {n : ℕ} (xs : List (Fin n)) : ℕ :=
  (xs.map fun v ↦ 4 ^ v.val).sum

@[simp] theorem exponentKey_zero {n : ℕ} :
    exponentKey (0 : Fin n →₀ ℕ) = 0 := by simp [exponentKey]

@[simp] theorem exponentKey_add {n : ℕ} (e f : Fin n →₀ ℕ) :
    exponentKey (e + f) = exponentKey e + exponentKey f := by
  simp [exponentKey, add_mul, Finset.sum_add_distrib]

@[simp] theorem exponentKey_single {n : ℕ} (v : Fin n) (k : ℕ) :
    exponentKey (Finsupp.single v k) = k * 4 ^ v.val := by
  simp [exponentKey, Finsupp.single_apply]

/-- The list API and the exponent API compute the same key. -/
@[simp] theorem exponentKey_listExponent {n : ℕ} (xs : List (Fin n)) :
    exponentKey (listExponent xs) = listKey xs := by
  induction xs with
  | nil => simp [listKey]
  | cons v xs ih => simp [listKey, ih]

/-- The key is the usual base-four numeral with a fixed number of digits. -/
theorem exponentKey_eq_ofDigits {n : ℕ} (e : Fin n →₀ ℕ) :
    exponentKey e = Nat.ofDigits 4 (List.ofFn fun v : Fin n ↦ e v) := by
  simp only [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.get_ofFn,
    List.length_ofFn, Fin.val_cast, List.sum_ofFn, exponentKey]
  rfl

/-- Base-four digits determine an exponent whenever each digit is below four. -/
theorem exponentKey_injective_of_digits {n : ℕ} {e f : Fin n →₀ ℕ}
    (he : ∀ v, e v < 4) (hf : ∀ v, f v < 4)
    (h : exponentKey e = exponentKey f) : e = f := by
  apply Finsupp.ext
  have hl : List.ofFn (fun v : Fin n ↦ e v) = List.ofFn (fun v : Fin n ↦ f v) := by
    apply Nat.ofDigits_inj_of_len_eq (b := 4) (by decide) (by simp)
    · exact List.forall_mem_ofFn_iff.mpr he
    · exact List.forall_mem_ofFn_iff.mpr hf
    · simpa only [← exponentKey_eq_ofDigits] using h
  exact congrFun (List.ofFn_inj.mp hl)

/-- Total degree at most three prevents carries in every positional digit. -/
theorem exponentKey_injective {n : ℕ} {e f : Fin n →₀ ℕ}
    (he : e.degree ≤ 3) (hf : f.degree ≤ 3)
    (h : exponentKey e = exponentKey f) : e = f := by
  apply exponentKey_injective_of_digits (h := h)
  · intro v; have := Finsupp.le_degree v e; omega
  · intro v; have := Finsupp.le_degree v f; omega

/-- Low-degree exponents fit in exactly `n` base-four lanes. -/
theorem exponentKey_lt {n : ℕ} (e : Fin n →₀ ℕ) (he : e.degree ≤ 3) :
    exponentKey e < 4 ^ n := by
  rw [exponentKey_eq_ofDigits]
  have hd (v : Fin n) : e v < 4 := by
    have := Finsupp.le_degree v e
    omega
  have h := Nat.ofDigits_lt_base_pow_length (b := 4)
    (l := List.ofFn fun v : Fin n ↦ e v) (by decide)
    (List.forall_mem_ofFn_iff.mpr hd)
  simpa only [List.length_ofFn] using h

/-- A list of at most three vertices has a carry-free bounded key. -/
theorem listKey_lt {n : ℕ} (xs : List (Fin n)) (hx : xs.length ≤ 3) :
    listKey xs < 4 ^ n := by
  rw [← exponentKey_listExponent]
  exact exponentKey_lt _ (by simpa using hx)

/-- Equality of low-degree list keys means equality of ordinary exponents. -/
theorem listKey_eq_iff {n : ℕ} (xs ys : List (Fin n))
    (hx : xs.length ≤ 3) (hy : ys.length ≤ 3) :
    listKey xs = listKey ys ↔ listExponent xs = listExponent ys := by
  rw [← exponentKey_listExponent, ← exponentKey_listExponent]
  exact ⟨exponentKey_injective (by simpa using hx) (by simpa using hy),
    congrArg exponentKey⟩

-- BEGIN GENERATED LOCAL
/-- Increasing local slots, degree first, then lexicographic order. -/
def localData : Fin 45 → {xs : List (Fin 8) // xs.length < 3} :=
  ![⟨[], by decide⟩,
    ⟨[0], by decide⟩,
    ⟨[1], by decide⟩,
    ⟨[2], by decide⟩,
    ⟨[3], by decide⟩,
    ⟨[4], by decide⟩,
    ⟨[5], by decide⟩,
    ⟨[6], by decide⟩,
    ⟨[7], by decide⟩,
    ⟨[0, 0], by decide⟩,
    ⟨[0, 1], by decide⟩,
    ⟨[0, 2], by decide⟩,
    ⟨[0, 3], by decide⟩,
    ⟨[0, 4], by decide⟩,
    ⟨[0, 5], by decide⟩,
    ⟨[0, 6], by decide⟩,
    ⟨[0, 7], by decide⟩,
    ⟨[1, 1], by decide⟩,
    ⟨[1, 2], by decide⟩,
    ⟨[1, 3], by decide⟩,
    ⟨[1, 4], by decide⟩,
    ⟨[1, 5], by decide⟩,
    ⟨[1, 6], by decide⟩,
    ⟨[1, 7], by decide⟩,
    ⟨[2, 2], by decide⟩,
    ⟨[2, 3], by decide⟩,
    ⟨[2, 4], by decide⟩,
    ⟨[2, 5], by decide⟩,
    ⟨[2, 6], by decide⟩,
    ⟨[2, 7], by decide⟩,
    ⟨[3, 3], by decide⟩,
    ⟨[3, 4], by decide⟩,
    ⟨[3, 5], by decide⟩,
    ⟨[3, 6], by decide⟩,
    ⟨[3, 7], by decide⟩,
    ⟨[4, 4], by decide⟩,
    ⟨[4, 5], by decide⟩,
    ⟨[4, 6], by decide⟩,
    ⟨[4, 7], by decide⟩,
    ⟨[5, 5], by decide⟩,
    ⟨[5, 6], by decide⟩,
    ⟨[5, 7], by decide⟩,
    ⟨[6, 6], by decide⟩,
    ⟨[6, 7], by decide⟩,
    ⟨[7, 7], by decide⟩]
-- END GENERATED LOCAL

/-- The explicit local slot list in extractor order. -/
def localSlots (i : Fin 45) : List (Fin 8) := (localData i).val

/-- Convert a local slot list to the symmetric-tuple column representation. -/
def localColumn (i : Fin 45) : RestrictionEntries.MultiplierIndex :=
  ⟨⟨(localSlots i).length, (localData i).property⟩,
    ⟨(localSlots i : Multiset (Fin 8)), by simp⟩⟩

/-- Rank a sorted tuple. Outside lengths zero through two the value is unused. -/
def tupleRank (xs : List (Fin 8)) : ℕ :=
  match xs with
  | [a] => 1 + a.val
  | [a, b] => 9 + a.val * (17 - a.val) / 2 + b.val - a.val
  | _ => 0

/-- An executable total inverse candidate, bounded independently of its input. -/
def localInverse (c : RestrictionEntries.MultiplierIndex) : Fin 45 :=
  ⟨tupleRank ((c.2 : Multiset (Fin 8)).sort (· ≤ ·)) % 45, Nat.mod_lt _ (by decide)⟩

/-- Only 45 individual forward/inverse evaluations are needed. -/
theorem localInverse_leftInverse : Function.LeftInverse localInverse localColumn := by
  intro i
  apply Fin.ext
  change tupleRank ((localSlots i : Multiset (Fin 8)).sort (· ≤ ·)) % 45 = i.val
  rw [Multiset.coe_sort]
  fin_cases i <;> norm_num [localSlots, localData, tupleRank]

/-- Explicit local order, with surjectivity supplied by its cardinality. -/
def localOrder : Fin 45 ≃ RestrictionEntries.MultiplierIndex :=
  Equiv.ofLeftInverseOfCardLE
    (by rw [RestrictionEntries.card_multiplierIndex, Fintype.card_fin])
    localColumn localInverse localInverse_leftInverse

/-- The saved 360-column order: face, degree, lexicographic slot tuple. -/
def order : Fin 360 ≃ RestrictionEntries.Column :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin 8)) localOrder)

/-- Face number is the quotient by the 45 columns per face. -/
@[simp] theorem order_face (i : Fin 360) :
    (order i).1.val = i.val / 45 := rfl

/-- The multiplier index within a face is the remainder modulo 45. -/
theorem order_local (i : Fin 360) :
    (order i).2 = localColumn ⟨i.val % 45, Nat.mod_lt _ (by decide)⟩ := rfl

/-- The ordinary local exponent is exactly the explicit local slot-list count. -/
theorem order_exponent (i : Fin 360) :
    RestrictionEntries.exponent (order i).2 =
      listExponent (localSlots ⟨i.val % 45, Nat.mod_lt _ (by decide)⟩) := rfl

/-- Explicit ambient slots use the committed increasing decimal-mask face map. -/
def columnSlots (i : Fin 360) : List (Fin 16) :=
  (localSlots ⟨i.val % 45, Nat.mod_lt _ (by decide)⟩).map
    (MaskCharts.faceMask (order i).1)

/-- Mapping a slot list maps its ordinary exponent vector. -/
theorem listExponent_map {m n : ℕ} (xs : List (Fin m)) (f : Fin m → Fin n) :
    listExponent (xs.map f) = (listExponent xs).mapDomain f := by
  apply Multiset.toFinsupp.symm.injective
  change Finsupp.toMultiset ((↑(xs.map f) : Multiset (Fin n)).toFinsupp) =
    Finsupp.toMultiset ((↑xs : Multiset (Fin m)).toFinsupp.mapDomain f)
  rw [Multiset.toFinsupp_toMultiset, ← Finsupp.toMultiset_map,
    Multiset.toFinsupp_toMultiset]
  rfl

/-- The column exponent, embedded in 16 variables, matches the ambient slot list. -/
theorem order_ambient_exponent (i : Fin 360) :
    (RestrictionEntries.exponent (order i).2).mapDomain
      (MaskCharts.faceMask (order i).1) = listExponent (columnSlots i) := by
  rw [columnSlots, listExponent_map, order_exponent]

-- BEGIN GENERATED ROWS
set_option maxRecDepth 2048 in
/-- The 360 selected ambient monomials saved by the extraction. -/
def rowData : Fin 360 → {xs : List (Fin 16) // xs.length ≤ 3} :=
  ![⟨[0], by decide⟩,
    ⟨[1], by decide⟩,
    ⟨[2], by decide⟩,
    ⟨[4], by decide⟩,
    ⟨[8], by decide⟩,
    ⟨[0, 0], by decide⟩,
    ⟨[0, 1], by decide⟩,
    ⟨[0, 2], by decide⟩,
    ⟨[0, 3], by decide⟩,
    ⟨[0, 4], by decide⟩,
    ⟨[0, 5], by decide⟩,
    ⟨[0, 6], by decide⟩,
    ⟨[0, 7], by decide⟩,
    ⟨[0, 8], by decide⟩,
    ⟨[0, 9], by decide⟩,
    ⟨[0, 10], by decide⟩,
    ⟨[0, 11], by decide⟩,
    ⟨[0, 12], by decide⟩,
    ⟨[0, 13], by decide⟩,
    ⟨[0, 14], by decide⟩,
    ⟨[1, 1], by decide⟩,
    ⟨[1, 2], by decide⟩,
    ⟨[1, 3], by decide⟩,
    ⟨[1, 4], by decide⟩,
    ⟨[1, 5], by decide⟩,
    ⟨[1, 6], by decide⟩,
    ⟨[1, 7], by decide⟩,
    ⟨[1, 8], by decide⟩,
    ⟨[1, 9], by decide⟩,
    ⟨[1, 10], by decide⟩,
    ⟨[1, 11], by decide⟩,
    ⟨[1, 12], by decide⟩,
    ⟨[1, 13], by decide⟩,
    ⟨[1, 15], by decide⟩,
    ⟨[2, 2], by decide⟩,
    ⟨[2, 3], by decide⟩,
    ⟨[2, 4], by decide⟩,
    ⟨[2, 5], by decide⟩,
    ⟨[2, 6], by decide⟩,
    ⟨[2, 7], by decide⟩,
    ⟨[2, 8], by decide⟩,
    ⟨[2, 9], by decide⟩,
    ⟨[2, 10], by decide⟩,
    ⟨[2, 11], by decide⟩,
    ⟨[2, 12], by decide⟩,
    ⟨[2, 14], by decide⟩,
    ⟨[2, 15], by decide⟩,
    ⟨[3, 4], by decide⟩,
    ⟨[4, 4], by decide⟩,
    ⟨[4, 5], by decide⟩,
    ⟨[4, 6], by decide⟩,
    ⟨[4, 7], by decide⟩,
    ⟨[4, 8], by decide⟩,
    ⟨[4, 9], by decide⟩,
    ⟨[4, 10], by decide⟩,
    ⟨[4, 12], by decide⟩,
    ⟨[4, 13], by decide⟩,
    ⟨[4, 14], by decide⟩,
    ⟨[4, 15], by decide⟩,
    ⟨[8, 8], by decide⟩,
    ⟨[8, 9], by decide⟩,
    ⟨[8, 10], by decide⟩,
    ⟨[8, 11], by decide⟩,
    ⟨[8, 12], by decide⟩,
    ⟨[8, 13], by decide⟩,
    ⟨[8, 14], by decide⟩,
    ⟨[8, 15], by decide⟩,
    ⟨[0, 0, 0], by decide⟩,
    ⟨[0, 0, 1], by decide⟩,
    ⟨[0, 0, 2], by decide⟩,
    ⟨[0, 0, 3], by decide⟩,
    ⟨[0, 0, 4], by decide⟩,
    ⟨[0, 0, 5], by decide⟩,
    ⟨[0, 0, 6], by decide⟩,
    ⟨[0, 0, 7], by decide⟩,
    ⟨[0, 0, 8], by decide⟩,
    ⟨[0, 0, 9], by decide⟩,
    ⟨[0, 0, 10], by decide⟩,
    ⟨[0, 0, 11], by decide⟩,
    ⟨[0, 0, 12], by decide⟩,
    ⟨[0, 0, 13], by decide⟩,
    ⟨[0, 0, 14], by decide⟩,
    ⟨[0, 1, 1], by decide⟩,
    ⟨[0, 1, 2], by decide⟩,
    ⟨[0, 1, 3], by decide⟩,
    ⟨[0, 1, 4], by decide⟩,
    ⟨[0, 1, 5], by decide⟩,
    ⟨[0, 1, 6], by decide⟩,
    ⟨[0, 1, 7], by decide⟩,
    ⟨[0, 1, 8], by decide⟩,
    ⟨[0, 1, 9], by decide⟩,
    ⟨[0, 1, 10], by decide⟩,
    ⟨[0, 1, 11], by decide⟩,
    ⟨[0, 1, 12], by decide⟩,
    ⟨[0, 1, 13], by decide⟩,
    ⟨[0, 2, 2], by decide⟩,
    ⟨[0, 2, 3], by decide⟩,
    ⟨[0, 2, 4], by decide⟩,
    ⟨[0, 2, 5], by decide⟩,
    ⟨[0, 2, 6], by decide⟩,
    ⟨[0, 2, 7], by decide⟩,
    ⟨[0, 2, 8], by decide⟩,
    ⟨[0, 2, 9], by decide⟩,
    ⟨[0, 2, 10], by decide⟩,
    ⟨[0, 2, 11], by decide⟩,
    ⟨[0, 2, 12], by decide⟩,
    ⟨[0, 2, 14], by decide⟩,
    ⟨[0, 3, 3], by decide⟩,
    ⟨[0, 3, 4], by decide⟩,
    ⟨[0, 3, 5], by decide⟩,
    ⟨[0, 3, 6], by decide⟩,
    ⟨[0, 3, 7], by decide⟩,
    ⟨[0, 3, 8], by decide⟩,
    ⟨[0, 3, 9], by decide⟩,
    ⟨[0, 3, 10], by decide⟩,
    ⟨[0, 3, 11], by decide⟩,
    ⟨[0, 4, 4], by decide⟩,
    ⟨[0, 4, 5], by decide⟩,
    ⟨[0, 4, 6], by decide⟩,
    ⟨[0, 4, 7], by decide⟩,
    ⟨[0, 4, 8], by decide⟩,
    ⟨[0, 4, 9], by decide⟩,
    ⟨[0, 4, 10], by decide⟩,
    ⟨[0, 4, 12], by decide⟩,
    ⟨[0, 4, 13], by decide⟩,
    ⟨[0, 4, 14], by decide⟩,
    ⟨[0, 5, 5], by decide⟩,
    ⟨[0, 5, 6], by decide⟩,
    ⟨[0, 5, 7], by decide⟩,
    ⟨[0, 5, 8], by decide⟩,
    ⟨[0, 5, 9], by decide⟩,
    ⟨[0, 5, 12], by decide⟩,
    ⟨[0, 5, 13], by decide⟩,
    ⟨[0, 6, 6], by decide⟩,
    ⟨[0, 6, 7], by decide⟩,
    ⟨[0, 6, 8], by decide⟩,
    ⟨[0, 6, 10], by decide⟩,
    ⟨[0, 6, 12], by decide⟩,
    ⟨[0, 6, 14], by decide⟩,
    ⟨[0, 7, 7], by decide⟩,
    ⟨[0, 8, 8], by decide⟩,
    ⟨[0, 8, 9], by decide⟩,
    ⟨[0, 8, 10], by decide⟩,
    ⟨[0, 8, 11], by decide⟩,
    ⟨[0, 8, 12], by decide⟩,
    ⟨[0, 8, 13], by decide⟩,
    ⟨[0, 8, 14], by decide⟩,
    ⟨[0, 9, 9], by decide⟩,
    ⟨[0, 9, 10], by decide⟩,
    ⟨[0, 9, 11], by decide⟩,
    ⟨[0, 9, 12], by decide⟩,
    ⟨[0, 9, 13], by decide⟩,
    ⟨[0, 10, 10], by decide⟩,
    ⟨[0, 10, 11], by decide⟩,
    ⟨[0, 10, 12], by decide⟩,
    ⟨[0, 10, 14], by decide⟩,
    ⟨[0, 11, 11], by decide⟩,
    ⟨[0, 12, 12], by decide⟩,
    ⟨[0, 12, 13], by decide⟩,
    ⟨[0, 12, 14], by decide⟩,
    ⟨[0, 13, 13], by decide⟩,
    ⟨[0, 14, 14], by decide⟩,
    ⟨[1, 1, 1], by decide⟩,
    ⟨[1, 1, 2], by decide⟩,
    ⟨[1, 1, 3], by decide⟩,
    ⟨[1, 1, 4], by decide⟩,
    ⟨[1, 1, 5], by decide⟩,
    ⟨[1, 1, 6], by decide⟩,
    ⟨[1, 1, 7], by decide⟩,
    ⟨[1, 1, 8], by decide⟩,
    ⟨[1, 1, 9], by decide⟩,
    ⟨[1, 1, 10], by decide⟩,
    ⟨[1, 1, 11], by decide⟩,
    ⟨[1, 1, 12], by decide⟩,
    ⟨[1, 1, 13], by decide⟩,
    ⟨[1, 1, 15], by decide⟩,
    ⟨[1, 2, 2], by decide⟩,
    ⟨[1, 2, 3], by decide⟩,
    ⟨[1, 2, 4], by decide⟩,
    ⟨[1, 2, 5], by decide⟩,
    ⟨[1, 2, 6], by decide⟩,
    ⟨[1, 2, 7], by decide⟩,
    ⟨[1, 2, 8], by decide⟩,
    ⟨[1, 2, 9], by decide⟩,
    ⟨[1, 2, 10], by decide⟩,
    ⟨[1, 2, 11], by decide⟩,
    ⟨[1, 3, 3], by decide⟩,
    ⟨[1, 3, 4], by decide⟩,
    ⟨[1, 3, 5], by decide⟩,
    ⟨[1, 3, 6], by decide⟩,
    ⟨[1, 3, 7], by decide⟩,
    ⟨[1, 3, 8], by decide⟩,
    ⟨[1, 3, 9], by decide⟩,
    ⟨[1, 3, 10], by decide⟩,
    ⟨[1, 3, 11], by decide⟩,
    ⟨[1, 3, 13], by decide⟩,
    ⟨[1, 3, 15], by decide⟩,
    ⟨[1, 4, 4], by decide⟩,
    ⟨[1, 4, 5], by decide⟩,
    ⟨[1, 4, 6], by decide⟩,
    ⟨[1, 4, 7], by decide⟩,
    ⟨[1, 4, 8], by decide⟩,
    ⟨[1, 4, 9], by decide⟩,
    ⟨[1, 4, 12], by decide⟩,
    ⟨[1, 4, 13], by decide⟩,
    ⟨[1, 5, 5], by decide⟩,
    ⟨[1, 5, 6], by decide⟩,
    ⟨[1, 5, 7], by decide⟩,
    ⟨[1, 5, 8], by decide⟩,
    ⟨[1, 5, 9], by decide⟩,
    ⟨[1, 5, 11], by decide⟩,
    ⟨[1, 5, 12], by decide⟩,
    ⟨[1, 5, 13], by decide⟩,
    ⟨[1, 5, 15], by decide⟩,
    ⟨[1, 6, 6], by decide⟩,
    ⟨[1, 6, 7], by decide⟩,
    ⟨[1, 7, 7], by decide⟩,
    ⟨[1, 7, 9], by decide⟩,
    ⟨[1, 7, 11], by decide⟩,
    ⟨[1, 7, 13], by decide⟩,
    ⟨[1, 7, 15], by decide⟩,
    ⟨[1, 8, 8], by decide⟩,
    ⟨[1, 8, 9], by decide⟩,
    ⟨[1, 8, 10], by decide⟩,
    ⟨[1, 8, 11], by decide⟩,
    ⟨[1, 8, 12], by decide⟩,
    ⟨[1, 8, 13], by decide⟩,
    ⟨[1, 9, 9], by decide⟩,
    ⟨[1, 9, 10], by decide⟩,
    ⟨[1, 9, 11], by decide⟩,
    ⟨[1, 9, 12], by decide⟩,
    ⟨[1, 9, 13], by decide⟩,
    ⟨[1, 9, 15], by decide⟩,
    ⟨[1, 10, 10], by decide⟩,
    ⟨[1, 10, 11], by decide⟩,
    ⟨[1, 11, 11], by decide⟩,
    ⟨[1, 11, 13], by decide⟩,
    ⟨[1, 11, 15], by decide⟩,
    ⟨[1, 12, 12], by decide⟩,
    ⟨[1, 13, 13], by decide⟩,
    ⟨[1, 13, 15], by decide⟩,
    ⟨[1, 15, 15], by decide⟩,
    ⟨[2, 2, 2], by decide⟩,
    ⟨[2, 2, 3], by decide⟩,
    ⟨[2, 2, 4], by decide⟩,
    ⟨[2, 2, 5], by decide⟩,
    ⟨[2, 2, 6], by decide⟩,
    ⟨[2, 2, 7], by decide⟩,
    ⟨[2, 2, 8], by decide⟩,
    ⟨[2, 2, 9], by decide⟩,
    ⟨[2, 2, 10], by decide⟩,
    ⟨[2, 2, 11], by decide⟩,
    ⟨[2, 2, 14], by decide⟩,
    ⟨[2, 2, 15], by decide⟩,
    ⟨[2, 3, 3], by decide⟩,
    ⟨[2, 3, 6], by decide⟩,
    ⟨[2, 3, 7], by decide⟩,
    ⟨[2, 3, 10], by decide⟩,
    ⟨[2, 3, 11], by decide⟩,
    ⟨[2, 3, 14], by decide⟩,
    ⟨[2, 3, 15], by decide⟩,
    ⟨[2, 4, 4], by decide⟩,
    ⟨[2, 4, 6], by decide⟩,
    ⟨[2, 5, 5], by decide⟩,
    ⟨[2, 6, 6], by decide⟩,
    ⟨[2, 6, 7], by decide⟩,
    ⟨[2, 6, 10], by decide⟩,
    ⟨[2, 6, 11], by decide⟩,
    ⟨[2, 6, 14], by decide⟩,
    ⟨[2, 6, 15], by decide⟩,
    ⟨[2, 7, 7], by decide⟩,
    ⟨[2, 7, 10], by decide⟩,
    ⟨[2, 7, 11], by decide⟩,
    ⟨[2, 7, 14], by decide⟩,
    ⟨[2, 7, 15], by decide⟩,
    ⟨[2, 8, 8], by decide⟩,
    ⟨[2, 9, 9], by decide⟩,
    ⟨[2, 10, 10], by decide⟩,
    ⟨[2, 10, 11], by decide⟩,
    ⟨[2, 10, 14], by decide⟩,
    ⟨[2, 10, 15], by decide⟩,
    ⟨[2, 11, 11], by decide⟩,
    ⟨[2, 11, 14], by decide⟩,
    ⟨[2, 11, 15], by decide⟩,
    ⟨[2, 14, 14], by decide⟩,
    ⟨[2, 14, 15], by decide⟩,
    ⟨[2, 15, 15], by decide⟩,
    ⟨[3, 3, 4], by decide⟩,
    ⟨[4, 4, 4], by decide⟩,
    ⟨[4, 4, 5], by decide⟩,
    ⟨[4, 4, 6], by decide⟩,
    ⟨[4, 4, 7], by decide⟩,
    ⟨[4, 4, 12], by decide⟩,
    ⟨[4, 4, 13], by decide⟩,
    ⟨[4, 4, 14], by decide⟩,
    ⟨[4, 4, 15], by decide⟩,
    ⟨[4, 5, 5], by decide⟩,
    ⟨[4, 5, 6], by decide⟩,
    ⟨[4, 5, 7], by decide⟩,
    ⟨[4, 5, 12], by decide⟩,
    ⟨[4, 5, 13], by decide⟩,
    ⟨[4, 5, 14], by decide⟩,
    ⟨[4, 5, 15], by decide⟩,
    ⟨[4, 6, 6], by decide⟩,
    ⟨[4, 6, 7], by decide⟩,
    ⟨[4, 6, 12], by decide⟩,
    ⟨[4, 6, 13], by decide⟩,
    ⟨[4, 6, 14], by decide⟩,
    ⟨[4, 6, 15], by decide⟩,
    ⟨[4, 7, 7], by decide⟩,
    ⟨[4, 7, 12], by decide⟩,
    ⟨[4, 7, 13], by decide⟩,
    ⟨[4, 7, 14], by decide⟩,
    ⟨[4, 7, 15], by decide⟩,
    ⟨[4, 12, 12], by decide⟩,
    ⟨[4, 12, 13], by decide⟩,
    ⟨[4, 12, 14], by decide⟩,
    ⟨[4, 12, 15], by decide⟩,
    ⟨[4, 13, 13], by decide⟩,
    ⟨[4, 13, 14], by decide⟩,
    ⟨[4, 13, 15], by decide⟩,
    ⟨[4, 14, 14], by decide⟩,
    ⟨[4, 14, 15], by decide⟩,
    ⟨[4, 15, 15], by decide⟩,
    ⟨[8, 8, 8], by decide⟩,
    ⟨[8, 8, 9], by decide⟩,
    ⟨[8, 8, 10], by decide⟩,
    ⟨[8, 8, 11], by decide⟩,
    ⟨[8, 8, 12], by decide⟩,
    ⟨[8, 8, 13], by decide⟩,
    ⟨[8, 8, 14], by decide⟩,
    ⟨[8, 8, 15], by decide⟩,
    ⟨[8, 9, 9], by decide⟩,
    ⟨[8, 9, 10], by decide⟩,
    ⟨[8, 9, 11], by decide⟩,
    ⟨[8, 9, 12], by decide⟩,
    ⟨[8, 9, 13], by decide⟩,
    ⟨[8, 9, 14], by decide⟩,
    ⟨[8, 9, 15], by decide⟩,
    ⟨[8, 10, 10], by decide⟩,
    ⟨[8, 10, 11], by decide⟩,
    ⟨[8, 10, 12], by decide⟩,
    ⟨[8, 10, 13], by decide⟩,
    ⟨[8, 10, 14], by decide⟩,
    ⟨[8, 10, 15], by decide⟩,
    ⟨[8, 11, 11], by decide⟩,
    ⟨[8, 11, 12], by decide⟩,
    ⟨[8, 11, 13], by decide⟩,
    ⟨[8, 11, 14], by decide⟩,
    ⟨[8, 11, 15], by decide⟩,
    ⟨[8, 12, 12], by decide⟩,
    ⟨[8, 12, 13], by decide⟩,
    ⟨[8, 12, 14], by decide⟩,
    ⟨[8, 12, 15], by decide⟩,
    ⟨[8, 13, 13], by decide⟩,
    ⟨[8, 13, 14], by decide⟩,
    ⟨[8, 13, 15], by decide⟩,
    ⟨[8, 14, 14], by decide⟩,
    ⟨[8, 14, 15], by decide⟩,
    ⟨[8, 15, 15], by decide⟩]
-- END GENERATED ROWS

/-- Selected ambient row slots, including repeated variables. -/
def rowSlots (i : Fin 360) : List (Fin 16) := (rowData i).val

/-- Ordinary exponents of the saved row keys. -/
def rows (i : Fin 360) : Fin 16 →₀ ℕ := listExponent (rowSlots i)

/-- Every selected row has total degree at most three. -/
theorem rows_degree_le_three (i : Fin 360) : (rows i).degree ≤ 3 := by
  rw [rows, listExponent_degree]
  exact (rowData i).property

/-- The row's small natural key, in base four. -/
def rowKey (i : Fin 360) : ℕ := listKey (rowSlots i)

/-- Later sparse lookup can use a natural key instead of exponent equality. -/
theorem rowKey_eq_exponentKey (i : Fin 360) : rowKey i = exponentKey (rows i) :=
  (exponentKey_listExponent (rowSlots i)).symm

/-- Every selected-row key fits within 32 bits. -/
theorem rowKey_lt (i : Fin 360) : rowKey i < 2 ^ 32 := by
  change listKey (rowSlots i) < 4 ^ 16
  exact listKey_lt _ (rowData i).property

/-- Lookup by a selected-row key is ordinary coefficient-index lookup. -/
theorem rowKey_lookup_iff (i : Fin 360) (e : Fin 16 →₀ ℕ) (he : e.degree ≤ 3) :
    rowKey i = exponentKey e ↔ rows i = e := by
  rw [rowKey_eq_exponentKey]
  exact ⟨exponentKey_injective (rows_degree_le_three i) he, congrArg exponentKey⟩

/-- Equality of selected-row keys is exactly equality of selected-row exponents. -/
theorem rowKey_eq_iff (i j : Fin 360) : rowKey i = rowKey j ↔ rows i = rows j := by
  rw [rowKey_eq_exponentKey, rowKey_eq_exponentKey]
  exact ⟨exponentKey_injective (rows_degree_le_three i) (rows_degree_le_three j),
    congrArg exponentKey⟩

end IntegrableSystems.Variational.VBKP.ConjH.RestrictionOrder
