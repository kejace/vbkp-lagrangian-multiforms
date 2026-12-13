module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionOrder

/-!
# Uncombined terms of the restriction matrix

Each column multiplies the eight linear and four quadratic terms of the actual
translated face equation by its ordinary multiplier monomial. Terms above
degree three are discarded. Repeated exponents are deliberately retained:
coefficient extraction sums all occurrences, including cancellations modulo 31.

The executable output contains only base-four exponent keys and residues. Its
link to the integer coefficient matrix is proved from polynomial operations,
without a table of entries, a selected-row lookup, or an inverse certificate.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.RestrictionTerms

open MvPolynomial RestrictionOrder

/-- The twelve nonconstant terms in increasing local decimal-mask coordinates.
The zero constant term follows from the witness equations, rather than being
an additional term to be combined during certificate checking. -/
def equationTerms (f : Fin 8) : List (List (Fin 8) × ℤ) :=
  let a := fun v ↦ RestrictionEntries.pointZ (MaskCharts.faceMask f v)
  [([0], a 7), ([1], -a 6), ([2], a 5), ([3], -a 4),
   ([4], -a 3), ([5], a 2), ([6], -a 1), ([7], a 0),
   ([0, 7], 1), ([1, 6], -1), ([2, 5], 1), ([3, 4], -1)]

/-- Multiply every equation term by the column's ambient multiplier slots.
The append retains all variable occurrences, including repeated variables. -/
def multipliedTerms (j : Fin 360) : List (List (Fin 16) × ℤ) :=
  (equationTerms (order j).1).map fun t ↦
    (t.1.map (MaskCharts.faceMask (order j).1) ++ columnSlots j, t.2)

/-- Strict truncation below degree four before encoding exponent keys. -/
def boundedTerms (j : Fin 360) : List (List (Fin 16) × ℤ) :=
  (multipliedTerms j).filter fun t ↦ t.1.length ≤ 3

/-- A coefficient's canonical residue in the range zero through thirty. -/
def residue (a : ℤ) : ℕ := (a : ZMod 31).val

/-- The executable stream for a column: carry-free exponent key and residue.
This definition performs no row lookup and no combination of equal keys. -/
def terms (j : Fin 360) : List (ℕ × ℕ) :=
  (boundedTerms j).map fun t ↦ (listKey t.1, residue t.2)

/-- Every translated face equation has exactly twelve uncombined terms. -/
@[simp] theorem equationTerms_length (f : Fin 8) : (equationTerms f).length = 12 := rfl

/-- Multiplication does not change the number of candidate terms. -/
@[simp] theorem multipliedTerms_length (j : Fin 360) :
    (multipliedTerms j).length = 12 := by simp [multipliedTerms]

/-- Truncation leaves at most twelve terms per column. -/
theorem terms_length_le (j : Fin 360) : (terms j).length ≤ 12 := by
  simpa only [terms, boundedTerms, List.length_map, multipliedTerms_length] using
    List.length_filter_le (fun t : List (Fin 16) × ℤ ↦ decide (t.1.length ≤ 3))
      (multipliedTerms j)

/-- An encoded coefficient is always a canonical residue. -/
theorem residue_lt (a : ℤ) : residue a < 31 := ZMod.val_lt _

/-- Casting an encoded coefficient recovers the canonical integer cast. -/
@[simp] theorem residue_cast (a : ℤ) : (residue a : ZMod 31) = (a : ZMod 31) :=
  ZMod.natCast_zmod_val _

/-- The retained slot lists have exactly the degree bound needed by base four. -/
theorem boundedTerms_degree (j : Fin 360) (t : List (Fin 16) × ℤ)
    (ht : t ∈ boundedTerms j) : t.1.length ≤ 3 :=
  of_decide_eq_true (List.mem_filter.mp ht).2

/-- All term weights lie in zero through thirty, without any entry-table assumption. -/
theorem term_weight_lt (j : Fin 360) (t : ℕ × ℕ) (ht : t ∈ terms j) : t.2 < 31 := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
  exact residue_lt s.2

/-- Every emitted key fits in sixteen carry-free base-four lanes. -/
theorem term_key_lt (j : Fin 360) (t : ℕ × ℕ) (ht : t ∈ terms j) : t.1 < 2 ^ 32 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact listKey_lt s.1 (boundedTerms_degree j s hs)

/-- Appending variable occurrences adds ordinary monomial exponents. -/
theorem listExponent_append {n : ℕ} (xs ys : List (Fin n)) :
    listExponent (xs ++ ys) = listExponent xs + listExponent ys := by
  induction xs with
  | nil => simp
  | cons v xs ih => simp [ih, add_assoc]

noncomputable section

/-- Interpret an integer term list as a sum of ordinary monomials. -/
def polynomial {n : ℕ} (ts : List (List (Fin n) × ℤ)) : MvPolynomial (Fin n) ℤ :=
  (ts.map fun t ↦ monomial (listExponent t.1) t.2).sum

/-- An occurrence list is the ordinary product of its variables. -/
theorem monomial_list (xs : List (Fin 8)) (a : ℤ) :
    monomial (listExponent xs) a = C a * (xs.map fun v ↦ (X v : MvPolynomial (Fin 8) ℤ)).prod := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    rw [listExponent_cons]
    have h := monomial_mul_monomial (s := Finsupp.single v 1)
      (s' := listExponent xs) (a := (1 : ℤ)) (b := a)
    rw [one_mul] at h
    rw [← h, ← X_pow_eq_monomial, pow_one, ih]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- The integer witness satisfies all eight polynomial equations. -/
theorem pointZ_solution (f : Fin 8) :
    MaskCharts.quadric (fun v ↦ RestrictionEntries.pointZ (MaskCharts.faceMask f v)) = 0 := by
  fin_cases f <;> norm_num [MaskCharts.quadric, RestrictionEntries.pointZ, MaskCharts.faceMask]

/-- The twelve-term list is exactly the translated quadric, including its
proved vanishing constant term. -/
theorem equationTerms_polynomial (f : Fin 8) :
    polynomial (equationTerms f) = RestrictionEntries.quadricZ f := by
  have h := congrArg (C : ℤ →+* MvPolynomial (Fin 8) ℤ) (pointZ_solution f)
  simp only [MaskCharts.quadric, map_sub, map_mul, map_add, map_zero] at h
  simp only [polynomial, equationTerms, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, monomial_list, List.prod_cons,
    List.prod_nil, map_neg, map_one, mul_one, one_mul]
  unfold RestrictionEntries.quadricZ MaskCharts.quadric
  linear_combination -h

/-- Truncating one monomial uses the occurrence-list length, not its support size. -/
theorem truncate_monomial (xs : List (Fin 8)) (a : ℤ) :
    RestrictionEntries.truncate ℤ (monomial (listExponent xs) a) =
      if xs.length ≤ 3 then monomial (listExponent xs) a else 0 := by
  ext d
  rw [RestrictionEntries.truncate_coeff]
  by_cases hd : d = listExponent xs
  · subst d
    simp only [listExponent_degree]
    by_cases hx : xs.length ≤ 3
    · simp [hx, show xs.length < 4 by omega]
    · simp [hx, show ¬xs.length < 4 by omega]
  · by_cases hx : xs.length ≤ 3 <;> simp [hx, coeff_monomial, Ne.symm hd]

/-- Polynomial truncation is additive, so expansion can precede truncation. -/
theorem truncate_add (p q : MvPolynomial (Fin 8) ℤ) :
    RestrictionEntries.truncate ℤ (p + q) =
      RestrictionEntries.truncate ℤ p + RestrictionEntries.truncate ℤ q := by
  ext d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, RestrictionEntries.truncate_coeff]
  split <;> simp

/-- Expand, multiply, truncate, and embed a whole local term list. -/
theorem expand_terms (f : Fin 8) (xs : List (Fin 8))
    (ts : List (List (Fin 8) × ℤ)) :
    rename (MaskCharts.faceMask f)
      (RestrictionEntries.truncate ℤ (polynomial ts * monomial (listExponent xs) 1)) =
    polynomial ((ts.map fun t ↦
      (t.1.map (MaskCharts.faceMask f) ++ xs.map (MaskCharts.faceMask f), t.2)).filter
        fun t ↦ t.1.length ≤ 3) := by
  induction ts with
  | nil => simp [polynomial, RestrictionEntries.truncate]
  | cons t ts ih =>
    simp only [polynomial, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_mul, truncate_add, map_add, ih, monomial_mul_monomial, mul_one,
      ← listExponent_append, truncate_monomial]
    simp only [List.filter_cons, List.length_append, List.length_map]
    by_cases ht : t.1.length + xs.length ≤ 3
    · simp [ht, rename_monomial, listExponent_append, listExponent_map, Finsupp.mapDomain_add]
    · simp [ht]

/-- Each committed integer column equals the sum of the retained uncombined terms. -/
theorem columnZ_polynomial (j : Fin 360) :
    RestrictionEntries.columnZ (order j) = polynomial (boundedTerms j) := by
  unfold RestrictionEntries.columnZ
  rw [← equationTerms_polynomial, order_exponent]
  exact expand_terms (order j).1 _ (equationTerms (order j).1)

/-- Coefficient extraction from a list counts every occurrence. -/
theorem polynomial_coeff {n : ℕ} (ts : List (List (Fin n) × ℤ))
    (d : Fin n →₀ ℕ) :
    (polynomial ts).coeff d =
      (ts.map fun t ↦ if d = listExponent t.1 then t.2 else 0).sum := by
  induction ts with
  | nil => simp [polynomial]
  | cons t ts ih =>
    simp only [polynomial, List.map_cons, List.sum_cons,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ih ⊢
    rw [ih, coeff_monomial]
    simp only [eq_comm]

/-- A duplicate-inclusive sum of encoded weights at one exponent key. -/
def weightSum (ts : List (ℕ × ℕ)) (key : ℕ) : ZMod 31 :=
  (ts.map fun t ↦ if t.1 = key then (t.2 : ZMod 31) else 0).sum

/-- Key equality on a retained term is precisely coefficient-index equality. -/
theorem key_eq_iff (i : Fin 360) (t : List (Fin 16) × ℤ)
    (ht : t.1.length ≤ 3) :
    listKey t.1 = rowKey i ↔ rows i = listExponent t.1 := by
  rw [eq_comm, ← exponentKey_listExponent]
  exact rowKey_lookup_iff i _ (by simpa using ht)

/-- The encoded sum agrees with the integer coefficient sum after reduction.
No deduplication is allowed or needed in either sum. -/
theorem boundedTerms_weightSum (i : Fin 360) (ts : List (List (Fin 16) × ℤ))
    (ht : ∀ t ∈ ts, t.1.length ≤ 3) :
    ((polynomial ts).coeff (rows i) : ZMod 31) =
      weightSum (ts.map fun t ↦ (listKey t.1, residue t.2)) (rowKey i) := by
  rw [polynomial_coeff]
  induction ts with
  | nil => simp [weightSum]
  | cons t ts ih =>
    have he := key_eq_iff i t (ht t (by simp))
    have hi := ih (fun s hs ↦ ht s (by simp [hs]))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, weightSum,
      List.map_map, residue_cast] at hi ⊢
    rw [← hi]
    by_cases h : rows i = listExponent t.1
    · simp [h, he.mpr h]
    · simp [h, show listKey t.1 ≠ rowKey i from fun hk ↦ h (he.mp hk)]

/-- Semantic linkage for every entry of the saved ordered R minor. The right
side sums all weights with matching key, including duplicate contributions. -/
theorem orderedMatrixZ_eq_weightSum (i j : Fin 360) :
    (RestrictionEntries.orderedMatrixZ rows order i j : ZMod 31) =
      weightSum (terms j) (rowKey i) := by
  change ((RestrictionEntries.columnZ (order j)).coeff (rows i) : ZMod 31) = _
  rw [columnZ_polynomial]
  exact boundedTerms_weightSum i (boundedTerms j) (boundedTerms_degree j)

end

end IntegrableSystems.Variational.VBKP.ConjH.RestrictionTerms
