module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeProducts
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeNormalEntries

/-!
# Executable terms of the sixteen extra opposite columns

Each selected column is the lower split-normal product minus the upper
split-normal product. A split normal has four terms. The representation
below retains all sixty-four terms on each side, including repeated
exponents and zero coefficients. The upper split already carries its own
negative normal coefficients; subtraction of the upper product contributes
one further minus sign.

The executable stream uses the committed base-four keys and residues modulo
31. Its semantic linkage is proved by expanding the integer polynomials,
then applying the ordinary cubic coefficient lookup theorem. No matrix
entries or independence certificates are assumed here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeExtraEntries

open MvPolynomial RestrictionOrder
open scoped BigOperators

/-- The signed integer coefficient of one term of a split normal. -/
def splitScalar (l : Fin 4) (g : Fin 6) (s : Fin 2) (q : Fin 4) : ℤ :=
  (if s = 0 then 1 else -1) *
    SixDirections.normal (SixDirections.transverse l g)
      (DirectionLink.squareLocal l g s q)

/-- One term of the three-factor product, retaining all variable occurrences. -/
def productTerm (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2)
    (a b c : Fin 4) : List (Fin 16) × ℤ :=
  ([DirectionLink.squareMask l (g 0) s a,
    DirectionLink.squareMask l (g 1) s b,
    DirectionLink.squareMask l (g 2) s c],
   splitScalar l (g 0) s a * splitScalar l (g 1) s b * splitScalar l (g 2) s c)

/-- Lexicographic enumeration of the complete four by four by four product. -/
def productTermsZ (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2) :
    List (List (Fin 16) × ℤ) :=
  (List.ofFn fun a : Fin 4 ↦
    (List.ofFn fun b : Fin 4 ↦
      List.ofFn fun c : Fin 4 ↦ productTerm l g s a b c).flatten).flatten

/-- Lower product followed by the negated upper product in the saved order. -/
def extraTermsZ (j : Fin 16) : List (List (Fin 16) × ℤ) :=
  productTermsZ (OppositeOrder.pair j) (OppositeOrder.triple j) 0 ++
    (productTermsZ (OppositeOrder.pair j) (OppositeOrder.triple j) 1).map
      (fun t ↦ (t.1, -t.2))

/-- Executable key and canonical residue for each of the 128 occurrences. -/
def extraTerms (j : Fin 16) : List (ℕ × ℕ) :=
  (extraTermsZ j).map fun t ↦ (listKey t.1, RestrictionTerms.residue t.2)

/-- On the lower square the coefficient is the original normal coefficient. -/
@[simp] theorem splitScalar_lower (l : Fin 4) (g : Fin 6) (q : Fin 4) :
    splitScalar l g 0 q = SixDirections.normal (SixDirections.transverse l g)
      (DirectionLink.squareLocal l g 0 q) := by
  simp [splitScalar]

/-- On the upper square each of the three factors uses a negative normal. -/
@[simp] theorem splitScalar_upper (l : Fin 4) (g : Fin 6) (q : Fin 4) :
    splitScalar l g 1 q = -SixDirections.normal (SixDirections.transverse l g)
      (DirectionLink.squareLocal l g 1 q) := by
  simp [splitScalar]

/-- Every product term has exactly three occurrences, even for repeated masks. -/
@[simp] theorem productTerm_length (l : Fin 4) (g : Fin 3 → Fin 6)
    (s : Fin 2) (a b c : Fin 4) : (productTerm l g s a b c).1.length = 3 := rfl

/-- Enumeration retains all sixty-four choices on either side. -/
@[simp] theorem productTermsZ_length (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2) :
    (productTermsZ l g s).length = 64 := by
  simp [productTermsZ]

/-- There are exactly 128 uncombined integer terms per selected column. -/
@[simp] theorem extraTermsZ_length (j : Fin 16) : (extraTermsZ j).length = 128 := by
  simp [extraTermsZ]

/-- Encoding does not discard zero weights or combine duplicate keys. -/
@[simp] theorem extraTerms_length (j : Fin 16) : (extraTerms j).length = 128 := by
  simp [extraTerms]

/-- Membership in a product stream comes from an actual triple of square slots. -/
theorem mem_productTermsZ_iff (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2)
    (t : List (Fin 16) × ℤ) :
    t ∈ productTermsZ l g s ↔ ∃ a b c : Fin 4, productTerm l g s a b c = t := by
  simp only [productTermsZ, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and]

/-- The product stream consists entirely of ordinary cubic terms. -/
theorem productTermsZ_degree (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2)
    (t : List (Fin 16) × ℤ) (ht : t ∈ productTermsZ l g s) : t.1.length = 3 := by
  obtain ⟨a, b, c, rfl⟩ := (mem_productTermsZ_iff l g s t).mp ht
  rfl

/-- Negating upper coefficients leaves the cubic occurrence lists unchanged. -/
theorem extraTermsZ_degree (j : Fin 16) (t : List (Fin 16) × ℤ)
    (ht : t ∈ extraTermsZ j) : t.1.length = 3 := by
  rcases List.mem_append.mp ht with h | h
  · exact productTermsZ_degree _ _ _ t h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact productTermsZ_degree _ _ _ u hu

/-- Every encoded scalar is the canonical residue between zero and thirty. -/
theorem extraTerms_weight_lt (j : Fin 16) (t : ℕ × ℕ)
    (ht : t ∈ extraTerms j) : t.2 < 31 := by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact RestrictionTerms.residue_lt _

/-- Each cubic key occupies at most sixteen base-four lanes. -/
theorem extraTerms_key_lt (j : Fin 16) (t : ℕ × ℕ)
    (ht : t ∈ extraTerms j) : t.1 < 2 ^ 32 := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact listKey_lt _ (by rw [extraTermsZ_degree j u hu])

/-- Both bounds needed by a packed modular consumer hold for every occurrence. -/
theorem extraTerms_bounds (j : Fin 16) :
    ∀ t ∈ extraTerms j, t.1 < 2 ^ 32 ∧ t.2 < 31 := by
  intro t ht
  exact ⟨extraTerms_key_lt j t ht, extraTerms_weight_lt j t ht⟩

/-- Casting an emitted scalar recovers its integer coefficient modulo 31. -/
theorem encoded_scalar_cast (t : List (Fin 16) × ℤ) :
    ((listKey t.1, RestrictionTerms.residue t.2).2 : ZMod 31) = (t.2 : ZMod 31) :=
  RestrictionTerms.residue_cast _

noncomputable section

/-- Appending integer term streams adds the represented polynomials. -/
theorem polynomial_append (ts us : List (List (Fin 16) × ℤ)) :
    RestrictionTerms.polynomial (ts ++ us) =
      RestrictionTerms.polynomial ts + RestrictionTerms.polynomial us := by
  simp [RestrictionTerms.polynomial]

/-- Coefficient negation on a term stream is polynomial negation. -/
theorem polynomial_negate (ts : List (List (Fin 16) × ℤ)) :
    RestrictionTerms.polynomial (ts.map fun t ↦ (t.1, -t.2)) =
      -RestrictionTerms.polynomial ts := by
  induction ts with
  | nil => simp [RestrictionTerms.polynomial]
  | cons t ts ih =>
    simp only [RestrictionTerms.polynomial, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, map_neg, neg_add]

/-- Three ordinary linear monomials multiply to the occurrence-list monomial. -/
theorem monomial_three (a b c : Fin 16) (x y z : ℤ) :
    monomial (listExponent [a, b, c]) (x * y * z) =
      (C x * X a) * (C y * X b) * (C z * X c) := by
  simp only [C_mul_X_eq_monomial, monomial_mul_monomial,
    listExponent_cons, listExponent_nil, add_zero]
  rw [add_assoc]

/-- A single enumerated product term represents the corresponding three factors. -/
theorem productTerm_monomial (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2)
    (a b c : Fin 4) :
    monomial (listExponent (productTerm l g s a b c).1)
        (productTerm l g s a b c).2 =
      (C (splitScalar l (g 0) s a) * X (DirectionLink.squareMask l (g 0) s a)) *
      (C (splitScalar l (g 1) s b) * X (DirectionLink.squareMask l (g 1) s b)) *
      (C (splitScalar l (g 2) s c) * X (DirectionLink.squareMask l (g 2) s c)) :=
  monomial_three _ _ _ _ _ _

/-- Expanding the two flattened enumerations gives the three independent sums. -/
theorem productTermsZ_polynomial (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2) :
    RestrictionTerms.polynomial (productTermsZ l g s) =
      OppositeProducts.splitNormalZ l (g 0) s *
        OppositeProducts.splitNormalZ l (g 1) s *
        OppositeProducts.splitNormalZ l (g 2) s := by
  simp only [RestrictionTerms.polynomial, productTermsZ, List.map_flatten,
    List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  simp only [productTerm_monomial, OppositeProducts.splitNormalZ,
    OppositeProducts.splitNormal, Int.cast_id]
  simp only [splitScalar]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  simp only [Finset.sum_mul_sum]

/-- The selected lower-minus-upper integer polynomial has exactly this term stream. -/
theorem differenceZ_polynomial (j : Fin 16) :
    OppositeProducts.differenceZ (OppositeOrder.pair j) (OppositeOrder.triple j) =
      RestrictionTerms.polynomial (extraTermsZ j) := by
  rw [extraTermsZ, polynomial_append, polynomial_negate,
    productTermsZ_polynomial, productTermsZ_polynomial]
  simp only [OppositeProducts.differenceZ, Fin.prod_univ_three, sub_eq_add_neg]

/-- Exact semantic linkage of all sixteen extra columns at all selected rows.
The coefficient is extracted over the integers before reducing modulo 31. -/
theorem differenceZ_coeff_eq_weightSum (i : Fin 304) (j : Fin 16) :
    ((OppositeProducts.differenceZ (OppositeOrder.pair j) (OppositeOrder.triple j)).coeff
        (OppositeOrder.rows i) : ZMod 31) =
      RestrictionTerms.weightSum (extraTerms j) (OppositeOrder.rowKey i) := by
  rw [differenceZ_polynomial]
  exact OppositeNormalEntries.cubicTerms_weightSum i _
    (fun t ht ↦ (extraTermsZ_degree j t ht).le)

end

end IntegrableSystems.Variational.VBKP.ConjH.OppositeExtraEntries
