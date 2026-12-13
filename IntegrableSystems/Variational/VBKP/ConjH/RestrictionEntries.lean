module

public import IntegrableSystems.Variational.VBKP.ConjH.JetRestriction
public import IntegrableSystems.ForMathlib.MinorTransfer
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset

/-!
# The geometric coefficient matrix for certificate R

The columns are all eight face multipliers, including their constant terms.
Their exponent indices are symmetric tuples of lengths zero, one and two.
Thus each face has 45 columns. These are the unordered tuples enumerated by
`combinations_with_replacement` in `tier1/extract.py`; an arbitrary bijective
column order is allowed explicitly. No numerical certificate is assumed here.

The integer entries are coefficients of the actual translated BKP quadrics,
truncated strictly below degree four and embedded by the committed mask maps.
The matrix acting on multiplier coefficients is proved to equal coefficient
extraction from `JetRestriction.W`. Consequently a residue left inverse for
this matrix, with any 360 selected ambient monomials, proves injectivity of
that semantic map over every characteristic-zero field.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.RestrictionEntries

open MvPolynomial Module

noncomputable section

/-- A multiplier monomial: an unordered tuple of length zero, one or two. -/
abbrev MultiplierIndex := Σ d : Fin 3, Sym (Fin 8) d.val

/-- The corresponding ordinary exponent vector. -/
def exponent (i : MultiplierIndex) : Fin 8 →₀ ℕ :=
  (i.2 : Multiset (Fin 8)).toFinsupp

/-- The exponent degree is exactly the tuple length. -/
theorem exponent_degree (i : MultiplierIndex) : (exponent i).degree = i.1.val := by
  change ((i.2 : Multiset (Fin 8)).toFinsupp.sum fun _ n ↦ n) = i.1.val
  exact (Multiset.toFinsupp_sum_eq (i.2 : Multiset (Fin 8))).trans i.2.property

/-- Every column multiplier has degree at most two. -/
theorem exponent_le_two (i : MultiplierIndex) : (exponent i).degree ≤ 2 := by
  rw [exponent_degree]
  omega

/-- The multiset representation gives a bijection onto all bounded exponents. -/
def exponentEquiv : MultiplierIndex ≃ {d : Fin 8 →₀ ℕ // d.degree ≤ 2} where
  toFun i := ⟨exponent i, exponent_le_two i⟩
  invFun d := ⟨⟨d.val.degree, by omega⟩,
    ⟨d.val.toMultiset, Finsupp.card_toMultiset d.val⟩⟩
  left_inv i := by
    rcases i with ⟨⟨d, hd⟩, ⟨s, hs⟩⟩
    have he : (s.toFinsupp : Fin 8 →₀ ℕ).degree = d :=
      (Multiset.toFinsupp_sum_eq s).trans hs
    change (⟨⟨s.toFinsupp.degree, _⟩,
      ⟨s.toFinsupp.toMultiset, _⟩⟩ : MultiplierIndex) = ⟨⟨d, hd⟩, ⟨s, hs⟩⟩
    simp only [Multiset.toFinsupp_toMultiset]
    cases he
    rfl
  right_inv d := by
    apply Subtype.ext
    exact Finsupp.toMultiset_toFinsupp d.val

/-- The face multiplier count is `1 + 8 + 36`. -/
theorem card_multiplierIndex : Fintype.card MultiplierIndex = 45 := by
  simp only [MultiplierIndex, Fintype.card_sigma]
  simp [Fin.sum_univ_succ, Sym.card_sym_eq_choose, Nat.choose]

/-- Eight face labels paired with their 45 multiplier monomials. -/
abbrev Column := Fin 8 × MultiplierIndex

/-- Exactly 360 multiplier columns occur in the semantic map. -/
theorem card_column : Fintype.card Column = 360 := by
  rw [Fintype.card_prod, Fintype.card_fin, card_multiplierIndex]

/-- A generic bijective ordering of the 360 columns. An external enumeration
can supply its own equivalence to the same type instead. -/
def columnEquiv : Fin 360 ≃ Column :=
  (finCongr card_column.symm).trans (Fintype.equivFin Column).symm

/-- Polynomial basis containing precisely the degree-at-most-two monomials. -/
def multiplierBasis (K : Type*) [Field K] :
    Basis MultiplierIndex K (restrictTotalDegree (Fin 8) K 2) :=
  (basisRestrictSupport K {d : Fin 8 →₀ ℕ | d.degree ≤ 2}).reindex exponentEquiv.symm

/-- Basis vectors are ordinary monomials, with no divided-power normalization. -/
theorem multiplierBasis_apply (K : Type*) [Field K] (i : MultiplierIndex) :
    (multiplierBasis K i : MvPolynomial (Fin 8) K) = monomial (exponent i) 1 := by
  have h := (basisRestrictSupport K {d : Fin 8 →₀ ℕ | d.degree ≤ 2}).reindex_apply
    exponentEquiv.symm i
  have hc := congrArg (fun q : restrictTotalDegree (Fin 8) K 2 ↦
    (q : MvPolynomial (Fin 8) K)) h
  refine hc.trans ?_
  change AddMonoidAlgebra.ofCoeff
    (((Finsupp.supportedEquivFinsupp {d : Fin 8 →₀ ℕ | d.degree ≤ 2}).symm
      (Finsupp.single (exponentEquiv i) (1 : K))).val) = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

/-- Expansion in all 45 monomials, including the constant monomial. -/
theorem multiplier_expansion {K : Type*} [Field K]
    (p : restrictTotalDegree (Fin 8) K 2) :
    (p : MvPolynomial (Fin 8) K) =
      ∑ i, (multiplierBasis K).repr p i • monomial (exponent i) 1 := by
  have h := (multiplierBasis K).sum_repr p
  have hc := congrArg (fun q : restrictTotalDegree (Fin 8) K 2 ↦
    (q : MvPolynomial (Fin 8) K)) h
  simpa only [Submodule.coe_sum, Submodule.coe_smul, multiplierBasis_apply] using hc.symm

/-- The integral witness, in global decimal-mask order. -/
def pointZ (v : Fin 16) : ℤ :=
  ![1, 2, 3, 5, 7, 11, 13, 28, 17, 19, 23, 74, 29, 112, 147, 139] v

/-- The integer witness casts to the committed geometric point. -/
theorem pointZ_cast {K : Type*} [Field K] (v : Fin 16) :
    (pointZ v : K) = MaskCharts.point v := by
  fin_cases v <;> norm_num [pointZ, MaskCharts.point]

/-- The translated quadric over the integers, before coefficient reduction. -/
def quadricZ (f : Fin 8) : MvPolynomial (Fin 8) ℤ :=
  MaskCharts.quadric (fun i ↦ C (pointZ (MaskCharts.faceMask f i)) + X i)

/-- Mapping the integer polynomial and including it in formal series gives the
actual translated face equation used in local division. -/
theorem quadricZ_cast {K : Type*} [Field K] [CharZero K] (f : Fin 8) :
    ((map (Int.castRingHom K) (quadricZ f) : MvPolynomial (Fin 8) K) :
      MvPowerSeries (Fin 8) K) = JetRestriction.translatedQuadric f := by
  change MvPolynomial.coeToMvPowerSeries.ringHom
    (map (Int.castRingHom K) (quadricZ f)) = _
  simp only [quadricZ, JetRestriction.translatedQuadric, MaskCharts.quadric,
    map_sub, map_add, map_mul, map_C, map_X]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
    MvPolynomial.coe_X, Int.coe_castRingHom, pointZ_cast]

/-- Integral coefficients of the translated polynomial are precisely those
of the actual formal face equation, after the canonical characteristic-zero cast. -/
theorem translatedQuadric_coeff {K : Type*} [Field K] [CharZero K]
    (f : Fin 8) (d : Fin 8 →₀ ℕ) :
    MvPowerSeries.coeff d (JetRestriction.translatedQuadric (K := K) f) =
      ((quadricZ f).coeff d : K) := by
  rw [← quadricZ_cast]
  simp only [MvPolynomial.coeff_coe, coeff_map, Int.coe_castRingHom]

/-- Strict truncation below degree four, for an ambient polynomial. -/
def truncate (R : Type*) [CommRing R] (p : MvPolynomial (Fin 8) R) :
    MvPolynomial (Fin 8) R :=
  (p : MvPowerSeries (Fin 8) R).truncTotal 4

/-- Truncation keeps exactly coefficients of degree at most three. -/
theorem truncate_coeff (R : Type*) [CommRing R] (p : MvPolynomial (Fin 8) R)
    (d : Fin 8 →₀ ℕ) :
    (truncate R p).coeff d = if d.degree < 4 then p.coeff d else 0 := by
  simp [truncate, MvPowerSeries.coeff_truncTotal_eq_ite]

/-- Integer coefficient casting commutes with the strict truncation. -/
theorem map_truncate {K : Type*} [Field K] (p : MvPolynomial (Fin 8) ℤ) :
    map (Int.castRingHom K) (truncate ℤ p) =
      truncate K (map (Int.castRingHom K) p) := by
  ext d
  simp only [coeff_map, truncate_coeff]
  split <;> simp_all

/-- One integer column, with its local multiplier embedded into the actual face. -/
def columnZ (c : Column) : MvPolynomial (Fin 16) ℤ :=
  rename (MaskCharts.faceMask c.1)
    (truncate ℤ (quadricZ c.1 * monomial (exponent c.2) 1))

/-- Sparse local entry formula: subtract the multiplier exponent, read a
translated-quadric coefficient, and discard degrees at least four. -/
theorem columnZ_coeff_local (c : Column) (d : Fin 8 →₀ ℕ) :
    (columnZ c).coeff (d.mapDomain (MaskCharts.faceMask c.1)) =
      if d.degree < 4 then
        if exponent c.2 ≤ d then (quadricZ c.1).coeff (d - exponent c.2) else 0
      else 0 := by
  rw [columnZ, coeff_rename_mapDomain _ (MaskCharts.faceMask_injective c.1),
    truncate_coeff, coeff_mul_monomial']
  simp only [mul_one]

/-- A row whose monomial is not supported in this face has zero entry. -/
theorem columnZ_coeff_off_face (c : Column) (d : Fin 16 →₀ ℕ)
    (hd : ∀ e : Fin 8 →₀ ℕ, e.mapDomain (MaskCharts.faceMask c.1) ≠ d) :
    (columnZ c).coeff d = 0 := by
  apply coeff_rename_eq_zero
  intro e he
  exact (hd e he).elim

/-- The coefficient matrix on arbitrary selected ambient monomials.
Repeated row selections are allowed; a successful inverse will rule them out. -/
def matrixZ (rows : Fin 360 → (Fin 16 →₀ ℕ)) : Matrix (Fin 360) Column ℤ :=
  fun r c ↦ (columnZ c).coeff (rows r)

/-- A fully finite matrix with an explicitly supplied bijective column order. -/
def orderedMatrixZ (rows : Fin 360 → (Fin 16 →₀ ℕ))
    (order : Fin 360 ≃ Column) : Matrix (Fin 360) (Fin 360) ℤ :=
  (matrixZ rows).submatrix id order

variable {K : Type*} [Field K] [CharZero K]

instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- The local contribution to the semantic map W, as a linear map on polynomials. -/
def faceContribution (f : Fin 8) :
    MvPolynomial (Fin 8) K →ₗ[K] MvPolynomial (Fin 16) K where
  toFun p := rename (MaskCharts.faceMask f)
    ((JetRestriction.translatedQuadric f * (p : MvPowerSeries (Fin 8) K)).truncTotal 4)
  map_add' p q := by
    simp only [MvPolynomial.coe_add, mul_add, map_add]
  map_smul' a p := by
    simp only [MvPolynomial.coe_smul, mul_smul_comm, map_smul, RingHom.id_apply]

/-- Each cast integer column is exactly a geometric multiplier column of W. -/
theorem columnZ_cast (c : Column) :
    map (Int.castRingHom K) (columnZ c) =
      faceContribution (K := K) c.1 (monomial (exponent c.2) 1) := by
  simp only [columnZ, map_rename, map_truncate, map_mul, map_monomial, map_one]
  unfold truncate faceContribution
  simp only [MvPolynomial.coe_mul, quadricZ_cast, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- Coefficients of multipliers in the ordinary monomial basis. -/
def coordinates (p : JetRestriction.QuadraticMultipliers K) : Column → K :=
  fun c ↦ (multiplierBasis K).repr (p c.1) c.2

omit [CharZero K] in
/-- The vector entries are ordinary polynomial coefficients, with no factorials. -/
theorem coordinates_apply (p : JetRestriction.QuadraticMultipliers K) (c : Column) :
    coordinates p c = (p c.1 : MvPolynomial (Fin 8) K).coeff (exponent c.2) := by
  have h := (basisRestrictSupport K {d : Fin 8 →₀ ℕ | d.degree ≤ 2}).repr_reindex_apply
    (p c.1) exponentEquiv.symm c.2
  exact h

/-- The semantic W is the sum of the cast integer columns with the actual
multiplier coordinates as coefficients. -/
theorem W_expansion (p : JetRestriction.QuadraticMultipliers K) :
    JetRestriction.W p = ∑ c : Column,
      coordinates p c • map (Int.castRingHom K) (columnZ c) := by
  have hf (f : Fin 8) : faceContribution (K := K) f (p f) =
      ∑ i, (multiplierBasis K).repr (p f) i •
        faceContribution (K := K) f (monomial (exponent i) 1) := by
    have h := congrArg (faceContribution (K := K) f) (multiplier_expansion (p f))
    simpa only [map_sum, map_smul] using h
  calc
    JetRestriction.W p = ∑ f, faceContribution (K := K) f (p f) := rfl
    _ = ∑ f, ∑ i, (multiplierBasis K).repr (p f) i •
        faceContribution (K := K) f (monomial (exponent i) 1) :=
      Finset.sum_congr rfl (fun f _ ↦ hf f)
    _ = ∑ c : Column, coordinates p c • map (Int.castRingHom K) (columnZ c) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro i _
      rw [columnZ_cast]
      rfl

/-- The matrix on selected monomials acts by coefficient extraction from W. -/
theorem matrix_mulVec_coordinates (rows : Fin 360 → (Fin 16 →₀ ℕ))
    (p : JetRestriction.QuadraticMultipliers K) :
    (MinorTransfer.castMatrix K (matrixZ rows)).mulVec (coordinates p) =
      fun r ↦ (JetRestriction.W p).coeff (rows r) := by
  funext r
  rw [W_expansion]
  simp only [Matrix.mulVec, dotProduct, MinorTransfer.castMatrix_apply,
    matrixZ, coeff_sum, coeff_smul, coeff_map, Int.coe_castRingHom,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro c _
  exact mul_comm _ _

omit [CharZero K] in
/-- The multiplier coordinate map is injective, independently of W. -/
theorem coordinates_injective : Function.Injective (coordinates (K := K)) := by
  intro p q h
  funext f
  apply (multiplierBasis K).repr.injective
  ext i
  exact congrFun h (f, i)

/-- A residue left inverse of the actual selected matrix proves W injective
over any characteristic-zero field. This is the geometric linkage for R. -/
theorem W_injective_of_leftInverse
    (rows : Fin 360 → (Fin 16 →₀ ℕ))
    (B : Matrix Column (Fin 360) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) (matrixZ rows) = 1) :
    Function.Injective (JetRestriction.W (K := K)) := by
  have hinj := MinorTransfer.mulVec_injective_of_leftInverse K (matrixZ rows) B hB
  intro p q hpq
  apply coordinates_injective
  apply hinj
  rw [matrix_mulVec_coordinates, matrix_mulVec_coordinates, hpq]

/-- Transfer for a matrix whose column indices are literally `Fin 360`.
The equivalence is part of the statement, so no numerical order is implicit. -/
theorem W_injective_of_ordered_leftInverse
    (rows : Fin 360 → (Fin 16 →₀ ℕ)) (order : Fin 360 ≃ Column)
    (B : Matrix (Fin 360) (Fin 360) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) (orderedMatrixZ rows order) = 1) :
    Function.Injective (JetRestriction.W (K := K)) := by
  let B' : Matrix Column (Fin 360) (ZMod 31) := fun c r ↦ B (order.symm c) r
  apply W_injective_of_leftInverse rows B'
  ext c d
  have h := congrFun (congrFun hB (order.symm c)) (order.symm d)
  simpa only [Matrix.mul_apply, MinorTransfer.castMatrix_apply, orderedMatrixZ,
    Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply, Matrix.one_apply,
    Equiv.symm_apply_eq] using h

/-- Restriction of signed ambient boundary jets through degree three is
injective whenever the selected residue coefficient matrix has a left inverse. -/
theorem restrictionThroughThree_of_leftInverse
    (rows : Fin 360 → (Fin 16 →₀ ℕ))
    (B : Matrix Column (Fin 360) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) (matrixZ rows) = 1) :
    Function.Injective (JetRestriction.restrictionJet (K := K)) :=
  JetRestriction.restrictionThroughThree_injective (W_injective_of_leftInverse rows B hB)

/-- The finite ordered certificate can be consumed directly at the restriction API. -/
theorem restrictionThroughThree_of_ordered_leftInverse
    (rows : Fin 360 → (Fin 16 →₀ ℕ)) (order : Fin 360 ≃ Column)
    (B : Matrix (Fin 360) (Fin 360) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) (orderedMatrixZ rows order) = 1) :
    Function.Injective (JetRestriction.restrictionJet (K := K)) :=
  JetRestriction.restrictionThroughThree_injective
    (W_injective_of_ordered_leftInverse rows order B hB)

end

end IntegrableSystems.Variational.VBKP.ConjH.RestrictionEntries
