module

import IntegrableSystems.Variational.VBKP.ConjH.CoupledCubicMinor
public import IntegrableSystems.Variational.VBKP.ConjH.SquarePullbacks
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import IntegrableSystems.Variational.VBKP.ConjH.RestrictionOrder
import IntegrableSystems.Variational.VBKP.ConjH.NormalDivisibility
import Mathlib.Tactic

/-!
# Coupled cubic injectivity and the BKP proportionality locus
Local vertices use increasing binary masks. In particular the antipodal BKP
equation is `x₀ x₇ - x₁ x₆ + x₂ x₅ - x₃ x₄ = 0`.
-/

namespace IntegrableSystems.Variational.VBKP.ConjH.ProportionalLocus
open MvPolynomial Finset
open SquarePullbacks (firstFace secondFace firstSlot secondSlot slotMask slotSign
  square_masks_agree incident_faces_ne local_incidence_complete slotMask_injective incidence_pairing)
open CoupledCubicMinor (quadraticPairs unsupportedTriples quadraticValue weightedConstraintMat squareSum
  weighted_cubic_decomposition coupled_proportionality)
open MaskCharts (faceMask faceSign faceMask_injective faceSign_sq quadric completion completion_solution)
open FacePrimitiveSupport (normal normal_homogeneous SquareSupported InSquare bit)
noncomputable section
/-- The signed cubical coboundary: twenty-four common square polynomials give eight ambient facet polynomials,
in the committed VBKP orientation. -/
@[expose] public def ambientCoboundary {K : Type*} [Field K]
    (m : Fin 24 → MvPolynomial (Fin 4) K) (f : Fin 8) : MvPolynomial (Fin 8) K :=
  ∑ q, ((if firstFace q = f then
    C (slotSign (K := K) (firstSlot q)) *
      rename (slotMask (firstSlot q)) (m q) else 0) +
    (if secondFace q = f then
    C (slotSign (K := K) (secondSlot q)) *
      rename (slotMask (secondSlot q)) (m q) else 0))
/-- The actual coupled ambient degree-three boundary space. Square primitives are homogeneous cubics; the
primitive itself is not asserted to be unique. -/
@[expose] public def IsCoupledCubicBoundary {K : Type*} [Field K] (M : Fin 8 → MvPolynomial (Fin 8) K) : Prop :=
  ∃ m : Fin 24 → MvPolynomial (Fin 4) K,
    (∀ q, (m q).IsHomogeneous 3) ∧ ambientCoboundary m = M
private theorem boundary_homogeneous {K : Type*} [Field K] (m : Fin 24 → MvPolynomial (Fin 4) K)
    (hm : ∀ q, (m q).IsHomogeneous 3) (f : Fin 8) : (ambientCoboundary m f).IsHomogeneous 3 := by
  apply IsHomogeneous.sum
  intro q _
  apply IsHomogeneous.add
  · split_ifs
    · exact (hm q).rename_isHomogeneous.C_mul _
    · exact isHomogeneous_zero _ _ _
  · split_ifs
    · exact (hm q).rename_isHomogeneous.C_mul _
    · exact isHomogeneous_zero _ _ _
private theorem slot_supported {K : Type*} [Field K] (k : Fin 6) (m : MvPolynomial (Fin 4) K) :
    SquareSupported (rename (slotMask k) m) := by
  have hs : ∀ k : Fin 6, ∃ a : Fin 3, ∃ b : Fin 2, ∀ i : Fin 4,
      bit (slotMask k i) a = b.val := by
    decide +kernel
  intro d hd
  obtain ⟨a, b, h⟩ := hs k
  refine ⟨a, b, ?_⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_vars_rename (slotMask k) m
    (support_subset_vars_of_mem_support (mem_support_iff.mpr hd) hv)
  exact h i
private theorem boundary_supported {K : Type*} [Field K] (m : Fin 24 → MvPolynomial (Fin 4) K) (f : Fin 8) :
    SquareSupported (ambientCoboundary m f) := by
  apply BoundaryProlongation.squareSupported_sum
  intro q _
  apply BoundaryProlongation.squareSupported_add
  · split_ifs
    · simpa only [smul_eq_C_mul] using
        BoundaryProlongation.squareSupported_smul
          (slot_supported (firstSlot q) (m q))
          (slotSign (K := K) (firstSlot q))
    · simp [SquareSupported]
  · split_ifs
    · simpa only [smul_eq_C_mul] using
        BoundaryProlongation.squareSupported_smul
          (slot_supported (secondSlot q) (m q))
          (slotSign (K := K) (secondSlot q))
    · simp [SquareSupported]
private theorem boundary_closed {K : Type*} [Field K] (m : Fin 24 → MvPolynomial (Fin 4) K) :
    (∑ f, C (faceSign (K := K) f) *
      rename (faceMask f) (ambientCoboundary m f)) = 0 := by
  have hr (f : Fin 8) (p q : MvPolynomial (Fin 8) K) (b : Prop) [Decidable b] :
      rename (faceMask f) (if b then p else q) =
        if b then rename (faceMask f) p
        else rename (faceMask f) q := by
    split_ifs <;> rfl
  simp only [ambientCoboundary, map_sum, map_add, hr, map_mul, rename_C,
    map_zero, mul_sum, mul_add, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_eq_zero
  intro q _
  rw [sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true, rename_rename]
  have hmask : (faceMask (firstFace q) ∘
        slotMask (firstSlot q)) =
      (faceMask (secondFace q) ∘
        slotMask (secondSlot q)) :=
    funext (square_masks_agree q)
  rw [hmask]
  have h := congrArg (C (σ := Fin 16)) (incidence_pairing (K := K) q)
  simp only [map_add, map_mul, map_zero] at h
  linear_combination h * rename (faceMask (secondFace q) ∘
    slotMask (secondSlot q)) (m q)

section Cubic
variable {K : Type*} [Field K] [CharZero K]
private def quadCoeff (P : MvPolynomial (Fin 8) K) (j : Fin 36) : K :=
  P.coeff (Finsupp.single (quadraticPairs j).1 1 +
    Finsupp.single (quadraticPairs j).2 1)
omit [CharZero K] in
private theorem quad_expansion (P : MvPolynomial (Fin 8) K) (hP : P.IsHomogeneous 2) :
    P = quadraticValue (quadCoeff P) (X : Fin 8 → MvPolynomial (Fin 8) K) := by
  classical
  have hdeg : P ∈ restrictTotalDegree (Fin 8) K 2 := by
    rw [mem_restrictTotalDegree]
    by_cases hp : P = 0
    · simp [hp]
    · exact (hP.totalDegree hp).le
  have he := RestrictionEntries.multiplier_expansion (⟨P, hdeg⟩ : restrictTotalDegree (Fin 8) K 2)
  have hc (i : RestrictionEntries.MultiplierIndex) :
      (RestrictionEntries.multiplierBasis K).repr ⟨P, hdeg⟩ i =
        P.coeff (RestrictionEntries.exponent i) :=
    RestrictionEntries.coordinates_apply (fun _ => ⟨P, hdeg⟩) (0, i)
  simp_rw [hc] at he
  rw [← RestrictionOrder.localOrder.sum_comp] at he
  change P = ∑ i : Fin 45, P.coeff (RestrictionEntries.exponent (RestrictionOrder.localColumn i)) •
    monomial (RestrictionEntries.exponent (RestrictionOrder.localColumn i)) 1 at he
  have hm (a b : Fin 8) (c : K) :
      monomial (Finsupp.single a 1 + Finsupp.single b 1) c = C c * X a * X b := by
    calc
      _ = monomial (Finsupp.single a 1) c * monomial (Finsupp.single b 1) 1 := by
        rw [monomial_mul_monomial, mul_one]
      _ = _ := by rw [← C_mul_X_eq_monomial]; rfl
  have hsmall : ∀ i : Fin 9,
      (RestrictionEntries.exponent (RestrictionOrder.localColumn (i.castAdd 36))).degree ≠ 2 := by
    decide +kernel
  have hlarge : ∀ j : Fin 36,
      RestrictionEntries.exponent (RestrictionOrder.localColumn (j.natAdd 9)) =
        Finsupp.single (quadraticPairs j).1 1 +
          Finsupp.single (quadraticPairs j).2 1 := by
    intro j
    ext v
    change ((RestrictionOrder.localSlots (j.natAdd 9) : Multiset (Fin 8)).count v) = _
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    revert v j
    decide +kernel
  rw [Fin.sum_univ_add (a := 9) (b := 36)] at he
  have hzero : (∑ i : Fin 9,
      P.coeff (RestrictionEntries.exponent (RestrictionOrder.localColumn (i.castAdd 36))) •
        (monomial (RestrictionEntries.exponent (RestrictionOrder.localColumn (i.castAdd 36))) 1 :
          MvPolynomial (Fin 8) K)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [hP.coeff_eq_zero (hsmall i), zero_smul]
  rw [hzero, zero_add] at he
  refine he.trans ?_
  apply sum_congr rfl
  intro j _
  rw [hlarge, hm]
  simp [quadCoeff, algebraMap_eq, smul_eq_C_mul, mul_assoc]
private def unsupportedExp (r : Fin 40) : Fin 8 →₀ ℕ :=
  Finsupp.single (unsupportedTriples r).1 1 +
    Finsupp.single (unsupportedTriples r).2.1 1 +
    Finsupp.single (unsupportedTriples r).2.2 1
private theorem weighted_selection : ∀ (r : Fin 40) (j : Fin 36) (i : Fin 8),
    (Finsupp.single i 1 + Finsupp.single (quadraticPairs j).1 1 +
      Finsupp.single (quadraticPairs j).2 1 = unsupportedExp r) ↔ (if (quadraticPairs j).1 = (unsupportedTriples r).1 ∧
            (quadraticPairs j).2 = (unsupportedTriples r).2.1 then i = (unsupportedTriples r).2.2 else
        if (quadraticPairs j).1 = (unsupportedTriples r).1 ∧ (quadraticPairs j).2 = (unsupportedTriples r).2.2 then
            i = (unsupportedTriples r).2.1 else if (quadraticPairs j).1 = (unsupportedTriples r).2.1 ∧
            (quadraticPairs j).2 = (unsupportedTriples r).2.2 then i = (unsupportedTriples r).1 else False) := by
  simp only [Finsupp.ext_iff, Finsupp.add_apply, Finsupp.single_apply, unsupportedExp]
  decide +kernel
omit [CharZero K] in
private theorem weighted_coeff_column (n : Fin 8 → K) (r : Fin 40) (j : Fin 36) : (normal n * X (quadraticPairs j).1 *
      X (quadraticPairs j).2).coeff (unsupportedExp r) = weightedConstraintMat n r j := by
  classical
  have hm (i a b : Fin 8) : C (n i) * X i * X a * X b =
      monomial (Finsupp.single i 1 + Finsupp.single a 1 + Finsupp.single b 1) (n i) := by
    rw [C_mul_X_eq_monomial]
    change monomial (Finsupp.single i 1) (n i) *
      monomial (Finsupp.single a 1) 1 * monomial (Finsupp.single b 1) 1 = _
    simp only [monomial_mul_monomial, mul_one]
  simp only [normal, sum_mul, coeff_sum]
  simp_rw [hm, coeff_monomial, weighted_selection]
  dsimp only [weightedConstraintMat]
  split_ifs <;> simp_all
private theorem unsupported_not_square : ∀ r : Fin 40, ¬ InSquare (unsupportedExp r).support := by
  simp only [InSquare, Finsupp.mem_support_iff, unsupportedExp,
    Finsupp.add_apply, Finsupp.single_apply]
  decide +kernel
omit [CharZero K] in
private theorem weighted_coeff (n : Fin 8 → K) (q : Fin 36 → K) (r : Fin 40) : (normal n * quadraticValue q
      (X : Fin 8 → MvPolynomial (Fin 8) K)).coeff (unsupportedExp r) = (weightedConstraintMat n).mulVec q r := by
  simp only [quadraticValue, algebraMap_eq, mul_sum,
    coeff_sum, Matrix.mulVec, dotProduct]
  apply sum_congr rfl
  intro j _
  have he : normal n *
      (C (q j) * X (quadraticPairs j).1 * X (quadraticPairs j).2) =
      C (q j) * (normal n * X (quadraticPairs j).1 *
        X (quadraticPairs j).2) := by ring
  rw [he, coeff_C_mul, weighted_coeff_column, mul_comm]
omit [CharZero K] in
private theorem weighted_constraint_of_supported (n : Fin 8 → K) (q : Fin 36 → K) (hs : SquareSupported (normal n *
      quadraticValue q (X : Fin 8 → MvPolynomial (Fin 8) K))) : (weightedConstraintMat n).mulVec q = 0 := by
  funext r
  change (weightedConstraintMat n).mulVec q r = 0
  rw [← weighted_coeff]
  by_contra h
  exact unsupported_not_square r (hs _ h)
private theorem face_decomposition (n : Fin 8 → K) (hn : ∀ i, n i ≠ 0)
    (P : MvPolynomial (Fin 8) K) (hh : P.IsHomogeneous 3) (hs : SquareSupported P)
    (hv : ∀ y : Fin 8 → K, (∑ i, n i * y i) = 0 → eval y P = 0) : ∃ c : Fin 3 → K, P = ∑ d, C (c d) *
        (squareSum d 0 (fun v => C (n v) * X v) ^ 3 + squareSum d 1 (fun v => C (n v) * X v) ^ 3) := by
  obtain ⟨q, hq, he⟩ := NormalDivisibility.exists_homogeneous_quotient
    (by decide : 0 < 3) (normal_homogeneous n) hh
    (NormalDivisibility.normal_dvd_of_eval_zero n (hn 0) P hv)
  have heq := quad_expansion q hq
  have hsq : SquareSupported (normal n *
      quadraticValue (quadCoeff q) (X : Fin 8 → MvPolynomial (Fin 8) K)) := by
    rw [← heq, ← he]
    exact hs
  obtain ⟨c, hc⟩ := weighted_cubic_decomposition n hn (quadCoeff q)
    (weighted_constraint_of_supported n (quadCoeff q) hsq)
  refine ⟨c, ?_⟩
  rw [he, heq]
  simpa only [normal, algebraMap_eq] using
    hc (MvPolynomial (Fin 8) K) (X : Fin 8 → MvPolynomial (Fin 8) K)

end Cubic

section Coupling
variable {K : Type*} [Field K]
private def tri : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]
private theorem erase_tri (i : Fin 4) : (univ : Finset (Fin 4)).erase i = {tri i 0, tri i 1, tri i 2} := by
  revert i
  decide +kernel
private def im (f : Fin 8) (k : Fin 6) (j : Fin 4) : Fin 16 :=
  faceMask f (slotMask k j)
private def wt (n : Fin 8 → Fin 8 → K) (f : Fin 8) (k : Fin 6) (v : Fin 16) : K :=
  ∑ j, if im f k j = v then n f (slotMask k j) else 0
private def lin (n : Fin 8 → Fin 8 → K) (f : Fin 8) (k : Fin 6) : MvPolynomial (Fin 16) K :=
  ∑ j, C (n f (slotMask k j)) * X (im f k j)
private theorem lin_deriv (n : Fin 8 → Fin 8 → K) (f : Fin 8) (k : Fin 6)
    (v : Fin 16) : pderiv v (lin n f k) = C (wt n f k v) := by
  simp [lin, wt, pderiv_X, Pi.single_apply, apply_ite]
private theorem wt_at (n : Fin 8 → Fin 8 → K) (f : Fin 8) (k : Fin 6)
    (j : Fin 4) : wt n f k (im f k j) = n f (slotMask k j) := by
  have hi : Function.Injective (im f k) :=
    (faceMask_injective f).comp (slotMask_injective k)
  simp [wt, hi.eq_iff]
private theorem cube_deriv (L : MvPolynomial (Fin 16) K) (a : Fin 16 → K)
    (hL : ∀ v, pderiv v L = C (a v)) (u v w : Fin 16) :
    pderiv w (pderiv v (pderiv u (L ^ 3))) = C (6 * a u * a v * a w) := by
  simp only [pderiv_pow, hL, pderiv_mul, pderiv_C, Derivation.map_natCast,
    Nat.reduceSub, pow_one, mul_zero, zero_mul, zero_add, add_zero]
  simp only [map_mul, map_ofNat]
  ring
private theorem geom : ∀ (q : Fin 24) (i : Fin 4) (f : Fin 8) (k : Fin 6), (f = firstFace q ∧ k = firstSlot q) ∨
    (f = secondFace q ∧ k = secondSlot q) ∨ ∃ j : Fin 3, ∀ h : Fin 4, im f k h ≠
      im (firstFace q) (firstSlot q) (tri i j) := by
  decide +kernel
private def tp (n : Fin 8 → Fin 8 → K) (q : Fin 24) (i : Fin 4) (f : Fin 8) (k : Fin 6) : K :=
  let v := fun j => im (firstFace q) (firstSlot q) (tri i j)
  wt n f k (v 0) * wt n f k (v 1) * wt n f k (v 2)
private theorem tp_first (n : Fin 8 → Fin 8 → K) (q : Fin 24) (i : Fin 4) : tp n q i (firstFace q) (firstSlot q) =
      ∏ j ∈ univ.erase i, n (firstFace q) (slotMask (firstSlot q) j) := by
  simp only [tp, wt_at]
  rw [erase_tri]
  fin_cases i <;> simp [tri, mul_assoc]
private theorem tp_second (n : Fin 8 → Fin 8 → K) (q : Fin 24) (i : Fin 4) : tp n q i (secondFace q) (secondSlot q) =
      ∏ j ∈ univ.erase i, n (secondFace q) (slotMask (secondSlot q) j) := by
  have hh (j : Fin 4) : im (firstFace q) (firstSlot q) j =
      im (secondFace q) (secondSlot q) j :=
    square_masks_agree q j
  simp only [tp, hh, wt_at]
  rw [erase_tri]
  fin_cases i <;> simp [tri, mul_assoc]
private theorem tp_zero (n : Fin 8 → Fin 8 → K) (q : Fin 24) (i : Fin 4) (f : Fin 8) (k : Fin 6)
    (hf : ¬ (f = firstFace q ∧ k = firstSlot q)) (hg : ¬ (f = secondFace q ∧ k = secondSlot q)) : tp n q i f k = 0 := by
  obtain h | h | ⟨j, hj⟩ := geom q i f k
  · exact (hf h).elim
  · exact (hg h).elim
  have hz : wt n f k
      (im (firstFace q) (firstSlot q) (tri i j)) = 0 := by
    simp [wt, hj]
  fin_cases j <;> simp_all [tp]
private def axis (k : Fin 6) : Fin 3 := ⟨k.val / 2, by omega⟩
private theorem decomposition_global (n : Fin 8 → Fin 8 → K) (c : Fin 8 → Fin 3 → K) (f : Fin 8) :
    rename (faceMask f) (∑ d, C (c f d) * (squareSum d 0 (fun v => C (n f v) * X v) ^ 3 +
        squareSum d 1 (fun v => C (n f v) * X v) ^ 3)) = ∑ k, C (c f (axis k)) * lin n f k ^ 3 := by
  norm_num [squareSum, lin, im, axis, slotMask,
    Fin.sum_univ_succ, map_sum, map_mul, map_pow, map_add]
  ring
private theorem tp_pair (n : Fin 8 → Fin 8 → K) (q : Fin 24) (i : Fin 4) (f : Fin 8) (k : Fin 6) : tp n q i f k =
      (if f = firstFace q ∧ k = firstSlot q then ∏ j ∈ univ.erase i, n (firstFace q)
          (slotMask (firstSlot q) j) else 0) + (if f = secondFace q ∧ k = secondSlot q then
        ∏ j ∈ univ.erase i, n (secondFace q) (slotMask (secondSlot q) j) else 0) := by
  have hne := incident_faces_ne q
  by_cases hf : f = firstFace q ∧ k = firstSlot q
  · rcases hf with ⟨rfl, rfl⟩
    simp [hne, tp_first]
  · by_cases hg : f = secondFace q ∧ k = secondSlot q
    · rcases hg with ⟨rfl, rfl⟩
      simp [hne.symm, tp_second]
    · simp [hf, hg, tp_zero n q i f k hf hg]
private theorem coupling [CharZero K] (n : Fin 8 → Fin 8 → K) (c : Fin 8 → Fin 3 → K) (hz : (∑ f : Fin 8, ∑ k : Fin 6,
      C (faceSign (K := K) f * c f (axis k)) * lin n f k ^ 3) = 0)
    (q : Fin 24) (i : Fin 4) :
    faceSign (K := K) (firstFace q) *
      c (firstFace q) (axis (firstSlot q)) *
      (∏ j ∈ univ.erase i, n (firstFace q)
        (slotMask (firstSlot q) j)) =
    -(faceSign (K := K) (secondFace q) *
      c (secondFace q) (axis (secondSlot q))) *
      (∏ j ∈ univ.erase i, n (secondFace q)
        (slotMask (secondSlot q) j)) := by
  let v := fun j => im (firstFace q) (firstSlot q) (tri i j)
  have hh := congrArg (fun P : MvPolynomial (Fin 16) K =>
    (pderiv (v 2) (pderiv (v 1) (pderiv (v 0) P))).coeff 0) hz
  simp only [map_sum, pderiv_C_mul,
    cube_deriv (lin n _ _) (wt n _ _) (lin_deriv n _ _),
    map_zero, coeff_sum, ← map_mul, coeff_C, ite_true] at hh
  have hh' : (∑ f : Fin 8, ∑ k : Fin 6,
      (faceSign (K := K) f * c f (axis k)) * (6 * tp n q i f k)) = 0 := by
    simpa [tp, v, mul_assoc] using hh
  simp_rw [tp_pair] at hh'
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, ite_and] at hh'
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true] at hh'
  linear_combination hh' / 6
private theorem classified_zero [CharZero K] (n : Fin 8 → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (M : Fin 8 → MvPolynomial (Fin 8) K) (c : Fin 8 → Fin 3 → K)
    (hdec : ∀ f, M f = ∑ d, C (c f d) * (squareSum d 0 (fun v => C (n f v) * X v) ^ 3 +
        squareSum d 1 (fun v => C (n f v) * X v) ^ 3)) (hclosed : ∑ f : Fin 8, C (faceSign (K := K) f) *
      rename (faceMask f) (M f) = 0)
    (hnp : ∀ q : Fin 24, ¬ ∃ lam : K, lam ≠ 0 ∧ ∀ j,
      n (secondFace q) (slotMask (secondSlot q) j) =
        lam * n (firstFace q)
          (slotMask (firstSlot q) j)) : M = 0 := by
  have hz : (∑ f : Fin 8, ∑ k : Fin 6,
      C (faceSign (K := K) f * c f (axis k)) * lin n f k ^ 3) = 0 := by
    calc
      _ = ∑ f : Fin 8, C (faceSign (K := K) f) *
          rename (faceMask f) (M f) := by
        apply sum_congr rfl
        intro f _
        rw [hdec f, decomposition_global, mul_sum]
        apply sum_congr rfl
        intro k _
        rw [map_mul, mul_assoc]
      _ = 0 := hclosed
  have hs (f : Fin 8) : faceSign (K := K) f ≠ 0 := by
    intro h
    have hh := faceSign_sq (K := K) f
    simp [h] at hh
  have hp (q : Fin 24) :
      c (firstFace q) (axis (firstSlot q)) = 0 ∧
      c (secondFace q) (axis (secondSlot q)) = 0 := by
    have hf : c (firstFace q) (axis (firstSlot q)) = 0 := by
      by_contra hc
      exact hnp q (coupled_proportionality _ _
        (fun _ => hn _ _) (fun _ => hn _ _) _ _
        (mul_ne_zero (hs _) hc) (coupling n c hz q))
    refine ⟨hf, ?_⟩
    have he := coupling n c hz q 0
    simp only [hf, mul_zero, zero_mul] at he
    have hm : (∏ j ∈ (univ : Finset (Fin 4)).erase 0,
        n (secondFace q)
          (slotMask (secondSlot q) j)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun _ _ => hn _ _)
    have hh := (mul_eq_zero.mp he.symm).resolve_right hm
    exact (mul_eq_zero.mp (neg_eq_zero.mp hh)).resolve_left (hs _)
  have hc (f : Fin 8) (d : Fin 3) : c f d = 0 := by
    let k : Fin 6 := ⟨2 * d.val, by omega⟩
    have hk : axis k = d := by
      apply Fin.ext
      dsimp [axis, k]
      omega
    obtain ⟨q, hq, _⟩ := local_incidence_complete f k
    obtain hq | hq := hq
    · simpa [hq.1, hq.2, hk] using (hp q).1
    · simpa [hq.1, hq.2, hk] using (hp q).2
  funext f
  simp [hdec f, hc]

/-- Coupled ambient cubic restriction is injective outside all shared-square proportionality loci. -/
public theorem coupled_cubic_injective_of_not_proportional [CharZero K] (n : Fin 8 → Fin 8 → K) (hn : ∀ f i, n f i ≠ 0)
    (M : Fin 8 → MvPolynomial (Fin 8) K) (hM : IsCoupledCubicBoundary M)
    (hv : ∀ f y, (∑ i, n f i * y i) = 0 → eval y (M f) = 0) (hnp : ∀ q : Fin 24, ¬ ∃ lam : K, lam ≠ 0 ∧ ∀ j,
      n (secondFace q) (slotMask (secondSlot q) j) = lam * n (firstFace q) (slotMask (firstSlot q) j)) : M = 0 := by
  classical
  obtain ⟨m, hm, rfl⟩ := hM
  choose c hc using fun f => face_decomposition (n f) (hn f) (ambientCoboundary m f)
    (boundary_homogeneous m hm f) (boundary_supported m f) (hv f)
  exact classified_zero n hn (ambientCoboundary m) c hc (boundary_closed m) hnp

end Coupling

private theorem linear_ne_zero {σ K : Type*} [Field K]
    (a : σ) (g : MvPolynomial σ K) (ha : a ∉ g.vars) : X a - g ≠ 0 := by
  intro h
  have h' := congrArg (pderiv a) h
  simp [pderiv_eq_zero_of_notMem_vars ha] at h'

/-- Two coordinate-linear equations with independent leading coordinates have only units as common divisors. No
primality hypothesis is necessary. -/
public theorem mvPoly_isUnit_of_dvd_linear_pair {σ K : Type*} [Field K]
    (a b : σ) (hab : a ≠ b) (g₁ g₂ p : MvPolynomial σ K) (ha₁ : a ∉ g₁.vars) (ha₂ : a ∉ g₂.vars)
    (_hb₁ : b ∉ g₁.vars) (hb₂ : b ∉ g₂.vars) (h₁ : p ∣ X a - g₁) (h₂ : p ∣ X b - g₂) : IsUnit p := by
  classical
  have hg : g₂.degreeOf a = 0 := by
    simpa only [mem_vars_iff_degreeOf_ne_zero, ne_eq, not_not] using ha₂
  obtain ⟨q, hq⟩ := h₂
  have hz := linear_ne_zero b g₂ hb₂
  have hp : p ≠ 0 := left_ne_zero_of_mul (hq ▸ hz)
  have hq₀ : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hz)
  have hd : (X b - g₂).degreeOf a = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa [degreeOf_X, hab, hg]
      using degreeOf_sub_le a (X b : MvPolynomial σ K) g₂
  have hd' : p.degreeOf a = 0 := by
    rw [hq, degreeOf_mul_eq hp hq₀] at hd
    omega
  have hpa : a ∉ p.vars := by simp [mem_vars_iff_degreeOf_ne_zero, hd']
  obtain ⟨r, hr⟩ := h₁
  have he := congrArg (pderiv a) hr
  have hdiv : p ∣ 1 := ⟨pderiv a r, by
    simpa [pderiv_eq_zero_of_notMem_vars ha₁,
      pderiv_eq_zero_of_notMem_vars hpa, pderiv_mul] using he⟩
  exact isUnit_of_dvd_one hdiv
private theorem localization_no_prime_of_source {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (s x y : R) (hxy : ∀ q : R, Prime q → q ∣ x → q ∣ y → IsUnit (algebraMap R (Localization.Away s) q))
    (p : Localization.Away s) (hp : Prime p) (hx : p ∣ algebraMap R (Localization.Away s) x)
    (hy : p ∣ algebraMap R (Localization.Away s) y) : False := by
  let f := IsLocalization.toLocalizationMap (Submonoid.powers s) (Localization.Away s)
  obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj s p
  have hu : IsUnit (algebraMap R (Localization.Away s) s ^ k) :=
    IsLocalization.Away.algebraMap_pow_isUnit s k
  have hir : Irreducible (f r) := by
    change Irreducible (algebraMap R (Localization.Away s) r)
    rw [← hr]
    exact (irreducible_mul_isUnit hu).mpr hp.irreducible
  obtain ⟨u, q, huq, hq, hru⟩ :=
    f.eq_isUnit_map_mul_irreducible_of_irreducible_map hir
  have hqu : ¬ IsUnit (f q) := by
    intro h
    apply hir.not_isUnit
    rw [hru, map_mul]
    exact huq.mul h
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hqd (z : R) (hz : p ∣ algebraMap R (Localization.Away s) z) : q ∣ z := by
    have hmap : f q ∣ f z := by
      apply dvd_trans ?_ hz
      apply hu.dvd_mul_right.mp
      rw [hr, hru]
      change f q ∣ f (u * q)
      rw [map_mul]
      exact dvd_mul_left _ _
    obtain ⟨t, ht, hqt⟩ := f.map_dvd_map.mp hmap
    exact (hqp.dvd_mul.mp hqt).resolve_left fun h =>
      hqu (isUnit_of_dvd_unit (map_dvd f h) (f.map_units ⟨t, ht⟩))
  exact hqu (hxy q hqp (hqd x hx) (hqd y hy))

/-- The coordinate pair has no common prime element after arbitrary localization. The inverted polynomial may
involve either leading variable. -/
public theorem loc_no_prime_dvd_linear_pair {σ K : Type*} [Field K] (s : MvPolynomial σ K) (_hs : s ≠ 0)
    (a b : σ) (hab : a ≠ b) (g₁ g₂ : MvPolynomial σ K) (ha₁ : a ∉ g₁.vars) (ha₂ : a ∉ g₂.vars)
    (hb₁ : b ∉ g₁.vars) (hb₂ : b ∉ g₂.vars) (p : Localization.Away s) (hp : Prime p)
    (h₁ : p ∣ algebraMap _ (Localization.Away s) (X a - g₁))
    (h₂ : p ∣ algebraMap _ (Localization.Away s) (X b - g₂)) : False := by
  apply localization_no_prime_of_source s (X a - g₁) (X b - g₂) ?_ p hp h₁ h₂
  intro q _ hq₁ hq₂
  exact (mvPoly_isUnit_of_dvd_linear_pair a b hab g₁ g₂ q
    ha₁ ha₂ hb₁ hb₂ hq₁ hq₂).map (algebraMap _ _)

/-! The star rooted on the square with masks `0,1,2,3`.
Coordinates `0,...,3` are `A`; `4,5,6` are the free entries of `B`;
`7,8,9` are the free entries of `C`; coordinate `10` is the remaining
star vertex. Only the two solved entries require denominators. -/
/-- Numerators of the two antipodal solves, before any localization. -/
@[expose] public def solveNumerator (c : Fin 2) : MvPolynomial (Fin 11) ℚ :=
  if c = 0 then X 1 * X 6 - X 2 * X 5 + X 3 * X 4
  else X 1 * X 9 - X 2 * X 8 + X 3 * X 7
/-- Inverting this product makes all twelve square entries and solve pivots units. -/
@[expose] public def starDenominator : MvPolynomial (Fin 11) ℚ :=
  (∏ i, X i) * solveNumerator 0 * solveNumerator 1
/-- The torus chart is a localization of the eleven-variable polynomial ring. -/
public abbrev StarRing := Localization.Away starDenominator
/-- The eleven free star coordinates, in the torus ring. -/
@[expose] public def z (i : Fin 11) : StarRing :=
  algebraMap (MvPolynomial (Fin 11) ℚ) StarRing (X i)

/-- The chart denominator is nonzero, as witnessed by setting every coordinate to one. -/
public theorem starDenominator_ne_zero : starDenominator ≠ 0 := by
  intro h
  have he := congrArg (eval (fun _ => (1 : ℚ))) h
  norm_num [starDenominator, solveNumerator, Fin.prod_univ_succ] at he

/-- All eleven free torus values are invertible. -/
public theorem z_isUnit (i : Fin 11) : IsUnit (z i) := by
  apply IsLocalization.Away.isUnit_of_dvd (S := StarRing) starDenominator
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_prod_of_mem (fun j : Fin 11 => (X j : MvPolynomial (Fin 11) ℚ))
      (mem_univ i)) _) _
/-- The common square and the two adjacent opposite squares. -/
@[expose] public def starA : Fin 4 → StarRing := ![z 0, z 1, z 2, z 3]
/-- Opposite squares with their fourth entries solved individually. -/
@[expose] public def starOpposite (c : Fin 2) : Fin 4 → StarRing :=
  if c = 0 then ![z 4, z 5, z 6,
    (z 1 * z 6 - z 2 * z 5 + z 3 * z 4) * Ring.inverse (z 0)]
  else ![z 7, z 8, z 9,
    (z 1 * z 9 - z 2 * z 8 + z 3 * z 7) * Ring.inverse (z 0)]
/-- The restricted BKP normal on the common square, in increasing mask order. -/
@[expose] public def squareNormal {R : Type*} [CommRing R] (B : Fin 4 → R) : Fin 4 → R := ![B 3, -B 2, B 1, -B 0]

/-- Every entry of the three squares is a unit, including the two solved entries. -/
public theorem bkp_star_torus_units : (∀ i, IsUnit (starA i)) ∧ ∀ c i, IsUnit (starOpposite c i) := by
  have hn (c : Fin 2) : IsUnit (algebraMap _ StarRing (solveNumerator c)) := by
    apply IsLocalization.Away.isUnit_of_dvd (S := StarRing) starDenominator
    fin_cases c
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  constructor
  · intro i
    fin_cases i <;> exact z_isUnit _
  · intro c i
    have hu := (hn c).mul (z_isUnit 0).ringInverse
    fin_cases c <;> fin_cases i <;>
      first | exact z_isUnit _ | simpa [starOpposite, solveNumerator, z] using hu
/-- Completion of the eleven free coordinates to the entire BKP four-cube. -/
@[expose] public def starPoint : Fin 16 → StarRing :=
  completion z (Ring.inverse (z 0))

/-- The star parametrization satisfies all eight BKP equations. -/
public theorem starPoint_solution (f : Fin 8) : quadric (fun i ↦ starPoint (faceMask f i)) = 0 :=
  completion_solution z _ (Ring.mul_inverse_cancel _ (z_isUnit 0)) f

/-- The common and opposite squares are actual restrictions of the same star. -/
public theorem starPoint_squares : (∀ i, starPoint (![0, 1, 2, 3] i) = starA i) ∧
    (∀ i, starPoint (![4, 5, 6, 7] i) = starOpposite 0 i) ∧
    (∀ i, starPoint (![8, 9, 10, 11] i) = starOpposite 1 i) := by
  constructor
  · intro i
    fin_cases i <;> rfl
  constructor <;> intro i <;> fin_cases i <;>
    dsimp [starPoint, starOpposite, completion] <;> ring

/-- The antipodal equation is precisely orthogonality on either square. -/
public theorem bkp_face_normal_orthogonality {R : Type*} [CommRing R] (A B : Fin 4 → R) :
    (∑ i, squareNormal B i * A i) = A 0 * B 3 - A 1 * B 2 + A 2 * B 1 - A 3 * B 0 := by
  simp [squareNormal, Fin.sum_univ_succ]
  ring

/-- Both star face equations give the asserted orthogonality identities. -/
public theorem bkp_star_normals_orthogonal (c : Fin 2) : ∑ i, squareNormal (starOpposite c) i * starA i = 0 := by
  rw [bkp_face_normal_orthogonality]
  have hu := Ring.mul_inverse_cancel (z 0) (z_isUnit 0)
  fin_cases c <;> norm_num [starA, starOpposite]
  · linear_combination (z 1 * z 6 - z 2 * z 5 + z 3 * z 4) * hu
  · linear_combination (z 1 * z 9 - z 2 * z 8 + z 3 * z 7) * hu
/-- Ordinary two by two proportionality minors. -/
@[expose] public def normalMinor {R : Type*} [CommRing R] (n m : Fin 4 → R) (i j : Fin 4) : R := n i * m j - n j * m i

/-- The two minors used in the non-divisoriality proof need no global clearing. -/
public theorem bkp_star_two_minors : normalMinor (squareNormal (starOpposite 0)) (squareNormal (starOpposite 1)) 3 2 =
      -(z 4 * z 8 - z 5 * z 7) ∧ normalMinor (squareNormal (starOpposite 0)) (squareNormal (starOpposite 1)) 3 1 =
      z 4 * z 9 - z 6 * z 7 := by
  simp [normalMinor, squareNormal, starOpposite]
  ring
/-- The coordinate targets use only `B₀,B₁,B₂,C₀`; neither free coordinate `C₁ = z 8` nor `C₂ = z 9` occurs. -/
@[expose] public def proportionalTarget (c : Fin 2) : StarRing :=
  (if c = 0 then z 5 else z 6) * z 7 * Ring.inverse (z 4)

/-- In the torus ring the selected minors are unit multiples of two independent coordinate equations. Each minor
retains its own unit factor. -/
public theorem bkp_star_minor_coordinates :
    normalMinor (squareNormal (starOpposite 0)) (squareNormal (starOpposite 1)) 3 2 =
      -z 4 * (z 8 - proportionalTarget 0) ∧
    normalMinor (squareNormal (starOpposite 0)) (squareNormal (starOpposite 1)) 3 1 =
      z 4 * (z 9 - proportionalTarget 1) := by
  have hu := Ring.mul_inverse_cancel (z 4) (z_isUnit 4)
  rw [bkp_star_two_minors.1, bkp_star_two_minors.2]
  norm_num only [proportionalTarget, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  constructor
  · linear_combination -(z 5 * z 7) * hu
  · linear_combination (z 6 * z 7) * hu

/-- No prime element of the torus chart divides all proportionality minors. -/
public theorem bkp_proportional_no_prime_divisor (p : StarRing) (hp : Prime p) (h : ∀ i j, p ∣ normalMinor
      (squareNormal (starOpposite 0)) (squareNormal (starOpposite 1)) i j) : False := by
  let m₁ : MvPolynomial (Fin 11) ℚ := X 4 * X 8 - X 5 * X 7
  let m₂ : MvPolynomial (Fin 11) ℚ := X 4 * X 9 - X 6 * X 7
  have h₁ : p ∣ algebraMap _ StarRing m₁ := by
    simpa only [bkp_star_two_minors.1, dvd_neg, m₁, map_sub, map_mul, z] using h 3 2
  have h₂ : p ∣ algebraMap _ StarRing m₂ := by
    simpa only [bkp_star_two_minors.2, m₂, map_sub, map_mul, z] using h 3 1
  apply localization_no_prime_of_source starDenominator m₁ m₂ ?_ p hp h₁ h₂
  intro q hq hq₁ hq₂
  obtain ⟨r, hr⟩ := hq₂
  have hm₂ : m₂ ≠ 0 := by
    intro he
    have hd := congrArg (pderiv (9 : Fin 11)) he
    simp [m₂, pderiv_X] at hd
  have hd : m₂.degreeOf 8 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_sub_le 8 (X 4 * X 9 : MvPolynomial (Fin 11) ℚ)
      (X 6 * X 7)).trans
    norm_num [degreeOf_mul_X_of_ne, degreeOf_X]
  have hqd : q.degreeOf 8 = 0 := by
    rw [hr, degreeOf_mul_eq hq.ne_zero (right_ne_zero_of_mul (hr ▸ hm₂))] at hd
    omega
  have hqa : (8 : Fin 11) ∉ q.vars := by
    simp [mem_vars_iff_degreeOf_ne_zero, hqd]
  obtain ⟨t, ht⟩ := hq₁
  have he := congrArg (pderiv (8 : Fin 11)) ht
  have hq4 : q ∣ X 4 := ⟨pderiv 8 t, by
    simpa [m₁, pderiv_mul, pderiv_X, pderiv_eq_zero_of_notMem_vars hqa] using he⟩
  exact isUnit_of_dvd_unit (map_dvd (algebraMap _ StarRing) hq4) (z_isUnit 4)

/-! An explicit sharpness control at the regular all-ones torus point. -/
/-- The square cubic used on the four squares fixing global axes one and two. -/
@[expose] public def sharpSquareCube : MvPolynomial (Fin 4) ℚ :=
  (X 0 - X 1 - X 2 + X 3) ^ 3
/-- A common square primitive, with its four explicit coefficients. -/
@[expose] public def sharpPrimitive (q : Fin 24) : MvPolynomial (Fin 4) ℚ :=
  if q = 12 ∨ q = 15 then sharpSquareCube
  else if q = 13 ∨ q = 14 then -sharpSquareCube else 0
/-- The corresponding opposite-square cubic on a single facet. -/
@[expose] public def sharpCubic : MvPolynomial (Fin 8) ℚ :=
  (X 0 - X 1 - X 4 + X 5) ^ 3 + (X 2 - X 3 - X 6 + X 7) ^ 3
/-- The nonzero ambient tuple has precisely four nonzero components. -/
@[expose] public def sharpBoundary : Fin 8 → MvPolynomial (Fin 8) ℚ :=
  ![0, 0, sharpCubic, -sharpCubic, sharpCubic, -sharpCubic, 0, 0]
/-- An explicit rational BKP torus point. -/
@[expose] public def sharpPoint (_ : Fin 16) : ℚ := 1
/-- The eight ordinary derivatives of the BKP quadric at any rational point. -/
@[expose] public def pointNormal (a : Fin 16 → ℚ) (f : Fin 8) : Fin 8 → ℚ :=
  let x := fun i ↦ a (faceMask f i)
  ![x 7, -x 6, x 5, -x 4, -x 3, x 2, -x 1, x 0]
private theorem sharp_coboundary : ambientCoboundary sharpPrimitive = sharpBoundary := by
  funext f
  fin_cases f <;>
    norm_num [ambientCoboundary, sharpPrimitive, sharpBoundary, sharpCubic,
      sharpSquareCube, firstFace, secondFace,
      firstSlot, secondSlot,
      slotSign, slotMask,
      Fin.sum_univ_succ, map_pow, map_add, map_sub] <;> ring
private theorem sharp_homogeneous : ∀ q, (sharpPrimitive q).IsHomogeneous 3 := by
  have h : sharpSquareCube.IsHomogeneous 3 := by
    exact (((isHomogeneous_X ℚ (0 : Fin 4)).sub
      (isHomogeneous_X ℚ 1)).sub (isHomogeneous_X ℚ 2) |>.add
      (isHomogeneous_X ℚ 3)).pow 3
  intro q
  fin_cases q <;> simp only [sharpPrimitive] <;> norm_num <;>
    first | exact h | exact h.neg | exact isHomogeneous_zero _ _ _
private theorem sharp_nonzero : sharpBoundary ≠ 0 := by
  intro h
  have he := congrArg (fun p : Fin 8 → MvPolynomial (Fin 8) ℚ ↦
    eval (fun i ↦ if i = 0 then 1 else 0) (p 2)) h
  norm_num [sharpBoundary, sharpCubic] at he
private theorem sharp_vanish (f : Fin 8) (x : Fin 8 → ℚ) (hx : ∑ i, pointNormal sharpPoint f i * x i = 0) :
    eval x (sharpBoundary f) = 0 := by
  have ht : x 0 - x 1 + x 2 - x 3 - x 4 + x 5 - x 6 + x 7 = 0 := by
    norm_num [pointNormal, sharpPoint, Fin.sum_univ_succ] at hx
    linear_combination hx
  have hc : eval x sharpCubic = 0 := by
    simp only [sharpCubic, map_add, map_sub, map_pow, eval_X]
    linear_combination ((x 0 - x 1 - x 4 + x 5) ^ 2 -
      (x 0 - x 1 - x 4 + x 5) * (x 2 - x 3 - x 6 + x 7) +
      (x 2 - x 3 - x 6 + x 7) ^ 2) * ht
  fin_cases f <;> simp [sharpBoundary, hc]

/-- A regular rational torus point with proportional restricted normals and a nonzero coupled cubic kernel. -/
public theorem proportional_normal_nonzero_kernel : IsCoupledCubicBoundary sharpBoundary ∧ sharpBoundary ≠ 0 ∧
    (∀ v, sharpPoint v ≠ 0) ∧ (∀ f, quadric (fun i ↦ sharpPoint (faceMask f i)) = 0) ∧
    (∀ f i, pointNormal sharpPoint f i ≠ 0) ∧ (∀ i, pointNormal sharpPoint (firstFace 12) (slotMask (firstSlot 12) i) =
      pointNormal sharpPoint (secondFace 12) (slotMask (secondSlot 12) i)) ∧
    ∀ f x, (∑ i, pointNormal sharpPoint f i * x i = 0) → eval x (sharpBoundary f) = 0 := by
  refine ⟨⟨sharpPrimitive, sharp_homogeneous, sharp_coboundary⟩, sharp_nonzero,
    ?_, ?_, ?_, ?_, sharp_vanish⟩
  · intro v
    norm_num [sharpPoint]
  · intro f
    norm_num [quadric, sharpPoint]
  · intro f i
    fin_cases i <;> norm_num [pointNormal, sharpPoint]
  · intro i
    fin_cases i <;> norm_num [pointNormal, sharpPoint, firstFace,
      secondFace, firstSlot,
      secondSlot, slotMask]
end
end IntegrableSystems.Variational.VBKP.ConjH.ProportionalLocus
