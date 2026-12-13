module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianGluing

/-!
# A single formal Schwarzian star exchange

A centered assignment solves the eight actual cleared face equations and fixes
an ordered list of eleven vertices. If a face contains one new vertex and all
its other vertices occur in that list, its equation exchanges the new vertex
with any one of the old vertices on that face. Nonvanishing of the two actual
face slopes proves that the new vertex is a formal coordinate. Straightening
inverts that coordinate, preserving every other free variable and all eight
equations. The construction uses no completion formula.

No characteristic-zero hypothesis is needed for an exchange. Only the regular
slopes from the simultaneous locus enter the inverse-coordinate construction.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianStarSwap

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (slot free)

variable {K : Type*} [Field K]

/-- A centered solution parametrized by an ordered list of eleven vertices.
The components are deviations from the fixed point `x`. -/
structure Assignment (x : Fin 16 → K) (b : Fin 11 → CubeVertex) where
  val : CubeVertex → FormalCorner.Star K
  centered : ∀ w, constantCoeff (val w) = 0
  fixes : ∀ i, val (b i) = X i
  solves : ∀ f, FormalSchwarzianCell.cleared
    (fun j ↦ C (FormalSchwarzianEight.face x f j) + val (slot f j)) = 0

/-- Substitution by centered components preserves the constant coefficient. -/
theorem constant_subst {σ τ : Type*} [Finite σ]
    (a : σ → MvPowerSeries τ K) (ha : ∀ i, constantCoeff (a i) = 0)
    (R : MvPowerSeries σ K) : constantCoeff (subst a R) = constantCoeff R := by
  have hz := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha
    (f := R - C (constantCoeff R)) (by simp)
  simpa only [subst_sub (hasSubst_of_constantCoeff_zero ha), subst_C,
    map_sub, constantCoeff_C, sub_eq_zero] using hz

/-- An algebra automorphism preserves the ideal of series with zero constant.
This also applies to the inverse straightening automorphism. -/
theorem equiv_centered {σ : Type*} (e : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K)
    {R : MvPowerSeries σ K} (hR : constantCoeff R = 0) :
    constantCoeff (e R) = 0 := by
  by_contra hn
  have hu : IsUnit (e R) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
  have hv : IsUnit R := by simpa using hu.map e.symm.toRingHom
  have := isUnit_iff_constantCoeff.mp hv
  simp [hR] at this

/-- The unscaled translated face equation. Its slopes are the actual slopes of
the cleared polynomial, before the normalization used by the gluing theorem. -/
def raw (x : Fin 16 → K) (f : Fin 8) : FormalCell.Series K :=
  FormalSchwarzianNormalization.affine (FormalSchwarzianEight.face x f)
    (fun _ ↦ 1) FormalSchwarzianNormalization.polynomial

/-- Expanding the unscaled translation introduces only genuine deviations. -/
theorem raw_eq (x : Fin 16 → K) (f : Fin 8) : raw x f =
    FormalSchwarzianCell.cleared
      (fun j ↦ C (FormalSchwarzianEight.face x f j) + X j) := by
  simp [raw, FormalSchwarzianNormalization.affine,
    FormalSchwarzianNormalization.polynomial, FormalSchwarzianCell.cleared]

/-- Pulling the translated equation back along an assignment is exactly the
cleared equation appearing in `Assignment.solves`. -/
theorem subst_raw (x : Fin 16 → K) (a : CubeVertex → FormalCorner.Star K)
    (ha : ∀ w, constantCoeff (a w) = 0) (f : Fin 8) :
    subst (fun j ↦ a (slot f j)) (raw x f) =
      FormalSchwarzianCell.cleared
        (fun j ↦ C (FormalSchwarzianEight.face x f j) + a (slot f j)) := by
  have hs := hasSubst_of_constantCoeff_zero (fun j ↦ ha (slot f j))
  rw [raw_eq]
  simp only [FormalSchwarzianCell.cleared, subst_sub hs, subst_mul hs,
    subst_add hs, subst_C, subst_X hs]

/-- The first-order face equation after a centered solution substitution. -/
theorem tangent_equation (x : Fin 16 → K) (b : Fin 11 → CubeVertex)
    (A : Assignment x b) (f : Fin 8) (i : Fin 11) :
    (∑ j : Fin 8, FormalSchwarzianNormalization.slope
      (FormalSchwarzianEight.face x f) j *
        constantCoeff (pderiv i (A.val (slot f j)))) = 0 := by
  have hzero : subst (fun j ↦ A.val (slot f j)) (raw x f) = 0 := by
    rw [subst_raw x A.val A.centered, A.solves]
  have hd := congrArg (fun R : FormalCorner.Star K ↦ constantCoeff (pderiv i R)) hzero
  rw [FormalBKPCharts.substitution_chain_rule _
    (fun j ↦ A.centered (slot f j)), map_sum] at hd
  simpa only [map_mul, constant_subst _ (fun j ↦ A.centered (slot f j)),
    raw, FormalSchwarzianNormalization.original_slopes, map_zero] using hd

/-- Face data sufficient for one exchange. The six remaining face vertices
are already free and have indices different from the exchanged index. -/
structure Exchange (b : Fin 11 → CubeVertex) (i : Fin 11) (z : CubeVertex) where
  face : Fin 8
  oldSlot : Fin 8
  newSlot : Fin 8
  distinct : oldSlot ≠ newSlot
  old_eq : b i = slot face oldSlot
  new_eq : z = slot face newSlot
  retained : ∀ j, j ≠ oldSlot → j ≠ newSlot →
    ∃ k : Fin 11, k ≠ i ∧ b k = slot face j

/-- Implicit differentiation isolates two nonzero face slopes. In particular
the new coordinate has a nonzero coefficient in the exchanged old direction. -/
theorem exchange_linear_ne (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (b : Fin 11 → CubeVertex) (A : Assignment x b)
    (i : Fin 11) (z : CubeVertex) (E : Exchange b i z) :
    coeff (Finsupp.single i 1) (A.val z) ≠ 0 := by
  have hold : constantCoeff (pderiv i (A.val (slot E.face E.oldSlot))) = 1 := by
    rw [← E.old_eq, A.fixes, pderiv_X_self, map_one]
  have hrest (j : Fin 8) (hp : j ≠ E.oldSlot) (hq : j ≠ E.newSlot) :
      constantCoeff (pderiv i (A.val (slot E.face j))) = 0 := by
    obtain ⟨k, hk, hb⟩ := E.retained j hp hq
    rw [← hb, A.fixes, pderiv_X_of_ne hk, map_zero]
  have hsum := tangent_equation x b A E.face i
  rw [sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ E.oldSlot)] at hsum
  have hq : E.newSlot ∈ univ \ {E.oldSlot} := by simp [Ne.symm E.distinct]
  rw [sum_eq_add_sum_sdiff_singleton_of_mem hq] at hsum
  have hz : (∑ j ∈ (univ \ {E.oldSlot}) \ {E.newSlot},
      FormalSchwarzianNormalization.slope (FormalSchwarzianEight.face x E.face) j *
        constantCoeff (pderiv i (A.val (slot E.face j)))) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' : j ≠ E.oldSlot ∧ j ≠ E.newSlot := by simpa using hj
    rw [hrest j hj'.1 hj'.2, mul_zero]
  rw [hz, hold, mul_one, add_zero] at hsum
  intro h
  have hnew : constantCoeff (pderiv i (A.val (slot E.face E.newSlot))) = 0 := by
    rw [← E.new_eq]
    simpa [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] using h
  rw [hnew, mul_zero, add_zero] at hsum
  exact FormalSchwarzianEight.regular hx E.face E.oldSlot hsum

/-- Exchange a single old free vertex for the new vertex. Formal straightening
constructs the inverse; all other parameters and every face equation survive. -/
def swap (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (b : Fin 11 → CubeVertex) (A : Assignment x b)
    (i : Fin 11) (z : CubeVertex) (E : Exchange b i z) :
    Assignment x (Function.update b i z) := by
  let e := formalStraightening i (A.val z) (A.centered z)
    (isUnit_iff_ne_zero.mpr (exchange_linear_ne x hx b A i z E))
  refine ⟨fun w ↦ e.symm (A.val w), fun w ↦ equiv_centered e.symm (A.centered w), ?_, ?_⟩
  · intro k
    by_cases hk : k = i
    · subst k
      simp only [Function.update_self]
      exact e.injective (by simp [e])
    · rw [Function.update_of_ne hk, A.fixes]
      apply e.injective
      simpa only [AlgEquiv.apply_symm_apply] using
        (formalStraightening_X_of_ne i (A.val z) (A.centered z)
          (isUnit_iff_ne_zero.mpr (exchange_linear_ne x hx b A i z E)) k hk).symm
  · intro f
    have h := congrArg e.symm (A.solves f)
    have hC (a : K) : e.symm (C a) = C a := e.symm.commutes a
    simpa only [FormalSchwarzianCell.cleared, map_sub, map_mul, map_add,
      map_zero, hC] using h

/-- Reorder an assignment along an equivalence of the free parameter indices. -/
def reindex (x : Fin 16 → K) (b c : Fin 11 → CubeVertex)
    (A : Assignment x b) (e : Fin 11 ≃ Fin 11) (he : ∀ i, b i = c (e i)) :
    Assignment x c where
  val w := rename e (A.val w)
  centered w := by simp [A.centered]
  fixes i := by
    have h := he (e.symm i)
    simp only [Equiv.apply_symm_apply] at h
    rw [← h, A.fixes, rename_X]
    simp
  solves f := by
    have h := congrArg (rename e : FormalCorner.Star K →ₐ[K] FormalCorner.Star K) (A.solves f)
    simpa only [FormalSchwarzianCell.cleared, map_sub, map_mul, map_add,
      map_zero, rename_C] using h

/-- Equal ranges of two injective free lists allow transport of assignments.
The finite cube geometry supplies these hypotheses after three exchanges. -/
theorem assignment_of_range (x : Fin 16 → K) (b c : Fin 11 → CubeVertex)
    (hb : Function.Injective b) (hc : Function.Injective c)
    (hr : Set.range b = Set.range c) (A : Assignment x b) :
    Nonempty (Assignment x c) := by
  have h (i : Fin 11) : ∃ j, b i = c j := by
    have : b i ∈ Set.range c := hr ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj.symm⟩
  choose r h using h
  have hinj : Function.Injective r := by
    intro i j hij
    apply hb
    rw [h i, h j, hij]
  have hsurj : Function.Surjective r := by
    intro j
    have : c j ∈ Set.range b := hr.symm ▸ Set.mem_range_self j
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hc ((h i).symm.trans hi)⟩
  let e := Equiv.ofBijective r ⟨hinj, hsurj⟩
  exact ⟨reindex x b c A e h⟩

end IntegrableSystems.Variational.VBKP.FormalSchwarzianStarSwap
