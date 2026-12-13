module

public import IntegrableSystems.Variational.VBKP.FormalLinearQuotientCore
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The formal linear census quotient

The matrix kernel maps to stationary densities modulo actual supported common
boundaries, face constants and local residual squares. This map is unconditionally
injective at nonzero parameters in characteristic zero. Its surjectivity, linear
equivalence and dimension formula require exactly the explicitly stated `Spanning`
property. This module does not assert that property or import a classification
under construction.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalLinearQuotient

open Finset MvPowerSeries FormalCorner
open FormalLinearMultiplier (faceDensity residual)
open FormalCensusLinear (Col censusKernel)

variable {K : Type*} [Field K]

/-- The trivial subspace inside the solution space. -/
def trivialInSolution (p q r : K) : Submodule K (solution p q r) :=
  (trivial p q r).comap (solution p q r).subtype

/-- Actual stationary local densities modulo the actual trivial submodule. -/
abbrev SolutionQuotient (p q r : K) :=
  (solution p q r) ⧸ trivialInSolution p q r

/-- Send a stationary density to its class. -/
def classOf (p q r : K) : solution p q r →ₗ[K] SolutionQuotient p q r :=
  (trivialInSolution p q r).mkQ

/-- Equality of classes is exactly a supported common boundary decomposition. -/
theorem classOf_eq_iff (p q r : K) (L M : solution p q r) :
    classOf p q r L = classOf p q r M ↔ Trivial p q r (L.val - M.val) := by
  change (Submodule.Quotient.mk L : SolutionQuotient p q r) =
    Submodule.Quotient.mk M ↔ L - M ∈ trivialInSolution p q r
  exact Submodule.Quotient.eq (p := trivialInSolution p q r)

/-- The zero class is precisely actual triviality. -/
theorem classOf_eq_zero_iff (p q r : K) (L : solution p q r) :
    classOf p q r L = 0 ↔ Trivial p q r L.val := by
  simpa using classOf_eq_iff p q r L 0

/-- Every quotient element has an actual stationary local density representative. -/
theorem classOf_surjective (p q r : K) : Function.Surjective (classOf p q r) :=
  (trivialInSolution p q r).mkQ_surjective

/-- The canonical multiplier densities depend linearly on all 24 coefficients. -/
def densityMap (p q r : K) : (Col → K) →ₗ[K] Densities K where
  toFun h f := faceDensity p q r h f
  map_add' h k := by
    have hr (f v) : FormalLinearMultiplier.rho (h + k) f v =
        FormalLinearMultiplier.rho h f v + FormalLinearMultiplier.rho k f v := by
      simp only [FormalLinearMultiplier.rho, Pi.add_apply, add_mul]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      split_ifs <;> simp
    ext f d
    simp only [faceDensity, FormalLinearMultiplier.density,
      FormalLinearMultiplier.multiplier, FormalLinearMultiplier.localRho, hr]
    simp [FormalLinearMultiplier.linear, mul_add, map_add, sum_add_distrib, add_mul]
  map_smul' a h := by
    have hr (f v) : FormalLinearMultiplier.rho (a • h) f v =
        a * FormalLinearMultiplier.rho h f v := by
      simp [FormalLinearMultiplier.rho, mul_assoc, mul_ite, mul_sum]
    funext f
    change faceDensity p q r (a • h) f = a • faceDensity p q r h f
    simp only [faceDensity, FormalLinearMultiplier.density,
      FormalLinearMultiplier.multiplier, FormalLinearMultiplier.localRho, hr]
    have hl : FormalLinearMultiplier.linear (fun i ↦
        FormalLinearMultiplier.slopes p q r f i *
          (a * FormalLinearMultiplier.rho h f (FormalLinearMultiplier.maskSlot f i))) =
        C a * FormalLinearMultiplier.linear (fun i ↦
          FormalLinearMultiplier.slopes p q r f i *
            FormalLinearMultiplier.rho h f (FormalLinearMultiplier.maskSlot f i)) := by
      simp only [FormalLinearMultiplier.linear, mul_sum, map_mul]
      apply sum_congr rfl
      intro i _
      ring
    rw [hl, MvPowerSeries.smul_eq_C_mul]
    ring

variable [CharZero K]

/-- Every census-kernel vector gives a solution of the concrete chart equations. -/
theorem densityMap_mem_solution (p q r : K) (hpqr : p * q * r ≠ 0)
    (h : censusKernel p q r) : densityMap p q r h.val ∈ solution p q r := by
  apply (mem_solution p q r _).mpr
  intro v
  have he : (∑ f, faceSign (K := K) (facet f) •
      rename (FormalBKPCharts.slot f) (densityMap p q r h.val f)) =
      FormalLinearGluing.geometricAction p q r h.val := by
    rw [FormalLinearGluing.geometricAction_eq]
    simp [densityMap, ← MvPowerSeries.smul_eq_C_mul]
  rw [he]
  exact FormalLinearGluing.geometric_kernel_corners p q r h.val h.property
    (FormalLinearCharts.pull p q r v) (pull_residual p q r hpqr v) v

/-- The linear realization of the census kernel by actual stationary densities. -/
def realization (p q r : K) (hpqr : p * q * r ≠ 0) :
    censusKernel p q r →ₗ[K] solution p q r :=
  ((densityMap p q r).comp (censusKernel p q r).subtype).codRestrict _
    (densityMap_mem_solution p q r hpqr)

/-- The canonical linear map from the matrix kernel into the solution quotient. -/
def kernelMap (p q r : K) (hpqr : p * q * r ≠ 0) :
    censusKernel p q r →ₗ[K] SolutionQuotient p q r :=
  (classOf p q r).comp (realization p q r hpqr)

/-- No census coefficient is lost in the actual quotient. -/
theorem kernelMap_injective (p q r : K) (hpqr : p * q * r ≠ 0) :
    Function.Injective (kernelMap p q r hpqr) := by
  intro h k he
  have ht := (classOf_eq_iff p q r _ _).mp he
  obtain ⟨m, c, g, hm, hd⟩ := ht
  apply Subtype.ext
  exact FormalLinearInjectivity.faceDensity_injective p q r hpqr h.val k.val
    m hm c g hd

/-- Spanning is the sole classification assumption for the quotient equivalence.
It uses the original local variables, one supported common boundary, and local
residual-square multipliers. The representative coefficient vector must lie in
the actual eighty-row census kernel. -/
def Spanning (p q r : K) : Prop :=
  ∀ L : Densities K, L ∈ solution p q r →
    ∃ h : censusKernel p q r, ∃ (m : TwoFace → Ambient K)
      (c : Fin 8 → K) (g : Densities K), SupportedTwo m ∧ ∀ f,
        rename (FormalBKPCharts.slot f) (L f - faceDensity p q r h.val f) =
          StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
            rename (FormalBKPCharts.slot f) (residual p q r f ^ 2 * g f)

omit [CharZero K] in
/-- Spanning is equivalently a trivial difference from a canonical kernel density. -/
theorem spanning_iff (p q r : K) : Spanning p q r ↔
    ∀ L : solution p q r, ∃ h : censusKernel p q r,
      Trivial p q r (L.val - densityMap p q r h.val) := by
  constructor
  · intro hs L
    obtain ⟨h, m, c, g, hm, he⟩ := hs L.val L.property
    exact ⟨h, m, c, g, hm, he⟩
  · intro hs L hL
    obtain ⟨h, m, c, g, hm, he⟩ := hs ⟨L, hL⟩
    exact ⟨h, m, c, g, hm, he⟩

/-- Spanning supplies precisely the missing surjectivity. -/
theorem kernelMap_surjective (p q r : K) (hpqr : p * q * r ≠ 0)
    (hs : Spanning p q r) : Function.Surjective (kernelMap p q r hpqr) := by
  intro x
  obtain ⟨L, rfl⟩ := classOf_surjective p q r x
  obtain ⟨h, ht⟩ := (spanning_iff p q r).mp hs L
  exact ⟨h, ((classOf_eq_iff p q r L (realization p q r hpqr h)).mpr ht).symm⟩

/-- Conversely surjectivity of the canonical map is the exact spanning assertion. -/
theorem spanning_of_surjective (p q r : K) (hpqr : p * q * r ≠ 0)
    (hs : Function.Surjective (kernelMap p q r hpqr)) : Spanning p q r := by
  apply (spanning_iff p q r).mpr
  intro L
  obtain ⟨h, he⟩ := hs (classOf p q r L)
  exact ⟨h, (classOf_eq_iff p q r L (realization p q r hpqr h)).mp he.symm⟩

/-- The explicit remaining assumption is necessary and sufficient for surjectivity. -/
theorem spanning_iff_surjective (p q r : K) (hpqr : p * q * r ≠ 0) :
    Spanning p q r ↔ Function.Surjective (kernelMap p q r hpqr) :=
  ⟨kernelMap_surjective p q r hpqr, spanning_of_surjective p q r hpqr⟩

/-- Conditional identification of the actual density quotient with the matrix kernel. -/
def kernelEquiv (p q r : K) (hpqr : p * q * r ≠ 0) (hs : Spanning p q r) :
    censusKernel p q r ≃ₗ[K] SolutionQuotient p q r :=
  LinearEquiv.ofBijective (kernelMap p q r hpqr)
    ⟨kernelMap_injective p q r hpqr, kernelMap_surjective p q r hpqr hs⟩

/-- The equivalence sends coefficients to the canonical multiplier class. -/
theorem kernelEquiv_apply (p q r : K) (hpqr : p * q * r ≠ 0)
    (hs : Spanning p q r) (h : censusKernel p q r) :
    kernelEquiv p q r hpqr hs h = kernelMap p q r hpqr h := rfl

/-- A density's coefficient vector is unique modulo the actual trivial terms. -/
theorem representative_unique (p q r : K) (hpqr : p * q * r ≠ 0)
    (L : solution p q r) (h k : censusKernel p q r)
    (hh : Trivial p q r (L.val - densityMap p q r h.val))
    (hk : Trivial p q r (L.val - densityMap p q r k.val)) : h = k := by
  apply kernelMap_injective p q r hpqr
  exact ((classOf_eq_iff p q r L (realization p q r hpqr h)).mpr hh).symm.trans
    ((classOf_eq_iff p q r L (realization p q r hpqr k)).mpr hk)

/-- Under Spanning every stationary density has exactly one coefficient class. -/
theorem existsUnique_representative (p q r : K) (hpqr : p * q * r ≠ 0)
    (hs : Spanning p q r) (L : solution p q r) :
    ∃! h : censusKernel p q r, Trivial p q r (L.val - densityMap p q r h.val) := by
  obtain ⟨h, hh⟩ := (spanning_iff p q r).mp hs L
  exact ⟨h, hh, fun k hk ↦ representative_unique p q r hpqr L k h hk hh⟩

/-- Spanning makes the infinite-series solution quotient finite dimensional. -/
theorem quotient_finiteDimensional (p q r : K) (hpqr : p * q * r ≠ 0)
    (hs : Spanning p q r) : FiniteDimensional K (SolutionQuotient p q r) :=
  FiniteDimensional.of_injective (kernelEquiv p q r hpqr hs).symm.toLinearMap
    (kernelEquiv p q r hpqr hs).symm.injective

/-- The quotient and the census kernel have the same dimension under Spanning. -/
theorem quotient_finrank_eq_kernel (p q r : K) (hpqr : p * q * r ≠ 0)
    (hs : Spanning p q r) :
    Module.finrank K (SolutionQuotient p q r) = Module.finrank K (censusKernel p q r) :=
  (kernelEquiv p q r hpqr hs).finrank_eq.symm

/-- The formal density quotient has exactly the census indicator dimension,
conditional only on Spanning, characteristic zero and nonzero parameters. -/
theorem quotient_finrank [DecidableEq K] (p q r : K) (hpqr : p * q * r ≠ 0)
    (hs : Spanning p q r) :
    Module.finrank K (SolutionQuotient p q r) =
      LinearCensusFormula.linearCensusCount p q r := by
  rw [quotient_finrank_eq_kernel p q r hpqr hs]
  exact FormalCensusLinear.linear_census_finrank p q r hpqr

end IntegrableSystems.Variational.VBKP.FormalLinearQuotient
