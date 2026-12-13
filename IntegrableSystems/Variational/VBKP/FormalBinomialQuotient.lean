module

public import IntegrableSystems.Variational.VBKP.FormalBinomialTransport
public import IntegrableSystems.Variational.VBKP.FormalLinearSpanning

/-!
# The actual binomial density quotient at every torus solution

The exponential coordinate map induces a linear equivalence between stationary
densities modulo original binomial squares, one supported common boundary and
face constants, and the committed linear density quotient. This transport is
unconditional. The linear spanning theorem at the associated sign parameters
then gives finite dimensionality and unique multiplier classes for all seven rules.
There is no analytic convergence assertion.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalBinomialQuotient

open Finset MvPowerSeries FormalCorner FormalBinomialCensus
open FormalBinomialTransport
open FormalLinearQuotient (Densities SupportedTwo)

variable {K : Type*} [Field K] [CharZero K]
variable (c : Fin 7) (κ : K) (a : CubeVertex → K) (ha : ∀ i, a i ≠ 0)

/-- Triviality uses the original centered quartic squares and one common
geometrically supported two-cochain, rather than a transported abstract span. -/
def Trivial (L : Densities K) : Prop :=
  ∃ (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Densities K),
    SupportedTwo m ∧ ∀ f, rename (FormalBKPCharts.slot f) (L f) =
      StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        rename (FormalBKPCharts.slot f) (constraint c κ a f ^ 2 * g f)

/-- Exact forward transport of every local square multiple. -/
theorem square_image (hbase : BaseSolution c κ a) (f : Fin 8) (g : FormalCell.Series K) :
    faceCoordinates a ha f (constraint c κ a f ^ 2 * g) =
      FormalLinearMultiplier.residual (parameters (K := K) c 0) (parameters c 1) (parameters c 2) f ^ 2 *
        (factor c a f ^ 2 * faceCoordinates a ha f g) := by
  rw [map_mul, map_pow, constraint_factor c κ a ha hbase]
  ring

/-- Exact inverse transport of square multipliers; the reciprocal unit remains
local to this same face. -/
theorem square_preimage (hbase : BaseSolution c κ a) (f : Fin 8) (g : FormalCell.Series K) :
    faceCoordinates a ha f (constraint c κ a f ^ 2 *
      (faceCoordinates a ha f).symm
        ((↑((factor_unit c a ha f).unit⁻¹) : FormalCell.Series K) ^ 2 * g)) =
      FormalLinearMultiplier.residual (parameters (K := K) c 0) (parameters c 1) (parameters c 2) f ^ 2 * g := by
  rw [map_mul, map_pow, constraint_factor c κ a ha hbase, AlgEquiv.apply_symm_apply]
  rw (occs := .pos [1]) [← (factor_unit c a ha f).unit_spec]
  calc
    _ = ((↑(factor_unit c a ha f).unit : FormalCell.Series K) *
        ↑((factor_unit c a ha f).unit⁻¹)) ^ 2 *
        (FormalLinearMultiplier.residual (parameters (K := K) c 0) (parameters c 1) (parameters c 2) f ^ 2 * g) := by ring
    _ = _ := by simp

/-- Actual triviality transports in both directions, preserving one common
boundary and all of its square supports. -/
theorem trivial_transport (hbase : BaseSolution c κ a) (L : Densities K) :
    FormalLinearQuotient.Trivial (parameters (K := K) c 0) (parameters c 1) (parameters c 2)
      (densities a ha L) ↔ Trivial c κ a L := by
  have hC (k : K) : ambient a ha (C k) = C k :=
    FormalBinomialCoordinates.coordinates_C a ha k
  constructor
  · rintro ⟨m, b, g, hm, he⟩
    refine ⟨fun t ↦ (ambient a ha).symm (m t), b,
      fun f ↦ (faceCoordinates a ha f).symm
        ((↑((factor_unit c a ha f).unit⁻¹) : FormalCell.Series K) ^ 2 * g f),
      fun t ↦ ?_, fun f ↦ ?_⟩
    · exact inverse_supported a ha _ _ (hm t)
    · apply (ambient a ha).injective
      rw [face_commutes, map_add, map_add, boundary_commutes]
      simp only [AlgEquiv.apply_symm_apply]
      rw [hC, face_commutes, square_preimage c κ a ha hbase]
      exact he f
  · rintro ⟨m, b, g, hm, he⟩
    refine ⟨fun t ↦ ambient a ha (m t), b,
      fun f ↦ factor c a f ^ 2 * faceCoordinates a ha f (g f),
      (supportedTwo_transport a ha m).mpr hm, fun f ↦ ?_⟩
    have hf := congrArg (ambient a ha) (he f)
    rw [face_commutes, map_add, map_add, boundary_commutes,
      hC, face_commutes, square_image c κ a ha hbase] at hf
    exact hf

/-- Actual original trivial densities form a submodule; this definition uses
only the original quartics and the stated geometric support condition. -/
def trivial : Submodule K (Densities K) where
  carrier := {L | Trivial c κ a L}
  zero_mem' := by
    refine ⟨0, 0, 0, ?_, ?_⟩
    · intro t d hd
      exact (hd (by simp)).elim
    · intro f
      simp [StencilExactnessSeries.boundaryTwo, StencilExactnessSeries.pairValue]
  add_mem' := by
    rintro L M ⟨m, b, g, hm, he⟩ ⟨n, d, h, hn, hf⟩
    refine ⟨m + n, b + d, g + h, ?_, ?_⟩
    · intro t e he'
      by_cases hz : coeff e (m t) = 0
      · exact hn t e (by simpa [hz] using he')
      · exact hm t e hz
    · intro f
      simp only [Pi.add_apply, map_add, he, hf, FormalLinearQuotient.boundary_add,
        mul_add]
      abel
  smul_mem' := by
    rintro k L ⟨m, b, g, hm, he⟩
    refine ⟨k • m, k • b, k • g, ?_, ?_⟩
    · intro t d hd
      apply hm t d
      intro hz
      apply hd
      simp [hz]
    · intro f
      rw [Pi.smul_apply, map_smul, he, FormalLinearQuotient.boundary_smul]
      simp only [smul_add, Pi.smul_apply, map_mul,
        smul_eq_mul, MvPowerSeries.smul_eq_C_mul]
      simp
      ring

omit [CharZero K] in
/-- Membership is definitionally the original binomial decomposition. -/
theorem mem_trivial (L : Densities K) :
    L ∈ trivial c κ a ↔ Trivial c κ a L := Iff.rfl

/-- Every original trivial density satisfies all the original-coordinate corners. -/
theorem trivial_le_solution (hbase : BaseSolution c κ a) :
    trivial c κ a ≤ solution c a ha := by
  intro L hL
  apply (solution_transport c a ha L).mp
  exact FormalLinearQuotient.trivial_le_solution _ _ _ (parameters_nonzero c)
    ((trivial_transport c κ a ha hbase L).mpr hL)

/-- The coordinate equivalence restricts to the actual solution spaces. -/
def solutionEquiv : solution c a ha ≃ₗ[K]
    FormalLinearQuotient.solution (parameters (K := K) c 0) (parameters c 1) (parameters c 2) where
  toFun L := ⟨densities a ha L.val, (solution_transport c a ha L.val).mpr L.property⟩
  invFun L := ⟨(densities a ha).symm L.val,
    (solution_transport c a ha _).mp (by
      rw [LinearEquiv.apply_symm_apply]
      exact L.property)⟩
  left_inv L := by apply Subtype.ext; exact (densities a ha).symm_apply_apply L.val
  right_inv L := by apply Subtype.ext; exact (densities a ha).apply_symm_apply L.val
  map_add' L M := by apply Subtype.ext; exact (densities a ha).map_add _ _
  map_smul' k L := by apply Subtype.ext; exact (densities a ha).map_smul _ _

/-- Original trivial densities inside the original stationary solution space. -/
def trivialInSolution : Submodule K (solution c a ha) :=
  (trivial c κ a).comap (solution c a ha).subtype

/-- Stationary original binomial densities modulo original trivial terms. -/
abbrev SolutionQuotient := (solution c a ha) ⧸ trivialInSolution c κ a ha

/-- Canonical class of an original stationary density. -/
def classOf : solution c a ha →ₗ[K] SolutionQuotient c κ a ha :=
  (trivialInSolution c κ a ha).mkQ

/-- Equality in the quotient means exactly the original supported decomposition. -/
theorem classOf_eq_iff (L M : solution c a ha) :
    classOf c κ a ha L = classOf c κ a ha M ↔ Trivial c κ a (L.val - M.val) := by
  rw [← mem_trivial c κ a]
  exact Submodule.Quotient.eq (p := trivialInSolution c κ a ha)

/-- The solution equivalence takes precisely the actual trivial submodule to
its linear counterpart. No spanning hypothesis enters this step. -/
theorem solutionEquiv_map_trivial (hbase : BaseSolution c κ a) :
    (trivialInSolution c κ a ha).map (solutionEquiv c a ha).toLinearMap =
      FormalLinearQuotient.trivialInSolution
        (parameters (K := K) c 0) (parameters c 1) (parameters c 2) := by
  ext L
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact (trivial_transport c κ a ha hbase M.val).mpr hM
  · intro hL
    refine ⟨(solutionEquiv c a ha).symm L, ?_, (solutionEquiv c a ha).apply_symm_apply L⟩
    change Trivial c κ a ((densities a ha).symm L.val)
    apply (trivial_transport c κ a ha hbase _).mp
    change FormalLinearQuotient.Trivial (parameters (K := K) c 0)
      (parameters c 1) (parameters c 2) L.val at hL
    simpa only [LinearEquiv.apply_symm_apply] using hL

/-- Actual binomial and linear density quotients are linearly equivalent at
every torus solution and for all seven cases, with no classification assumption. -/
def quotientEquiv (hbase : BaseSolution c κ a) : SolutionQuotient c κ a ha ≃ₗ[K]
    FormalLinearQuotient.SolutionQuotient (parameters (K := K) c 0) (parameters c 1) (parameters c 2) :=
  Submodule.Quotient.equiv _ _ (solutionEquiv c a ha) (solutionEquiv_map_trivial c κ a ha hbase)

/-- On representatives this is the actual exponential density substitution. -/
theorem quotientEquiv_classOf (hbase : BaseSolution c κ a) (L : solution c a ha) :
    quotientEquiv c κ a ha hbase (classOf c κ a ha L) =
      FormalLinearQuotient.classOf _ _ _ (solutionEquiv c a ha L) := rfl

/-- The linear census identifies the actual binomial quotient with the matrix kernel. -/
def kernelEquiv (hbase : BaseSolution c κ a) :
    FormalCensusLinear.censusKernel
      (parameters (K := K) c 0) (parameters c 1) (parameters c 2) ≃ₗ[K]
      SolutionQuotient c κ a ha :=
  (FormalLinearSpanning.censusEquiv _ _ _ (parameters_nonzero c)).trans
    (quotientEquiv c κ a ha hbase).symm

/-- The original binomial quotient is finite dimensional at every torus solution. -/
theorem quotient_finiteDimensional (hbase : BaseSolution c κ a) :
    FiniteDimensional K (SolutionQuotient c κ a ha) :=
  FiniteDimensional.of_injective (kernelEquiv c κ a ha hbase).symm.toLinearMap
    (kernelEquiv c κ a ha hbase).symm.injective

/-- Six mixed cases have dimension two, and the symmetric case has dimension
zero. -/
theorem quotient_finrank (hbase : BaseSolution c κ a) :
    Module.finrank K (SolutionQuotient c κ a ha) = censusValue c :=
  (kernelEquiv c κ a ha hbase).finrank_eq.symm.trans (binomial_matrix_census c)

/-- Each of the six mixed rules has two independent formal density classes. -/
theorem mixed_finrank (hbase : BaseSolution c κ a)
    (hc : c ≠ 6) : Module.finrank K (SolutionQuotient c κ a ha) = 2 := by
  rw [quotient_finrank c κ a ha hbase, censusValue, ite_eq_right hc]

/-- The symmetric rule has no nontrivial formal stationary density classes. -/
theorem symmetric_finrank (hbase : BaseSolution 6 κ a) :
    Module.finrank K (SolutionQuotient 6 κ a ha) = 0 := by
  rw [quotient_finrank 6 κ a ha hbase]
  rfl

/-- Canonical representatives in the original centered multiplicative variables. -/
def representative (h : FormalCensusLinear.Col → K) : Densities K :=
  (densities a ha).symm (FormalLinearQuotient.densityMap
    (parameters (K := K) c 0) (parameters c 1) (parameters c 2) h)

/-- Every canonical representative is an actual stationary binomial density. -/
theorem representative_mem_solution (h : FormalCensusLinear.censusKernel
    (parameters (K := K) c 0) (parameters c 1) (parameters c 2)) :
    representative c a ha h.val ∈ solution c a ha := by
  apply (solution_transport c a ha _).mp
  simpa [representative] using FormalLinearQuotient.densityMap_mem_solution
    _ _ _ (parameters_nonzero c) h

/-- The quotient equivalence realizes each coefficient vector by the specified
original-coordinate multiplier density. -/
theorem kernelEquiv_apply (hbase : BaseSolution c κ a)
    (h : FormalCensusLinear.censusKernel
      (parameters (K := K) c 0) (parameters c 1) (parameters c 2)) :
    kernelEquiv c κ a ha hbase h =
      classOf c κ a ha ⟨representative c a ha h.val,
        representative_mem_solution c a ha h⟩ := by
  apply (quotientEquiv c κ a ha hbase).injective
  rw [kernelEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    quotientEquiv_classOf, FormalLinearSpanning.censusEquiv, FormalLinearQuotient.kernelEquiv_apply]
  apply congrArg (FormalLinearQuotient.classOf _ _ _)
  apply Subtype.ext
  change FormalLinearQuotient.densityMap _ _ _ h.val =
    densities a ha ((densities a ha).symm (FormalLinearQuotient.densityMap _ _ _ h.val))
  rw [LinearEquiv.apply_symm_apply]

/-- Each representative is a literal multiple of its original quartic binomial,
with a formal logarithmic multiplier that stays local to this face. -/
theorem representative_multiplier (hbase : BaseSolution c κ a)
    (h : FormalCensusLinear.Col → K) (f : Fin 8) :
    ∃ m : FormalCell.Series K,
      representative c a ha h f = constraint c κ a f * m := by
  refine ⟨(faceCoordinates a ha f).symm
    ((↑((factor_unit c a ha f).unit⁻¹) : FormalCell.Series K) *
      FormalLinearMultiplier.multiplier
        (FormalLinearMultiplier.slopes (parameters (K := K) c 0) (parameters c 1) (parameters c 2) f)
        (FormalLinearMultiplier.localRho h f)), ?_⟩
  apply (faceCoordinates a ha f).injective
  rw [map_mul, constraint_factor c κ a ha hbase, AlgEquiv.apply_symm_apply]
  rw (occs := .pos [1]) [← (factor_unit c a ha f).unit_spec]
  change faceCoordinates a ha f ((faceCoordinates a ha f).symm
    (FormalLinearMultiplier.faceDensity _ _ _ h f)) = _
  rw [AlgEquiv.apply_symm_apply, FormalLinearMultiplier.faceDensity_factor]
  calc
    _ = ((↑(factor_unit c a ha f).unit : FormalCell.Series K) *
        ↑((factor_unit c a ha f).unit⁻¹)) *
        (FormalLinearMultiplier.multiplier
          (FormalLinearMultiplier.slopes (parameters (K := K) c 0) (parameters c 1) (parameters c 2) f)
          (FormalLinearMultiplier.localRho h f) *
          FormalLinearMultiplier.residual (parameters (K := K) c 0) (parameters c 1) (parameters c 2) f) := by simp
    _ = _ := by ring

/-- Every original stationary density
has one and only one census coefficient class modulo original trivial terms. -/
theorem existsUnique_representative (hbase : BaseSolution c κ a)
    (L : solution c a ha) :
    ∃! h : FormalCensusLinear.censusKernel
      (parameters (K := K) c 0) (parameters c 1) (parameters c 2),
      Trivial c κ a (L.val - representative c a ha h.val) := by
  obtain ⟨h, hh, hu⟩ := FormalLinearQuotient.existsUnique_representative
    _ _ _ (parameters_nonzero c) (FormalLinearSpanning.spanning _ _ _ (parameters_nonzero c))
      (solutionEquiv c a ha L)
  have ht (k : FormalCensusLinear.censusKernel
      (parameters (K := K) c 0) (parameters c 1) (parameters c 2)) :
      Trivial c κ a (L.val - representative c a ha k.val) ↔
        FormalLinearQuotient.Trivial (parameters (K := K) c 0) (parameters c 1) (parameters c 2)
          ((solutionEquiv c a ha L).val - FormalLinearQuotient.densityMap
            (parameters (K := K) c 0) (parameters c 1) (parameters c 2) k.val) := by
    rw [← trivial_transport c κ a ha hbase, map_sub]
    simp [representative, solutionEquiv]
  exact ⟨h, (ht h).mpr hh, fun k hk ↦ hu k ((ht k).mp hk)⟩

/-- **Formal binomial density census at every torus solution.** The quotient
has dimension two in the six mixed cases and zero in case `1237`. Each class
has unique coefficients, and its representative is a multiple of the original
quartic on every face. The local multiplier itself need not be unique here. -/
theorem binomial_density_census (hbase : BaseSolution c κ a) :
    FiniteDimensional K (SolutionQuotient c κ a ha) ∧
    Module.finrank K (SolutionQuotient c κ a ha) = censusValue c ∧
    ∀ L : solution c a ha, ∃! h : FormalCensusLinear.censusKernel
      (parameters (K := K) c 0) (parameters c 1) (parameters c 2),
      Trivial c κ a (L.val - representative c a ha h.val) ∧
      ∀ f, ∃ m : FormalCell.Series K, representative c a ha h.val f = constraint c κ a f * m := by
  refine ⟨quotient_finiteDimensional c κ a ha hbase, quotient_finrank c κ a ha hbase, ?_⟩
  intro L
  obtain ⟨h, hh, hu⟩ := existsUnique_representative c κ a ha hbase L
  exact ⟨h, ⟨hh, representative_multiplier c κ a ha hbase h.val⟩, fun k hk ↦ hu k hk.1⟩

end IntegrableSystems.Variational.VBKP.FormalBinomialQuotient
