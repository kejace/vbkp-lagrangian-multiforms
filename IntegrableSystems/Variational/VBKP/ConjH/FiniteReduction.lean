module

public import IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
public import IntegrableSystems.Variational.VBKP.ConjH.LeadingCriterion
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeCorrection
public import IntegrableSystems.Variational.VBKP.ConjH.QuarticBase

/-!
# Formal Conjecture H reduced to finite bounds at the rational star

The projected quartic map pairs the actual signed homogeneous symbol with
37 tests of its actual first correction. The tests are required to annihilate
the degree-five homogeneous symbol. Every homogeneous square boundary is in
this kernel: its first correction is cancelled by the next jet of the same
actual formal boundary. The committed ambient restriction injection supplies
696 independent such boundaries. A rank lower bound of 984 bounds the kernel
by 696, so the kernel is exactly the actual homogeneous boundary space.

This equality proves the quartic premise of the all-degree leading criterion.
The opposite correction formula, its homogeneous quadratic coefficients, W
injectivity, and the lower bound on the actual nonlinear four-jet boundary
image are supplied by committed theorems. Formal assembly therefore leaves
only the cubic intersection containment, two quartic rank bounds, annihilation
of the fifth symbol by the tests, and semantic vanishing and a rank bound for
the positive-jet test map J. The semantic condition on J concerns all positive
jets through four, including the degree-five tests on low-degree inputs.

All statements use the fixed rational witness, ordinary homogeneous degree,
the increasing decimal-mask coordinates, and the actual centered pullbacks.
The conclusions assert formal exactness; they assert no convergence or
uniformity in the base point.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.FiniteReduction

open MvPolynomial Module
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- The test rows annihilate the actual homogeneous degree-five closure symbol. -/
def AnnihilatesFifthSymbol
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K)) : Prop :=
  ∀ h : WebSymbols.FacePolynomials K,
    (∀ f, (h f).IsHomogeneous 5) → tests (WebSymbols.s h) = 0

/-- The actual quartic closure symbol paired with tested first correction. -/
def projectedQuartic
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K)) :
    BaseDimension.FaceBlock (K := K) 4 →ₗ[K]
      MvPolynomial (Fin 11) K × (Fin 37 → K) :=
  (QuarticBase.symbol 4).prod
    ((tests.comp WebSymbols.c).comp (QuarticBase.faceCoe 4))

omit [CharZero K] in
/-- Evaluation of the projected map uses the actual symbol and correction. -/
theorem projectedQuartic_apply
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) :
    projectedQuartic tests h =
      (WebSymbols.s (QuarticBase.faceCoe 4 h),
        tests (WebSymbols.c (QuarticBase.faceCoe 4 h))) := rfl

omit [CharZero K] in
/-- The projected kernel imposes exactly these two polynomial conditions. -/
theorem mem_ker_projectedQuartic_iff
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) :
    h ∈ LinearMap.ker (projectedQuartic tests) ↔
      WebSymbols.s (QuarticBase.faceCoe 4 h) = 0 ∧
        tests (WebSymbols.c (QuarticBase.faceCoe 4 h)) = 0 := by
  change (_, _) = (0, 0) ↔ _
  exact ⟨fun he => ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩,
    fun ⟨hs, hc⟩ => Prod.ext hs hc⟩

/-- Actual local homogeneous quartics whose globalization is an ambient boundary. -/
def quarticBoundaries : Submodule K (BaseDimension.FaceBlock (K := K) 4) :=
  (WitnessBoundary.B 4).comap (QuarticBase.evaluateBlock 4)

omit [CharZero K] in
/-- The local boundary condition is membership in the actual global space B4. -/
theorem mem_quarticBoundaries_iff (h : BaseDimension.FaceBlock (K := K) 4) :
    h ∈ quarticBoundaries ↔
      LocalBoundary.globalize (QuarticBase.faceCoe 4 h) ∈ WitnessBoundary.B 4 := by
  rfl

/-- The boundary condition provides an actual homogeneous square-symbol lift. -/
theorem mem_quarticBoundaries_iff_square
    (h : BaseDimension.FaceBlock (K := K) 4) :
    h ∈ quarticBoundaries ↔
      ∃ p : WebSymbols.SquarePolynomials K,
        (∀ q, (p q).IsHomogeneous 4) ∧
          WebSymbols.squareSymbol StarSymbol.starData p = QuarticBase.faceCoe 4 h := by
  rw [mem_quarticBoundaries_iff, LocalBoundary.globalize_mem_B_iff]

/-- The leading restriction of an actual ambient cycle is a local quartic boundary. -/
def ambientToQuarticBoundaries : AmbientBlocks.ambientKernel (K := K) 4 →ₗ[K]
    quarticBoundaries (K := K) :=
  (FourthRestriction.leadingRestriction 4).codRestrict _ (by
    intro p
    exact (QuarticBase.ambientToB 4 p).property)

/-- The committed W certificate makes this actual boundary map injective. -/
theorem ambientToQuarticBoundaries_injective :
    Function.Injective (ambientToQuarticBoundaries (K := K)) := by
  intro p q he
  exact RFullCheck.leadingRestriction_injective (by decide : 3 ≤ 4)
    (congrArg Subtype.val he)

/-- There are at least 696 independent actual homogeneous quartic boundaries. -/
theorem finrank_quarticBoundaries_ge :
    696 ≤ finrank K (quarticBoundaries (K := K)) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (ambientToQuarticBoundaries_injective (K := K))
  simpa only [AmbientBlocks.finrank_ambientKernel_four] using h

/-- Annihilation of the fifth symbol kills the first correction of every
actual homogeneous quartic square boundary. -/
theorem quarticBoundaries_le_ker
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests) :
    quarticBoundaries ≤ LinearMap.ker (projectedQuartic tests) := by
  intro h hh
  obtain ⟨p, hp, he⟩ := (mem_quarticBoundaries_iff_square h).mp hh
  rw [mem_ker_projectedQuartic_iff, ← he]
  refine ⟨StarSymbol.s_squareSymbol p, ?_⟩
  obtain ⟨k, hk, hsk⟩ := StarSymbol.c_squareSymbol_mem_next_image hp
  rw [← hsk]
  exact htests k hk

omit [CharZero K] in
/-- Rank-nullity bounds the projected quartic kernel by the ambient dimension. -/
theorem finrank_ker_projectedQuartic_le
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (hrank : 984 ≤ finrank K (LinearMap.range (projectedQuartic tests))) :
    finrank K (LinearMap.ker (projectedQuartic tests)) ≤ 696 := by
  have h := (projectedQuartic tests).finrank_range_add_finrank_ker
  rw [QuarticBase.finrank_faceBlock_four] at h
  omega

/-- The finite projected rank bound identifies its kernel with actual square
boundaries, without an assumed obstruction-kernel equality. -/
theorem quarticBoundaries_eq_ker
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests)
    (hrank : 984 ≤ finrank K (LinearMap.range (projectedQuartic tests))) :
    quarticBoundaries = LinearMap.ker (projectedQuartic tests) := by
  exact Submodule.eq_of_le_of_finrank_le (quarticBoundaries_le_ker tests htests)
    ((finrank_ker_projectedQuartic_le tests hrank).trans finrank_quarticBoundaries_ge)

/-- The projected kernel has exactly the dimension of the ambient quartic cycles. -/
theorem finrank_ker_projectedQuartic
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests)
    (hrank : 984 ≤ finrank K (LinearMap.range (projectedQuartic tests))) :
    finrank K (LinearMap.ker (projectedQuartic tests)) = 696 := by
  apply le_antisymm (finrank_ker_projectedQuartic_le tests hrank)
  rw [← quarticBoundaries_eq_ker tests htests hrank]
  exact finrank_quarticBoundaries_ge

/-- The projected rank lower bound is sharp when the tests annihilate s5. -/
theorem finrank_projectedQuartic
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests)
    (hrank : 984 ≤ finrank K (LinearMap.range (projectedQuartic tests))) :
    finrank K (LinearMap.range (projectedQuartic tests)) = 984 := by
  have h := (projectedQuartic tests).finrank_range_add_finrank_ker
  rw [QuarticBase.finrank_faceBlock_four,
    finrank_ker_projectedQuartic tests htests hrank] at h
  omega

/-- The precise hfour premise of the committed leading-degree criterion follows
from the projected quartic rank and annihilation of the actual fifth symbol. -/
theorem quartic_leading_criterion
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests)
    (hrank : 984 ≤ finrank K (LinearMap.range (projectedQuartic tests)))
    (h k : WebSymbols.FacePolynomials K)
    (hh : ∀ f, (h f).IsHomogeneous 4)
    (hk : ∀ f, (k f).IsHomogeneous 5)
    (hs : WebSymbols.s h = 0) (hc : WebSymbols.c h = -WebSymbols.s k) :
    LocalBoundary.globalize h ∈ WitnessBoundary.B 4 := by
  let H : BaseDimension.FaceBlock (K := K) 4 := fun f => ⟨h f, hh f⟩
  have he : QuarticBase.faceCoe 4 H = h := rfl
  have hm : H ∈ LinearMap.ker (projectedQuartic tests) := by
    rw [mem_ker_projectedQuartic_iff, he]
    refine ⟨hs, ?_⟩
    rw [hc, map_neg, htests k hk, neg_zero]
  rw [← quarticBoundaries_eq_ker tests htests hrank] at hm
  exact (mem_quarticBoundaries_iff H).mp hm

/-- The all-degree homogeneous criterion, with only finite bounds and test
annihilation remaining; the opposite correction is the constructed actual one. -/
theorem leadingDegreeCriterion_of_finite_bounds
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests)
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hsymbol : 948 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 4)))
    (hprojected : 984 ≤ finrank K (LinearMap.range (projectedQuartic tests))) :
    WebSymbols.LeadingDegreeCriterion (StarSymbol.starData (K := K)) := by
  apply LeadingCriterion.leadingDegreeCriterion hcubic
    (quartic_leading_criterion tests htests hprojected)
    OppositeCorrection.delta OppositeCorrection.direction
    (fun _ _ hp => OppositeCorrection.exists_local_inputs hp)
    RFullCheck.W_injective
    (QuarticBase.quartic_le RFullCheck.W_injective hcubic hsymbol)
    OppositeCorrection.delta_homogeneous

/-- The actual finite base lift uses the checked R certificate for its 1272
boundary dimensions; semantic vanishing and the rank of J remain explicit. -/
theorem baseLifting_of_finite_bounds
    {W : Type*} [AddCommGroup W] [Module K W]
    (J : BaseDimension.PositiveJets K →ₗ[K] W)
    (hvanish : BaseDimension.VanishesOnClosed J)
    (hJ : 1360 ≤ finrank K (LinearMap.range J)) :
    FormalClosure.BaseLifting (SquarePullbacks.D (K := K)) SquarePullbacks.C :=
  BaseDimension.baseLifting_of_ranks J hvanish RFullCheck.finrank_N4_ge hJ

/-- Formal Conjecture H at the actual rational star under only the remaining
finite semantic inputs. The face constants are exactly the original constants. -/
theorem formalClosureExactAtStar_of_finite_bounds
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests)
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hsymbol : 948 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 4)))
    (hprojected : 984 ≤ finrank K (LinearMap.range (projectedQuartic tests)))
    {W : Type*} [AddCommGroup W] [Module K W]
    (J : BaseDimension.PositiveJets K →ₗ[K] W)
    (hvanish : BaseDimension.VanishesOnClosed J)
    (hJ : 1360 ≤ finrank K (LinearMap.range J))
    (r : FormalClosure.FaceForms K) (c : K)
    (hclosed : SquarePullbacks.C r = MvPowerSeries.C c) :
    ∃ (m : FormalClosure.SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = MvPowerSeries.constantCoeff (r f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, r f = MvPowerSeries.C (b f) + SquarePullbacks.D m f) :=
  BaseDimension.formalClosureExactAtStar_of_ranks J hvanish RFullCheck.finrank_N4_ge hJ
    (leadingDegreeCriterion_of_finite_bounds tests htests hcubic hsymbol hprojected)
    r c hclosed

/-- At zero closure constant the actual square differential has a literal
formal primitive, with all inductive and correction hypotheses discharged. -/
theorem formalClosureLiterallyExactAtStar_of_finite_bounds
    (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests)
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hsymbol : 948 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 4)))
    (hprojected : 984 ≤ finrank K (LinearMap.range (projectedQuartic tests)))
    {W : Type*} [AddCommGroup W] [Module K W]
    (J : BaseDimension.PositiveJets K →ₗ[K] W)
    (hvanish : BaseDimension.VanishesOnClosed J)
    (hJ : 1360 ≤ finrank K (LinearMap.range J))
    (r : FormalClosure.FaceForms K) (hclosed : SquarePullbacks.C r = 0) :
    ∃ m : FormalClosure.SquarePotentials K, SquarePullbacks.D m = r :=
  BaseDimension.formalClosureLiterallyExactAtStar_of_ranks J hvanish
    RFullCheck.finrank_N4_ge hJ
    (leadingDegreeCriterion_of_finite_bounds tests htests hcubic hsymbol hprojected)
    r hclosed

end IntegrableSystems.Variational.VBKP.ConjH.FiniteReduction
