module

public import IntegrableSystems.Variational.VBKP.ConjH.FiniteReduction
public import IntegrableSystems.Variational.VBKP.ConjH.JTests
public import IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
public import IntegrableSystems.Variational.VBKP.ConjH.ProjectedClosure

/-!
# Formal closure at the witness under three concrete rank bounds

This module specializes the finite reduction to the committed 37 matching
tests and the actual projected closure map. Test annihilation, semantic
vanishing on closed normalized forms, and the cubic opposite intersection
are unconditional. In particular the fifth test block on low-degree inputs
is defined by full formal substitution, as required by review R3.

`RankBounds K` contains exactly three lower bounds: 948 for the quartic
symbol, 984 for its tested first correction, and 1360 for projected closure
on all 2632 positive coefficients. No kernel equality, lifting property,
or semantic identity is assumed in that predicate.

The actual nonlinear boundary image `N4` lies in the projected kernel and
has dimension at least 1272 by the committed R certificate. Rank-nullity
therefore gives an unconditional upper bound of 1360 on projected closure.
Under `RankBounds`, all three ranks are exact, its kernel is `N4`, and
`N4` has dimension 1272. The finite and leading lifts then give formal
closure modulo the original constants and literal exactness at zero
closure, also for ambient densities restricted to the actual face charts.

These are conditional intermediate theorems at the fixed rational star.
They do not discharge the three lower bounds or assert convergence.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.WitnessRanks

open Module

variable {K : Type*} [Field K]

/-- The actual quartic symbol and the 37 tested first-correction values. -/
abbrev projectedQuartic (K : Type*) [Field K] :=
  FiniteReduction.projectedQuartic (JTests.tests K)

/-- The actual positive-jet closure map, including all fifth-degree tests. -/
abbrev projectedClosure (K : Type*) [Field K] :=
  ProjectedClosure.projectedClosure (JTests.tests K)

/-- The matching tests satisfy the annihilation premise of finite reduction. -/
theorem annihilatesFifthSymbol :
    FiniteReduction.AnnihilatesFifthSymbol (JTests.tests K) := by
  intro h _
  exact JTests.tests_s h

/-- The same unconditional annihilation in the semantic closure interface. -/
theorem projectedClosure_annihilatesFifthSymbol :
    ProjectedClosure.AnnihilatesFifthSymbol (JTests.tests K) := by
  intro h _
  exact JTests.tests_s h

section CharacteristicZero

variable [CharZero K]

/-- The only remaining numerical assumptions, all on concrete actual maps. -/
structure RankBounds (K : Type*) [Field K] [CharZero K] : Prop where
  /-- Lower bound for the actual homogeneous quartic symbol. -/
  symbol : 948 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 4))
  /-- Lower bound for the actual symbol with tested first correction. -/
  quartic : 984 ≤ finrank K (LinearMap.range (projectedQuartic K))
  /-- Lower bound on semantic closure of all positive face jets through four. -/
  closure : 1360 ≤ finrank K (LinearMap.range (projectedClosure K))

omit [CharZero K] in
/-- Semantic vanishing includes the fifth test rows on linear and quadratic inputs. -/
theorem vanishesOnClosed : BaseDimension.VanishesOnClosed (projectedClosure K) :=
  ProjectedClosure.vanishesOnClosed (JTests.tests K)
    projectedClosure_annihilatesFifthSymbol

/-- Every actual normalized square boundary has zero projected closure. -/
theorem N4_le_ker :
    BaseDimension.N4 (K := K) ≤ LinearMap.ker (projectedClosure K) :=
  BaseDimension.N4_le_ker _ vanishesOnClosed

/-- The committed restriction certificate gives 1272 independent boundary jets. -/
theorem finrank_N4_ge : 1272 ≤ finrank K (BaseDimension.N4 (K := K)) :=
  RFullCheck.finrank_N4_ge

/-- Without rank assumptions the semantic closure kernel has dimension at least 1272. -/
theorem finrank_ker_projectedClosure_ge :
    1272 ≤ finrank K (LinearMap.ker (projectedClosure K)) :=
  finrank_N4_ge.trans (Submodule.finrank_mono N4_le_ker)

/-- Rank-nullity and actual boundaries bound the semantic closure rank unconditionally. -/
theorem finrank_projectedClosure_le :
    finrank K (LinearMap.range (projectedClosure K)) ≤ 1360 := by
  have h := (projectedClosure K).finrank_range_add_finrank_ker
  rw [BaseDimension.finrank_positiveJets] at h
  have hk := finrank_ker_projectedClosure_ge (K := K)
  omega

/-- Actual homogeneous quartic boundaries lie in the concrete projected kernel. -/
theorem quarticBoundaries_le_ker :
    FiniteReduction.quarticBoundaries (K := K) ≤
      LinearMap.ker (projectedQuartic K) :=
  FiniteReduction.quarticBoundaries_le_ker (JTests.tests K) annihilatesFifthSymbol

/-- The concrete projected quartic kernel is exactly the actual boundary space. -/
theorem quarticBoundaries_eq_ker (h : RankBounds K) :
    FiniteReduction.quarticBoundaries (K := K) =
      LinearMap.ker (projectedQuartic K) :=
  FiniteReduction.quarticBoundaries_eq_ker (JTests.tests K)
    annihilatesFifthSymbol h.quartic

/-- The quartic projected kernel has exactly 696 independent directions. -/
theorem finrank_ker_projectedQuartic (h : RankBounds K) :
    finrank K (LinearMap.ker (projectedQuartic K)) = 696 :=
  FiniteReduction.finrank_ker_projectedQuartic (JTests.tests K)
    annihilatesFifthSymbol h.quartic

/-- The 984 lower bound is the exact rank of the tested quartic map. -/
theorem finrank_projectedQuartic (h : RankBounds K) :
    finrank K (LinearMap.range (projectedQuartic K)) = 984 :=
  FiniteReduction.finrank_projectedQuartic (JTests.tests K)
    annihilatesFifthSymbol h.quartic

/-- The 948 lower bound is the exact rank of the actual quartic symbol. -/
theorem finrank_symbol_four (h : RankBounds K) :
    finrank K (LinearMap.range (QuarticBase.symbol (K := K) 4)) = 948 :=
  QuarticBase.finrank_symbol_four RFullCheck.W_injective
    OFullCheck.B_inf_O_three_le_D h.symbol

/-- The actual quartic symbol cocycles are boundaries plus opposite tuples. -/
theorem quartic_eq (h : RankBounds K) :
    SymbolTail.Z (K := K) 4 = WitnessBoundary.B 4 ⊔ WitnessIntersection.O 4 :=
  QuarticBase.quartic_eq RFullCheck.W_injective OFullCheck.B_inf_O_three_le_D h.symbol

/-- The actual homogeneous quartic boundary dimension is 696. -/
theorem finrank_B_four (h : RankBounds K) :
    finrank K (WitnessBoundary.B (K := K) 4) = 696 :=
  QuarticBase.finrank_B_four RFullCheck.W_injective
    OFullCheck.B_inf_O_three_le_D h.symbol

/-- The positive-jet kernel equals the actual nonlinear boundary image. -/
theorem N4_eq_ker (h : RankBounds K) :
    BaseDimension.N4 (K := K) = LinearMap.ker (projectedClosure K) :=
  BaseDimension.N4_eq_ker_of_ranks _ vanishesOnClosed finrank_N4_ge h.closure

/-- Kernel-first form of the identification with actual normalized boundaries. -/
theorem ker_eq_N4 (h : RankBounds K) :
    LinearMap.ker (projectedClosure K) = BaseDimension.N4 (K := K) :=
  (N4_eq_ker h).symm

/-- The actual nonlinear boundary image has dimension exactly 1272. -/
theorem finrank_N4 (h : RankBounds K) :
    finrank K (BaseDimension.N4 (K := K)) = 1272 :=
  BaseDimension.finrank_N4_of_ranks _ vanishesOnClosed finrank_N4_ge h.closure

/-- The concrete positive-jet closure kernel has dimension exactly 1272. -/
theorem finrank_ker_projectedClosure (h : RankBounds K) :
    finrank K (LinearMap.ker (projectedClosure K)) = 1272 := by
  rw [ker_eq_N4 h, finrank_N4 h]

/-- The unconditional upper bound makes the 1360 lower bound sharp. -/
theorem finrank_projectedClosure (h : RankBounds K) :
    finrank K (LinearMap.range (projectedClosure K)) = 1360 :=
  le_antisymm finrank_projectedClosure_le h.closure

/-- Kernel membership supplies a normalized actual formal square primitive. -/
theorem mem_ker_iff (h : RankBounds K) (j : BaseDimension.PositiveJets K) :
    j ∈ LinearMap.ker (projectedClosure K) ↔
      ∃ m : FormalClosure.SquarePotentials K,
        FormalClosure.OrderAtLeast 1 m ∧
          BaseDimension.positiveJet (SquarePullbacks.D m) = j := by
  rw [ker_eq_N4 h, BaseDimension.mem_N4_iff]

/-- Every closed normalized form has the positive four-jet of an actual boundary. -/
theorem positiveJet_mem_N4 (h : RankBounds K) (r : FormalClosure.FaceForms K)
    (hc : SquarePullbacks.C r = 0) (hr : FormalClosure.OrderAtLeast 1 r) :
    BaseDimension.positiveJet r ∈ BaseDimension.N4 :=
  BaseDimension.positiveJet_mem_N4_of_ranks _ vanishesOnClosed finrank_N4_ge
    h.closure r hc hr

/-- The all-degree polynomial criterion now requires only the three rank bounds. -/
theorem leadingDegreeCriterion (h : RankBounds K) :
    WebSymbols.LeadingDegreeCriterion (StarSymbol.starData (K := K)) :=
  FiniteReduction.leadingDegreeCriterion_of_finite_bounds (JTests.tests K)
    annihilatesFifthSymbol OFullCheck.B_inf_O_three_le_D h.symbol h.quartic

/-- Actual leading lifts in every degree at least five under the concrete bounds. -/
theorem degreeLifting (h : RankBounds K) :
    FormalClosure.DegreeLifting (SquarePullbacks.D (K := K)) SquarePullbacks.C :=
  StarSymbol.degreeLifting_of_symbol (leadingDegreeCriterion h)

/-- The finite base lift follows from semantic closure and its concrete rank bound. -/
theorem baseLifting (h : RankBounds K) :
    FormalClosure.BaseLifting (SquarePullbacks.D (K := K)) SquarePullbacks.C :=
  FiniteReduction.baseLifting_of_finite_bounds _ vanishesOnClosed h.closure

/-- Formal closure modulo the original face constants at the rational star. -/
theorem formalClosureExactAtStar (h : RankBounds K)
    (r : FormalClosure.FaceForms K) (c : K)
    (hclosed : SquarePullbacks.C r = MvPowerSeries.C c) :
    ∃ (m : FormalClosure.SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = MvPowerSeries.constantCoeff (r f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, r f = MvPowerSeries.C (b f) + SquarePullbacks.D m f) :=
  SquarePullbacks.formalClosureExactAtStar_of_lifting
    (baseLifting h) (degreeLifting h) r c hclosed

/-- Zero formal closure has an actual literal square primitive under the bounds. -/
theorem formalClosureLiterallyExactAtStar (h : RankBounds K)
    (r : FormalClosure.FaceForms K) (hclosed : SquarePullbacks.C r = 0) :
    ∃ m : FormalClosure.SquarePotentials K, SquarePullbacks.D m = r :=
  SquarePullbacks.formalClosureLiterallyExactAtStar_of_lifting
    (baseLifting h) (degreeLifting h) r hclosed

/-- Ambient densities are formally exact modulo their original constants on the charts. -/
theorem ambientFormalClosureExactAtStar (h : RankBounds K)
    (L : Fin 8 → MvPowerSeries (Fin 8) K) (c : K)
    (hclosed : (∑ f : Fin 8,
      MaskCharts.faceSign (K := K) f • MaskCharts.facePull f (L f)) =
        MvPowerSeries.C c) :
    ∃ (m : FormalClosure.SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = MvPowerSeries.constantCoeff (L f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, MaskCharts.rhoPull f (L f) =
        MvPowerSeries.C (b f) + SquarePullbacks.D m f) :=
  SquarePullbacks.ambientFormalClosureExactAtStar_of_lifting
    (baseLifting h) (degreeLifting h) L c hclosed

/-- Zero ambient closure gives literal equality after actual on-shell restriction. -/
theorem ambientFormalClosureLiterallyExactAtStar (h : RankBounds K)
    (L : Fin 8 → MvPowerSeries (Fin 8) K)
    (hclosed : (∑ f : Fin 8,
      MaskCharts.faceSign (K := K) f • MaskCharts.facePull f (L f)) = 0) :
    ∃ m : FormalClosure.SquarePotentials K,
      ∀ f, MaskCharts.rhoPull f (L f) = SquarePullbacks.D m f :=
  SquarePullbacks.ambientFormalClosureLiterallyExactAtStar_of_lifting
    (baseLifting h) (degreeLifting h) L hclosed

end CharacteristicZero

end IntegrableSystems.Variational.VBKP.ConjH.WitnessRanks
