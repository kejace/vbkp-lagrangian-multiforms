module

public import IntegrableSystems.Variational.VBKP.ConjH.JFunctional
public import IntegrableSystems.Variational.VBKP.ConjH.JInputs
public import IntegrableSystems.Variational.VBKP.ConjH.JMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.JQuarticLink
public import IntegrableSystems.Variational.VBKP.ConjH.JRowCompare
public import IntegrableSystems.Variational.VBKP.ConjH.WitnessRanks

/-!
# Formal closure exactness at the rational BKP star

The selected integer minor has two roles. Modulo 31 it is the checked hit matrix.
Over the ground field its columns are observations of actual homogeneous inputs.
These identifications are separate: only rank lower bounds cross characteristics.
In particular, the modular flag is not asserted to annihilate a characteristic-zero
matrix. The kernel comparison and prolongation use the geometric maps themselves.

The statements below concern formal series at the fixed point of `MaskCharts`.
They do not require analytic continuation or assert convergence of a primitive.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH

open Module
open IntegrableSystems.Variational.VBKP.MinorTransfer (castMatrix)

namespace ExactAtStar

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- The 366 coefficient rows and 37 differential tests give exactly the
modular matrix used by the packed inverse checker. -/
theorem matrix_mod31 :
    castMatrix (ZMod 31) JMatrix.matrixZ = DescriptorMatrix.hitMatrix JDescriptors.descriptors := by
  apply JMatrix.hm
  · intro p i
    exact JFunctional.rowFunctional_coefficient i (JRowCompare.lookup_coefficient i) p
  · intro p r
    have ht := JFunctional.rowFunctional_test r (JRowCompare.lookup_test r) p
    with_reducible exact ht

/-- The left inverse is for the reduction of the semantic integer matrix. -/
theorem modular_leftInverse : HitMatrix.B * castMatrix (ZMod 31) JMatrix.matrixZ = 1 := by
  rw [matrix_mod31]
  exact JFullCheck.leftInverse

variable {K : Type*} [Field K]

/-- The input and matrix presentations cast the same integral polynomial. -/
theorem column_eq (j : Fin 403) :
    JInputs.columnPolynomial K j = JMatrix.columnPolynomial K j := rfl

/-- No selected input contributes to the linear output. -/
theorem first_zero (j : Fin 403) :
    (WitnessRanks.projectedClosure K (JInputs.inputs K j)).1 = 0 := by
  unfold WitnessRanks.projectedClosure
  rw [JInputs.projectedClosure_inputs]

/-- No selected input contributes to the quadratic output. -/
theorem second_zero (j : Fin 403) :
    (WitnessRanks.projectedClosure K (JInputs.inputs K j)).2.1 = 0 := by
  unfold WitnessRanks.projectedClosure
  rw [JInputs.projectedClosure_inputs]

/-- The selected columns after geometric substitution, including the
fifth-order tests. Coefficient selection already discards all other degrees. -/
theorem projected_column (j : Fin 403) :
    JProjection.P (WitnessRanks.projectedClosure K (JInputs.inputs K j)) =
      (castMatrix K JMatrix.matrixZ).col j := by
  unfold WitnessRanks.projectedClosure
  rw [JInputs.projectedClosure_inputs, JProjection.P_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [JCoefficientRows.cubicRows_homogeneousComponent, column_eq]
    exact (JMatrix.castMatrix_cubic (K := K) i j).symm
  · intro i
    simp only [JCoefficientRows.quarticRows_homogeneousComponent, column_eq]
    exact (JMatrix.castMatrix_quartic (K := K) i j).symm
  · intro i
    change JTests.tests K (JInputs.columnPolynomial K j) i =
      castMatrix K JMatrix.matrixZ (SelectedRankBounds.testRow i) j
    exact (congrArg (fun p => JTests.tests K p i) (column_eq j)).trans
      (JMatrix.castMatrix_test i j).symm

/-- The quartic rows on the homogeneous quartic symbol. -/
theorem symbol_entry (i : Fin 311) (j : Fin 335) :
    JCoefficientRows.quarticRows (QuarticBase.symbol 4 (JInputs.quarticInputs K j)) i =
      castMatrix K JMatrix.matrixZ (SelectedRankBounds.quarticRow i)
        (SelectedRankBounds.quarticColumn j) := by
  rw [JInputs.symbol_quarticInputs, JCoefficientRows.quarticRows_homogeneousComponent,
    column_eq, JMatrix.castMatrix_quartic]
  rfl

/-- The last 37 rows on the first correction of a quartic input. -/
theorem correction_entry (i : Fin 37) (j : Fin 335) :
    JTests.tests K (WebSymbols.c (QuarticBase.faceCoe 4 (JInputs.quarticInputs K j))) i =
      castMatrix K JMatrix.matrixZ (SelectedRankBounds.testRow i)
        (SelectedRankBounds.quarticColumn j) := by
  have he : JInputs.columnPolynomial K (j.castLE (by decide)) =
      JMatrix.columnPolynomial K (SelectedRankBounds.quarticColumn j) := by
    rw [column_eq]
    exact congrArg _ (Fin.ext rfl)
  have h := JInputs.tests_correction_quarticInputs (K := K) j
  rw [he] at h
  have ht := (JMatrix.castMatrix_test (K := K) i (SelectedRankBounds.quarticColumn j)).symm
  with_reducible exact (congrFun h i).trans ht

variable [CharZero K]

/-- The selected minor has full rank and its quartic block has rank at least 299. -/
theorem selected_ranks :
    (castMatrix K JMatrix.matrixZ).rank = 403 ∧
      299 ≤ (SelectedRankBounds.quarticBlock (castMatrix K JMatrix.matrixZ)).rank :=
  JFullCheck.selected_rank_bounds K JMatrix.matrixZ matrix_mod31 JMatrix.hz

/-- Add the lower-face pivots to the two observed quartic blocks. -/
theorem quartic_bounds :
    948 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 4)) ∧
      984 ≤ finrank K (LinearMap.range (WitnessRanks.projectedQuartic K)) :=
  JQuarticLink.quartic_rank_bounds JMatrix.matrixZ (JTests.tests K)
    (JInputs.quarticInputs K) symbol_entry correction_entry matrix_mod31 JMatrix.hz

/-- The 403 selected inputs supplement 77 low and 880 lower-face pivots. -/
theorem closure_bound :
    1360 ≤ finrank K (LinearMap.range (WitnessRanks.projectedClosure K)) :=
  JProjection.rank_projectedClosure (JTests.tests K) JMatrix.matrixZ matrix_mod31
    (JInputs.inputs K) first_zero second_zero projected_column

/-- All finite inputs for the fixed witness, with no rank assumptions. -/
theorem rankBounds : WitnessRanks.RankBounds K :=
  ⟨(quartic_bounds (K := K)).1, (quartic_bounds (K := K)).2, closure_bound⟩

/-- Exact dimension of the quartic symbol image. -/
theorem symbol_rank : finrank K (LinearMap.range (QuarticBase.symbol (K := K) 4)) = 948 :=
  WitnessRanks.finrank_symbol_four rankBounds

/-- Exact dimension including the first tested correction. -/
theorem tested_rank : finrank K (LinearMap.range (WitnessRanks.projectedQuartic K)) = 984 :=
  WitnessRanks.finrank_projectedQuartic rankBounds

/-- Exact dimension of the projected closure image. -/
theorem closure_rank : finrank K (LinearMap.range (WitnessRanks.projectedClosure K)) = 1360 :=
  WitnessRanks.finrank_projectedClosure rankBounds

/-- The projected kernel consists exactly of actual positive boundary jets. -/
theorem kernel_eq_boundaries :
    LinearMap.ker (WitnessRanks.projectedClosure K) = BaseDimension.N4 (K := K) :=
  WitnessRanks.ker_eq_N4 rankBounds

/-- Dimension of the positive boundary jets through order four. -/
theorem boundary_dimension : finrank K (BaseDimension.N4 (K := K)) = 1272 :=
  WitnessRanks.finrank_N4 rankBounds

/-- In all degrees starting at four, the homogeneous closure symbol kernel
in global coordinates is the sum of boundaries and opposite tuples. -/
theorem symbol_tail (d : ℕ) (hd : 4 ≤ d) :
    SymbolTail.Z (K := K) d = WitnessBoundary.B d ⊔ WitnessIntersection.O d :=
  QuarticBase.symbol_tail_eq RFullCheck.W_injective OFullCheck.B_inf_O_three_le_D
    rankBounds.symbol d hd

/-- The tested correction eliminates the non-boundary part in the tail. -/
theorem leading_criterion :
    WebSymbols.LeadingDegreeCriterion (StarSymbol.starData (K := K)) :=
  WitnessRanks.leadingDegreeCriterion rankBounds

end ExactAtStar

variable {K : Type*} [Field K] [CharZero K]

/-- Formal Conjecture H at the rational witness. A constant signed closure
admits a single family of square potentials after subtraction of the original
face constants. The primitive itself has zero constant term. -/
theorem formalClosureExactAtStar (r : FormalClosure.FaceForms K) (c : K)
    (hclosed : SquarePullbacks.C r = MvPowerSeries.C c) :
    ∃ (m : FormalClosure.SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = MvPowerSeries.constantCoeff (r f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, r f = MvPowerSeries.C (b f) + SquarePullbacks.D m f) :=
  WitnessRanks.formalClosureExactAtStar ExactAtStar.rankBounds r c hclosed

/-- For zero closure the constants can be absorbed into the primitive. -/
theorem formalClosureLiterallyExactAtStar (r : FormalClosure.FaceForms K)
    (hclosed : SquarePullbacks.C r = 0) :
    ∃ m : FormalClosure.SquarePotentials K, SquarePullbacks.D m = r :=
  WitnessRanks.formalClosureLiterallyExactAtStar ExactAtStar.rankBounds r hclosed

/-- Ambient face densities with constant signed closure are exact modulo their
original constants after restriction to the eight solution charts. -/
theorem ambientFormalClosureExactAtStar (L : Fin 8 → MvPowerSeries (Fin 8) K) (c : K)
    (hclosed : (∑ f : Fin 8,
      MaskCharts.faceSign (K := K) f • MaskCharts.facePull f (L f)) = MvPowerSeries.C c) :
    ∃ (m : FormalClosure.SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = MvPowerSeries.constantCoeff (L f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, MaskCharts.rhoPull f (L f) =
        MvPowerSeries.C (b f) + SquarePullbacks.D m f) :=
  WitnessRanks.ambientFormalClosureExactAtStar ExactAtStar.rankBounds L c hclosed

/-- Zero ambient closure gives literal exactness on the solution charts. -/
theorem ambientFormalClosureLiterallyExactAtStar (L : Fin 8 → MvPowerSeries (Fin 8) K)
    (hclosed : (∑ f : Fin 8,
      MaskCharts.faceSign (K := K) f • MaskCharts.facePull f (L f)) = 0) :
    ∃ m : FormalClosure.SquarePotentials K,
      ∀ f, MaskCharts.rhoPull f (L f) = SquarePullbacks.D m f :=
  WitnessRanks.ambientFormalClosureLiterallyExactAtStar ExactAtStar.rankBounds L hclosed

end IntegrableSystems.Variational.VBKP.ConjH

end
