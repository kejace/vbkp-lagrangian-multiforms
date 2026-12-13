module

public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf00
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf01
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf02
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf03
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf04
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf05
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf06
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf07
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf08
public import IntegrableSystems.Variational.VBKP.ConjH.OLeaf09

/-!
# Unconditional opposite-face intersection at the rational witness

The 288 ordinary normal columns are checked in six-column intervals.
The sixteen selected opposite cubic differences use two-column intervals.
All four packed output groups are checked separately in independent leaves.
The intervals cover all 304 columns with the saved oppositeWords, and the
coefficient formula in OppositeHits identifies the executable hit matrix
with the genuine selected integer OppositeMatrix.matrixZ modulo 31.

Its left inverse gives independence of the actual ambient columns over
every characteristic-zero field. Normal division and the dimension argument
then prove cubic intersection containment. The committed derivative
induction proves the opposite intersection equality in every degree at
least three. No finite certificate or geometric rank assumption remains.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OFullCheck

/-- Forty-eight normal intervals followed by eight extra intervals. -/
def blocks : List (ℕ × ℕ) :=
  (List.range 48).map (fun i => (6 * i, 6)) ++
    (List.range 8).map (fun i => (288 + 2 * i, 2))

/-- Every interval has its four inverse-product groups proved in a leaf. -/
theorem blocks_checked : ∀ block ∈ blocks,
    groupIntervalCheck InverseWords.oppositeWords block.1 block.2 = true := by
  intro block hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hi48 : i < 48 := List.mem_range.mp hi
    interval_cases i
    · exact columns_000_checked
    · exact columns_006_checked
    · exact columns_012_checked
    · exact columns_018_checked
    · exact columns_024_checked
    · exact columns_030_checked
    · exact columns_036_checked
    · exact columns_042_checked
    · exact columns_048_checked
    · exact columns_054_checked
    · exact columns_060_checked
    · exact columns_066_checked
    · exact columns_072_checked
    · exact columns_078_checked
    · exact columns_084_checked
    · exact columns_090_checked
    · exact columns_096_checked
    · exact columns_102_checked
    · exact columns_108_checked
    · exact columns_114_checked
    · exact columns_120_checked
    · exact columns_126_checked
    · exact columns_132_checked
    · exact columns_138_checked
    · exact columns_144_checked
    · exact columns_150_checked
    · exact columns_156_checked
    · exact columns_162_checked
    · exact columns_168_checked
    · exact columns_174_checked
    · exact columns_180_checked
    · exact columns_186_checked
    · exact columns_192_checked
    · exact columns_198_checked
    · exact columns_204_checked
    · exact columns_210_checked
    · exact columns_216_checked
    · exact columns_222_checked
    · exact columns_228_checked
    · exact columns_234_checked
    · exact columns_240_checked
    · exact columns_246_checked
    · exact columns_252_checked
    · exact columns_258_checked
    · exact columns_264_checked
    · exact columns_270_checked
    · exact columns_276_checked
    · exact columns_282_checked
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hi8 : i < 8 := List.mem_range.mp hi
    interval_cases i
    · exact columns_288_checked
    · exact columns_290_checked
    · exact columns_292_checked
    · exact columns_294_checked
    · exact columns_296_checked
    · exact columns_298_checked
    · exact columns_300_checked
    · exact columns_302_checked

/-- Every actual selected column lies in a checked interval. -/
theorem blocks_cover : ∀ j < 304, ∃ block ∈ blocks,
    block.1 ≤ j ∧ j < block.1 + block.2 := by
  intro j hj
  by_cases hn : j < 288
  · refine ⟨(6 * (j / 6), 6), List.mem_append.mpr (Or.inl ?_), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨j / 6, List.mem_range.mpr (by omega), rfl⟩
    · dsimp; omega
    · dsimp; omega
  · refine ⟨(288 + 2 * ((j - 288) / 2), 2),
      List.mem_append.mpr (Or.inr ?_), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨(j - 288) / 2, List.mem_range.mpr (by omega), rfl⟩
    · dsimp; omega
    · dsimp; omega

/-- Structural guards and arithmetic groups give the original checker. -/
theorem blocks_full_checked : ∀ block ∈ blocks,
    SparseInverse.intervalCheck 76 InverseWords.oppositeWords hits
      block.1 block.2 = true := by
  intro block hb
  exact (intervalCheck_iff _ _ _).mpr (blocks_checked block hb)

/-- The saved words invert the actual integer O minor reduced modulo 31. -/
theorem leftInverse :
    SparseInverse.B 76 InverseWords.oppositeWords *
      MinorTransfer.castMatrix (ZMod 31) OppositeMatrix.matrixZ = 1 :=
  leftInverse_of_interval_cover InverseWords.oppositeWords
    blocks blocks_full_checked blocks_cover

noncomputable section

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- All 304 actual ambient cubic columns are independent over K. -/
theorem linearIndependent_column :
    LinearIndependent K (OppositeMatrix.column (K := K)) :=
  OppositeMatrix.linearIndependent_column _ leftInverse

/-- The spans of the actual normal and extra column blocks are disjoint. -/
theorem disjoint_normal_extra_spans :
    Disjoint (OppositeNormalEntries.normalSpan (K := K))
      (Submodule.span K (Set.range fun i : Fin 16 =>
        OppositeMatrix.column (K := K) (OppositeOrder.extraEmbedding i))) :=
  OppositeMatrix.disjoint_normal_extra_spans _ leftInverse

/-- An extra combination in the normal span has zero coefficients. -/
theorem extra_coefficients_eq_zero (c : Fin 16 → K)
    (hc : (∑ i, c i • OppositeMatrix.column (OppositeOrder.extraEmbedding i)) ∈
      OppositeNormalEntries.normalSpan (K := K)) :
    ∀ i, c i = 0 :=
  OppositeMatrix.extra_coefficients_eq_zero _ leftInverse c hc

/-- A relation modulo actual cubic boundaries has zero coefficients. -/
theorem boundary_combination_coefficients_eq_zero (c : Fin 16 → K)
    (hc : (∑ i, c i • OppositeMatrix.selectedTuple (K := K) i) ∈ WitnessBoundary.B 3) :
    ∀ i, c i = 0 :=
  OppositeMatrix.boundary_combination_coefficients_eq_zero _ leftInverse c hc

/-- The sixteen selected classes are independent modulo the actual B 3. -/
theorem linearIndependent_quotient :
    LinearIndependent K (fun i =>
      (WitnessBoundary.B 3).mkQ (OppositeMatrix.selectedTuple (K := K) i)) :=
  OppositeMatrix.linearIndependent_quotient _ leftInverse

/-- Cubic boundary and opposite membership imply direction-power membership. -/
theorem B_inf_O_three_le_D :
    WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤ WitnessIntersection.D 3 :=
  OppositeMatrix.B_inf_O_three_le_D _ leftInverse

/-- At every degree at least three, the actual intersection equals D. -/
theorem B_inf_O_eq_D {d : ℕ} (hd : 3 ≤ d) :
    WitnessBoundary.B (K := K) d ⊓ WitnessIntersection.O d = WitnessIntersection.D d :=
  OppositeMatrix.B_inf_O_eq_D _ leftInverse hd

/-- Membership form of the unconditional intersection equality. -/
theorem mem_D_iff {d : ℕ} (hd : 3 ≤ d) (w : WitnessBoundary.StarTuple K) :
    w ∈ WitnessIntersection.D d ↔
      w ∈ WitnessBoundary.B d ∧ w ∈ WitnessIntersection.O d := by
  rw [← B_inf_O_eq_D hd]
  rfl

/-- Direction-power membership follows from actual boundary and opposite membership. -/
theorem mem_D_of_mem_B_and_mem_O {d : ℕ} (hd : 3 ≤ d)
    {w : WitnessBoundary.StarTuple K}
    (hB : w ∈ WitnessBoundary.B d) (hO : w ∈ WitnessIntersection.O d) :
    w ∈ WitnessIntersection.D d :=
  (mem_D_iff hd w).mpr ⟨hB, hO⟩

end

end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
