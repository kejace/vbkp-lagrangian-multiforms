module

public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf00
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf01
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf02
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf03
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf04
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf05
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf06
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf07
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf08
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf09
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf10
public import IntegrableSystems.Variational.VBKP.ConjH.RLeaf11
public import IntegrableSystems.Variational.VBKP.ConjH.FourthRestriction

/-!
# Unconditional restriction injection at the rational BKP witness

The sixty intervals below cover precisely the 360 selected R columns. Each
interval's four packed groups are proved against the actual hit producer in
independent leaves. The selected integer matrix is linked to that producer by
RestrictionMatrix, so its modular left inverse transfers to every field of
characteristic zero. All inverse words are the committed restrictionWords.

This removes the finite W hypothesis from cubic ambient restriction, boundary
prolongation, and the lower bound 1272 on the actual nonlinear four-jet image.
The polynomial membership criterion retains its necessary homogeneity and
degree assumptions. These theorems concern the fixed rational witness only.
No formal closure or analytic convergence conclusion is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.RFullCheck

/-- Sixty adjacent intervals, each containing six actual selected columns. -/
def blocks : List (ℕ × ℕ) :=
  (List.range 60).map (fun i => (6 * i, 6))

/-- Every interval has all four inverse-product groups checked in the kernel. -/
theorem blocks_checked : ∀ block ∈ blocks,
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords
      block.1 block.2 = true := by
  intro block hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  have hi60 : i < 60 := List.mem_range.mp hi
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
  · exact columns_288_checked
  · exact columns_294_checked
  · exact columns_300_checked
  · exact columns_306_checked
  · exact columns_312_checked
  · exact columns_318_checked
  · exact columns_324_checked
  · exact columns_330_checked
  · exact columns_336_checked
  · exact columns_342_checked
  · exact columns_348_checked
  · exact columns_354_checked

/-- Every selected column occurs in one of the checked intervals. -/
theorem blocks_cover : ∀ j < 360, ∃ block ∈ blocks,
    block.1 ≤ j ∧ j < block.1 + block.2 := by
  intro j hj
  refine ⟨(6 * (j / 6), 6), ?_, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨j / 6, List.mem_range.mpr (by omega), rfl⟩
  · dsimp
    omega
  · dsimp
    omega

/-- All guards and four groups hold on every covering interval. -/
theorem blocks_full_checked : ∀ block ∈ blocks,
    SparseInverse.intervalCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits block.1 block.2 = true := by
  intro block hb
  exact (RestrictionMatrix.intervalCheck_iff _ _ _).mpr (blocks_checked block hb)

/-- The saved words are a left inverse of the genuine selected integer matrix
reduced modulo 31; this uses the committed semantic entry theorem. -/
theorem leftInverse :
    SparseInverse.B 90 InverseWords.restrictionWords *
      MinorTransfer.castMatrix (ZMod 31) RestrictionMatrix.matrixZ = 1 :=
  RestrictionMatrix.leftInverse_of_interval_cover InverseWords.restrictionWords
    blocks blocks_full_checked blocks_cover

noncomputable section

open MvPolynomial BoundaryProlongation
open WitnessBoundary (StarTuple)

variable {K : Type*} [Field K] [CharZero K]

/-- The actual simultaneous multiplier restriction map is injective over
every characteristic-zero field, with no remaining finite certificate input. -/
theorem W_injective : Function.Injective (JetRestriction.W (K := K)) :=
  RestrictionMatrix.W_injective_of_group_interval_cover InverseWords.restrictionWords
    blocks blocks_checked blocks_cover

/-- Cubic ambient cycles inject into their restrictions at the witness. -/
theorem injectiveThree :
    BoundaryProlongation.InjectiveThree (WitnessTangent.dx (K := K)) :=
  WitnessBoundary.injectiveThree W_injective

/-- Restriction of actual ambient boundary jets through degree three is injective. -/
theorem restrictionThroughThree_injective :
    Function.Injective (JetRestriction.restrictionJet (K := K)) :=
  JetRestriction.restrictionThroughThree_injective W_injective

/-- Ambient cycles in every homogeneous degree at least three are detected
by restriction to the common tangent star. -/
theorem restriction_injective_tail
    {d : ℕ} (hd : 3 ≤ d) {P : FaceTuple K} (hP : Cycle d P)
    (hr : ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = 0) : P = 0 :=
  WitnessBoundary.restriction_injective_tail W_injective hd hP hr

/-- Actual homogeneous ambient cycles with equal restrictions are equal. -/
theorem cycle_ext
    {d : ℕ} (hd : 3 ≤ d) {P Q : FaceTuple K} (hP : Cycle d P) (hQ : Cycle d Q)
    (hr : ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f =
      BoundaryProlongation.restriction WitnessTangent.dx Q f) : P = Q :=
  WitnessBoundary.cycle_ext W_injective hd hP hQ hr

/-- Every degree at least three has injective leading nonlinear local restriction. -/
theorem leadingRestriction_injective {d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (FourthRestriction.leadingRestriction (K := K) d) :=
  FourthRestriction.leadingRestriction_injective W_injective hd

/-- The fourth-degree leading map has no kernel at the witness. -/
theorem degreeFourLeading_injective :
    Function.Injective (BoundaryJetInjection.degreeFourLeading (K := K)) :=
  FourthRestriction.degreeFourLeading_injective W_injective

/-- The nonlinear boundary four-jet map is injective on positive ambient blocks. -/
theorem boundaryJet_injective :
    Function.Injective (BoundaryJetInjection.boundaryJet (K := K)) :=
  FourthRestriction.boundaryJet_injective W_injective

/-- The same injection with codomain the actual normalized boundary image. -/
theorem boundaryJetToN4_injective :
    Function.Injective (BoundaryJetInjection.boundaryJetToN4 (K := K)) :=
  FourthRestriction.boundaryJetToN4_injective W_injective

/-- The actual nonlinear normalized boundary four-jet image has dimension at
least 1272 over every characteristic-zero field. -/
theorem finrank_N4_ge : 1272 ≤ Module.finrank K (BaseDimension.N4 (K := K)) :=
  FourthRestriction.finrank_N4_ge W_injective

/-- Coordinate partials that are preceding-degree boundaries give a unique
ambient cycle lift, with all tangent geometry and finite checks discharged. -/
theorem existsUnique_lift_of_partials_mem_B
    {d : ℕ} (hd : 4 ≤ d) (w : StarTuple K)
    (hw : ∀ f, (w f).IsHomogeneous (d + 1))
    (hpartials : ∀ a : Fin 11,
      (fun f => pderiv a (w f)) ∈ WitnessBoundary.B d) :
    ∃! P : FaceTuple K, Cycle (d + 1) P ∧
      ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = w f :=
  WitnessBoundary.existsUnique_lift_of_partials_mem_B W_injective hd w hw hpartials

/-- Homogeneous boundary membership in degrees at least five is exactly
boundary membership of all eleven ordinary coordinate partials. -/
theorem mem_B_iff_partials
    {d : ℕ} (hd : 4 ≤ d) {w : StarTuple K}
    (hw : ∀ f, (w f).IsHomogeneous (d + 1)) :
    w ∈ WitnessBoundary.B (d + 1) ↔
      ∀ a : Fin 11, (fun f => pderiv a (w f)) ∈ WitnessBoundary.B d :=
  WitnessBoundary.mem_B_iff_partials W_injective hd hw

/-- A boundary of degree at least three has a unique actual ambient cycle lift. -/
theorem existsUnique_lift_of_mem_B
    {d : ℕ} (hd : 3 ≤ d) {w : StarTuple K} (hw : w ∈ WitnessBoundary.B d) :
    ∃! P : FaceTuple K, Cycle d P ∧
      ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = w f :=
  WitnessBoundary.existsUnique_lift_of_mem_B W_injective hd hw

end

end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
