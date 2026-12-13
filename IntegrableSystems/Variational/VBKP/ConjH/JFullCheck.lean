module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf00
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf01
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf02
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf03
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf04
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf05
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf06
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf07
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf08
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf09
public import IntegrableSystems.Variational.VBKP.ConjH.JLeaf10

/-!
# Complete 403-column modular J certificate

The leaves kernel-check every column of the committed JDescriptors table.
They use one shared copy of the saved row tree, inverse, spaced words, and
factor tables. This module assembles their interval proofs, identifies the
actual matrix product B * hitMatrix descriptors with the identity, and proves
the quartic-only flag relation with a nonzero test tail.

The characteristic-zero conclusions assume only semantic identification hm
of an integer matrix and its structural zero block hz. No modular relation
is lifted to characteristic zero. The remaining geometric linkage includes
the signed centered chart substitution, the apolar fifth-order tests and the
full semantic J with degree-one and degree-two inputs (design review R3).
This selected-matrix theorem alone is not formal Conjecture H.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JFullCheck

open Matrix DescriptorMatrix
open IntegrableSystems.Variational.VBKP.MinorTransfer

/-- Scheduling intervals; all arithmetic lives in the independent leaves. -/
def intervals : List (ℕ × ℕ) := [
  (0,32),
  (32,32),
  (64,32),
  (96,32),
  (128,14),
  (142,12),
  (154,12),
  (166,12),
  (178,12),
  (190,12),
  (202,12),
  (214,12),
  (226,12),
  (238,12),
  (250,12),
  (262,12),
  (274,1),
  (275,2),
  (277,1),
  (278,2),
  (280,1),
  (281,1),
  (282,1),
  (283,1),
  (284,1),
  (285,1),
  (286,2),
  (288,2),
  (290,2),
  (292,2),
  (294,2),
  (296,2),
  (298,2),
  (300,2),
  (302,2),
  (304,2),
  (306,2),
  (308,2),
  (310,2),
  (312,2),
  (314,2),
  (316,2),
  (318,2),
  (320,2),
  (322,2),
  (324,2),
  (326,2),
  (328,2),
  (330,2),
  (332,2),
  (334,1),
  (335,32),
  (367,17),
  (384,4),
  (388,4),
  (392,4),
  (396,4),
  (400,3)
]

/-- Every interval is proved from six independently reduced kernel checks. -/
theorem intervals_checked (c : ℕ × ℕ) (hc : c ∈ intervals) :
    intervalCheck JDescriptors.descriptors c.1 c.2 = true := by
  simp only [intervals, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk00_checked
  · exact chunk01_checked
  · exact chunk02_checked
  · exact chunk03_checked
  · exact chunk04_checked
  · exact chunk05_checked
  · exact chunk06_checked
  · exact chunk07_checked
  · exact chunk08_checked
  · exact chunk09_checked
  · exact chunk10_checked
  · exact chunk11_checked
  · exact chunk12_checked
  · exact chunk13_checked
  · exact chunk14_checked
  · exact chunk15_checked
  · exact chunk16_checked
  · exact chunk17_checked
  · exact chunk18_checked
  · exact chunk19_checked
  · exact chunk20_checked
  · exact chunk21_checked
  · exact chunk22_checked
  · exact chunk23_checked
  · exact chunk24_checked
  · exact chunk25_checked
  · exact chunk26_checked
  · exact chunk27_checked
  · exact chunk28_checked
  · exact chunk29_checked
  · exact chunk30_checked
  · exact chunk31_checked
  · exact chunk32_checked
  · exact chunk33_checked
  · exact chunk34_checked
  · exact chunk35_checked
  · exact chunk36_checked
  · exact chunk37_checked
  · exact chunk38_checked
  · exact chunk39_checked
  · exact chunk40_checked
  · exact chunk41_checked
  · exact chunk42_checked
  · exact chunk43_checked
  · exact chunk44_checked
  · exact chunk45_checked
  · exact chunk46_checked
  · exact chunk47_checked
  · exact chunk48_checked
  · exact chunk49_checked
  · exact chunk50_checked
  · exact chunk51_checked
  · exact chunk52_checked
  · exact chunk53_checked
  · exact chunk54_checked
  · exact chunk55_checked
  · exact chunk56_checked
  · exact chunk57_checked

/-- The finite cover guard checks indices only, with no matrix arithmetic. -/
theorem intervals_cover_check : (List.range 403).all (fun j ↦
    intervals.any (fun c ↦ decide (c.1 ≤ j ∧ j < c.1 + c.2))) = true := by
  decide +kernel

/-- The independent ranges cover every one of the 403 global column indices. -/
theorem intervals_cover (j : ℕ) (hj : j < 403) :
    ∃ c ∈ intervals, c.1 ≤ j ∧ j < c.1 + c.2 := by
  have hh := List.all_eq_true.mp intervals_cover_check j (List.mem_range.mpr hj)
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hh
  exact ⟨c, hc, of_decide_eq_true hb⟩

/-- All real stream guards and four groups are discharged, without assumptions. -/
theorem all_checks :
    (∀ j : Fin 403, rowCheck JDescriptors.descriptors j.val = true) ∧
    (∀ j : Fin 403, countCheck JDescriptors.descriptors j.val = true) ∧
    (∀ j : Fin 403, ∀ g, g < 4 → groupCheck JDescriptors.descriptors j.val g = true) :=
  checks_of_intervals JDescriptors.descriptors intervals intervals_checked intervals_cover

/-- Every streamed hit lands in the selected 403-row matrix. -/
theorem all_rows (j : Fin 403) : rowCheck JDescriptors.descriptors j.val = true :=
  all_checks.1 j

/-- Every column satisfies the actual duplicate-inclusive hit bound. -/
theorem all_counts (j : Fin 403) : countCheck JDescriptors.descriptors j.val = true :=
  all_checks.2.1 j

/-- Every one of the four carry-safe group checks is complete. -/
theorem all_groups (j : Fin 403) (g : ℕ) (hg : g < 4) :
    groupCheck JDescriptors.descriptors j.val g = true :=
  all_checks.2.2 j g hg

/-- Complete column checks are available for every global selected index. -/
theorem column_checked (j : Fin 403) :
    columnCheck JDescriptors.descriptors j.val = true := by
  simp only [columnCheck, Bool.and_eq_true]
  exact ⟨⟨all_rows j, all_counts j⟩,
    List.all_eq_true.mpr fun g hm ↦ all_groups j g (List.mem_range.mp hm)⟩

/-- Every retained output lane has the identity-column residue.
The flag is retained for quartics only. -/
theorem product_residue_nat (j r : ℕ) (hj : j < 403) (hr : r < 404)
    (hretain : 335 ≤ j → r < 403) :
    entrySum JDescriptors.descriptors j r % 31 = if r = j then 1 else 0 :=
  checked_entry_residue JDescriptors.descriptors j r hj hr
    (all_rows ⟨j, hj⟩) (all_counts ⟨j, hj⟩)
    (all_groups ⟨j, hj⟩) hretain

/-- All 403 ordinary output rows, including all cubic inputs. -/
theorem product_residue (j r : Fin 403) :
    entrySum JDescriptors.descriptors j.val r.val % 31 = if r = j then 1 else 0 := by
  have he := product_residue_nat j.val r.val j.isLt (by omega) (by omega)
  simpa only [Fin.ext_iff] using he

/-- The appended modular relation vanishes on the 335 quartic inputs. -/
theorem quartic_flag_residue (j : Fin 335) :
    entrySum JDescriptors.descriptors j.val 403 % 31 = 0 := by
  have hj := j.isLt
  have he := product_residue_nat j.val 403 (by omega) (by decide) (by omega)
  simpa only [show 403 ≠ j.val by omega, ite_false] using he

/-- The actual saved inverse multiplies the complete streamed matrix to one. -/
theorem leftInverse : HitMatrix.B * hitMatrix JDescriptors.descriptors = 1 :=
  leftInverse_of_entries JDescriptors.descriptors all_rows product_residue

/-- The flag is a relation on quartic columns over ZMod 31. -/
theorem flag_relation : HitMatrix.h ᵥ*
    SelectedRankBounds.quarticColumns (hitMatrix JDescriptors.descriptors) = 0 :=
  relation_of_entries JDescriptors.descriptors all_rows quartic_flag_residue

/-- Its test-row tail is nonzero, as required for the hyperplane rank estimate. -/
theorem flag_nonzero_test_tail :
    ∃ i : Fin 37, HitMatrix.h (SelectedRankBounds.testRow i) ≠ 0 :=
  HitMatrix.nonzero_test_tail

/-- Semantic identification alone transports the checked modular product. -/
theorem semantic_modular_leftInverse (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix JDescriptors.descriptors) :
    HitMatrix.B * castMatrix (ZMod 31) M = 1 := by
  rw [hm]
  exact leftInverse

/-- Semantic identification transports the relation only to the residue field. -/
theorem semantic_modular_relation (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix JDescriptors.descriptors) :
    HitMatrix.h ᵥ* SelectedRankBounds.quarticColumns (castMatrix (ZMod 31) M) = 0 := by
  rw [hm]
  exact flag_relation

/-- Full selected rank and the quartic-block estimate over any characteristic-zero
field. Only semantic identification and the integer zero block remain assumed. -/
theorem selected_rank_bounds (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    (castMatrix K M).rank = 403 ∧
      299 ≤ (SelectedRankBounds.quarticBlock (castMatrix K M)).rank :=
  DescriptorMatrix.selected_rank_bounds_of_checks JDescriptors.descriptors
    K M hm hz all_rows all_counts all_groups

/-- Full selected rank needs semantic identification alone. -/
theorem selected_full_rank (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix JDescriptors.descriptors) :
    (castMatrix K M).rank = 403 :=
  SelectedRankBounds.selected_full_rank K M HitMatrix.B (semantic_modular_leftInverse M hm)

/-- The sharper quartic estimate uses the structural cubic-row zero block. -/
theorem selected_quartic_rank (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    299 ≤ (SelectedRankBounds.quarticBlock (castMatrix K M)).rank :=
  (selected_rank_bounds K M hm hz).2

/-- The selected quartic inputs themselves remain 335 independent columns. -/
theorem selected_quartic_columns_rank (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix JDescriptors.descriptors) :
    (SelectedRankBounds.quarticColumns (castMatrix K M)).rank = 335 :=
  SelectedRankBounds.quarticColumns_rank K M HitMatrix.B (semantic_modular_leftInverse M hm)

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
