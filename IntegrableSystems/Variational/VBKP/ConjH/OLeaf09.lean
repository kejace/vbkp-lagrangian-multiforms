module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 296 through 303

Each arithmetic declaration checks one of four disjoint packed groups.
The actual hit producer expands ordinary integer normal columns and
lower-minus-upper split-normal products, retaining every repeated term.
Both the producer and saved inverse words are imported once from the
shared modules. There are no alternate entries or inverse literals here.
Group assembly reuses proofs without evaluating the producer again.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OFullCheck

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
set_option Elab.async false
set_option profiler true

/-! Selected columns [296, 298); all 304 output rows. -/

/-- Group 0 on actual selected columns [296, 298).
The correction uses the global selected-column diagonal index. -/
theorem columns_296_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 296 2) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [296, 298).
The correction uses the global selected-column diagonal index. -/
theorem columns_296_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 296 2) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [296, 298).
The correction uses the global selected-column diagonal index. -/
theorem columns_296_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 296 2) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [296, 298).
The correction uses the global selected-column diagonal index. -/
theorem columns_296_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 296 2) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [296, 298). -/
theorem columns_296_checked :
    groupIntervalCheck InverseWords.oppositeWords 296 2 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_296_g0
  · exact columns_296_g1
  · exact columns_296_g2
  · exact columns_296_g3


/-! Selected columns [298, 300); all 304 output rows. -/

/-- Group 0 on actual selected columns [298, 300).
The correction uses the global selected-column diagonal index. -/
theorem columns_298_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 298 2) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [298, 300).
The correction uses the global selected-column diagonal index. -/
theorem columns_298_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 298 2) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [298, 300).
The correction uses the global selected-column diagonal index. -/
theorem columns_298_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 298 2) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [298, 300).
The correction uses the global selected-column diagonal index. -/
theorem columns_298_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 298 2) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [298, 300). -/
theorem columns_298_checked :
    groupIntervalCheck InverseWords.oppositeWords 298 2 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_298_g0
  · exact columns_298_g1
  · exact columns_298_g2
  · exact columns_298_g3


/-! Selected columns [300, 302); all 304 output rows. -/

/-- Group 0 on actual selected columns [300, 302).
The correction uses the global selected-column diagonal index. -/
theorem columns_300_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 300 2) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [300, 302).
The correction uses the global selected-column diagonal index. -/
theorem columns_300_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 300 2) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [300, 302).
The correction uses the global selected-column diagonal index. -/
theorem columns_300_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 300 2) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [300, 302).
The correction uses the global selected-column diagonal index. -/
theorem columns_300_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 300 2) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [300, 302). -/
theorem columns_300_checked :
    groupIntervalCheck InverseWords.oppositeWords 300 2 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_300_g0
  · exact columns_300_g1
  · exact columns_300_g2
  · exact columns_300_g3


/-! Selected columns [302, 304); all 304 output rows. -/

/-- Group 0 on actual selected columns [302, 304).
The correction uses the global selected-column diagonal index. -/
theorem columns_302_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 302 2) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [302, 304).
The correction uses the global selected-column diagonal index. -/
theorem columns_302_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 302 2) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [302, 304).
The correction uses the global selected-column diagonal index. -/
theorem columns_302_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 302 2) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [302, 304).
The correction uses the global selected-column diagonal index. -/
theorem columns_302_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 302 2) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [302, 304). -/
theorem columns_302_checked :
    groupIntervalCheck InverseWords.oppositeWords 302 2 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_302_g0
  · exact columns_302_g1
  · exact columns_302_g2
  · exact columns_302_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
