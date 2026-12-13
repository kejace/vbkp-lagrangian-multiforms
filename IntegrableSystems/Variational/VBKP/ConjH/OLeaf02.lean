module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 72 through 107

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

/-! Selected columns [72, 78); all 304 output rows. -/

/-- Group 0 on actual selected columns [72, 78).
The correction uses the global selected-column diagonal index. -/
theorem columns_072_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 72 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [72, 78).
The correction uses the global selected-column diagonal index. -/
theorem columns_072_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 72 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [72, 78).
The correction uses the global selected-column diagonal index. -/
theorem columns_072_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 72 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [72, 78).
The correction uses the global selected-column diagonal index. -/
theorem columns_072_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 72 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [72, 78). -/
theorem columns_072_checked :
    groupIntervalCheck InverseWords.oppositeWords 72 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_072_g0
  · exact columns_072_g1
  · exact columns_072_g2
  · exact columns_072_g3


/-! Selected columns [78, 84); all 304 output rows. -/

/-- Group 0 on actual selected columns [78, 84).
The correction uses the global selected-column diagonal index. -/
theorem columns_078_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 78 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [78, 84).
The correction uses the global selected-column diagonal index. -/
theorem columns_078_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 78 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [78, 84).
The correction uses the global selected-column diagonal index. -/
theorem columns_078_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 78 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [78, 84).
The correction uses the global selected-column diagonal index. -/
theorem columns_078_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 78 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [78, 84). -/
theorem columns_078_checked :
    groupIntervalCheck InverseWords.oppositeWords 78 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_078_g0
  · exact columns_078_g1
  · exact columns_078_g2
  · exact columns_078_g3


/-! Selected columns [84, 90); all 304 output rows. -/

/-- Group 0 on actual selected columns [84, 90).
The correction uses the global selected-column diagonal index. -/
theorem columns_084_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 84 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [84, 90).
The correction uses the global selected-column diagonal index. -/
theorem columns_084_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 84 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [84, 90).
The correction uses the global selected-column diagonal index. -/
theorem columns_084_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 84 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [84, 90).
The correction uses the global selected-column diagonal index. -/
theorem columns_084_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 84 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [84, 90). -/
theorem columns_084_checked :
    groupIntervalCheck InverseWords.oppositeWords 84 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_084_g0
  · exact columns_084_g1
  · exact columns_084_g2
  · exact columns_084_g3


/-! Selected columns [90, 96); all 304 output rows. -/

/-- Group 0 on actual selected columns [90, 96).
The correction uses the global selected-column diagonal index. -/
theorem columns_090_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 90 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [90, 96).
The correction uses the global selected-column diagonal index. -/
theorem columns_090_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 90 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [90, 96).
The correction uses the global selected-column diagonal index. -/
theorem columns_090_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 90 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [90, 96).
The correction uses the global selected-column diagonal index. -/
theorem columns_090_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 90 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [90, 96). -/
theorem columns_090_checked :
    groupIntervalCheck InverseWords.oppositeWords 90 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_090_g0
  · exact columns_090_g1
  · exact columns_090_g2
  · exact columns_090_g3


/-! Selected columns [96, 102); all 304 output rows. -/

/-- Group 0 on actual selected columns [96, 102).
The correction uses the global selected-column diagonal index. -/
theorem columns_096_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 96 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [96, 102).
The correction uses the global selected-column diagonal index. -/
theorem columns_096_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 96 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [96, 102).
The correction uses the global selected-column diagonal index. -/
theorem columns_096_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 96 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [96, 102).
The correction uses the global selected-column diagonal index. -/
theorem columns_096_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 96 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [96, 102). -/
theorem columns_096_checked :
    groupIntervalCheck InverseWords.oppositeWords 96 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_096_g0
  · exact columns_096_g1
  · exact columns_096_g2
  · exact columns_096_g3


/-! Selected columns [102, 108); all 304 output rows. -/

/-- Group 0 on actual selected columns [102, 108).
The correction uses the global selected-column diagonal index. -/
theorem columns_102_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 102 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [102, 108).
The correction uses the global selected-column diagonal index. -/
theorem columns_102_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 102 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [102, 108).
The correction uses the global selected-column diagonal index. -/
theorem columns_102_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 102 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [102, 108).
The correction uses the global selected-column diagonal index. -/
theorem columns_102_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 102 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [102, 108). -/
theorem columns_102_checked :
    groupIntervalCheck InverseWords.oppositeWords 102 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_102_g0
  · exact columns_102_g1
  · exact columns_102_g2
  · exact columns_102_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
