module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 36 through 71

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

/-! Selected columns [36, 42); all 304 output rows. -/

/-- Group 0 on actual selected columns [36, 42).
The correction uses the global selected-column diagonal index. -/
theorem columns_036_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 36 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [36, 42).
The correction uses the global selected-column diagonal index. -/
theorem columns_036_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 36 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [36, 42).
The correction uses the global selected-column diagonal index. -/
theorem columns_036_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 36 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [36, 42).
The correction uses the global selected-column diagonal index. -/
theorem columns_036_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 36 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [36, 42). -/
theorem columns_036_checked :
    groupIntervalCheck InverseWords.oppositeWords 36 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_036_g0
  · exact columns_036_g1
  · exact columns_036_g2
  · exact columns_036_g3


/-! Selected columns [42, 48); all 304 output rows. -/

/-- Group 0 on actual selected columns [42, 48).
The correction uses the global selected-column diagonal index. -/
theorem columns_042_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 42 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [42, 48).
The correction uses the global selected-column diagonal index. -/
theorem columns_042_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 42 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [42, 48).
The correction uses the global selected-column diagonal index. -/
theorem columns_042_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 42 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [42, 48).
The correction uses the global selected-column diagonal index. -/
theorem columns_042_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 42 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [42, 48). -/
theorem columns_042_checked :
    groupIntervalCheck InverseWords.oppositeWords 42 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_042_g0
  · exact columns_042_g1
  · exact columns_042_g2
  · exact columns_042_g3


/-! Selected columns [48, 54); all 304 output rows. -/

/-- Group 0 on actual selected columns [48, 54).
The correction uses the global selected-column diagonal index. -/
theorem columns_048_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 48 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [48, 54).
The correction uses the global selected-column diagonal index. -/
theorem columns_048_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 48 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [48, 54).
The correction uses the global selected-column diagonal index. -/
theorem columns_048_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 48 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [48, 54).
The correction uses the global selected-column diagonal index. -/
theorem columns_048_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 48 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [48, 54). -/
theorem columns_048_checked :
    groupIntervalCheck InverseWords.oppositeWords 48 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_048_g0
  · exact columns_048_g1
  · exact columns_048_g2
  · exact columns_048_g3


/-! Selected columns [54, 60); all 304 output rows. -/

/-- Group 0 on actual selected columns [54, 60).
The correction uses the global selected-column diagonal index. -/
theorem columns_054_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 54 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [54, 60).
The correction uses the global selected-column diagonal index. -/
theorem columns_054_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 54 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [54, 60).
The correction uses the global selected-column diagonal index. -/
theorem columns_054_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 54 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [54, 60).
The correction uses the global selected-column diagonal index. -/
theorem columns_054_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 54 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [54, 60). -/
theorem columns_054_checked :
    groupIntervalCheck InverseWords.oppositeWords 54 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_054_g0
  · exact columns_054_g1
  · exact columns_054_g2
  · exact columns_054_g3


/-! Selected columns [60, 66); all 304 output rows. -/

/-- Group 0 on actual selected columns [60, 66).
The correction uses the global selected-column diagonal index. -/
theorem columns_060_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 60 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [60, 66).
The correction uses the global selected-column diagonal index. -/
theorem columns_060_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 60 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [60, 66).
The correction uses the global selected-column diagonal index. -/
theorem columns_060_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 60 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [60, 66).
The correction uses the global selected-column diagonal index. -/
theorem columns_060_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 60 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [60, 66). -/
theorem columns_060_checked :
    groupIntervalCheck InverseWords.oppositeWords 60 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_060_g0
  · exact columns_060_g1
  · exact columns_060_g2
  · exact columns_060_g3


/-! Selected columns [66, 72); all 304 output rows. -/

/-- Group 0 on actual selected columns [66, 72).
The correction uses the global selected-column diagonal index. -/
theorem columns_066_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 66 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [66, 72).
The correction uses the global selected-column diagonal index. -/
theorem columns_066_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 66 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [66, 72).
The correction uses the global selected-column diagonal index. -/
theorem columns_066_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 66 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [66, 72).
The correction uses the global selected-column diagonal index. -/
theorem columns_066_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 66 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [66, 72). -/
theorem columns_066_checked :
    groupIntervalCheck InverseWords.oppositeWords 66 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_066_g0
  · exact columns_066_g1
  · exact columns_066_g2
  · exact columns_066_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
