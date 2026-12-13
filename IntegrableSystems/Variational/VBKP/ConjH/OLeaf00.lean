module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 0 through 35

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

/-! Selected columns [0, 6); all 304 output rows. -/

/-- Group 0 on actual selected columns [0, 6).
The correction uses the global selected-column diagonal index. -/
theorem columns_000_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 0 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [0, 6).
The correction uses the global selected-column diagonal index. -/
theorem columns_000_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 0 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [0, 6).
The correction uses the global selected-column diagonal index. -/
theorem columns_000_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 0 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [0, 6).
The correction uses the global selected-column diagonal index. -/
theorem columns_000_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 0 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [0, 6). -/
theorem columns_000_checked :
    groupIntervalCheck InverseWords.oppositeWords 0 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_000_g0
  · exact columns_000_g1
  · exact columns_000_g2
  · exact columns_000_g3


/-! Selected columns [6, 12); all 304 output rows. -/

/-- Group 0 on actual selected columns [6, 12).
The correction uses the global selected-column diagonal index. -/
theorem columns_006_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 6 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [6, 12).
The correction uses the global selected-column diagonal index. -/
theorem columns_006_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 6 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [6, 12).
The correction uses the global selected-column diagonal index. -/
theorem columns_006_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 6 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [6, 12).
The correction uses the global selected-column diagonal index. -/
theorem columns_006_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 6 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [6, 12). -/
theorem columns_006_checked :
    groupIntervalCheck InverseWords.oppositeWords 6 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_006_g0
  · exact columns_006_g1
  · exact columns_006_g2
  · exact columns_006_g3


/-! Selected columns [12, 18); all 304 output rows. -/

/-- Group 0 on actual selected columns [12, 18).
The correction uses the global selected-column diagonal index. -/
theorem columns_012_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 12 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [12, 18).
The correction uses the global selected-column diagonal index. -/
theorem columns_012_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 12 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [12, 18).
The correction uses the global selected-column diagonal index. -/
theorem columns_012_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 12 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [12, 18).
The correction uses the global selected-column diagonal index. -/
theorem columns_012_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 12 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [12, 18). -/
theorem columns_012_checked :
    groupIntervalCheck InverseWords.oppositeWords 12 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_012_g0
  · exact columns_012_g1
  · exact columns_012_g2
  · exact columns_012_g3


/-! Selected columns [18, 24); all 304 output rows. -/

/-- Group 0 on actual selected columns [18, 24).
The correction uses the global selected-column diagonal index. -/
theorem columns_018_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 18 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [18, 24).
The correction uses the global selected-column diagonal index. -/
theorem columns_018_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 18 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [18, 24).
The correction uses the global selected-column diagonal index. -/
theorem columns_018_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 18 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [18, 24).
The correction uses the global selected-column diagonal index. -/
theorem columns_018_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 18 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [18, 24). -/
theorem columns_018_checked :
    groupIntervalCheck InverseWords.oppositeWords 18 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_018_g0
  · exact columns_018_g1
  · exact columns_018_g2
  · exact columns_018_g3


/-! Selected columns [24, 30); all 304 output rows. -/

/-- Group 0 on actual selected columns [24, 30).
The correction uses the global selected-column diagonal index. -/
theorem columns_024_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 24 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [24, 30).
The correction uses the global selected-column diagonal index. -/
theorem columns_024_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 24 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [24, 30).
The correction uses the global selected-column diagonal index. -/
theorem columns_024_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 24 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [24, 30).
The correction uses the global selected-column diagonal index. -/
theorem columns_024_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 24 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [24, 30). -/
theorem columns_024_checked :
    groupIntervalCheck InverseWords.oppositeWords 24 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_024_g0
  · exact columns_024_g1
  · exact columns_024_g2
  · exact columns_024_g3


/-! Selected columns [30, 36); all 304 output rows. -/

/-- Group 0 on actual selected columns [30, 36).
The correction uses the global selected-column diagonal index. -/
theorem columns_030_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 30 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [30, 36).
The correction uses the global selected-column diagonal index. -/
theorem columns_030_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 30 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [30, 36).
The correction uses the global selected-column diagonal index. -/
theorem columns_030_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 30 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [30, 36).
The correction uses the global selected-column diagonal index. -/
theorem columns_030_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 30 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [30, 36). -/
theorem columns_030_checked :
    groupIntervalCheck InverseWords.oppositeWords 30 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_030_g0
  · exact columns_030_g1
  · exact columns_030_g2
  · exact columns_030_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
