module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 108 through 143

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

/-! Selected columns [108, 114); all 304 output rows. -/

/-- Group 0 on actual selected columns [108, 114).
The correction uses the global selected-column diagonal index. -/
theorem columns_108_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 108 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [108, 114).
The correction uses the global selected-column diagonal index. -/
theorem columns_108_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 108 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [108, 114).
The correction uses the global selected-column diagonal index. -/
theorem columns_108_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 108 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [108, 114).
The correction uses the global selected-column diagonal index. -/
theorem columns_108_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 108 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [108, 114). -/
theorem columns_108_checked :
    groupIntervalCheck InverseWords.oppositeWords 108 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_108_g0
  · exact columns_108_g1
  · exact columns_108_g2
  · exact columns_108_g3


/-! Selected columns [114, 120); all 304 output rows. -/

/-- Group 0 on actual selected columns [114, 120).
The correction uses the global selected-column diagonal index. -/
theorem columns_114_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 114 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [114, 120).
The correction uses the global selected-column diagonal index. -/
theorem columns_114_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 114 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [114, 120).
The correction uses the global selected-column diagonal index. -/
theorem columns_114_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 114 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [114, 120).
The correction uses the global selected-column diagonal index. -/
theorem columns_114_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 114 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [114, 120). -/
theorem columns_114_checked :
    groupIntervalCheck InverseWords.oppositeWords 114 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_114_g0
  · exact columns_114_g1
  · exact columns_114_g2
  · exact columns_114_g3


/-! Selected columns [120, 126); all 304 output rows. -/

/-- Group 0 on actual selected columns [120, 126).
The correction uses the global selected-column diagonal index. -/
theorem columns_120_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 120 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [120, 126).
The correction uses the global selected-column diagonal index. -/
theorem columns_120_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 120 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [120, 126).
The correction uses the global selected-column diagonal index. -/
theorem columns_120_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 120 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [120, 126).
The correction uses the global selected-column diagonal index. -/
theorem columns_120_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 120 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [120, 126). -/
theorem columns_120_checked :
    groupIntervalCheck InverseWords.oppositeWords 120 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_120_g0
  · exact columns_120_g1
  · exact columns_120_g2
  · exact columns_120_g3


/-! Selected columns [126, 132); all 304 output rows. -/

/-- Group 0 on actual selected columns [126, 132).
The correction uses the global selected-column diagonal index. -/
theorem columns_126_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 126 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [126, 132).
The correction uses the global selected-column diagonal index. -/
theorem columns_126_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 126 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [126, 132).
The correction uses the global selected-column diagonal index. -/
theorem columns_126_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 126 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [126, 132).
The correction uses the global selected-column diagonal index. -/
theorem columns_126_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 126 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [126, 132). -/
theorem columns_126_checked :
    groupIntervalCheck InverseWords.oppositeWords 126 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_126_g0
  · exact columns_126_g1
  · exact columns_126_g2
  · exact columns_126_g3


/-! Selected columns [132, 138); all 304 output rows. -/

/-- Group 0 on actual selected columns [132, 138).
The correction uses the global selected-column diagonal index. -/
theorem columns_132_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 132 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [132, 138).
The correction uses the global selected-column diagonal index. -/
theorem columns_132_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 132 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [132, 138).
The correction uses the global selected-column diagonal index. -/
theorem columns_132_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 132 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [132, 138).
The correction uses the global selected-column diagonal index. -/
theorem columns_132_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 132 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [132, 138). -/
theorem columns_132_checked :
    groupIntervalCheck InverseWords.oppositeWords 132 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_132_g0
  · exact columns_132_g1
  · exact columns_132_g2
  · exact columns_132_g3


/-! Selected columns [138, 144); all 304 output rows. -/

/-- Group 0 on actual selected columns [138, 144).
The correction uses the global selected-column diagonal index. -/
theorem columns_138_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 138 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [138, 144).
The correction uses the global selected-column diagonal index. -/
theorem columns_138_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 138 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [138, 144).
The correction uses the global selected-column diagonal index. -/
theorem columns_138_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 138 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [138, 144).
The correction uses the global selected-column diagonal index. -/
theorem columns_138_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 138 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [138, 144). -/
theorem columns_138_checked :
    groupIntervalCheck InverseWords.oppositeWords 138 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_138_g0
  · exact columns_138_g1
  · exact columns_138_g2
  · exact columns_138_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
