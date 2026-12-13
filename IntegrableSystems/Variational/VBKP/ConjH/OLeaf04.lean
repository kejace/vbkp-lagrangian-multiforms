module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 144 through 179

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

/-! Selected columns [144, 150); all 304 output rows. -/

/-- Group 0 on actual selected columns [144, 150).
The correction uses the global selected-column diagonal index. -/
theorem columns_144_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 144 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [144, 150).
The correction uses the global selected-column diagonal index. -/
theorem columns_144_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 144 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [144, 150).
The correction uses the global selected-column diagonal index. -/
theorem columns_144_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 144 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [144, 150).
The correction uses the global selected-column diagonal index. -/
theorem columns_144_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 144 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [144, 150). -/
theorem columns_144_checked :
    groupIntervalCheck InverseWords.oppositeWords 144 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_144_g0
  · exact columns_144_g1
  · exact columns_144_g2
  · exact columns_144_g3


/-! Selected columns [150, 156); all 304 output rows. -/

/-- Group 0 on actual selected columns [150, 156).
The correction uses the global selected-column diagonal index. -/
theorem columns_150_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 150 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [150, 156).
The correction uses the global selected-column diagonal index. -/
theorem columns_150_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 150 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [150, 156).
The correction uses the global selected-column diagonal index. -/
theorem columns_150_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 150 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [150, 156).
The correction uses the global selected-column diagonal index. -/
theorem columns_150_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 150 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [150, 156). -/
theorem columns_150_checked :
    groupIntervalCheck InverseWords.oppositeWords 150 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_150_g0
  · exact columns_150_g1
  · exact columns_150_g2
  · exact columns_150_g3


/-! Selected columns [156, 162); all 304 output rows. -/

/-- Group 0 on actual selected columns [156, 162).
The correction uses the global selected-column diagonal index. -/
theorem columns_156_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 156 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [156, 162).
The correction uses the global selected-column diagonal index. -/
theorem columns_156_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 156 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [156, 162).
The correction uses the global selected-column diagonal index. -/
theorem columns_156_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 156 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [156, 162).
The correction uses the global selected-column diagonal index. -/
theorem columns_156_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 156 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [156, 162). -/
theorem columns_156_checked :
    groupIntervalCheck InverseWords.oppositeWords 156 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_156_g0
  · exact columns_156_g1
  · exact columns_156_g2
  · exact columns_156_g3


/-! Selected columns [162, 168); all 304 output rows. -/

/-- Group 0 on actual selected columns [162, 168).
The correction uses the global selected-column diagonal index. -/
theorem columns_162_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 162 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [162, 168).
The correction uses the global selected-column diagonal index. -/
theorem columns_162_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 162 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [162, 168).
The correction uses the global selected-column diagonal index. -/
theorem columns_162_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 162 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [162, 168).
The correction uses the global selected-column diagonal index. -/
theorem columns_162_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 162 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [162, 168). -/
theorem columns_162_checked :
    groupIntervalCheck InverseWords.oppositeWords 162 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_162_g0
  · exact columns_162_g1
  · exact columns_162_g2
  · exact columns_162_g3


/-! Selected columns [168, 174); all 304 output rows. -/

/-- Group 0 on actual selected columns [168, 174).
The correction uses the global selected-column diagonal index. -/
theorem columns_168_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 168 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [168, 174).
The correction uses the global selected-column diagonal index. -/
theorem columns_168_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 168 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [168, 174).
The correction uses the global selected-column diagonal index. -/
theorem columns_168_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 168 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [168, 174).
The correction uses the global selected-column diagonal index. -/
theorem columns_168_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 168 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [168, 174). -/
theorem columns_168_checked :
    groupIntervalCheck InverseWords.oppositeWords 168 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_168_g0
  · exact columns_168_g1
  · exact columns_168_g2
  · exact columns_168_g3


/-! Selected columns [174, 180); all 304 output rows. -/

/-- Group 0 on actual selected columns [174, 180).
The correction uses the global selected-column diagonal index. -/
theorem columns_174_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 174 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [174, 180).
The correction uses the global selected-column diagonal index. -/
theorem columns_174_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 174 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [174, 180).
The correction uses the global selected-column diagonal index. -/
theorem columns_174_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 174 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [174, 180).
The correction uses the global selected-column diagonal index. -/
theorem columns_174_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 174 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [174, 180). -/
theorem columns_174_checked :
    groupIntervalCheck InverseWords.oppositeWords 174 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_174_g0
  · exact columns_174_g1
  · exact columns_174_g2
  · exact columns_174_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
