module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 150 through 179

Each declaration checks one packed group of six actual selected columns.
The executable hit stream retains repeated contributions from the translated
face equations. The inverse words are imported once from the committed data.
All four groups are assembled propositionally after independent checks.
No matrix entries, alternate streams, or inverse literals are supplied here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.RFullCheck

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
set_option Elab.async false
set_option profiler true

/-! Selected columns [150, 156); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [150, 156).
The diagonal correction uses global selected-column indices. -/
theorem columns_150_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 150 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [150, 156).
The diagonal correction uses global selected-column indices. -/
theorem columns_150_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 150 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [150, 156).
The diagonal correction uses global selected-column indices. -/
theorem columns_150_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 150 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [150, 156).
The diagonal correction uses global selected-column indices. -/
theorem columns_150_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 150 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [150, 156). -/
theorem columns_150_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 150 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_150_g0
  · exact columns_150_g1
  · exact columns_150_g2
  · exact columns_150_g3


/-! Selected columns [156, 162); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [156, 162).
The diagonal correction uses global selected-column indices. -/
theorem columns_156_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 156 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [156, 162).
The diagonal correction uses global selected-column indices. -/
theorem columns_156_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 156 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [156, 162).
The diagonal correction uses global selected-column indices. -/
theorem columns_156_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 156 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [156, 162).
The diagonal correction uses global selected-column indices. -/
theorem columns_156_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 156 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [156, 162). -/
theorem columns_156_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 156 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_156_g0
  · exact columns_156_g1
  · exact columns_156_g2
  · exact columns_156_g3


/-! Selected columns [162, 168); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [162, 168).
The diagonal correction uses global selected-column indices. -/
theorem columns_162_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 162 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [162, 168).
The diagonal correction uses global selected-column indices. -/
theorem columns_162_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 162 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [162, 168).
The diagonal correction uses global selected-column indices. -/
theorem columns_162_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 162 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [162, 168).
The diagonal correction uses global selected-column indices. -/
theorem columns_162_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 162 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [162, 168). -/
theorem columns_162_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 162 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_162_g0
  · exact columns_162_g1
  · exact columns_162_g2
  · exact columns_162_g3


/-! Selected columns [168, 174); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [168, 174).
The diagonal correction uses global selected-column indices. -/
theorem columns_168_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 168 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [168, 174).
The diagonal correction uses global selected-column indices. -/
theorem columns_168_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 168 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [168, 174).
The diagonal correction uses global selected-column indices. -/
theorem columns_168_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 168 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [168, 174).
The diagonal correction uses global selected-column indices. -/
theorem columns_168_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 168 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [168, 174). -/
theorem columns_168_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 168 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_168_g0
  · exact columns_168_g1
  · exact columns_168_g2
  · exact columns_168_g3


/-! Selected columns [174, 180); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [174, 180).
The diagonal correction uses global selected-column indices. -/
theorem columns_174_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 174 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [174, 180).
The diagonal correction uses global selected-column indices. -/
theorem columns_174_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 174 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [174, 180).
The diagonal correction uses global selected-column indices. -/
theorem columns_174_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 174 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [174, 180).
The diagonal correction uses global selected-column indices. -/
theorem columns_174_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 174 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [174, 180). -/
theorem columns_174_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 174 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_174_g0
  · exact columns_174_g1
  · exact columns_174_g2
  · exact columns_174_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
