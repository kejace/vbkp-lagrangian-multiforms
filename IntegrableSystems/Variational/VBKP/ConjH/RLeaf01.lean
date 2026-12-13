module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 30 through 59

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

/-! Selected columns [30, 36); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [30, 36).
The diagonal correction uses global selected-column indices. -/
theorem columns_030_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 30 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [30, 36).
The diagonal correction uses global selected-column indices. -/
theorem columns_030_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 30 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [30, 36).
The diagonal correction uses global selected-column indices. -/
theorem columns_030_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 30 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [30, 36).
The diagonal correction uses global selected-column indices. -/
theorem columns_030_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 30 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [30, 36). -/
theorem columns_030_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 30 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_030_g0
  · exact columns_030_g1
  · exact columns_030_g2
  · exact columns_030_g3


/-! Selected columns [36, 42); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [36, 42).
The diagonal correction uses global selected-column indices. -/
theorem columns_036_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 36 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [36, 42).
The diagonal correction uses global selected-column indices. -/
theorem columns_036_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 36 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [36, 42).
The diagonal correction uses global selected-column indices. -/
theorem columns_036_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 36 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [36, 42).
The diagonal correction uses global selected-column indices. -/
theorem columns_036_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 36 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [36, 42). -/
theorem columns_036_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 36 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_036_g0
  · exact columns_036_g1
  · exact columns_036_g2
  · exact columns_036_g3


/-! Selected columns [42, 48); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [42, 48).
The diagonal correction uses global selected-column indices. -/
theorem columns_042_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 42 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [42, 48).
The diagonal correction uses global selected-column indices. -/
theorem columns_042_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 42 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [42, 48).
The diagonal correction uses global selected-column indices. -/
theorem columns_042_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 42 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [42, 48).
The diagonal correction uses global selected-column indices. -/
theorem columns_042_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 42 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [42, 48). -/
theorem columns_042_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 42 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_042_g0
  · exact columns_042_g1
  · exact columns_042_g2
  · exact columns_042_g3


/-! Selected columns [48, 54); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [48, 54).
The diagonal correction uses global selected-column indices. -/
theorem columns_048_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 48 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [48, 54).
The diagonal correction uses global selected-column indices. -/
theorem columns_048_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 48 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [48, 54).
The diagonal correction uses global selected-column indices. -/
theorem columns_048_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 48 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [48, 54).
The diagonal correction uses global selected-column indices. -/
theorem columns_048_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 48 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [48, 54). -/
theorem columns_048_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 48 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_048_g0
  · exact columns_048_g1
  · exact columns_048_g2
  · exact columns_048_g3


/-! Selected columns [54, 60); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [54, 60).
The diagonal correction uses global selected-column indices. -/
theorem columns_054_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 54 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [54, 60).
The diagonal correction uses global selected-column indices. -/
theorem columns_054_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 54 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [54, 60).
The diagonal correction uses global selected-column indices. -/
theorem columns_054_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 54 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [54, 60).
The diagonal correction uses global selected-column indices. -/
theorem columns_054_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 54 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [54, 60). -/
theorem columns_054_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 54 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_054_g0
  · exact columns_054_g1
  · exact columns_054_g2
  · exact columns_054_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
