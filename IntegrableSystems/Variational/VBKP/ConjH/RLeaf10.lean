module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 300 through 329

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

/-! Selected columns [300, 306); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [300, 306).
The diagonal correction uses global selected-column indices. -/
theorem columns_300_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 300 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [300, 306).
The diagonal correction uses global selected-column indices. -/
theorem columns_300_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 300 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [300, 306).
The diagonal correction uses global selected-column indices. -/
theorem columns_300_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 300 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [300, 306).
The diagonal correction uses global selected-column indices. -/
theorem columns_300_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 300 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [300, 306). -/
theorem columns_300_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 300 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_300_g0
  · exact columns_300_g1
  · exact columns_300_g2
  · exact columns_300_g3


/-! Selected columns [306, 312); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [306, 312).
The diagonal correction uses global selected-column indices. -/
theorem columns_306_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 306 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [306, 312).
The diagonal correction uses global selected-column indices. -/
theorem columns_306_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 306 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [306, 312).
The diagonal correction uses global selected-column indices. -/
theorem columns_306_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 306 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [306, 312).
The diagonal correction uses global selected-column indices. -/
theorem columns_306_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 306 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [306, 312). -/
theorem columns_306_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 306 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_306_g0
  · exact columns_306_g1
  · exact columns_306_g2
  · exact columns_306_g3


/-! Selected columns [312, 318); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [312, 318).
The diagonal correction uses global selected-column indices. -/
theorem columns_312_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 312 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [312, 318).
The diagonal correction uses global selected-column indices. -/
theorem columns_312_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 312 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [312, 318).
The diagonal correction uses global selected-column indices. -/
theorem columns_312_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 312 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [312, 318).
The diagonal correction uses global selected-column indices. -/
theorem columns_312_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 312 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [312, 318). -/
theorem columns_312_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 312 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_312_g0
  · exact columns_312_g1
  · exact columns_312_g2
  · exact columns_312_g3


/-! Selected columns [318, 324); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [318, 324).
The diagonal correction uses global selected-column indices. -/
theorem columns_318_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 318 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [318, 324).
The diagonal correction uses global selected-column indices. -/
theorem columns_318_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 318 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [318, 324).
The diagonal correction uses global selected-column indices. -/
theorem columns_318_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 318 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [318, 324).
The diagonal correction uses global selected-column indices. -/
theorem columns_318_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 318 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [318, 324). -/
theorem columns_318_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 318 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_318_g0
  · exact columns_318_g1
  · exact columns_318_g2
  · exact columns_318_g3


/-! Selected columns [324, 330); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [324, 330).
The diagonal correction uses global selected-column indices. -/
theorem columns_324_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 324 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [324, 330).
The diagonal correction uses global selected-column indices. -/
theorem columns_324_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 324 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [324, 330).
The diagonal correction uses global selected-column indices. -/
theorem columns_324_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 324 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [324, 330).
The diagonal correction uses global selected-column indices. -/
theorem columns_324_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 324 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [324, 330). -/
theorem columns_324_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 324 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_324_g0
  · exact columns_324_g1
  · exact columns_324_g2
  · exact columns_324_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
