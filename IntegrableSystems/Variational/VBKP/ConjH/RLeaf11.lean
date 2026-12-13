module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 330 through 359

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

/-! Selected columns [330, 336); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [330, 336).
The diagonal correction uses global selected-column indices. -/
theorem columns_330_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 330 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [330, 336).
The diagonal correction uses global selected-column indices. -/
theorem columns_330_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 330 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [330, 336).
The diagonal correction uses global selected-column indices. -/
theorem columns_330_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 330 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [330, 336).
The diagonal correction uses global selected-column indices. -/
theorem columns_330_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 330 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [330, 336). -/
theorem columns_330_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 330 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_330_g0
  · exact columns_330_g1
  · exact columns_330_g2
  · exact columns_330_g3


/-! Selected columns [336, 342); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [336, 342).
The diagonal correction uses global selected-column indices. -/
theorem columns_336_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 336 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [336, 342).
The diagonal correction uses global selected-column indices. -/
theorem columns_336_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 336 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [336, 342).
The diagonal correction uses global selected-column indices. -/
theorem columns_336_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 336 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [336, 342).
The diagonal correction uses global selected-column indices. -/
theorem columns_336_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 336 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [336, 342). -/
theorem columns_336_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 336 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_336_g0
  · exact columns_336_g1
  · exact columns_336_g2
  · exact columns_336_g3


/-! Selected columns [342, 348); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [342, 348).
The diagonal correction uses global selected-column indices. -/
theorem columns_342_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 342 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [342, 348).
The diagonal correction uses global selected-column indices. -/
theorem columns_342_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 342 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [342, 348).
The diagonal correction uses global selected-column indices. -/
theorem columns_342_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 342 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [342, 348).
The diagonal correction uses global selected-column indices. -/
theorem columns_342_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 342 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [342, 348). -/
theorem columns_342_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 342 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_342_g0
  · exact columns_342_g1
  · exact columns_342_g2
  · exact columns_342_g3


/-! Selected columns [348, 354); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [348, 354).
The diagonal correction uses global selected-column indices. -/
theorem columns_348_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 348 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [348, 354).
The diagonal correction uses global selected-column indices. -/
theorem columns_348_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 348 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [348, 354).
The diagonal correction uses global selected-column indices. -/
theorem columns_348_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 348 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [348, 354).
The diagonal correction uses global selected-column indices. -/
theorem columns_348_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 348 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [348, 354). -/
theorem columns_348_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 348 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_348_g0
  · exact columns_348_g1
  · exact columns_348_g2
  · exact columns_348_g3


/-! Selected columns [354, 360); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [354, 360).
The diagonal correction uses global selected-column indices. -/
theorem columns_354_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 354 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [354, 360).
The diagonal correction uses global selected-column indices. -/
theorem columns_354_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 354 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [354, 360).
The diagonal correction uses global selected-column indices. -/
theorem columns_354_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 354 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [354, 360).
The diagonal correction uses global selected-column indices. -/
theorem columns_354_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 354 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [354, 360). -/
theorem columns_354_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 354 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_354_g0
  · exact columns_354_g1
  · exact columns_354_g2
  · exact columns_354_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
