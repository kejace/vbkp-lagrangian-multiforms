module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 60 through 89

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

/-! Selected columns [60, 66); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [60, 66).
The diagonal correction uses global selected-column indices. -/
theorem columns_060_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 60 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [60, 66).
The diagonal correction uses global selected-column indices. -/
theorem columns_060_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 60 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [60, 66).
The diagonal correction uses global selected-column indices. -/
theorem columns_060_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 60 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [60, 66).
The diagonal correction uses global selected-column indices. -/
theorem columns_060_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 60 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [60, 66). -/
theorem columns_060_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 60 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_060_g0
  · exact columns_060_g1
  · exact columns_060_g2
  · exact columns_060_g3


/-! Selected columns [66, 72); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [66, 72).
The diagonal correction uses global selected-column indices. -/
theorem columns_066_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 66 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [66, 72).
The diagonal correction uses global selected-column indices. -/
theorem columns_066_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 66 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [66, 72).
The diagonal correction uses global selected-column indices. -/
theorem columns_066_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 66 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [66, 72).
The diagonal correction uses global selected-column indices. -/
theorem columns_066_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 66 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [66, 72). -/
theorem columns_066_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 66 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_066_g0
  · exact columns_066_g1
  · exact columns_066_g2
  · exact columns_066_g3


/-! Selected columns [72, 78); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [72, 78).
The diagonal correction uses global selected-column indices. -/
theorem columns_072_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 72 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [72, 78).
The diagonal correction uses global selected-column indices. -/
theorem columns_072_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 72 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [72, 78).
The diagonal correction uses global selected-column indices. -/
theorem columns_072_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 72 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [72, 78).
The diagonal correction uses global selected-column indices. -/
theorem columns_072_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 72 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [72, 78). -/
theorem columns_072_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 72 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_072_g0
  · exact columns_072_g1
  · exact columns_072_g2
  · exact columns_072_g3


/-! Selected columns [78, 84); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [78, 84).
The diagonal correction uses global selected-column indices. -/
theorem columns_078_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 78 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [78, 84).
The diagonal correction uses global selected-column indices. -/
theorem columns_078_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 78 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [78, 84).
The diagonal correction uses global selected-column indices. -/
theorem columns_078_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 78 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [78, 84).
The diagonal correction uses global selected-column indices. -/
theorem columns_078_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 78 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [78, 84). -/
theorem columns_078_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 78 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_078_g0
  · exact columns_078_g1
  · exact columns_078_g2
  · exact columns_078_g3


/-! Selected columns [84, 90); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [84, 90).
The diagonal correction uses global selected-column indices. -/
theorem columns_084_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 84 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [84, 90).
The diagonal correction uses global selected-column indices. -/
theorem columns_084_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 84 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [84, 90).
The diagonal correction uses global selected-column indices. -/
theorem columns_084_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 84 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [84, 90).
The diagonal correction uses global selected-column indices. -/
theorem columns_084_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 84 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [84, 90). -/
theorem columns_084_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 84 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_084_g0
  · exact columns_084_g1
  · exact columns_084_g2
  · exact columns_084_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
