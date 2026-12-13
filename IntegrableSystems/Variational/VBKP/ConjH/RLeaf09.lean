module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 270 through 299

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

/-! Selected columns [270, 276); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [270, 276).
The diagonal correction uses global selected-column indices. -/
theorem columns_270_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 270 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [270, 276).
The diagonal correction uses global selected-column indices. -/
theorem columns_270_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 270 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [270, 276).
The diagonal correction uses global selected-column indices. -/
theorem columns_270_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 270 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [270, 276).
The diagonal correction uses global selected-column indices. -/
theorem columns_270_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 270 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [270, 276). -/
theorem columns_270_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 270 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_270_g0
  · exact columns_270_g1
  · exact columns_270_g2
  · exact columns_270_g3


/-! Selected columns [276, 282); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [276, 282).
The diagonal correction uses global selected-column indices. -/
theorem columns_276_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 276 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [276, 282).
The diagonal correction uses global selected-column indices. -/
theorem columns_276_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 276 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [276, 282).
The diagonal correction uses global selected-column indices. -/
theorem columns_276_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 276 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [276, 282).
The diagonal correction uses global selected-column indices. -/
theorem columns_276_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 276 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [276, 282). -/
theorem columns_276_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 276 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_276_g0
  · exact columns_276_g1
  · exact columns_276_g2
  · exact columns_276_g3


/-! Selected columns [282, 288); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [282, 288).
The diagonal correction uses global selected-column indices. -/
theorem columns_282_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 282 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [282, 288).
The diagonal correction uses global selected-column indices. -/
theorem columns_282_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 282 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [282, 288).
The diagonal correction uses global selected-column indices. -/
theorem columns_282_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 282 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [282, 288).
The diagonal correction uses global selected-column indices. -/
theorem columns_282_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 282 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [282, 288). -/
theorem columns_282_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 282 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_282_g0
  · exact columns_282_g1
  · exact columns_282_g2
  · exact columns_282_g3


/-! Selected columns [288, 294); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [288, 294).
The diagonal correction uses global selected-column indices. -/
theorem columns_288_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 288 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [288, 294).
The diagonal correction uses global selected-column indices. -/
theorem columns_288_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 288 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [288, 294).
The diagonal correction uses global selected-column indices. -/
theorem columns_288_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 288 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [288, 294).
The diagonal correction uses global selected-column indices. -/
theorem columns_288_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 288 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [288, 294). -/
theorem columns_288_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 288 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_288_g0
  · exact columns_288_g1
  · exact columns_288_g2
  · exact columns_288_g3


/-! Selected columns [294, 300); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [294, 300).
The diagonal correction uses global selected-column indices. -/
theorem columns_294_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 294 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [294, 300).
The diagonal correction uses global selected-column indices. -/
theorem columns_294_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 294 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [294, 300).
The diagonal correction uses global selected-column indices. -/
theorem columns_294_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 294 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [294, 300).
The diagonal correction uses global selected-column indices. -/
theorem columns_294_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 294 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [294, 300). -/
theorem columns_294_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 294 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_294_g0
  · exact columns_294_g1
  · exact columns_294_g2
  · exact columns_294_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
