module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 180 through 209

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

/-! Selected columns [180, 186); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [180, 186).
The diagonal correction uses global selected-column indices. -/
theorem columns_180_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 180 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [180, 186).
The diagonal correction uses global selected-column indices. -/
theorem columns_180_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 180 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [180, 186).
The diagonal correction uses global selected-column indices. -/
theorem columns_180_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 180 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [180, 186).
The diagonal correction uses global selected-column indices. -/
theorem columns_180_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 180 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [180, 186). -/
theorem columns_180_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 180 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_180_g0
  · exact columns_180_g1
  · exact columns_180_g2
  · exact columns_180_g3


/-! Selected columns [186, 192); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [186, 192).
The diagonal correction uses global selected-column indices. -/
theorem columns_186_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 186 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [186, 192).
The diagonal correction uses global selected-column indices. -/
theorem columns_186_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 186 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [186, 192).
The diagonal correction uses global selected-column indices. -/
theorem columns_186_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 186 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [186, 192).
The diagonal correction uses global selected-column indices. -/
theorem columns_186_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 186 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [186, 192). -/
theorem columns_186_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 186 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_186_g0
  · exact columns_186_g1
  · exact columns_186_g2
  · exact columns_186_g3


/-! Selected columns [192, 198); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [192, 198).
The diagonal correction uses global selected-column indices. -/
theorem columns_192_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 192 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [192, 198).
The diagonal correction uses global selected-column indices. -/
theorem columns_192_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 192 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [192, 198).
The diagonal correction uses global selected-column indices. -/
theorem columns_192_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 192 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [192, 198).
The diagonal correction uses global selected-column indices. -/
theorem columns_192_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 192 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [192, 198). -/
theorem columns_192_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 192 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_192_g0
  · exact columns_192_g1
  · exact columns_192_g2
  · exact columns_192_g3


/-! Selected columns [198, 204); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [198, 204).
The diagonal correction uses global selected-column indices. -/
theorem columns_198_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 198 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [198, 204).
The diagonal correction uses global selected-column indices. -/
theorem columns_198_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 198 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [198, 204).
The diagonal correction uses global selected-column indices. -/
theorem columns_198_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 198 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [198, 204).
The diagonal correction uses global selected-column indices. -/
theorem columns_198_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 198 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [198, 204). -/
theorem columns_198_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 198 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_198_g0
  · exact columns_198_g1
  · exact columns_198_g2
  · exact columns_198_g3


/-! Selected columns [204, 210); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [204, 210).
The diagonal correction uses global selected-column indices. -/
theorem columns_204_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 204 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [204, 210).
The diagonal correction uses global selected-column indices. -/
theorem columns_204_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 204 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [204, 210).
The diagonal correction uses global selected-column indices. -/
theorem columns_204_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 204 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [204, 210).
The diagonal correction uses global selected-column indices. -/
theorem columns_204_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 204 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [204, 210). -/
theorem columns_204_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 204 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_204_g0
  · exact columns_204_g1
  · exact columns_204_g2
  · exact columns_204_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
