module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 90 through 119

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

/-! Selected columns [90, 96); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [90, 96).
The diagonal correction uses global selected-column indices. -/
theorem columns_090_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 90 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [90, 96).
The diagonal correction uses global selected-column indices. -/
theorem columns_090_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 90 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [90, 96).
The diagonal correction uses global selected-column indices. -/
theorem columns_090_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 90 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [90, 96).
The diagonal correction uses global selected-column indices. -/
theorem columns_090_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 90 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [90, 96). -/
theorem columns_090_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 90 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_090_g0
  · exact columns_090_g1
  · exact columns_090_g2
  · exact columns_090_g3


/-! Selected columns [96, 102); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [96, 102).
The diagonal correction uses global selected-column indices. -/
theorem columns_096_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 96 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [96, 102).
The diagonal correction uses global selected-column indices. -/
theorem columns_096_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 96 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [96, 102).
The diagonal correction uses global selected-column indices. -/
theorem columns_096_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 96 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [96, 102).
The diagonal correction uses global selected-column indices. -/
theorem columns_096_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 96 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [96, 102). -/
theorem columns_096_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 96 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_096_g0
  · exact columns_096_g1
  · exact columns_096_g2
  · exact columns_096_g3


/-! Selected columns [102, 108); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [102, 108).
The diagonal correction uses global selected-column indices. -/
theorem columns_102_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 102 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [102, 108).
The diagonal correction uses global selected-column indices. -/
theorem columns_102_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 102 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [102, 108).
The diagonal correction uses global selected-column indices. -/
theorem columns_102_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 102 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [102, 108).
The diagonal correction uses global selected-column indices. -/
theorem columns_102_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 102 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [102, 108). -/
theorem columns_102_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 102 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_102_g0
  · exact columns_102_g1
  · exact columns_102_g2
  · exact columns_102_g3


/-! Selected columns [108, 114); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [108, 114).
The diagonal correction uses global selected-column indices. -/
theorem columns_108_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 108 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [108, 114).
The diagonal correction uses global selected-column indices. -/
theorem columns_108_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 108 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [108, 114).
The diagonal correction uses global selected-column indices. -/
theorem columns_108_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 108 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [108, 114).
The diagonal correction uses global selected-column indices. -/
theorem columns_108_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 108 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [108, 114). -/
theorem columns_108_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 108 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_108_g0
  · exact columns_108_g1
  · exact columns_108_g2
  · exact columns_108_g3


/-! Selected columns [114, 120); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [114, 120).
The diagonal correction uses global selected-column indices. -/
theorem columns_114_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 114 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [114, 120).
The diagonal correction uses global selected-column indices. -/
theorem columns_114_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 114 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [114, 120).
The diagonal correction uses global selected-column indices. -/
theorem columns_114_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 114 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [114, 120).
The diagonal correction uses global selected-column indices. -/
theorem columns_114_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 114 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [114, 120). -/
theorem columns_114_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 114 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_114_g0
  · exact columns_114_g1
  · exact columns_114_g2
  · exact columns_114_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
