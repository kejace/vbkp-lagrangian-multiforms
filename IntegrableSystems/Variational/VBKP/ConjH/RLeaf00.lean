module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 0 through 29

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

/-! Selected columns [0, 6); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [0, 6).
The diagonal correction uses global selected-column indices. -/
theorem columns_000_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 0 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [0, 6).
The diagonal correction uses global selected-column indices. -/
theorem columns_000_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 0 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [0, 6).
The diagonal correction uses global selected-column indices. -/
theorem columns_000_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 0 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [0, 6).
The diagonal correction uses global selected-column indices. -/
theorem columns_000_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 0 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [0, 6). -/
theorem columns_000_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 0 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_000_g0
  · exact columns_000_g1
  · exact columns_000_g2
  · exact columns_000_g3


/-! Selected columns [6, 12); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [6, 12).
The diagonal correction uses global selected-column indices. -/
theorem columns_006_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 6 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [6, 12).
The diagonal correction uses global selected-column indices. -/
theorem columns_006_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 6 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [6, 12).
The diagonal correction uses global selected-column indices. -/
theorem columns_006_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 6 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [6, 12).
The diagonal correction uses global selected-column indices. -/
theorem columns_006_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 6 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [6, 12). -/
theorem columns_006_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 6 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_006_g0
  · exact columns_006_g1
  · exact columns_006_g2
  · exact columns_006_g3


/-! Selected columns [12, 18); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [12, 18).
The diagonal correction uses global selected-column indices. -/
theorem columns_012_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 12 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [12, 18).
The diagonal correction uses global selected-column indices. -/
theorem columns_012_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 12 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [12, 18).
The diagonal correction uses global selected-column indices. -/
theorem columns_012_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 12 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [12, 18).
The diagonal correction uses global selected-column indices. -/
theorem columns_012_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 12 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [12, 18). -/
theorem columns_012_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 12 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_012_g0
  · exact columns_012_g1
  · exact columns_012_g2
  · exact columns_012_g3


/-! Selected columns [18, 24); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [18, 24).
The diagonal correction uses global selected-column indices. -/
theorem columns_018_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 18 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [18, 24).
The diagonal correction uses global selected-column indices. -/
theorem columns_018_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 18 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [18, 24).
The diagonal correction uses global selected-column indices. -/
theorem columns_018_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 18 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [18, 24).
The diagonal correction uses global selected-column indices. -/
theorem columns_018_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 18 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [18, 24). -/
theorem columns_018_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 18 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_018_g0
  · exact columns_018_g1
  · exact columns_018_g2
  · exact columns_018_g3


/-! Selected columns [24, 30); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [24, 30).
The diagonal correction uses global selected-column indices. -/
theorem columns_024_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 24 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [24, 30).
The diagonal correction uses global selected-column indices. -/
theorem columns_024_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 24 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [24, 30).
The diagonal correction uses global selected-column indices. -/
theorem columns_024_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 24 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [24, 30).
The diagonal correction uses global selected-column indices. -/
theorem columns_024_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 24 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [24, 30). -/
theorem columns_024_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 24 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_024_g0
  · exact columns_024_g1
  · exact columns_024_g2
  · exact columns_024_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
