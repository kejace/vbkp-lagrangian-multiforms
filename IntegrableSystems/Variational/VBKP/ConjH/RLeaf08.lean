module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 240 through 269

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

/-! Selected columns [240, 246); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [240, 246).
The diagonal correction uses global selected-column indices. -/
theorem columns_240_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 240 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [240, 246).
The diagonal correction uses global selected-column indices. -/
theorem columns_240_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 240 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [240, 246).
The diagonal correction uses global selected-column indices. -/
theorem columns_240_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 240 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [240, 246).
The diagonal correction uses global selected-column indices. -/
theorem columns_240_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 240 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [240, 246). -/
theorem columns_240_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 240 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_240_g0
  · exact columns_240_g1
  · exact columns_240_g2
  · exact columns_240_g3


/-! Selected columns [246, 252); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [246, 252).
The diagonal correction uses global selected-column indices. -/
theorem columns_246_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 246 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [246, 252).
The diagonal correction uses global selected-column indices. -/
theorem columns_246_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 246 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [246, 252).
The diagonal correction uses global selected-column indices. -/
theorem columns_246_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 246 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [246, 252).
The diagonal correction uses global selected-column indices. -/
theorem columns_246_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 246 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [246, 252). -/
theorem columns_246_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 246 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_246_g0
  · exact columns_246_g1
  · exact columns_246_g2
  · exact columns_246_g3


/-! Selected columns [252, 258); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [252, 258).
The diagonal correction uses global selected-column indices. -/
theorem columns_252_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 252 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [252, 258).
The diagonal correction uses global selected-column indices. -/
theorem columns_252_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 252 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [252, 258).
The diagonal correction uses global selected-column indices. -/
theorem columns_252_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 252 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [252, 258).
The diagonal correction uses global selected-column indices. -/
theorem columns_252_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 252 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [252, 258). -/
theorem columns_252_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 252 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_252_g0
  · exact columns_252_g1
  · exact columns_252_g2
  · exact columns_252_g3


/-! Selected columns [258, 264); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [258, 264).
The diagonal correction uses global selected-column indices. -/
theorem columns_258_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 258 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [258, 264).
The diagonal correction uses global selected-column indices. -/
theorem columns_258_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 258 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [258, 264).
The diagonal correction uses global selected-column indices. -/
theorem columns_258_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 258 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [258, 264).
The diagonal correction uses global selected-column indices. -/
theorem columns_258_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 258 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [258, 264). -/
theorem columns_258_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 258 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_258_g0
  · exact columns_258_g1
  · exact columns_258_g2
  · exact columns_258_g3


/-! Selected columns [264, 270); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [264, 270).
The diagonal correction uses global selected-column indices. -/
theorem columns_264_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 264 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [264, 270).
The diagonal correction uses global selected-column indices. -/
theorem columns_264_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 264 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [264, 270).
The diagonal correction uses global selected-column indices. -/
theorem columns_264_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 264 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [264, 270).
The diagonal correction uses global selected-column indices. -/
theorem columns_264_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 264 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [264, 270). -/
theorem columns_264_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 264 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_264_g0
  · exact columns_264_g1
  · exact columns_264_g2
  · exact columns_264_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
