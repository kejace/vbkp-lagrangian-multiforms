module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 210 through 239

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

/-! Selected columns [210, 216); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [210, 216).
The diagonal correction uses global selected-column indices. -/
theorem columns_210_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 210 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [210, 216).
The diagonal correction uses global selected-column indices. -/
theorem columns_210_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 210 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [210, 216).
The diagonal correction uses global selected-column indices. -/
theorem columns_210_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 210 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [210, 216).
The diagonal correction uses global selected-column indices. -/
theorem columns_210_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 210 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [210, 216). -/
theorem columns_210_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 210 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_210_g0
  · exact columns_210_g1
  · exact columns_210_g2
  · exact columns_210_g3


/-! Selected columns [216, 222); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [216, 222).
The diagonal correction uses global selected-column indices. -/
theorem columns_216_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 216 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [216, 222).
The diagonal correction uses global selected-column indices. -/
theorem columns_216_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 216 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [216, 222).
The diagonal correction uses global selected-column indices. -/
theorem columns_216_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 216 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [216, 222).
The diagonal correction uses global selected-column indices. -/
theorem columns_216_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 216 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [216, 222). -/
theorem columns_216_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 216 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_216_g0
  · exact columns_216_g1
  · exact columns_216_g2
  · exact columns_216_g3


/-! Selected columns [222, 228); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [222, 228).
The diagonal correction uses global selected-column indices. -/
theorem columns_222_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 222 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [222, 228).
The diagonal correction uses global selected-column indices. -/
theorem columns_222_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 222 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [222, 228).
The diagonal correction uses global selected-column indices. -/
theorem columns_222_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 222 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [222, 228).
The diagonal correction uses global selected-column indices. -/
theorem columns_222_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 222 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [222, 228). -/
theorem columns_222_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 222 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_222_g0
  · exact columns_222_g1
  · exact columns_222_g2
  · exact columns_222_g3


/-! Selected columns [228, 234); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [228, 234).
The diagonal correction uses global selected-column indices. -/
theorem columns_228_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 228 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [228, 234).
The diagonal correction uses global selected-column indices. -/
theorem columns_228_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 228 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [228, 234).
The diagonal correction uses global selected-column indices. -/
theorem columns_228_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 228 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [228, 234).
The diagonal correction uses global selected-column indices. -/
theorem columns_228_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 228 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [228, 234). -/
theorem columns_228_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 228 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_228_g0
  · exact columns_228_g1
  · exact columns_228_g2
  · exact columns_228_g3


/-! Selected columns [234, 240); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [234, 240).
The diagonal correction uses global selected-column indices. -/
theorem columns_234_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 234 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [234, 240).
The diagonal correction uses global selected-column indices. -/
theorem columns_234_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 234 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [234, 240).
The diagonal correction uses global selected-column indices. -/
theorem columns_234_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 234 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [234, 240).
The diagonal correction uses global selected-column indices. -/
theorem columns_234_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 234 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [234, 240). -/
theorem columns_234_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 234 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_234_g0
  · exact columns_234_g1
  · exact columns_234_g2
  · exact columns_234_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
