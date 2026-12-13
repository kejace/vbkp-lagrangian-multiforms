module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# R certificate columns 120 through 149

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

/-! Selected columns [120, 126); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [120, 126).
The diagonal correction uses global selected-column indices. -/
theorem columns_120_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 120 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [120, 126).
The diagonal correction uses global selected-column indices. -/
theorem columns_120_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 120 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [120, 126).
The diagonal correction uses global selected-column indices. -/
theorem columns_120_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 120 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [120, 126).
The diagonal correction uses global selected-column indices. -/
theorem columns_120_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 120 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [120, 126). -/
theorem columns_120_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 120 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_120_g0
  · exact columns_120_g1
  · exact columns_120_g2
  · exact columns_120_g3


/-! Selected columns [126, 132); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [126, 132).
The diagonal correction uses global selected-column indices. -/
theorem columns_126_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 126 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [126, 132).
The diagonal correction uses global selected-column indices. -/
theorem columns_126_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 126 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [126, 132).
The diagonal correction uses global selected-column indices. -/
theorem columns_126_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 126 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [126, 132).
The diagonal correction uses global selected-column indices. -/
theorem columns_126_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 126 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [126, 132). -/
theorem columns_126_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 126 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_126_g0
  · exact columns_126_g1
  · exact columns_126_g2
  · exact columns_126_g3


/-! Selected columns [132, 138); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [132, 138).
The diagonal correction uses global selected-column indices. -/
theorem columns_132_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 132 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [132, 138).
The diagonal correction uses global selected-column indices. -/
theorem columns_132_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 132 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [132, 138).
The diagonal correction uses global selected-column indices. -/
theorem columns_132_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 132 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [132, 138).
The diagonal correction uses global selected-column indices. -/
theorem columns_132_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 132 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [132, 138). -/
theorem columns_132_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 132 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_132_g0
  · exact columns_132_g1
  · exact columns_132_g2
  · exact columns_132_g3


/-! Selected columns [138, 144); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [138, 144).
The diagonal correction uses global selected-column indices. -/
theorem columns_138_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 138 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [138, 144).
The diagonal correction uses global selected-column indices. -/
theorem columns_138_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 138 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [138, 144).
The diagonal correction uses global selected-column indices. -/
theorem columns_138_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 138 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [138, 144).
The diagonal correction uses global selected-column indices. -/
theorem columns_138_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 138 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [138, 144). -/
theorem columns_138_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 138 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_138_g0
  · exact columns_138_g1
  · exact columns_138_g2
  · exact columns_138_g3


/-! Selected columns [144, 150); four disjoint packed row groups. -/

/-- Group 0 of the genuine inverse product on columns [144, 150).
The diagonal correction uses global selected-column indices. -/
theorem columns_144_g0 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 144 6) 0 = true := by
  decide +kernel


/-- Group 1 of the genuine inverse product on columns [144, 150).
The diagonal correction uses global selected-column indices. -/
theorem columns_144_g1 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 144 6) 1 = true := by
  decide +kernel


/-- Group 2 of the genuine inverse product on columns [144, 150).
The diagonal correction uses global selected-column indices. -/
theorem columns_144_g2 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 144 6) 2 = true := by
  decide +kernel


/-- Group 3 of the genuine inverse product on columns [144, 150).
The diagonal correction uses global selected-column indices. -/
theorem columns_144_g3 :
    SparseInverse.groupsCheck 90 InverseWords.restrictionWords
      RestrictionMatrix.hits (SparseInverse.columns 144 6) 3 = true := by
  decide +kernel


/-- Assemble all 360 row entries on columns [144, 150). -/
theorem columns_144_checked :
    RestrictionMatrix.groupIntervalCheck InverseWords.restrictionWords 144 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_144_g0
  · exact columns_144_g1
  · exact columns_144_g2
  · exact columns_144_g3


end IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
