module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 180 through 215

Each arithmetic declaration checks one of four disjoint packed groups.
The actual hit producer expands ordinary integer normal columns and
lower-minus-upper split-normal products, retaining every repeated term.
Both the producer and saved inverse words are imported once from the
shared modules. There are no alternate entries or inverse literals here.
Group assembly reuses proofs without evaluating the producer again.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OFullCheck

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
set_option Elab.async false
set_option profiler true

/-! Selected columns [180, 186); all 304 output rows. -/

/-- Group 0 on actual selected columns [180, 186).
The correction uses the global selected-column diagonal index. -/
theorem columns_180_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 180 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [180, 186).
The correction uses the global selected-column diagonal index. -/
theorem columns_180_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 180 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [180, 186).
The correction uses the global selected-column diagonal index. -/
theorem columns_180_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 180 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [180, 186).
The correction uses the global selected-column diagonal index. -/
theorem columns_180_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 180 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [180, 186). -/
theorem columns_180_checked :
    groupIntervalCheck InverseWords.oppositeWords 180 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_180_g0
  · exact columns_180_g1
  · exact columns_180_g2
  · exact columns_180_g3


/-! Selected columns [186, 192); all 304 output rows. -/

/-- Group 0 on actual selected columns [186, 192).
The correction uses the global selected-column diagonal index. -/
theorem columns_186_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 186 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [186, 192).
The correction uses the global selected-column diagonal index. -/
theorem columns_186_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 186 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [186, 192).
The correction uses the global selected-column diagonal index. -/
theorem columns_186_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 186 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [186, 192).
The correction uses the global selected-column diagonal index. -/
theorem columns_186_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 186 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [186, 192). -/
theorem columns_186_checked :
    groupIntervalCheck InverseWords.oppositeWords 186 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_186_g0
  · exact columns_186_g1
  · exact columns_186_g2
  · exact columns_186_g3


/-! Selected columns [192, 198); all 304 output rows. -/

/-- Group 0 on actual selected columns [192, 198).
The correction uses the global selected-column diagonal index. -/
theorem columns_192_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 192 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [192, 198).
The correction uses the global selected-column diagonal index. -/
theorem columns_192_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 192 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [192, 198).
The correction uses the global selected-column diagonal index. -/
theorem columns_192_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 192 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [192, 198).
The correction uses the global selected-column diagonal index. -/
theorem columns_192_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 192 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [192, 198). -/
theorem columns_192_checked :
    groupIntervalCheck InverseWords.oppositeWords 192 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_192_g0
  · exact columns_192_g1
  · exact columns_192_g2
  · exact columns_192_g3


/-! Selected columns [198, 204); all 304 output rows. -/

/-- Group 0 on actual selected columns [198, 204).
The correction uses the global selected-column diagonal index. -/
theorem columns_198_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 198 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [198, 204).
The correction uses the global selected-column diagonal index. -/
theorem columns_198_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 198 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [198, 204).
The correction uses the global selected-column diagonal index. -/
theorem columns_198_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 198 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [198, 204).
The correction uses the global selected-column diagonal index. -/
theorem columns_198_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 198 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [198, 204). -/
theorem columns_198_checked :
    groupIntervalCheck InverseWords.oppositeWords 198 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_198_g0
  · exact columns_198_g1
  · exact columns_198_g2
  · exact columns_198_g3


/-! Selected columns [204, 210); all 304 output rows. -/

/-- Group 0 on actual selected columns [204, 210).
The correction uses the global selected-column diagonal index. -/
theorem columns_204_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 204 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [204, 210).
The correction uses the global selected-column diagonal index. -/
theorem columns_204_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 204 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [204, 210).
The correction uses the global selected-column diagonal index. -/
theorem columns_204_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 204 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [204, 210).
The correction uses the global selected-column diagonal index. -/
theorem columns_204_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 204 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [204, 210). -/
theorem columns_204_checked :
    groupIntervalCheck InverseWords.oppositeWords 204 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_204_g0
  · exact columns_204_g1
  · exact columns_204_g2
  · exact columns_204_g3


/-! Selected columns [210, 216); all 304 output rows. -/

/-- Group 0 on actual selected columns [210, 216).
The correction uses the global selected-column diagonal index. -/
theorem columns_210_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 210 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [210, 216).
The correction uses the global selected-column diagonal index. -/
theorem columns_210_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 210 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [210, 216).
The correction uses the global selected-column diagonal index. -/
theorem columns_210_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 210 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [210, 216).
The correction uses the global selected-column diagonal index. -/
theorem columns_210_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 210 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [210, 216). -/
theorem columns_210_checked :
    groupIntervalCheck InverseWords.oppositeWords 210 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_210_g0
  · exact columns_210_g1
  · exact columns_210_g2
  · exact columns_210_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
