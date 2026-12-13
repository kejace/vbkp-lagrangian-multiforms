module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 216 through 251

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

/-! Selected columns [216, 222); all 304 output rows. -/

/-- Group 0 on actual selected columns [216, 222).
The correction uses the global selected-column diagonal index. -/
theorem columns_216_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 216 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [216, 222).
The correction uses the global selected-column diagonal index. -/
theorem columns_216_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 216 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [216, 222).
The correction uses the global selected-column diagonal index. -/
theorem columns_216_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 216 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [216, 222).
The correction uses the global selected-column diagonal index. -/
theorem columns_216_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 216 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [216, 222). -/
theorem columns_216_checked :
    groupIntervalCheck InverseWords.oppositeWords 216 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_216_g0
  · exact columns_216_g1
  · exact columns_216_g2
  · exact columns_216_g3


/-! Selected columns [222, 228); all 304 output rows. -/

/-- Group 0 on actual selected columns [222, 228).
The correction uses the global selected-column diagonal index. -/
theorem columns_222_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 222 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [222, 228).
The correction uses the global selected-column diagonal index. -/
theorem columns_222_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 222 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [222, 228).
The correction uses the global selected-column diagonal index. -/
theorem columns_222_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 222 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [222, 228).
The correction uses the global selected-column diagonal index. -/
theorem columns_222_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 222 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [222, 228). -/
theorem columns_222_checked :
    groupIntervalCheck InverseWords.oppositeWords 222 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_222_g0
  · exact columns_222_g1
  · exact columns_222_g2
  · exact columns_222_g3


/-! Selected columns [228, 234); all 304 output rows. -/

/-- Group 0 on actual selected columns [228, 234).
The correction uses the global selected-column diagonal index. -/
theorem columns_228_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 228 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [228, 234).
The correction uses the global selected-column diagonal index. -/
theorem columns_228_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 228 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [228, 234).
The correction uses the global selected-column diagonal index. -/
theorem columns_228_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 228 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [228, 234).
The correction uses the global selected-column diagonal index. -/
theorem columns_228_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 228 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [228, 234). -/
theorem columns_228_checked :
    groupIntervalCheck InverseWords.oppositeWords 228 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_228_g0
  · exact columns_228_g1
  · exact columns_228_g2
  · exact columns_228_g3


/-! Selected columns [234, 240); all 304 output rows. -/

/-- Group 0 on actual selected columns [234, 240).
The correction uses the global selected-column diagonal index. -/
theorem columns_234_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 234 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [234, 240).
The correction uses the global selected-column diagonal index. -/
theorem columns_234_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 234 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [234, 240).
The correction uses the global selected-column diagonal index. -/
theorem columns_234_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 234 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [234, 240).
The correction uses the global selected-column diagonal index. -/
theorem columns_234_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 234 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [234, 240). -/
theorem columns_234_checked :
    groupIntervalCheck InverseWords.oppositeWords 234 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_234_g0
  · exact columns_234_g1
  · exact columns_234_g2
  · exact columns_234_g3


/-! Selected columns [240, 246); all 304 output rows. -/

/-- Group 0 on actual selected columns [240, 246).
The correction uses the global selected-column diagonal index. -/
theorem columns_240_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 240 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [240, 246).
The correction uses the global selected-column diagonal index. -/
theorem columns_240_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 240 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [240, 246).
The correction uses the global selected-column diagonal index. -/
theorem columns_240_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 240 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [240, 246).
The correction uses the global selected-column diagonal index. -/
theorem columns_240_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 240 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [240, 246). -/
theorem columns_240_checked :
    groupIntervalCheck InverseWords.oppositeWords 240 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_240_g0
  · exact columns_240_g1
  · exact columns_240_g2
  · exact columns_240_g3


/-! Selected columns [246, 252); all 304 output rows. -/

/-- Group 0 on actual selected columns [246, 252).
The correction uses the global selected-column diagonal index. -/
theorem columns_246_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 246 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [246, 252).
The correction uses the global selected-column diagonal index. -/
theorem columns_246_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 246 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [246, 252).
The correction uses the global selected-column diagonal index. -/
theorem columns_246_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 246 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [246, 252).
The correction uses the global selected-column diagonal index. -/
theorem columns_246_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 246 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [246, 252). -/
theorem columns_246_checked :
    groupIntervalCheck InverseWords.oppositeWords 246 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_246_g0
  · exact columns_246_g1
  · exact columns_246_g2
  · exact columns_246_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
