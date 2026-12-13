module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 288 through 295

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

/-! Selected columns [288, 290); all 304 output rows. -/

/-- Group 0 on actual selected columns [288, 290).
The correction uses the global selected-column diagonal index. -/
theorem columns_288_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 288 2) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [288, 290).
The correction uses the global selected-column diagonal index. -/
theorem columns_288_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 288 2) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [288, 290).
The correction uses the global selected-column diagonal index. -/
theorem columns_288_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 288 2) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [288, 290).
The correction uses the global selected-column diagonal index. -/
theorem columns_288_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 288 2) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [288, 290). -/
theorem columns_288_checked :
    groupIntervalCheck InverseWords.oppositeWords 288 2 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_288_g0
  · exact columns_288_g1
  · exact columns_288_g2
  · exact columns_288_g3


/-! Selected columns [290, 292); all 304 output rows. -/

/-- Group 0 on actual selected columns [290, 292).
The correction uses the global selected-column diagonal index. -/
theorem columns_290_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 290 2) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [290, 292).
The correction uses the global selected-column diagonal index. -/
theorem columns_290_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 290 2) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [290, 292).
The correction uses the global selected-column diagonal index. -/
theorem columns_290_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 290 2) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [290, 292).
The correction uses the global selected-column diagonal index. -/
theorem columns_290_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 290 2) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [290, 292). -/
theorem columns_290_checked :
    groupIntervalCheck InverseWords.oppositeWords 290 2 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_290_g0
  · exact columns_290_g1
  · exact columns_290_g2
  · exact columns_290_g3


/-! Selected columns [292, 294); all 304 output rows. -/

/-- Group 0 on actual selected columns [292, 294).
The correction uses the global selected-column diagonal index. -/
theorem columns_292_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 292 2) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [292, 294).
The correction uses the global selected-column diagonal index. -/
theorem columns_292_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 292 2) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [292, 294).
The correction uses the global selected-column diagonal index. -/
theorem columns_292_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 292 2) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [292, 294).
The correction uses the global selected-column diagonal index. -/
theorem columns_292_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 292 2) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [292, 294). -/
theorem columns_292_checked :
    groupIntervalCheck InverseWords.oppositeWords 292 2 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_292_g0
  · exact columns_292_g1
  · exact columns_292_g2
  · exact columns_292_g3


/-! Selected columns [294, 296); all 304 output rows. -/

/-- Group 0 on actual selected columns [294, 296).
The correction uses the global selected-column diagonal index. -/
theorem columns_294_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 294 2) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [294, 296).
The correction uses the global selected-column diagonal index. -/
theorem columns_294_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 294 2) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [294, 296).
The correction uses the global selected-column diagonal index. -/
theorem columns_294_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 294 2) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [294, 296).
The correction uses the global selected-column diagonal index. -/
theorem columns_294_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 294 2) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [294, 296). -/
theorem columns_294_checked :
    groupIntervalCheck InverseWords.oppositeWords 294 2 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_294_g0
  · exact columns_294_g1
  · exact columns_294_g2
  · exact columns_294_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
