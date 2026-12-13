module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeHits

/-!
# O certificate columns 252 through 287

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

/-! Selected columns [252, 258); all 304 output rows. -/

/-- Group 0 on actual selected columns [252, 258).
The correction uses the global selected-column diagonal index. -/
theorem columns_252_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 252 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [252, 258).
The correction uses the global selected-column diagonal index. -/
theorem columns_252_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 252 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [252, 258).
The correction uses the global selected-column diagonal index. -/
theorem columns_252_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 252 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [252, 258).
The correction uses the global selected-column diagonal index. -/
theorem columns_252_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 252 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [252, 258). -/
theorem columns_252_checked :
    groupIntervalCheck InverseWords.oppositeWords 252 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_252_g0
  · exact columns_252_g1
  · exact columns_252_g2
  · exact columns_252_g3


/-! Selected columns [258, 264); all 304 output rows. -/

/-- Group 0 on actual selected columns [258, 264).
The correction uses the global selected-column diagonal index. -/
theorem columns_258_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 258 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [258, 264).
The correction uses the global selected-column diagonal index. -/
theorem columns_258_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 258 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [258, 264).
The correction uses the global selected-column diagonal index. -/
theorem columns_258_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 258 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [258, 264).
The correction uses the global selected-column diagonal index. -/
theorem columns_258_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 258 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [258, 264). -/
theorem columns_258_checked :
    groupIntervalCheck InverseWords.oppositeWords 258 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_258_g0
  · exact columns_258_g1
  · exact columns_258_g2
  · exact columns_258_g3


/-! Selected columns [264, 270); all 304 output rows. -/

/-- Group 0 on actual selected columns [264, 270).
The correction uses the global selected-column diagonal index. -/
theorem columns_264_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 264 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [264, 270).
The correction uses the global selected-column diagonal index. -/
theorem columns_264_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 264 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [264, 270).
The correction uses the global selected-column diagonal index. -/
theorem columns_264_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 264 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [264, 270).
The correction uses the global selected-column diagonal index. -/
theorem columns_264_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 264 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [264, 270). -/
theorem columns_264_checked :
    groupIntervalCheck InverseWords.oppositeWords 264 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_264_g0
  · exact columns_264_g1
  · exact columns_264_g2
  · exact columns_264_g3


/-! Selected columns [270, 276); all 304 output rows. -/

/-- Group 0 on actual selected columns [270, 276).
The correction uses the global selected-column diagonal index. -/
theorem columns_270_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 270 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [270, 276).
The correction uses the global selected-column diagonal index. -/
theorem columns_270_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 270 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [270, 276).
The correction uses the global selected-column diagonal index. -/
theorem columns_270_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 270 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [270, 276).
The correction uses the global selected-column diagonal index. -/
theorem columns_270_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 270 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [270, 276). -/
theorem columns_270_checked :
    groupIntervalCheck InverseWords.oppositeWords 270 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_270_g0
  · exact columns_270_g1
  · exact columns_270_g2
  · exact columns_270_g3


/-! Selected columns [276, 282); all 304 output rows. -/

/-- Group 0 on actual selected columns [276, 282).
The correction uses the global selected-column diagonal index. -/
theorem columns_276_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 276 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [276, 282).
The correction uses the global selected-column diagonal index. -/
theorem columns_276_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 276 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [276, 282).
The correction uses the global selected-column diagonal index. -/
theorem columns_276_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 276 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [276, 282).
The correction uses the global selected-column diagonal index. -/
theorem columns_276_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 276 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [276, 282). -/
theorem columns_276_checked :
    groupIntervalCheck InverseWords.oppositeWords 276 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_276_g0
  · exact columns_276_g1
  · exact columns_276_g2
  · exact columns_276_g3


/-! Selected columns [282, 288); all 304 output rows. -/

/-- Group 0 on actual selected columns [282, 288).
The correction uses the global selected-column diagonal index. -/
theorem columns_282_g0 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 282 6) 0 = true := by
  decide +kernel


/-- Group 1 on actual selected columns [282, 288).
The correction uses the global selected-column diagonal index. -/
theorem columns_282_g1 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 282 6) 1 = true := by
  decide +kernel


/-- Group 2 on actual selected columns [282, 288).
The correction uses the global selected-column diagonal index. -/
theorem columns_282_g2 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 282 6) 2 = true := by
  decide +kernel


/-- Group 3 on actual selected columns [282, 288).
The correction uses the global selected-column diagonal index. -/
theorem columns_282_g3 :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 282 6) 3 = true := by
  decide +kernel


/-- All four packed groups hold on columns [282, 288). -/
theorem columns_282_checked :
    groupIntervalCheck InverseWords.oppositeWords 282 6 = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have hglt : g < 4 := List.mem_range.mp hg
  interval_cases g
  · exact columns_282_g0
  · exact columns_282_g1
  · exact columns_282_g2
  · exact columns_282_g3


end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
