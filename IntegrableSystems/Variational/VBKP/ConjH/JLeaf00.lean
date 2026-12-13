module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 00

All arithmetic uses the committed complete descriptors and shared inverse.
Each interval has separate kernel declarations for rows, counts and four
groups. No witness literal is copied into this module. Global column
indices determine the diagonal correction and cubic flag exemption.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JFullCheck

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100

/-! Interval [262, 274); recorded work 1152 raw terms, 707 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk15_rows :
    rowsCheck JDescriptors.descriptors 262 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk15_counts :
    countsCheck JDescriptors.descriptors 262 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk15_g0 :
    groupsCheck JDescriptors.descriptors 262 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk15_g1 :
    groupsCheck JDescriptors.descriptors 262 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk15_g2 :
    groupsCheck JDescriptors.descriptors 262 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk15_g3 :
    groupsCheck JDescriptors.descriptors 262 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk15_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 262 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 262 12
    chunk15_rows chunk15_counts
    chunk15_g0 chunk15_g1 chunk15_g2 chunk15_g3

/-! Interval [274, 275); recorded work 544 raw terms, 889 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk16_rows :
    rowsCheck JDescriptors.descriptors 274 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk16_counts :
    countsCheck JDescriptors.descriptors 274 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk16_g0 :
    groupsCheck JDescriptors.descriptors 274 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk16_g1 :
    groupsCheck JDescriptors.descriptors 274 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk16_g2 :
    groupsCheck JDescriptors.descriptors 274 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk16_g3 :
    groupsCheck JDescriptors.descriptors 274 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk16_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 274 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 274 1
    chunk16_rows chunk16_counts
    chunk16_g0 chunk16_g1 chunk16_g2 chunk16_g3

/-! Interval [275, 277); recorded work 1088 raw terms, 689 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk17_rows :
    rowsCheck JDescriptors.descriptors 275 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk17_counts :
    countsCheck JDescriptors.descriptors 275 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk17_g0 :
    groupsCheck JDescriptors.descriptors 275 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk17_g1 :
    groupsCheck JDescriptors.descriptors 275 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk17_g2 :
    groupsCheck JDescriptors.descriptors 275 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk17_g3 :
    groupsCheck JDescriptors.descriptors 275 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk17_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 275 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 275 2
    chunk17_rows chunk17_counts
    chunk17_g0 chunk17_g1 chunk17_g2 chunk17_g3

/-! Interval [277, 278); recorded work 544 raw terms, 889 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk18_rows :
    rowsCheck JDescriptors.descriptors 277 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk18_counts :
    countsCheck JDescriptors.descriptors 277 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk18_g0 :
    groupsCheck JDescriptors.descriptors 277 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk18_g1 :
    groupsCheck JDescriptors.descriptors 277 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk18_g2 :
    groupsCheck JDescriptors.descriptors 277 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk18_g3 :
    groupsCheck JDescriptors.descriptors 277 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk18_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 277 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 277 1
    chunk18_rows chunk18_counts
    chunk18_g0 chunk18_g1 chunk18_g2 chunk18_g3

/-! Interval [278, 280); recorded work 1088 raw terms, 818 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk19_rows :
    rowsCheck JDescriptors.descriptors 278 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk19_counts :
    countsCheck JDescriptors.descriptors 278 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk19_g0 :
    groupsCheck JDescriptors.descriptors 278 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk19_g1 :
    groupsCheck JDescriptors.descriptors 278 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk19_g2 :
    groupsCheck JDescriptors.descriptors 278 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk19_g3 :
    groupsCheck JDescriptors.descriptors 278 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk19_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 278 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 278 2
    chunk19_rows chunk19_counts
    chunk19_g0 chunk19_g1 chunk19_g2 chunk19_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
