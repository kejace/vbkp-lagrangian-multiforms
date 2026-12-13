module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 08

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

/-! Interval [314, 316); recorded work 1088 raw terms, 122 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk40_rows :
    rowsCheck JDescriptors.descriptors 314 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk40_counts :
    countsCheck JDescriptors.descriptors 314 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk40_g0 :
    groupsCheck JDescriptors.descriptors 314 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk40_g1 :
    groupsCheck JDescriptors.descriptors 314 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk40_g2 :
    groupsCheck JDescriptors.descriptors 314 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk40_g3 :
    groupsCheck JDescriptors.descriptors 314 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk40_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 314 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 314 2
    chunk40_rows chunk40_counts
    chunk40_g0 chunk40_g1 chunk40_g2 chunk40_g3

/-! Interval [316, 318); recorded work 1088 raw terms, 119 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk41_rows :
    rowsCheck JDescriptors.descriptors 316 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk41_counts :
    countsCheck JDescriptors.descriptors 316 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk41_g0 :
    groupsCheck JDescriptors.descriptors 316 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk41_g1 :
    groupsCheck JDescriptors.descriptors 316 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk41_g2 :
    groupsCheck JDescriptors.descriptors 316 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk41_g3 :
    groupsCheck JDescriptors.descriptors 316 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk41_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 316 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 316 2
    chunk41_rows chunk41_counts
    chunk41_g0 chunk41_g1 chunk41_g2 chunk41_g3

/-! Interval [318, 320); recorded work 1088 raw terms, 128 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk42_rows :
    rowsCheck JDescriptors.descriptors 318 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk42_counts :
    countsCheck JDescriptors.descriptors 318 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk42_g0 :
    groupsCheck JDescriptors.descriptors 318 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk42_g1 :
    groupsCheck JDescriptors.descriptors 318 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk42_g2 :
    groupsCheck JDescriptors.descriptors 318 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk42_g3 :
    groupsCheck JDescriptors.descriptors 318 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk42_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 318 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 318 2
    chunk42_rows chunk42_counts
    chunk42_g0 chunk42_g1 chunk42_g2 chunk42_g3

/-! Interval [320, 322); recorded work 1088 raw terms, 75 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk43_rows :
    rowsCheck JDescriptors.descriptors 320 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk43_counts :
    countsCheck JDescriptors.descriptors 320 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk43_g0 :
    groupsCheck JDescriptors.descriptors 320 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk43_g1 :
    groupsCheck JDescriptors.descriptors 320 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk43_g2 :
    groupsCheck JDescriptors.descriptors 320 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk43_g3 :
    groupsCheck JDescriptors.descriptors 320 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk43_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 320 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 320 2
    chunk43_rows chunk43_counts
    chunk43_g0 chunk43_g1 chunk43_g2 chunk43_g3

/-! Interval [322, 324); recorded work 1088 raw terms, 342 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk44_rows :
    rowsCheck JDescriptors.descriptors 322 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk44_counts :
    countsCheck JDescriptors.descriptors 322 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk44_g0 :
    groupsCheck JDescriptors.descriptors 322 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk44_g1 :
    groupsCheck JDescriptors.descriptors 322 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk44_g2 :
    groupsCheck JDescriptors.descriptors 322 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk44_g3 :
    groupsCheck JDescriptors.descriptors 322 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk44_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 322 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 322 2
    chunk44_rows chunk44_counts
    chunk44_g0 chunk44_g1 chunk44_g2 chunk44_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
