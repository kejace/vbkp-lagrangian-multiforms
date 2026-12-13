module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 05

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

/-! Interval [285, 286); recorded work 544 raw terms, 859 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk25_rows :
    rowsCheck JDescriptors.descriptors 285 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk25_counts :
    countsCheck JDescriptors.descriptors 285 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk25_g0 :
    groupsCheck JDescriptors.descriptors 285 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk25_g1 :
    groupsCheck JDescriptors.descriptors 285 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk25_g2 :
    groupsCheck JDescriptors.descriptors 285 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk25_g3 :
    groupsCheck JDescriptors.descriptors 285 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk25_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 285 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 285 1
    chunk25_rows chunk25_counts
    chunk25_g0 chunk25_g1 chunk25_g2 chunk25_g3

/-! Interval [286, 288); recorded work 1088 raw terms, 146 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk26_rows :
    rowsCheck JDescriptors.descriptors 286 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk26_counts :
    countsCheck JDescriptors.descriptors 286 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk26_g0 :
    groupsCheck JDescriptors.descriptors 286 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk26_g1 :
    groupsCheck JDescriptors.descriptors 286 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk26_g2 :
    groupsCheck JDescriptors.descriptors 286 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk26_g3 :
    groupsCheck JDescriptors.descriptors 286 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk26_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 286 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 286 2
    chunk26_rows chunk26_counts
    chunk26_g0 chunk26_g1 chunk26_g2 chunk26_g3

/-! Interval [288, 290); recorded work 1088 raw terms, 145 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk27_rows :
    rowsCheck JDescriptors.descriptors 288 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk27_counts :
    countsCheck JDescriptors.descriptors 288 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk27_g0 :
    groupsCheck JDescriptors.descriptors 288 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk27_g1 :
    groupsCheck JDescriptors.descriptors 288 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk27_g2 :
    groupsCheck JDescriptors.descriptors 288 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk27_g3 :
    groupsCheck JDescriptors.descriptors 288 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk27_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 288 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 288 2
    chunk27_rows chunk27_counts
    chunk27_g0 chunk27_g1 chunk27_g2 chunk27_g3

/-! Interval [290, 292); recorded work 1088 raw terms, 271 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk28_rows :
    rowsCheck JDescriptors.descriptors 290 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk28_counts :
    countsCheck JDescriptors.descriptors 290 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk28_g0 :
    groupsCheck JDescriptors.descriptors 290 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk28_g1 :
    groupsCheck JDescriptors.descriptors 290 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk28_g2 :
    groupsCheck JDescriptors.descriptors 290 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk28_g3 :
    groupsCheck JDescriptors.descriptors 290 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk28_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 290 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 290 2
    chunk28_rows chunk28_counts
    chunk28_g0 chunk28_g1 chunk28_g2 chunk28_g3

/-! Interval [292, 294); recorded work 1088 raw terms, 227 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk29_rows :
    rowsCheck JDescriptors.descriptors 292 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk29_counts :
    countsCheck JDescriptors.descriptors 292 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk29_g0 :
    groupsCheck JDescriptors.descriptors 292 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk29_g1 :
    groupsCheck JDescriptors.descriptors 292 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk29_g2 :
    groupsCheck JDescriptors.descriptors 292 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk29_g3 :
    groupsCheck JDescriptors.descriptors 292 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk29_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 292 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 292 2
    chunk29_rows chunk29_counts
    chunk29_g0 chunk29_g1 chunk29_g2 chunk29_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
