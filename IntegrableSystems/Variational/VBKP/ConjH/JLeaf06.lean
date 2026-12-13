module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 06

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

/-! Interval [294, 296); recorded work 1088 raw terms, 201 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk30_rows :
    rowsCheck JDescriptors.descriptors 294 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk30_counts :
    countsCheck JDescriptors.descriptors 294 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk30_g0 :
    groupsCheck JDescriptors.descriptors 294 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk30_g1 :
    groupsCheck JDescriptors.descriptors 294 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk30_g2 :
    groupsCheck JDescriptors.descriptors 294 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk30_g3 :
    groupsCheck JDescriptors.descriptors 294 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk30_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 294 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 294 2
    chunk30_rows chunk30_counts
    chunk30_g0 chunk30_g1 chunk30_g2 chunk30_g3

/-! Interval [296, 298); recorded work 1088 raw terms, 149 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk31_rows :
    rowsCheck JDescriptors.descriptors 296 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk31_counts :
    countsCheck JDescriptors.descriptors 296 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk31_g0 :
    groupsCheck JDescriptors.descriptors 296 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk31_g1 :
    groupsCheck JDescriptors.descriptors 296 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk31_g2 :
    groupsCheck JDescriptors.descriptors 296 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk31_g3 :
    groupsCheck JDescriptors.descriptors 296 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk31_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 296 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 296 2
    chunk31_rows chunk31_counts
    chunk31_g0 chunk31_g1 chunk31_g2 chunk31_g3

/-! Interval [298, 300); recorded work 1088 raw terms, 291 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk32_rows :
    rowsCheck JDescriptors.descriptors 298 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk32_counts :
    countsCheck JDescriptors.descriptors 298 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk32_g0 :
    groupsCheck JDescriptors.descriptors 298 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk32_g1 :
    groupsCheck JDescriptors.descriptors 298 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk32_g2 :
    groupsCheck JDescriptors.descriptors 298 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk32_g3 :
    groupsCheck JDescriptors.descriptors 298 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk32_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 298 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 298 2
    chunk32_rows chunk32_counts
    chunk32_g0 chunk32_g1 chunk32_g2 chunk32_g3

/-! Interval [300, 302); recorded work 1088 raw terms, 299 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk33_rows :
    rowsCheck JDescriptors.descriptors 300 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk33_counts :
    countsCheck JDescriptors.descriptors 300 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk33_g0 :
    groupsCheck JDescriptors.descriptors 300 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk33_g1 :
    groupsCheck JDescriptors.descriptors 300 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk33_g2 :
    groupsCheck JDescriptors.descriptors 300 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk33_g3 :
    groupsCheck JDescriptors.descriptors 300 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk33_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 300 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 300 2
    chunk33_rows chunk33_counts
    chunk33_g0 chunk33_g1 chunk33_g2 chunk33_g3

/-! Interval [302, 304); recorded work 1088 raw terms, 131 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk34_rows :
    rowsCheck JDescriptors.descriptors 302 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk34_counts :
    countsCheck JDescriptors.descriptors 302 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk34_g0 :
    groupsCheck JDescriptors.descriptors 302 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk34_g1 :
    groupsCheck JDescriptors.descriptors 302 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk34_g2 :
    groupsCheck JDescriptors.descriptors 302 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk34_g3 :
    groupsCheck JDescriptors.descriptors 302 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk34_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 302 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 302 2
    chunk34_rows chunk34_counts
    chunk34_g0 chunk34_g1 chunk34_g2 chunk34_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
