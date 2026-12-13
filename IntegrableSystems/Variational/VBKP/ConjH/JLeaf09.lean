module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 09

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

/-! Interval [324, 326); recorded work 1088 raw terms, 737 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk45_rows :
    rowsCheck JDescriptors.descriptors 324 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk45_counts :
    countsCheck JDescriptors.descriptors 324 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk45_g0 :
    groupsCheck JDescriptors.descriptors 324 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk45_g1 :
    groupsCheck JDescriptors.descriptors 324 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk45_g2 :
    groupsCheck JDescriptors.descriptors 324 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk45_g3 :
    groupsCheck JDescriptors.descriptors 324 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk45_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 324 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 324 2
    chunk45_rows chunk45_counts
    chunk45_g0 chunk45_g1 chunk45_g2 chunk45_g3

/-! Interval [326, 328); recorded work 1088 raw terms, 741 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk46_rows :
    rowsCheck JDescriptors.descriptors 326 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk46_counts :
    countsCheck JDescriptors.descriptors 326 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk46_g0 :
    groupsCheck JDescriptors.descriptors 326 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk46_g1 :
    groupsCheck JDescriptors.descriptors 326 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk46_g2 :
    groupsCheck JDescriptors.descriptors 326 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk46_g3 :
    groupsCheck JDescriptors.descriptors 326 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk46_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 326 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 326 2
    chunk46_rows chunk46_counts
    chunk46_g0 chunk46_g1 chunk46_g2 chunk46_g3

/-! Interval [328, 330); recorded work 1088 raw terms, 345 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk47_rows :
    rowsCheck JDescriptors.descriptors 328 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk47_counts :
    countsCheck JDescriptors.descriptors 328 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk47_g0 :
    groupsCheck JDescriptors.descriptors 328 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk47_g1 :
    groupsCheck JDescriptors.descriptors 328 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk47_g2 :
    groupsCheck JDescriptors.descriptors 328 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk47_g3 :
    groupsCheck JDescriptors.descriptors 328 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk47_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 328 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 328 2
    chunk47_rows chunk47_counts
    chunk47_g0 chunk47_g1 chunk47_g2 chunk47_g3

/-! Interval [330, 332); recorded work 1088 raw terms, 109 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk48_rows :
    rowsCheck JDescriptors.descriptors 330 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk48_counts :
    countsCheck JDescriptors.descriptors 330 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk48_g0 :
    groupsCheck JDescriptors.descriptors 330 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk48_g1 :
    groupsCheck JDescriptors.descriptors 330 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk48_g2 :
    groupsCheck JDescriptors.descriptors 330 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk48_g3 :
    groupsCheck JDescriptors.descriptors 330 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk48_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 330 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 330 2
    chunk48_rows chunk48_counts
    chunk48_g0 chunk48_g1 chunk48_g2 chunk48_g3

/-! Interval [332, 334); recorded work 1088 raw terms, 600 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk49_rows :
    rowsCheck JDescriptors.descriptors 332 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk49_counts :
    countsCheck JDescriptors.descriptors 332 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk49_g0 :
    groupsCheck JDescriptors.descriptors 332 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk49_g1 :
    groupsCheck JDescriptors.descriptors 332 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk49_g2 :
    groupsCheck JDescriptors.descriptors 332 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk49_g3 :
    groupsCheck JDescriptors.descriptors 332 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk49_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 332 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 332 2
    chunk49_rows chunk49_counts
    chunk49_g0 chunk49_g1 chunk49_g2 chunk49_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
