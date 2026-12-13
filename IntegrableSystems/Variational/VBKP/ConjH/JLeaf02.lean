module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 02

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

/-! Interval [142, 154); recorded work 1152 raw terms, 87 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk05_rows :
    rowsCheck JDescriptors.descriptors 142 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk05_counts :
    countsCheck JDescriptors.descriptors 142 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk05_g0 :
    groupsCheck JDescriptors.descriptors 142 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk05_g1 :
    groupsCheck JDescriptors.descriptors 142 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk05_g2 :
    groupsCheck JDescriptors.descriptors 142 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk05_g3 :
    groupsCheck JDescriptors.descriptors 142 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk05_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 142 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 142 12
    chunk05_rows chunk05_counts
    chunk05_g0 chunk05_g1 chunk05_g2 chunk05_g3

/-! Interval [154, 166); recorded work 1152 raw terms, 455 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk06_rows :
    rowsCheck JDescriptors.descriptors 154 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk06_counts :
    countsCheck JDescriptors.descriptors 154 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk06_g0 :
    groupsCheck JDescriptors.descriptors 154 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk06_g1 :
    groupsCheck JDescriptors.descriptors 154 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk06_g2 :
    groupsCheck JDescriptors.descriptors 154 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk06_g3 :
    groupsCheck JDescriptors.descriptors 154 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk06_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 154 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 154 12
    chunk06_rows chunk06_counts
    chunk06_g0 chunk06_g1 chunk06_g2 chunk06_g3

/-! Interval [166, 178); recorded work 1152 raw terms, 746 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk07_rows :
    rowsCheck JDescriptors.descriptors 166 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk07_counts :
    countsCheck JDescriptors.descriptors 166 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk07_g0 :
    groupsCheck JDescriptors.descriptors 166 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk07_g1 :
    groupsCheck JDescriptors.descriptors 166 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk07_g2 :
    groupsCheck JDescriptors.descriptors 166 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk07_g3 :
    groupsCheck JDescriptors.descriptors 166 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk07_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 166 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 166 12
    chunk07_rows chunk07_counts
    chunk07_g0 chunk07_g1 chunk07_g2 chunk07_g3

/-! Interval [178, 190); recorded work 1152 raw terms, 558 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk08_rows :
    rowsCheck JDescriptors.descriptors 178 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk08_counts :
    countsCheck JDescriptors.descriptors 178 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk08_g0 :
    groupsCheck JDescriptors.descriptors 178 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk08_g1 :
    groupsCheck JDescriptors.descriptors 178 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk08_g2 :
    groupsCheck JDescriptors.descriptors 178 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk08_g3 :
    groupsCheck JDescriptors.descriptors 178 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk08_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 178 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 178 12
    chunk08_rows chunk08_counts
    chunk08_g0 chunk08_g1 chunk08_g2 chunk08_g3

/-! Interval [190, 202); recorded work 1152 raw terms, 588 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk09_rows :
    rowsCheck JDescriptors.descriptors 190 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk09_counts :
    countsCheck JDescriptors.descriptors 190 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk09_g0 :
    groupsCheck JDescriptors.descriptors 190 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk09_g1 :
    groupsCheck JDescriptors.descriptors 190 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk09_g2 :
    groupsCheck JDescriptors.descriptors 190 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk09_g3 :
    groupsCheck JDescriptors.descriptors 190 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk09_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 190 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 190 12
    chunk09_rows chunk09_counts
    chunk09_g0 chunk09_g1 chunk09_g2 chunk09_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
