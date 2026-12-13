module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 07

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

/-! Interval [304, 306); recorded work 1088 raw terms, 281 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk35_rows :
    rowsCheck JDescriptors.descriptors 304 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk35_counts :
    countsCheck JDescriptors.descriptors 304 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk35_g0 :
    groupsCheck JDescriptors.descriptors 304 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk35_g1 :
    groupsCheck JDescriptors.descriptors 304 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk35_g2 :
    groupsCheck JDescriptors.descriptors 304 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk35_g3 :
    groupsCheck JDescriptors.descriptors 304 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk35_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 304 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 304 2
    chunk35_rows chunk35_counts
    chunk35_g0 chunk35_g1 chunk35_g2 chunk35_g3

/-! Interval [306, 308); recorded work 1088 raw terms, 298 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk36_rows :
    rowsCheck JDescriptors.descriptors 306 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk36_counts :
    countsCheck JDescriptors.descriptors 306 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk36_g0 :
    groupsCheck JDescriptors.descriptors 306 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk36_g1 :
    groupsCheck JDescriptors.descriptors 306 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk36_g2 :
    groupsCheck JDescriptors.descriptors 306 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk36_g3 :
    groupsCheck JDescriptors.descriptors 306 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk36_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 306 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 306 2
    chunk36_rows chunk36_counts
    chunk36_g0 chunk36_g1 chunk36_g2 chunk36_g3

/-! Interval [308, 310); recorded work 1088 raw terms, 129 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk37_rows :
    rowsCheck JDescriptors.descriptors 308 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk37_counts :
    countsCheck JDescriptors.descriptors 308 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk37_g0 :
    groupsCheck JDescriptors.descriptors 308 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk37_g1 :
    groupsCheck JDescriptors.descriptors 308 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk37_g2 :
    groupsCheck JDescriptors.descriptors 308 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk37_g3 :
    groupsCheck JDescriptors.descriptors 308 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk37_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 308 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 308 2
    chunk37_rows chunk37_counts
    chunk37_g0 chunk37_g1 chunk37_g2 chunk37_g3

/-! Interval [310, 312); recorded work 1088 raw terms, 223 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk38_rows :
    rowsCheck JDescriptors.descriptors 310 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk38_counts :
    countsCheck JDescriptors.descriptors 310 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk38_g0 :
    groupsCheck JDescriptors.descriptors 310 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk38_g1 :
    groupsCheck JDescriptors.descriptors 310 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk38_g2 :
    groupsCheck JDescriptors.descriptors 310 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk38_g3 :
    groupsCheck JDescriptors.descriptors 310 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk38_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 310 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 310 2
    chunk38_rows chunk38_counts
    chunk38_g0 chunk38_g1 chunk38_g2 chunk38_g3

/-! Interval [312, 314); recorded work 1088 raw terms, 125 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk39_rows :
    rowsCheck JDescriptors.descriptors 312 2 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk39_counts :
    countsCheck JDescriptors.descriptors 312 2 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk39_g0 :
    groupsCheck JDescriptors.descriptors 312 2 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk39_g1 :
    groupsCheck JDescriptors.descriptors 312 2 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk39_g2 :
    groupsCheck JDescriptors.descriptors 312 2 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk39_g3 :
    groupsCheck JDescriptors.descriptors 312 2 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk39_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 312 2 = true :=
  intervalCheck_of_six JDescriptors.descriptors 312 2
    chunk39_rows chunk39_counts
    chunk39_g0 chunk39_g1 chunk39_g2 chunk39_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
