module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 01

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

/-! Interval [0, 32); recorded work 240 raw terms, 53 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk00_rows :
    rowsCheck JDescriptors.descriptors 0 32 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk00_counts :
    countsCheck JDescriptors.descriptors 0 32 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk00_g0 :
    groupsCheck JDescriptors.descriptors 0 32 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk00_g1 :
    groupsCheck JDescriptors.descriptors 0 32 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk00_g2 :
    groupsCheck JDescriptors.descriptors 0 32 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk00_g3 :
    groupsCheck JDescriptors.descriptors 0 32 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk00_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 0 32 = true :=
  intervalCheck_of_six JDescriptors.descriptors 0 32
    chunk00_rows chunk00_counts
    chunk00_g0 chunk00_g1 chunk00_g2 chunk00_g3

/-! Interval [32, 64); recorded work 448 raw terms, 79 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk01_rows :
    rowsCheck JDescriptors.descriptors 32 32 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk01_counts :
    countsCheck JDescriptors.descriptors 32 32 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk01_g0 :
    groupsCheck JDescriptors.descriptors 32 32 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk01_g1 :
    groupsCheck JDescriptors.descriptors 32 32 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk01_g2 :
    groupsCheck JDescriptors.descriptors 32 32 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk01_g3 :
    groupsCheck JDescriptors.descriptors 32 32 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk01_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 32 32 = true :=
  intervalCheck_of_six JDescriptors.descriptors 32 32
    chunk01_rows chunk01_counts
    chunk01_g0 chunk01_g1 chunk01_g2 chunk01_g3

/-! Interval [64, 96); recorded work 448 raw terms, 85 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk02_rows :
    rowsCheck JDescriptors.descriptors 64 32 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk02_counts :
    countsCheck JDescriptors.descriptors 64 32 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk02_g0 :
    groupsCheck JDescriptors.descriptors 64 32 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk02_g1 :
    groupsCheck JDescriptors.descriptors 64 32 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk02_g2 :
    groupsCheck JDescriptors.descriptors 64 32 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk02_g3 :
    groupsCheck JDescriptors.descriptors 64 32 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk02_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 64 32 = true :=
  intervalCheck_of_six JDescriptors.descriptors 64 32
    chunk02_rows chunk02_counts
    chunk02_g0 chunk02_g1 chunk02_g2 chunk02_g3

/-! Interval [96, 128); recorded work 448 raw terms, 100 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk03_rows :
    rowsCheck JDescriptors.descriptors 96 32 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk03_counts :
    countsCheck JDescriptors.descriptors 96 32 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk03_g0 :
    groupsCheck JDescriptors.descriptors 96 32 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk03_g1 :
    groupsCheck JDescriptors.descriptors 96 32 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk03_g2 :
    groupsCheck JDescriptors.descriptors 96 32 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk03_g3 :
    groupsCheck JDescriptors.descriptors 96 32 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk03_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 96 32 = true :=
  intervalCheck_of_six JDescriptors.descriptors 96 32
    chunk03_rows chunk03_counts
    chunk03_g0 chunk03_g1 chunk03_g2 chunk03_g3

/-! Interval [128, 142); recorded work 1180 raw terms, 109 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk04_rows :
    rowsCheck JDescriptors.descriptors 128 14 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk04_counts :
    countsCheck JDescriptors.descriptors 128 14 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk04_g0 :
    groupsCheck JDescriptors.descriptors 128 14 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk04_g1 :
    groupsCheck JDescriptors.descriptors 128 14 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk04_g2 :
    groupsCheck JDescriptors.descriptors 128 14 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk04_g3 :
    groupsCheck JDescriptors.descriptors 128 14 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk04_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 128 14 = true :=
  intervalCheck_of_six JDescriptors.descriptors 128 14
    chunk04_rows chunk04_counts
    chunk04_g0 chunk04_g1 chunk04_g2 chunk04_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
