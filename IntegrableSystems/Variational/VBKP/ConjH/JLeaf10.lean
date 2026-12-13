module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 10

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

/-! Interval [334, 335); recorded work 2816 raw terms, 207 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk50_rows :
    rowsCheck JDescriptors.descriptors 334 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk50_counts :
    countsCheck JDescriptors.descriptors 334 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk50_g0 :
    groupsCheck JDescriptors.descriptors 334 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk50_g1 :
    groupsCheck JDescriptors.descriptors 334 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk50_g2 :
    groupsCheck JDescriptors.descriptors 334 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk50_g3 :
    groupsCheck JDescriptors.descriptors 334 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk50_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 334 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 334 1
    chunk50_rows chunk50_counts
    chunk50_g0 chunk50_g1 chunk50_g2 chunk50_g3

/-! Interval [335, 367); recorded work 676 raw terms, 297 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk51_rows :
    rowsCheck JDescriptors.descriptors 335 32 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk51_counts :
    countsCheck JDescriptors.descriptors 335 32 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk51_g0 :
    groupsCheck JDescriptors.descriptors 335 32 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk51_g1 :
    groupsCheck JDescriptors.descriptors 335 32 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk51_g2 :
    groupsCheck JDescriptors.descriptors 335 32 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk51_g3 :
    groupsCheck JDescriptors.descriptors 335 32 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk51_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 335 32 = true :=
  intervalCheck_of_six JDescriptors.descriptors 335 32
    chunk51_rows chunk51_counts
    chunk51_g0 chunk51_g1 chunk51_g2 chunk51_g3

/-! Interval [367, 384); recorded work 1164 raw terms, 296 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk52_rows :
    rowsCheck JDescriptors.descriptors 367 17 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk52_counts :
    countsCheck JDescriptors.descriptors 367 17 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk52_g0 :
    groupsCheck JDescriptors.descriptors 367 17 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk52_g1 :
    groupsCheck JDescriptors.descriptors 367 17 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk52_g2 :
    groupsCheck JDescriptors.descriptors 367 17 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk52_g3 :
    groupsCheck JDescriptors.descriptors 367 17 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk52_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 367 17 = true :=
  intervalCheck_of_six JDescriptors.descriptors 367 17
    chunk52_rows chunk52_counts
    chunk52_g0 chunk52_g1 chunk52_g2 chunk52_g3

/-! Interval [384, 388); recorded work 1104 raw terms, 217 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk53_rows :
    rowsCheck JDescriptors.descriptors 384 4 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk53_counts :
    countsCheck JDescriptors.descriptors 384 4 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk53_g0 :
    groupsCheck JDescriptors.descriptors 384 4 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk53_g1 :
    groupsCheck JDescriptors.descriptors 384 4 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk53_g2 :
    groupsCheck JDescriptors.descriptors 384 4 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk53_g3 :
    groupsCheck JDescriptors.descriptors 384 4 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk53_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 384 4 = true :=
  intervalCheck_of_six JDescriptors.descriptors 384 4
    chunk53_rows chunk53_counts
    chunk53_g0 chunk53_g1 chunk53_g2 chunk53_g3

/-! Interval [388, 392); recorded work 1104 raw terms, 261 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk54_rows :
    rowsCheck JDescriptors.descriptors 388 4 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk54_counts :
    countsCheck JDescriptors.descriptors 388 4 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk54_g0 :
    groupsCheck JDescriptors.descriptors 388 4 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk54_g1 :
    groupsCheck JDescriptors.descriptors 388 4 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk54_g2 :
    groupsCheck JDescriptors.descriptors 388 4 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk54_g3 :
    groupsCheck JDescriptors.descriptors 388 4 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk54_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 388 4 = true :=
  intervalCheck_of_six JDescriptors.descriptors 388 4
    chunk54_rows chunk54_counts
    chunk54_g0 chunk54_g1 chunk54_g2 chunk54_g3

/-! Interval [392, 396); recorded work 1104 raw terms, 205 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk55_rows :
    rowsCheck JDescriptors.descriptors 392 4 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk55_counts :
    countsCheck JDescriptors.descriptors 392 4 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk55_g0 :
    groupsCheck JDescriptors.descriptors 392 4 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk55_g1 :
    groupsCheck JDescriptors.descriptors 392 4 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk55_g2 :
    groupsCheck JDescriptors.descriptors 392 4 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk55_g3 :
    groupsCheck JDescriptors.descriptors 392 4 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk55_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 392 4 = true :=
  intervalCheck_of_six JDescriptors.descriptors 392 4
    chunk55_rows chunk55_counts
    chunk55_g0 chunk55_g1 chunk55_g2 chunk55_g3

/-! Interval [396, 400); recorded work 1104 raw terms, 456 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk56_rows :
    rowsCheck JDescriptors.descriptors 396 4 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk56_counts :
    countsCheck JDescriptors.descriptors 396 4 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk56_g0 :
    groupsCheck JDescriptors.descriptors 396 4 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk56_g1 :
    groupsCheck JDescriptors.descriptors 396 4 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk56_g2 :
    groupsCheck JDescriptors.descriptors 396 4 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk56_g3 :
    groupsCheck JDescriptors.descriptors 396 4 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk56_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 396 4 = true :=
  intervalCheck_of_six JDescriptors.descriptors 396 4
    chunk56_rows chunk56_counts
    chunk56_g0 chunk56_g1 chunk56_g2 chunk56_g3

/-! Interval [400, 403); recorded work 828 raw terms, 686 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk57_rows :
    rowsCheck JDescriptors.descriptors 400 3 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk57_counts :
    countsCheck JDescriptors.descriptors 400 3 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk57_g0 :
    groupsCheck JDescriptors.descriptors 400 3 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk57_g1 :
    groupsCheck JDescriptors.descriptors 400 3 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk57_g2 :
    groupsCheck JDescriptors.descriptors 400 3 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk57_g3 :
    groupsCheck JDescriptors.descriptors 400 3 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk57_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 400 3 = true :=
  intervalCheck_of_six JDescriptors.descriptors 400 3
    chunk57_rows chunk57_counts
    chunk57_g0 chunk57_g1 chunk57_g2 chunk57_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
