module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 04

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

/-! Interval [280, 281); recorded work 544 raw terms, 85 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk20_rows :
    rowsCheck JDescriptors.descriptors 280 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk20_counts :
    countsCheck JDescriptors.descriptors 280 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk20_g0 :
    groupsCheck JDescriptors.descriptors 280 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk20_g1 :
    groupsCheck JDescriptors.descriptors 280 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk20_g2 :
    groupsCheck JDescriptors.descriptors 280 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk20_g3 :
    groupsCheck JDescriptors.descriptors 280 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk20_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 280 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 280 1
    chunk20_rows chunk20_counts
    chunk20_g0 chunk20_g1 chunk20_g2 chunk20_g3

/-! Interval [281, 282); recorded work 544 raw terms, 868 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk21_rows :
    rowsCheck JDescriptors.descriptors 281 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk21_counts :
    countsCheck JDescriptors.descriptors 281 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk21_g0 :
    groupsCheck JDescriptors.descriptors 281 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk21_g1 :
    groupsCheck JDescriptors.descriptors 281 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk21_g2 :
    groupsCheck JDescriptors.descriptors 281 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk21_g3 :
    groupsCheck JDescriptors.descriptors 281 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk21_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 281 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 281 1
    chunk21_rows chunk21_counts
    chunk21_g0 chunk21_g1 chunk21_g2 chunk21_g3

/-! Interval [282, 283); recorded work 544 raw terms, 49 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk22_rows :
    rowsCheck JDescriptors.descriptors 282 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk22_counts :
    countsCheck JDescriptors.descriptors 282 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk22_g0 :
    groupsCheck JDescriptors.descriptors 282 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk22_g1 :
    groupsCheck JDescriptors.descriptors 282 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk22_g2 :
    groupsCheck JDescriptors.descriptors 282 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk22_g3 :
    groupsCheck JDescriptors.descriptors 282 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk22_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 282 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 282 1
    chunk22_rows chunk22_counts
    chunk22_g0 chunk22_g1 chunk22_g2 chunk22_g3

/-! Interval [283, 284); recorded work 544 raw terms, 859 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk23_rows :
    rowsCheck JDescriptors.descriptors 283 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk23_counts :
    countsCheck JDescriptors.descriptors 283 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk23_g0 :
    groupsCheck JDescriptors.descriptors 283 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk23_g1 :
    groupsCheck JDescriptors.descriptors 283 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk23_g2 :
    groupsCheck JDescriptors.descriptors 283 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk23_g3 :
    groupsCheck JDescriptors.descriptors 283 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk23_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 283 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 283 1
    chunk23_rows chunk23_counts
    chunk23_g0 chunk23_g1 chunk23_g2 chunk23_g3

/-! Interval [284, 285); recorded work 544 raw terms, 733 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk24_rows :
    rowsCheck JDescriptors.descriptors 284 1 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk24_counts :
    countsCheck JDescriptors.descriptors 284 1 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk24_g0 :
    groupsCheck JDescriptors.descriptors 284 1 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk24_g1 :
    groupsCheck JDescriptors.descriptors 284 1 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk24_g2 :
    groupsCheck JDescriptors.descriptors 284 1 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk24_g3 :
    groupsCheck JDescriptors.descriptors 284 1 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk24_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 284 1 = true :=
  intervalCheck_of_six JDescriptors.descriptors 284 1
    chunk24_rows chunk24_counts
    chunk24_g0 chunk24_g1 chunk24_g2 chunk24_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
