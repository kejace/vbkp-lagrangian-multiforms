module

public import IntegrableSystems.Variational.VBKP.ConjH.JLeafCore

/-!
# Full J certificate leaf 03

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

/-! Interval [202, 214); recorded work 1152 raw terms, 584 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk10_rows :
    rowsCheck JDescriptors.descriptors 202 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk10_counts :
    countsCheck JDescriptors.descriptors 202 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk10_g0 :
    groupsCheck JDescriptors.descriptors 202 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk10_g1 :
    groupsCheck JDescriptors.descriptors 202 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk10_g2 :
    groupsCheck JDescriptors.descriptors 202 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk10_g3 :
    groupsCheck JDescriptors.descriptors 202 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk10_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 202 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 202 12
    chunk10_rows chunk10_counts
    chunk10_g0 chunk10_g1 chunk10_g2 chunk10_g3

/-! Interval [214, 226); recorded work 1152 raw terms, 427 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk11_rows :
    rowsCheck JDescriptors.descriptors 214 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk11_counts :
    countsCheck JDescriptors.descriptors 214 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk11_g0 :
    groupsCheck JDescriptors.descriptors 214 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk11_g1 :
    groupsCheck JDescriptors.descriptors 214 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk11_g2 :
    groupsCheck JDescriptors.descriptors 214 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk11_g3 :
    groupsCheck JDescriptors.descriptors 214 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk11_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 214 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 214 12
    chunk11_rows chunk11_counts
    chunk11_g0 chunk11_g1 chunk11_g2 chunk11_g3

/-! Interval [226, 238); recorded work 1152 raw terms, 453 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk12_rows :
    rowsCheck JDescriptors.descriptors 226 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk12_counts :
    countsCheck JDescriptors.descriptors 226 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk12_g0 :
    groupsCheck JDescriptors.descriptors 226 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk12_g1 :
    groupsCheck JDescriptors.descriptors 226 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk12_g2 :
    groupsCheck JDescriptors.descriptors 226 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk12_g3 :
    groupsCheck JDescriptors.descriptors 226 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk12_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 226 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 226 12
    chunk12_rows chunk12_counts
    chunk12_g0 chunk12_g1 chunk12_g2 chunk12_g3

/-! Interval [238, 250); recorded work 1152 raw terms, 398 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk13_rows :
    rowsCheck JDescriptors.descriptors 238 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk13_counts :
    countsCheck JDescriptors.descriptors 238 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk13_g0 :
    groupsCheck JDescriptors.descriptors 238 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk13_g1 :
    groupsCheck JDescriptors.descriptors 238 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk13_g2 :
    groupsCheck JDescriptors.descriptors 238 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk13_g3 :
    groupsCheck JDescriptors.descriptors 238 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk13_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 238 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 238 12
    chunk13_rows chunk13_counts
    chunk13_g0 chunk13_g1 chunk13_g2 chunk13_g3

/-! Interval [250, 262); recorded work 1152 raw terms, 284 hits.
These counts guide scheduling; the following guards check the actual stream. -/

/-- Every actual hit has a valid inverse-column index. -/
theorem chunk14_rows :
    rowsCheck JDescriptors.descriptors 250 12 = true := by
  decide +kernel

/-- Every actual column obeys the duplicate-inclusive no-carry bound. -/
theorem chunk14_counts :
    countsCheck JDescriptors.descriptors 250 12 = true := by
  decide +kernel

/-- Packed group 0; relation digit retained exactly on quartic inputs. -/
theorem chunk14_g0 :
    groupsCheck JDescriptors.descriptors 250 12 0 = true := by
  decide +kernel

/-- Packed group 1; relation digit retained exactly on quartic inputs. -/
theorem chunk14_g1 :
    groupsCheck JDescriptors.descriptors 250 12 1 = true := by
  decide +kernel

/-- Packed group 2; relation digit retained exactly on quartic inputs. -/
theorem chunk14_g2 :
    groupsCheck JDescriptors.descriptors 250 12 2 = true := by
  decide +kernel

/-- Packed group 3; relation digit retained exactly on quartic inputs. -/
theorem chunk14_g3 :
    groupsCheck JDescriptors.descriptors 250 12 3 = true := by
  decide +kernel

/-- Assemble the six independent kernel checks, without recomputation. -/
theorem chunk14_checked :
    DescriptorMatrix.intervalCheck JDescriptors.descriptors 250 12 = true :=
  intervalCheck_of_six JDescriptors.descriptors 250 12
    chunk14_rows chunk14_counts
    chunk14_g0 chunk14_g1 chunk14_g2 chunk14_g3

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
