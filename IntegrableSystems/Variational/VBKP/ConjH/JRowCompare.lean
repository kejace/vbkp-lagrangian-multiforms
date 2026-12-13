module

public import IntegrableSystems.Variational.VBKP.ConjH.JRowTree
public import IntegrableSystems.Variational.VBKP.ConjH.JWeightNormalize
public import IntegrableSystems.Variational.VBKP.ConjH.JCoefficientRows

/-!
# Complete comparison of the 403 saved J rows

The first 366 rows of `FastPilot.rowTree` are the selected ordinary cubic
and quartic coefficient rows. The remaining 37 are the duplicate-inclusive
factorial weights of the matching tests. This module checks all comparisons
against committed data, then removes the executable-check premises using
`JRowTree.lookup_eq_singleton` and `JRowTree.lookup_eq_expected_sums`.

The coefficient comparison uses the actual base-eight keys from
`JCoefficientRows`. Test comparisons use the canonical sparse lists from
`JWeightNormalize`; their unconditional `rowSum_canonical` theorem restores
the complete uncombined `JFactorialWeights.weights` expansion. Equality of
sums retains every occurrence and permits cancellation modulo 31.

All final identities quantify over arbitrary natural keys, including absent
keys. They are precisely the sparse lookup premises needed to identify the
coefficient and test row functionals. No polynomial, chart, matrix, rank,
or geometric hypothesis is needed or asserted by these identities.

Coordinates are the increasing decimal-mask star coordinates
`0,1,2,3,4,5,6,8,9,10,12`. The prefix uses
`JCoefficientRows.selectedRow`; the tail uses `SelectedRankBounds.testRow`.
The two selectors preserve the saved row numbers without any permutation.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JRowCompare

open HitPolynomial (labelWeight rowSum)

set_option maxRecDepth 10000

/-- Compare one complete coefficient bucket with its prescribed unit weight. -/
def coefficientComparison (i : Fin 366) : Bool :=
  JRowTree.compareRowSums (JCoefficientRows.selectedRow i)
    [(JCoefficientRows.coefficientKey i, 1)]

/-- Compare one complete test bucket with its certified canonical weights. -/
def testComparison (r : Fin 37) : Bool :=
  JRowTree.compareRowSums (SelectedRankBounds.testRow r)
    (JWeightNormalize.canonical r)

/-- Small prefix for comparing direct conversion and kernel decision. -/
def coefficientPilot : Bool :=
  (List.finRange 8).all fun i => coefficientComparison (Fin.castLE (by decide) i)

set_option profiler true in
/-- Direct kernel reduction of the same eight-row pilot. -/
theorem coefficientPilot_rfl : coefficientPilot = true := rfl

set_option profiler true in
/-- Kernel decision on the identical eight-row pilot. -/
theorem coefficientPilot_checked : coefficientPilot = true := by decide +kernel

set_option profiler true in
/-- All 55 cubic and 311 quartic sparse singleton comparisons succeed. -/
theorem coefficientComparison_checked :
    ∀ i : Fin 366, coefficientComparison i = true := by
  decide +kernel

/-! Each test certificate checks one entire row. Keeping them separate bounds
kernel reduction per declaration, including the longer final matching row. -/

/-- Complete sparse-sum comparison for saved test row 0 (global row 366). -/
theorem testComparison_row00 : testComparison 0 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 1 (global row 367). -/
theorem testComparison_row01 : testComparison 1 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 2 (global row 368). -/
theorem testComparison_row02 : testComparison 2 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 3 (global row 369). -/
theorem testComparison_row03 : testComparison 3 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 4 (global row 370). -/
theorem testComparison_row04 : testComparison 4 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 5 (global row 371). -/
theorem testComparison_row05 : testComparison 5 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 6 (global row 372). -/
theorem testComparison_row06 : testComparison 6 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 7 (global row 373). -/
theorem testComparison_row07 : testComparison 7 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 8 (global row 374). -/
theorem testComparison_row08 : testComparison 8 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 9 (global row 375). -/
theorem testComparison_row09 : testComparison 9 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 10 (global row 376). -/
theorem testComparison_row10 : testComparison 10 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 11 (global row 377). -/
theorem testComparison_row11 : testComparison 11 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 12 (global row 378). -/
theorem testComparison_row12 : testComparison 12 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 13 (global row 379). -/
theorem testComparison_row13 : testComparison 13 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 14 (global row 380). -/
theorem testComparison_row14 : testComparison 14 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 15 (global row 381). -/
theorem testComparison_row15 : testComparison 15 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 16 (global row 382). -/
theorem testComparison_row16 : testComparison 16 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 17 (global row 383). -/
theorem testComparison_row17 : testComparison 17 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 18 (global row 384). -/
theorem testComparison_row18 : testComparison 18 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 19 (global row 385). -/
theorem testComparison_row19 : testComparison 19 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 20 (global row 386). -/
theorem testComparison_row20 : testComparison 20 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 21 (global row 387). -/
theorem testComparison_row21 : testComparison 21 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 22 (global row 388). -/
theorem testComparison_row22 : testComparison 22 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 23 (global row 389). -/
theorem testComparison_row23 : testComparison 23 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 24 (global row 390). -/
theorem testComparison_row24 : testComparison 24 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 25 (global row 391). -/
theorem testComparison_row25 : testComparison 25 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 26 (global row 392). -/
theorem testComparison_row26 : testComparison 26 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 27 (global row 393). -/
theorem testComparison_row27 : testComparison 27 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 28 (global row 394). -/
theorem testComparison_row28 : testComparison 28 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 29 (global row 395). -/
theorem testComparison_row29 : testComparison 29 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 30 (global row 396). -/
theorem testComparison_row30 : testComparison 30 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 31 (global row 397). -/
theorem testComparison_row31 : testComparison 31 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 32 (global row 398). -/
theorem testComparison_row32 : testComparison 32 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 33 (global row 399). -/
theorem testComparison_row33 : testComparison 33 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 34 (global row 400). -/
theorem testComparison_row34 : testComparison 34 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 35 (global row 401). -/
theorem testComparison_row35 : testComparison 35 = true := by
  decide +kernel

/-- Complete sparse-sum comparison for saved test row 36 (global row 402). -/
theorem testComparison_row36 : testComparison 36 = true := by
  decide +kernel

/-- Every one of the 37 matching-test comparisons succeeds. -/
theorem testComparison_checked (r : Fin 37) : testComparison r = true := by
  fin_cases r
  · exact testComparison_row00
  · exact testComparison_row01
  · exact testComparison_row02
  · exact testComparison_row03
  · exact testComparison_row04
  · exact testComparison_row05
  · exact testComparison_row06
  · exact testComparison_row07
  · exact testComparison_row08
  · exact testComparison_row09
  · exact testComparison_row10
  · exact testComparison_row11
  · exact testComparison_row12
  · exact testComparison_row13
  · exact testComparison_row14
  · exact testComparison_row15
  · exact testComparison_row16
  · exact testComparison_row17
  · exact testComparison_row18
  · exact testComparison_row19
  · exact testComparison_row20
  · exact testComparison_row21
  · exact testComparison_row22
  · exact testComparison_row23
  · exact testComparison_row24
  · exact testComparison_row25
  · exact testComparison_row26
  · exact testComparison_row27
  · exact testComparison_row28
  · exact testComparison_row29
  · exact testComparison_row30
  · exact testComparison_row31
  · exact testComparison_row32
  · exact testComparison_row33
  · exact testComparison_row34
  · exact testComparison_row35
  · exact testComparison_row36

/-- The saved coefficient bucket has its unit weight at exactly the selected
key, for every natural key, with no bounded-key assumption. -/
theorem lookup_coefficient (i : Fin 366) (key : ℕ) :
    labelWeight i.val (FastPilot.rowTree.lookup key) =
      if key = JCoefficientRows.coefficientKey i then 1 else 0 := by
  exact JRowTree.lookup_eq_singleton (JCoefficientRows.selectedRow i)
    (JCoefficientRows.coefficientKey i) 1 (coefficientComparison_checked i) key

/-- The saved test bucket equals its certified canonical row sum at every
key, including keys outside the sparse support. -/
theorem lookup_test_canonical (r : Fin 37) (key : ℕ) :
    labelWeight (SelectedRankBounds.testRow r).val (FastPilot.rowTree.lookup key) =
      rowSum key (JWeightNormalize.canonical r) := by
  have h := JRowTree.lookup_eq_expected_sums (SelectedRankBounds.testRow r)
    (JWeightNormalize.canonical r) (testComparison_checked r) key
  simpa only [JRowTree.bucketWeight, rowSum, eq_comm] using h

/-- The exact sparse lookup premise for the ordinary matching-test functional:
all original occurrences and their multiplicity factorials are included. -/
theorem lookup_test (r : Fin 37) (key : ℕ) :
    labelWeight (SelectedRankBounds.testRow r).val (FastPilot.rowTree.lookup key) =
      rowSum key (JFactorialWeights.weights r) := by
  rw [lookup_test_canonical, JWeightNormalize.rowSum_canonical]

/-- Simultaneous unconditional singleton-key identities for the full prefix.
This also supplies each individual coefficient functional's lookup premise. -/
theorem coefficientRows : ∀ (i : Fin 366) key,
    labelWeight i.val (FastPilot.rowTree.lookup key) =
      if key = JCoefficientRows.coefficientKey i then 1 else 0 :=
  lookup_coefficient

/-- Simultaneous unconditional factorial-weight identities for the full tail.
This also supplies each individual test functional's lookup premise. -/
theorem testRows : ∀ (r : Fin 37) key,
    labelWeight (SelectedRankBounds.testRow r).val (FastPilot.rowTree.lookup key) =
      rowSum key (JFactorialWeights.weights r) :=
  lookup_test

end IntegrableSystems.Variational.VBKP.ConjH.JRowCompare
