module

public import IntegrableSystems.Variational.VBKP.ConjH.JCoefficientRows
public import IntegrableSystems.Variational.VBKP.ConjH.JFactorialWeights
public import IntegrableSystems.Variational.VBKP.ConjH.JTests

/-!
# Symbolic identification of the selected J row functionals

The hypotheses below are identities of duplicate-inclusive sparse key weights.
From these identities we identify the row functionals on arbitrary polynomials,
including monomials beyond the degree-five cutoff of the hit stream. No chart
identity, matrix identity, or geometric rank assertion is an input here.

For coefficient rows the base-eight key is converted to an actual exponent
using bounded-degree injectivity. The selected exponents have degree three or
four, so coefficients of higher-degree monomials vanish. For test rows the
committed factorial-weight expansion is ordinary apolarity; its dependence only
on the fifth homogeneous component handles every higher-degree monomial.

Coordinates are the increasing-mask star coordinates
`0,1,2,3,4,5,6,8,9,10,12`. The first 366 row numbers are the combined cubic and
quartic coefficient prefix. The last 37 use `SelectedRankBounds.testRow`.

The generic tree statements let a separate sparse-table proof supply exactly
the key identities. The final specializations use the committed
`FastPilot.rowTree`, without importing a row-table checker or a matrix bridge.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JFunctional

open MvPolynomial
open HitPolynomial (Exponent Residue Polynomial encode labelWeight rowSum rowFunctional)

noncomputable section

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- All coefficient-row exponents lie strictly below the hit-stream cutoff. -/
theorem coefficientExponent_degree_le (i : Fin 366) :
    (JCoefficientRows.coefficientExponent i).degree ≤ 5 := by
  refine Fin.addCases (m := 55) (n := 311) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- For bounded exponents a selected key is exactly the selected exponent. -/
theorem encode_eq_coefficientKey_iff (i : Fin 366) (e : Exponent)
    (he : e.degree ≤ 5) :
    encode e = JCoefficientRows.coefficientKey i ↔
      e = JCoefficientRows.coefficientExponent i := by
  rw [← JCoefficientRows.encode_coefficientExponent]
  exact HitPolynomial.encode_eq_iff he (coefficientExponent_degree_le i)

/-- Above the cutoff a monomial has zero coefficient at every selected row. -/
theorem coeff_monomial_high (i : Fin 366) (e : Exponent) (c : Residue)
    (he : 5 < e.degree) :
    (monomial e c).coeff (JCoefficientRows.coefficientExponent i) = 0 := by
  have hne : e ≠ JCoefficientRows.coefficientExponent i := by
    intro h
    have := coefficientExponent_degree_le i
    rw [← h] at this
    omega
  simp [coeff_monomial, hne]

/-- A sparse singleton-key identity determines the coefficient row on monomials. -/
theorem coefficientRow_monomial (tree : FastPilot.RowTree) (i : Fin 366)
    (hkey : ∀ key, labelWeight i.val (tree.lookup key) =
      if key = JCoefficientRows.coefficientKey i then 1 else 0)
    (e : Exponent) (c : Residue) :
    rowFunctional tree i.val (monomial e c) =
      (monomial e c).coeff (JCoefficientRows.coefficientExponent i) := by
  by_cases he : e.degree ≤ 5
  · rw [HitPolynomial.rowFunctional_monomial, HitPolynomial.monomialWeight,
      ite_eq_left he, hkey]
    simp only [encode_eq_coefficientKey_iff i e he]
    by_cases h : e = JCoefficientRows.coefficientExponent i <;>
      simp [h, coeff_monomial]
  · have hh : 5 < e.degree := Nat.lt_of_not_ge he
    rw [HitPolynomial.rowFunctional_monomial_high tree i.val e c hh,
      coeff_monomial_high i e c hh]

/-- A sparse singleton-key identity identifies the coefficient functional on
every polynomial, with no degree or homogeneity restriction on the input. -/
theorem coefficientRow (tree : FastPilot.RowTree) (i : Fin 366)
    (hkey : ∀ key, labelWeight i.val (tree.lookup key) =
      if key = JCoefficientRows.coefficientKey i then 1 else 0)
    (p : Polynomial) :
    rowFunctional tree i.val p = p.coeff (JCoefficientRows.coefficientExponent i) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c => exact coefficientRow_monomial tree i hkey e c
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

/-- Equality of linear maps for a selected ordinary coefficient row. -/
theorem coefficientRow_eq_lcoeff (tree : FastPilot.RowTree) (i : Fin 366)
    (hkey : ∀ key, labelWeight i.val (tree.lookup key) =
      if key = JCoefficientRows.coefficientKey i then 1 else 0) :
    rowFunctional tree i.val = lcoeff Residue (JCoefficientRows.coefficientExponent i) := by
  apply LinearMap.ext
  exact coefficientRow tree i hkey

/-- The saved factorial-weight list is the actual matching test on each
unit monomial of degree at most five. -/
theorem weights_eq_tests_monomial (r : Fin 37) (e : Exponent) (he : e.degree ≤ 5) :
    rowSum (encode e) (JFactorialWeights.weights r) =
      JTests.tests Residue (monomial e 1) r := by
  rw [JTests.tests_apply]
  unfold JTests.test JTests.directions
  with_reducible exact JFactorialWeights.weights_apolar r e he

/-- Arbitrary monomial coefficients scale the ordinary matching tests. -/
theorem tests_monomial_scalar (r : Fin 37) (e : Exponent) (c : Residue) :
    JTests.tests Residue (monomial e c) r =
      c * JTests.tests Residue (monomial e 1) r := by
  rw [JTests.tests_monomial, JTests.tests_monomial_one]
  ring

/-- Higher-degree monomials have zero fifth component and hence zero tests. -/
theorem tests_monomial_high (r : Fin 37) (e : Exponent) (c : Residue)
    (he : 5 < e.degree) : JTests.tests Residue (monomial e c) r = 0 := by
  have hz : homogeneousComponent 5 (monomial e c) = 0 := by
    apply MvPolynomial.ext
    intro f
    by_cases h : e = f
    · subst f
      simp [coeff_homogeneousComponent, show e.degree ≠ 5 by omega]
    · simp [coeff_homogeneousComponent, coeff_monomial, h]
  rw [← JTests.tests_fifthComponent, hz, map_zero]
  rfl

/-- A sparse factorial-weight identity determines a test row on all monomials.
The high-degree case uses only the actual test's fifth-component factorization. -/
theorem testRow_monomial (tree : FastPilot.RowTree) (r : Fin 37)
    (hkey : ∀ key, labelWeight (SelectedRankBounds.testRow r).val (tree.lookup key) =
      rowSum key (JFactorialWeights.weights r))
    (e : Exponent) (c : Residue) :
    rowFunctional tree (SelectedRankBounds.testRow r).val (monomial e c) =
      JTests.tests Residue (monomial e c) r := by
  by_cases he : e.degree ≤ 5
  · rw [HitPolynomial.rowFunctional_monomial, HitPolynomial.monomialWeight,
      ite_eq_left he, hkey, weights_eq_tests_monomial r e he]
    exact (tests_monomial_scalar r e c).symm
  · have hh : 5 < e.degree := Nat.lt_of_not_ge he
    rw [HitPolynomial.rowFunctional_monomial_high tree _ e c hh,
      tests_monomial_high r e c hh]

/-- Test additivity over an abstract field avoids unfolding the concrete saved
directions while elaborating the residue-field specialization. -/
private theorem test_add {K : Type*} [Field K] (r : Fin 37)
    (p q : MvPolynomial (Fin 11) K) :
    JTests.test K r p + JTests.test K r q = JTests.test K r (p + q) :=
  (map_add (JTests.test K r) p q).symm

/-- A sparse factorial-weight identity identifies a test functional on arbitrary
polynomials, without an input-degree bound. -/
theorem testRow (tree : FastPilot.RowTree) (r : Fin 37)
    (hkey : ∀ key, labelWeight (SelectedRankBounds.testRow r).val (tree.lookup key) =
      rowSum key (JFactorialWeights.weights r))
    (p : Polynomial) :
    rowFunctional tree (SelectedRankBounds.testRow r).val p =
      JTests.tests Residue p r := by
  rw [JTests.tests_apply]
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have h := testRow_monomial tree r hkey e c
    rw [JTests.tests_apply] at h
    with_reducible exact h
  | add p q hp hq =>
    calc
      rowFunctional tree _ (p + q) =
          rowFunctional tree _ p + rowFunctional tree _ q := map_add _ p q
      _ = JTests.test Residue r p + JTests.test Residue r q := by
        with_reducible exact congrArg₂ (· + ·) hp hq
      _ = JTests.test Residue r (p + q) := by
        with_reducible exact test_add r p q

/-- Equality of linear maps with the actual ordinary apolar test. -/
theorem testRow_eq_test (tree : FastPilot.RowTree) (r : Fin 37)
    (hkey : ∀ key, labelWeight (SelectedRankBounds.testRow r).val (tree.lookup key) =
      rowSum key (JFactorialWeights.weights r)) :
    rowFunctional tree (SelectedRankBounds.testRow r).val = JTests.test Residue r := by
  apply LinearMap.ext
  intro p
  have h := testRow tree r hkey p
  rw [JTests.tests_apply] at h
  with_reducible exact h

/-- The committed pilot row functional is the selected ordinary coefficient,
assuming precisely its sparse key-weight identity. -/
theorem rowFunctional_coefficient (i : Fin 366)
    (hkey : ∀ key, labelWeight i.val (FastPilot.rowTree.lookup key) =
      if key = JCoefficientRows.coefficientKey i then 1 else 0)
    (p : Polynomial) :
    rowFunctional FastPilot.rowTree i.val p =
      p.coeff (JCoefficientRows.coefficientExponent i) :=
  coefficientRow FastPilot.rowTree i hkey p

/-- The committed pilot row functional is the selected matching test,
assuming precisely its sparse key-weight identity. -/
theorem rowFunctional_test (r : Fin 37)
    (hkey : ∀ key,
      labelWeight (SelectedRankBounds.testRow r).val (FastPilot.rowTree.lookup key) =
        rowSum key (JFactorialWeights.weights r))
    (p : Polynomial) :
    rowFunctional FastPilot.rowTree (SelectedRankBounds.testRow r).val p =
      JTests.tests Residue p r :=
  testRow FastPilot.rowTree r hkey p

/-- Simultaneous coefficient-row identification for the full prefix. -/
theorem coefficientRows (tree : FastPilot.RowTree)
    (hkeys : ∀ (i : Fin 366) key, labelWeight i.val (tree.lookup key) =
      if key = JCoefficientRows.coefficientKey i then 1 else 0)
    (p : Polynomial) :
    (fun i : Fin 366 ↦ rowFunctional tree i.val p) =
      fun i ↦ p.coeff (JCoefficientRows.coefficientExponent i) := by
  funext i
  exact coefficientRow tree i (hkeys i) p

/-- Simultaneous identification of the test-row tail with the actual tests. -/
theorem testRows (tree : FastPilot.RowTree)
    (hkeys : ∀ (r : Fin 37) key,
      labelWeight (SelectedRankBounds.testRow r).val (tree.lookup key) =
        rowSum key (JFactorialWeights.weights r))
    (p : Polynomial) :
    (fun r : Fin 37 ↦ rowFunctional tree (SelectedRankBounds.testRow r).val p) =
      JTests.tests Residue p := by
  funext r
  exact testRow tree r (hkeys r) p

end

end IntegrableSystems.Variational.VBKP.ConjH.JFunctional
