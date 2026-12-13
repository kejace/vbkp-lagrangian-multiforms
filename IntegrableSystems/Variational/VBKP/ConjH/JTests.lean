module

public import IntegrableSystems.Variational.VBKP.ConjH.JApolarity
public import IntegrableSystems.Variational.VBKP.ConjH.JMatchingData

/-!
# The 37 actual fifth-order matching tests

Each test is the committed ordinary apolar operator on the five committed
integer directions, cast into the coefficient field. Exact integer matching
coverage supplies annihilation of every actual face symbol. Consequently the
assembled linear map annihilates `WebSymbols.s` without a certificate input.

The same tests are also defined on integer polynomials by coefficient pairing.
Their weights are products of multiplicity factorials. Casting commutes with
this definition over every field, including fields of positive characteristic.
No division, characteristic-zero assumption, packed rows, or numerical rank
claim is involved in this compatibility statement.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.JTests

open Finset MvPolynomial

variable {K : Type*} [Field K]

/-- The saved five directions, cast coordinatewise into the chosen field. -/
def directions (K : Type*) [Field K] (r : Fin 37) : List (Fin 11 → K) :=
  (JMatchingData.testDirections r).map fun v i => (v i : K)

/-- Every selected row has exactly five differential factors. -/
@[simp] theorem directions_length (r : Fin 37) : (directions K r).length = 5 := by
  simp [directions]

/-- The actual ordinary apolar functional for one saved selected row. -/
def test (K : Type*) [Field K] (r : Fin 37) : MvPolynomial (Fin 11) K →ₗ[K] K :=
  JApolarity.apolar (directions K r)

/-- All 37 actual functionals, in saved row order. -/
def tests (K : Type*) [Field K] :
    MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K) :=
  LinearMap.pi fun r => test K r

/-- Evaluation of the assembled test map reads its selected row. -/
@[simp] theorem tests_apply (p : MvPolynomial (Fin 11) K) (r : Fin 37) :
    tests K p r = test K r p := rfl

/-- Each row contains an actual killing direction for every face. -/
theorem directions_annihilate (r : Fin 37) (f : Fin 8) :
    ∃ v ∈ directions K r, ∀ j : Fin 7,
      JApolarity.directional v (WebSymbols.linearPart f j) = 0 := by
  obtain ⟨v, hv, hzero⟩ := JMatchingData.testDirections_annihilate (K := K) r f
  refine ⟨fun i => (v i : K), List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
  intro j
  simpa only [JApolarity.directional_apply, JMatchingData.directional] using hzero j

/-- The saved matching test annihilates the actual signed symbol, in every degree. -/
@[simp] theorem test_s (r : Fin 37) (h : WebSymbols.FacePolynomials K) :
    test K r (WebSymbols.s h) = 0 :=
  JApolarity.apolar_s_zero (directions K r) (directions_annihilate (K := K) r) h

/-- Unconditional annihilation by the assembled map. -/
@[simp] theorem tests_s (h : WebSymbols.FacePolynomials K) :
    tests K (WebSymbols.s h) = 0 := by
  funext r
  exact test_s (K := K) r h

/-- The composite with the actual signed face symbol is the zero linear map. -/
theorem tests_comp_s : (tests K).comp WebSymbols.s = 0 := by
  apply LinearMap.ext
  intro h
  exact tests_s (K := K) h

/-- One row only reads the homogeneous component of degree five. -/
@[simp] theorem test_fifthComponent (r : Fin 37) (p : MvPolynomial (Fin 11) K) :
    test K r (homogeneousComponent 5 p) = test K r p := by
  unfold test
  have h := JApolarity.apolar_fifthComponent (K := K)
    (directions K r) (directions_length (K := K) r) p
  rw [h]

/-- The assembled map factors through the fifth homogeneous component. -/
@[simp] theorem tests_fifthComponent (p : MvPolynomial (Fin 11) K) :
    tests K (homogeneousComponent 5 p) = tests K p := by
  funext r
  simp only [tests_apply]
  have h := test_fifthComponent (K := K) r p
  rw [h]

/-- The factorization is an equality of linear maps. -/
theorem tests_comp_fifthComponent :
    (tests K).comp (homogeneousComponent 5) = tests K := by
  apply LinearMap.ext
  intro p
  exact tests_fifthComponent (K := K) p

/-- The integral polynomial symbol retains all five factors and their signs. -/
def symbolZ (r : Fin 37) : MvPolynomial (Fin 11) ℤ :=
  ((JMatchingData.testDirections r).map fun v => ∑ i : Fin 11, C (v i) * X i).prod

/-- The integral product of multiplicity factorials, with no total-degree factorial. -/
def factorialWeightZ (α : Fin 11 →₀ ℕ) : ℤ := ∏ i, (Nat.factorial (α i) : ℤ)

/-- The integer test is the factorial-weighted coefficient pairing. -/
def testZ (r : Fin 37) (p : MvPolynomial (Fin 11) ℤ) : ℤ :=
  p.coeff.sum fun α a => factorialWeightZ α * a * (symbolZ r).coeff α

/-- Integer tests are additive before any coefficient reduction. -/
theorem testZ_add (r : Fin 37) (p q : MvPolynomial (Fin 11) ℤ) :
    testZ r (p + q) = testZ r p + testZ r q := by
  classical
  unfold testZ
  exact Finsupp.sum_add_index' (by intros; simp) (by intros; ring)

/-- Integer evaluation of a monomial, with arbitrary repeated coordinate indices. -/
theorem testZ_monomial (r : Fin 37) (α : Fin 11 →₀ ℕ) (a : ℤ) :
    testZ r (monomial α a) = factorialWeightZ α * a * (symbolZ r).coeff α := by
  simp [testZ]

/-- The integer zero polynomial has zero test value. -/
@[simp] theorem testZ_zero (r : Fin 37) : testZ r 0 = 0 := by
  simp [testZ]

/-- Reduction of the factorial weight is valid in any coefficient field. -/
theorem cast_factorialWeightZ (α : Fin 11 →₀ ℕ) :
    (factorialWeightZ α : K) = JApolarity.factorialWeight α := by
  simp [factorialWeightZ, JApolarity.factorialWeight]

/-- Casting the actual integral symbol gives the actual differential symbol. -/
theorem map_symbolZ (r : Fin 37) :
    MvPolynomial.map (Int.castRingHom K) (symbolZ r) =
      JApolarity.directionProduct (directions K r) := by
  classical
  simp [symbolZ, JApolarity.directionProduct, directions, JApolarity.linearForm,
    List.map_map, Function.comp_def, map_list_prod]

/-- Individual symbol coefficients commute with casting, even modulo 31. -/
theorem cast_symbolZ_coeff (r : Fin 37) (α : Fin 11 →₀ ℕ) :
    ((symbolZ r).coeff α : K) =
      (JApolarity.directionProduct (directions K r)).coeff α := by
  rw [← map_symbolZ, coeff_map]
  rfl

/-- The field test has precisely the committed integer monomial weights. -/
theorem test_monomial (r : Fin 37) (α : Fin 11 →₀ ℕ) (a : K) :
    test K r (monomial α a) =
      (factorialWeightZ α : K) * a * ((symbolZ r).coeff α : K) := by
  rw [test, JApolarity.apolar_monomial, cast_factorialWeightZ, cast_symbolZ_coeff]

/-- Componentwise monomial formula for the actual assembled test map. -/
theorem tests_monomial (α : Fin 11 →₀ ℕ) (a : K) (r : Fin 37) :
    tests K (monomial α a) r =
      (factorialWeightZ α : K) * a * ((symbolZ r).coeff α : K) :=
  test_monomial r α a

/-- Unit-monomial weights are exactly the integer multiplicity-factorial weights. -/
theorem tests_monomial_one (α : Fin 11 →₀ ℕ) (r : Fin 37) :
    tests K (monomial α 1) r =
      (factorialWeightZ α : K) * ((symbolZ r).coeff α : K) := by
  rw [tests_monomial, mul_one]

/-- Casting an integer test is exactly testing the coefficientwise cast polynomial.
No characteristic-zero hypothesis is needed. -/
theorem cast_testZ (r : Fin 37) (p : MvPolynomial (Fin 11) ℤ) :
    (testZ r p : K) = test K r (MvPolynomial.map (Int.castRingHom K) p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [testZ_add, Int.cast_add, map_add, map_add, hp, hq]
  | monomial α a =>
    rw [testZ_monomial, Int.cast_mul, Int.cast_mul, map_monomial, test_monomial]
    rfl

/-- The assembled field map on a cast polynomial is the cast integer row family. -/
theorem tests_map_int (p : MvPolynomial (Fin 11) ℤ) :
    tests K (MvPolynomial.map (Int.castRingHom K) p) = fun r => (testZ r p : K) := by
  funext r
  simp only [tests_apply]
  have h := cast_testZ (K := K) r p
  rw [h]

/-- An integer monomial cast into a field obeys the same row formula. -/
theorem tests_monomial_cast (α : Fin 11 →₀ ℕ) (a : ℤ) (r : Fin 37) :
    tests K (monomial α (a : K)) r = (testZ r (monomial α a) : K) := by
  rw [tests_apply, test_monomial, testZ_monomial, Int.cast_mul, Int.cast_mul]

/-- A finite expansion of each row uses precisely the integral monomial weights. -/
theorem test_eq_sum (r : Fin 37) (p : MvPolynomial (Fin 11) K) :
    test K r p = ∑ α ∈ p.support,
      (factorialWeightZ α : K) * p.coeff α * ((symbolZ r).coeff α : K) := by
  rw [test, JApolarity.apolar_eq_sum]
  simp only [cast_factorialWeightZ, cast_symbolZ_coeff]

/-- Removing a polynomial with zero fifth component leaves all test values unchanged. -/
theorem tests_eq_of_fifthComponent_eq (p q : MvPolynomial (Fin 11) K)
    (h : homogeneousComponent 5 p = homogeneousComponent 5 q) :
    tests K p = tests K q := by
  rw [← tests_fifthComponent p, h, tests_fifthComponent]

/-- A zero fifth component is sufficient for all 37 tests to vanish. -/
theorem tests_eq_zero_of_fifthComponent_eq_zero (p : MvPolynomial (Fin 11) K)
    (h : homogeneousComponent 5 p = 0) : tests K p = 0 := by
  rw [← tests_fifthComponent p, h, map_zero]

/-- Taking the fifth component preserves the unconditional symbol annihilation. -/
theorem tests_fifthComponent_s (h : WebSymbols.FacePolynomials K) :
    tests K (homogeneousComponent 5 (WebSymbols.s h)) = 0 := by
  rw [tests_fifthComponent, tests_s]

end IntegrableSystems.Variational.VBKP.ConjH.JTests
