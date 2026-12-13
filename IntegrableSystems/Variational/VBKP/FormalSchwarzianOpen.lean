module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianNormalization
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# A nonempty principal open locus of formal Schwarzian cell rigidity

The locus is cut out on the cleared cell by one explicit nonvanishing
polynomial. Its factors are the product of all eight actual slopes, the two
ordered cross-ratio denominators, and the two denominator-cleared GoodJet
tests. Products, differentiation and substitution define the polynomials
compositionally; no expanded coefficient tables are needed.

The relative open subset is also realized in the prime spectrum of the
polynomial ring. Its rational points are exactly the solutions satisfying our
nonvanishing condition. The committed rational witness proves nonemptiness.
Rigidity concerns one inverse-slope-normalized formal cell only.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianOpen

open Finset
open FormalSchwarzianNormalization

variable {K : Type*} [Field K]

/-- Common denominator for inverse-slope normalization. -/
def slopeProduct : TriplePoly K := ∏ i : Fin 8, slopePoly i

/-- Polynomial numerator of the inverse of one slope. -/
def cofactor (i : Fin 8) : TriplePoly K := ∏ j ∈ univ.erase i, slopePoly j

/-- The normalized Hessian multiplied by the square of the common denominator. -/
def numerator (i j : Fin 8) : TriplePoly K := hessianPoly i j * cofactor i * cofactor j

/-- First bilinear entry in the first separated triple. -/
def testA {R : Type*} [CommRing R] (H : Fin 8 → Fin 8 → R) : R :=
  H 0 7 - H 0 5 - H 1 7 + H 1 5

/-- Second bilinear entry in the first separated triple. -/
def testB {R : Type*} [CommRing R] (H : Fin 8 → Fin 8 → R) : R :=
  H 0 2 - H 0 6 - H 1 2 + H 1 6

/-- Third bilinear entry in the first separated triple. -/
def testC {R : Type*} [CommRing R] (H : Fin 8 → Fin 8 → R) : R :=
  H 7 2 - H 7 6 - H 5 2 + H 5 6

/-- The quadratic GoodJet test, defined over any coefficient ring. -/
def testOne {R : Type*} [CommRing R] (H : Fin 8 → Fin 8 → R) : R :=
  testA H * testB H - testA H * testC H - testB H * testC H

/-- The linear GoodJet test, defined over any coefficient ring. -/
def testTwo {R : Type*} [CommRing R] (H : Fin 8 → Fin 8 → R) : R :=
  (H 0 7 - H 0 4 - H 1 7 + H 1 4) +
    (H 0 3 - H 0 6 - H 1 3 + H 1 6)

/-- Product of the two denominators for the ordered cross-ratios. -/
def crossDenominator : TriplePoly K :=
  (MvPolynomial.X 3 - MvPolynomial.X 2) * (MvPolynomial.X 7 - MvPolynomial.X 1) *
    ((MvPolynomial.X 5 - MvPolynomial.X 4) * (MvPolynomial.X 6 - MvPolynomial.X 0))

/-- Explicit polynomial defining the principal open locus. -/
def openPolynomial : TriplePoly K :=
  slopeProduct * crossDenominator * testOne numerator * testTwo numerator

/-- Rational points of the relative principal open on the cleared cell. -/
def Locus (x : Fin 8 → K) : Prop :=
  FormalSchwarzianCell.cleared x = 0 ∧ MvPolynomial.eval x openPolynomial ≠ 0

/-- Cofactor multiplication reconstructs the common slope denominator. -/
theorem cofactor_mul (i : Fin 8) :
    cofactor (K := K) i * slopePoly i = slopeProduct := by
  exact prod_erase_mul _ _ (mem_univ i)

/-- Nonvanishing of the product is precisely regularity of all slopes. -/
theorem slopeProduct_ne (x : Fin 8 → K) :
    MvPolynomial.eval x (slopeProduct (K := K)) ≠ 0 ↔ ∀ i, slope x i ≠ 0 := by
  simp [slopeProduct, map_prod, slope, Finset.prod_ne_zero_iff]

/-- Evaluation of a cofactor is the common product divided by its slope. -/
theorem eval_cofactor (x : Fin 8 → K) (hn : ∀ i, slope x i ≠ 0) (i : Fin 8) :
    MvPolynomial.eval x (cofactor i) =
      MvPolynomial.eval x slopeProduct * (slope x i)⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq₀ (hn i)).mpr
  simpa only [map_mul, slope] using congrArg (MvPolynomial.eval x) (cofactor_mul (K := K) i)

/-- The numerator is exactly the actual normalized Hessian times `D²`. -/
theorem eval_numerator (x : Fin 8 → K) (hn : ∀ i, slope x i ≠ 0) (i j : Fin 8) :
    MvPolynomial.eval x (numerator i j) =
      (MvPolynomial.eval x slopeProduct)^2 * hessian x i j := by
  simp only [numerator, map_mul, eval_cofactor x hn, hessian]
  ring

/-- The quadratic test has denominator `D⁴`. -/
theorem eval_testOne (x : Fin 8 → K) (hn : ∀ i, slope x i ≠ 0) :
    MvPolynomial.eval x (testOne numerator) =
      (MvPolynomial.eval x slopeProduct)^4 * testOne (hessian x) := by
  simp only [testOne, testA, testB, testC, map_sub, map_add, map_mul, eval_numerator x hn]
  ring

/-- The second test has denominator `D²`. -/
theorem eval_testTwo (x : Fin 8 → K) (hn : ∀ i, slope x i ≠ 0) :
    MvPolynomial.eval x (testTwo numerator) =
      (MvPolynomial.eval x slopeProduct)^2 * testTwo (hessian x) := by
  simp only [testTwo, map_sub, map_add, eval_numerator x hn]
  ring

/-- Exact factorwise meaning of the explicit nonvanishing polynomial. -/
theorem openPolynomial_ne (x : Fin 8 → K) :
    MvPolynomial.eval x (openPolynomial (K := K)) ≠ 0 ↔
      MvPolynomial.eval x slopeProduct ≠ 0 ∧
      MvPolynomial.eval x crossDenominator ≠ 0 ∧
      MvPolynomial.eval x (testOne numerator) ≠ 0 ∧
      MvPolynomial.eval x (testTwo numerator) ≠ 0 := by
  simp only [openPolynomial, map_mul, mul_ne_zero_iff]
  tauto

/-- Clearing denominators loses no jet condition once the slopes are regular. -/
theorem openPolynomial_iff_conditions (x : Fin 8 → K) :
    MvPolynomial.eval x (openPolynomial (K := K)) ≠ 0 ↔
      (∀ i, slope x i ≠ 0) ∧ MvPolynomial.eval x crossDenominator ≠ 0 ∧
        FormalSchwarzianCell.GoodJet (hessian x) := by
  constructor
  · intro hx
    obtain ⟨hd, hc, h₁, h₂⟩ := (openPolynomial_ne x).mp hx
    have hn := (slopeProduct_ne x).mp hd
    rw [eval_testOne x hn] at h₁
    rw [eval_testTwo x hn] at h₂
    exact ⟨hn, hc, (mul_ne_zero_iff.mp h₁).2, (mul_ne_zero_iff.mp h₂).2⟩
  · rintro ⟨hn, hc, hg⟩
    have hd := (slopeProduct_ne x).mpr hn
    refine (openPolynomial_ne x).mpr ⟨hd, hc, ?_, ?_⟩
    · rw [eval_testOne x hn]
      exact mul_ne_zero (pow_ne_zero 4 hd) hg.1
    · rw [eval_testTwo x hn]
      exact mul_ne_zero (pow_ne_zero 2 hd) hg.2

/-- Exact solution, slope, denominator and jet conditions defining the locus. -/
theorem locus_iff_conditions (x : Fin 8 → K) : Locus x ↔
    FormalSchwarzianCell.cleared x = 0 ∧ (∀ i, slope x i ≠ 0) ∧
      MvPolynomial.eval x crossDenominator ≠ 0 ∧
        FormalSchwarzianCell.GoodJet (hessian x) := by
  simp only [Locus, openPolynomial_iff_conditions]

/-- Every point of the locus has all eight actual slopes nonzero. -/
theorem regular {x : Fin 8 → K} (hx : Locus x) : ∀ i, slope x i ≠ 0 :=
  (slopeProduct_ne x).mp ((openPolynomial_ne x).mp hx.2).1

/-- The polynomial tests imply GoodJet for the actual normalized Hessian. -/
theorem goodJet {x : Fin 8 → K} (hx : Locus x) :
    FormalSchwarzianCell.GoodJet (hessian x) := by
  obtain ⟨_, _, h₁, h₂⟩ := (openPolynomial_ne x).mp hx.2
  rw [eval_testOne x (regular hx)] at h₁
  rw [eval_testTwo x (regular hx)] at h₂
  exact ⟨(mul_ne_zero_iff.mp h₁).2, (mul_ne_zero_iff.mp h₂).2⟩

/-- The rational cross-ratio denominators are both nonzero on the locus. -/
theorem denominators {x : Fin 8 → K} (hx : Locus x) :
    (x 3 - x 2) * (x 7 - x 1) ≠ 0 ∧ (x 5 - x 4) * (x 6 - x 0) ≠ 0 := by
  have hd := ((openPolynomial_ne x).mp hx.2).2.1
  simpa [crossDenominator, mul_ne_zero_iff] using hd

/-- The locus consists of genuine ordered cross-ratio solutions. -/
theorem crossRatio_eq {x : Fin 8 → K} (hx : Locus x) :
    FormalSchwarzianCell.crossRatio (x 1) (x 3) (x 2) (x 7) =
      FormalSchwarzianCell.crossRatio (x 0) (x 5) (x 4) (x 6) :=
  (FormalSchwarzianCell.cleared_iff_crossRatio x (denominators hx).1
    (denominators hx).2).mp hx.1

/-- Prime-spectrum realization of a rational point, by its evaluation kernel. -/
def pointPrime (x : Fin 8 → K) : PrimeSpectrum (TriplePoly K) :=
  ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime (MvPolynomial.eval x)⟩

/-- The affine cleared cell, with its subspace Zariski topology. -/
abbrev CellSpectrum (K : Type*) [Field K] :=
  {p : PrimeSpectrum (TriplePoly K) // polynomial ∈ p.asIdeal}

/-- Restriction of the explicit principal open to the affine cell. -/
def openLocus : Set (CellSpectrum K) :=
  Subtype.val ⁻¹' (PrimeSpectrum.basicOpen (openPolynomial (K := K)) :
    Set (PrimeSpectrum (TriplePoly K)))

/-- The constructed locus is Zariski-open relative to the cleared cell. -/
theorem isOpen_openLocus : IsOpen (openLocus (K := K)) :=
  PrimeSpectrum.isOpen_basicOpen.preimage continuous_subtype_val

/-- A point lies on the spectrum cell exactly when it solves the cleared equation. -/
theorem pointPrime_on_cell (x : Fin 8 → K) :
    polynomial ∈ (pointPrime x).asIdeal ↔ FormalSchwarzianCell.cleared x = 0 := by
  change MvPolynomial.eval x polynomial = 0 ↔ _
  rw [eval_polynomial]

/-- The rational-point condition is the pullback of the relative principal open. -/
theorem locus_iff (x : Fin 8 → K) : Locus x ↔
    ∃ h : polynomial ∈ (pointPrime x).asIdeal,
      (⟨pointPrime x, h⟩ : CellSpectrum K) ∈ openLocus := by
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨(pointPrime_on_cell x).mpr h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨(pointPrime_on_cell x).mp h, hp⟩

variable [CharZero K]

/-- The committed explicit point belongs to the nonvanishing locus. -/
theorem witness_mem : Locus (FormalSchwarzianCell.point (K := K)) := by
  let x := FormalSchwarzianCell.point (K := K)
  have hn : ∀ i, slope x i ≠ 0 := by
    intro i
    rw [witness_slopes]
    intro hz
    have hs := FormalSchwarzianCell.slope_scale (K := K) i
    simp [hz] at hs
  have hd := (slopeProduct_ne x).mpr hn
  refine ⟨FormalSchwarzianCell.point_on_cell, (openPolynomial_ne x).mpr ⟨hd, ?_, ?_, ?_⟩⟩
  · have hc := FormalSchwarzianCell.denominators_ne (K := K)
    simpa [crossDenominator, x] using mul_ne_zero hc.1 hc.2
  · rw [eval_testOne x hn]
    apply mul_ne_zero (pow_ne_zero 4 hd)
    have hg := (FormalSchwarzianCell.goodJet (K := K)).1
    simpa only [testOne, testA, testB, testC, x, witness_hessian,
      FormalSchwarzianCell.entryA, FormalSchwarzianCell.entryB,
      FormalSchwarzianCell.entryC] using hg
  · rw [eval_testTwo x hn]
    apply mul_ne_zero (pow_ne_zero 2 hd)
    simpa only [testTwo, x, witness_hessian] using (FormalSchwarzianCell.goodJet (K := K)).2

/-- The rational-point locus is nonempty over every characteristic-zero field. -/
theorem locus_nonempty : ∃ x : Fin 8 → K, Locus x :=
  ⟨FormalSchwarzianCell.point, witness_mem⟩

/-- The relative Zariski-open subset of the cleared cell is nonempty. -/
theorem openLocus_nonempty : (openLocus (K := K)).Nonempty := by
  obtain ⟨h, hh⟩ := (locus_iff _).mp (witness_mem (K := K))
  exact ⟨⟨_, h⟩, hh⟩

/-- **Schwarzian formal cell rigidity on a nonempty Zariski-open locus.**
The equation is the translated cleared polynomial with inverse-slope deviations.
A supported formal one-form closed on it is the gradient of a supported formal
potential. No chart, density, global genericity or four-cube hypothesis is hidden. -/
theorem formal_rigidity {x : Fin 8 → K} (hx : Locus x)
    {p : Fin 8 → FormalCell.Series K} (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed (equation x) p) :
    ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, MvPowerSeries.pderiv i M = p i :=
  FormalSchwarzianCell.formal_rigidity_of_goodJet (hessian_symm x) (goodJet hx)
    (normalized x hx.1 (regular hx)) hp hc

end IntegrableSystems.Variational.VBKP.FormalSchwarzianOpen
