module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-!
# Universal cubic constraints and the moving-center pole argument

Vertices use little-endian binary masks, exactly as in `track2-pilots/cubic.py`.
Quadratics are their 36 ordinary monomial coefficients (no divided powers).
Unsupported triples are sorted triples not contained in any coordinate square.
The matrices below are integer certificates; all finite checks run in the kernel.

For the pole theorem the base ring is the height-one local DVR itself. The
hypothesis on positive natural numbers is residue characteristic zero, which is
stronger than characteristic zero of the fraction field and is essential here.
-/

@[expose] public section
namespace IntegrableSystems.Variational.VBKP.ConjH.CoupledCubicMinor
open Matrix Finset

/-- Lexicographic ordinary quadratic monomials. -/
def quadraticPairs : Fin 36 → Fin 8 × Fin 8 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (4, 4), (4, 5), (4, 6), (4, 7), (5, 5), (5, 6), (5, 7), (6, 6), (6, 7), (7, 7)]

/-- The exact forty unsupported ordinary cubic monomials. -/
def unsupportedTriples : Fin 40 → Fin 8 × Fin 8 × Fin 8 :=
  ![(0, 0, 7), (0, 1, 6), (0, 1, 7), (0, 2, 5), (0, 2, 7), (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 3, 7), (0, 4, 7), (0, 5, 6), (0, 5, 7), (0, 6, 7), (0, 7, 7), (1, 1, 6), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 3, 4), (1, 3, 6), (1, 4, 6), (1, 4, 7), (1, 5, 6), (1, 6, 6), (1, 6, 7), (2, 2, 5), (2, 3, 4), (2, 3, 5), (2, 4, 5), (2, 4, 7), (2, 5, 5), (2, 5, 6), (2, 5, 7), (3, 3, 4), (3, 4, 4), (3, 4, 5), (3, 4, 6), (3, 4, 7), (3, 5, 6)]

/-- Coefficient of the pair times the sum of all eight variables. -/
def cubicConstraintMat : Matrix (Fin 40) (Fin 36) ℤ := fun r c ↦
  let (a, b, c') := unsupportedTriples r
  let (i, j) := quadraticPairs c
  if (i = a ∧ j = b) ∨ (i = a ∧ j = c') ∨ (i = b ∧ j = c') then 1 else 0

/-- Being contained in one coordinate square, including repeated vertices. -/
def InSquare (a b c : Fin 8) : Prop :=
  ∃ d : Fin 3, a.val / 2 ^ d.val % 2 = b.val / 2 ^ d.val % 2 ∧
    b.val / 2 ^ d.val % 2 = c.val / 2 ^ d.val % 2

instance (a b c : Fin 8) : Decidable (InSquare a b c) := inferInstanceAs
  (Decidable (∃ _ : Fin 3, _))

/-- The table enumerates exactly all unsupported sorted triples, once each. -/
theorem unsupportedTriples_complete :
    Function.Injective unsupportedTriples ∧
    ∀ a b c : Fin 8, a ≤ b → b ≤ c →
      (¬ InSquare a b c ↔ ∃ r, unsupportedTriples r = (a, b, c)) := by
  decide +kernel

/-- The pair table enumerates exactly all ordinary quadratic monomials. -/
theorem quadraticPairs_complete :
    Function.Injective quadraticPairs ∧
    ∀ a b : Fin 8, a ≤ b ↔ ∃ c, quadraticPairs c = (a, b) := by
  decide +kernel

/-- Coefficient vectors of `L_d² - L_d R_d + R_d²`. -/
def oppositeQuadratics : Matrix (Fin 36) (Fin 3) ℤ := fun c d ↦
  let (i, j) := quadraticPairs c
  if i.val / 2 ^ d.val % 2 = j.val / 2 ^ d.val % 2 then
    if i = j then 1 else 2
  else -1

/-- All three opposite-square quadratics satisfy every support constraint. -/
theorem cubic_kernel_inclusion : cubicConstraintMat * oppositeQuadratics = 0 := by
  decide +kernel

/-- The universal cancellation identity works in every commutative ring. -/
theorem opposite_cube_identity {R : Type*} [CommRing R] (L R' : R) :
    (L + R') * (L ^ 2 - L * R' + R' ^ 2) = L ^ 3 + R' ^ 3 := by
  ring

/-- Rows of the precise minor selected by the reference script. -/
def minorRows : Fin 33 → Fin 40 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 34, 35, 36]

/-- Columns of the precise minor selected by the reference script. -/
def minorCols : Fin 33 → Fin 36 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33]

/-- The reference `33 × 33` integer minor. -/
def cubicMinor : Matrix (Fin 33) (Fin 33) ℤ :=
  cubicConstraintMat.submatrix minorRows minorCols

/-- An integer right inverse after multiplication by sixteen. -/
def minorCofactorCertificate : Matrix (Fin 33) (Fin 33) ℤ :=
  ![![16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 8, 8, 0, 0, -8, 0, 8, 0, 8, 0, 0, -16, 0, 0, 0, 0, 0, 0, 8, -8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 8, 8, -8, 8, 0, 0, 8, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 0, -8, 0, 0, 0, 0],
    ![0, 8, -8, 0, 0, -8, 16, 8, 0, 8, 0, -16, -16, 32, 0, -8, 0, 0, 8, 8, -8, 0, 0, 0, 0, 8, -8, 8, -8, 0, 0, 0, -8],
    ![0, -8, 8, -8, 8, 16, -8, -8, 0, 0, 0, 16, 16, -48, 0, 8, 0, 0, -8, -8, 8, 0, 0, 0, 0, -8, 8, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -8, 8, 0, 0, -8, 0, 8, 0, 8, 0, 0, 0, -16, 16, 0, 0, 0, 0, 8, -8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 8, -8, 8, -8, -16, 8, 8, 0, 16, 0, -16, -16, 32, 0, 0, 0, 0, 16, 8, -8, 0, -8, 0, 0, 8, -8, 0, -8, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -16, 16, 0, 0, 16, 0, -16, 0, 0, 0, -8, 0, 0, 8, 16, 0, 0, -8, 0, 0, 8, -8, 8, -8, 0, 0, 0, -8],
    ![0, 0, 0, -8, 8, 8, -8, 0, 0, -8, 0, 16, 0, -16, 0, 8, 0, 0, -8, 0, 0, 0, 8, 0, 0, -8, 8, 0, 0, 0, 0, 0, 0],
    ![0, -8, 8, -16, 16, 8, 0, -8, 0, -8, 0, 16, 16, -48, 0, 0, 16, 0, -16, -8, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 8, -8, 0, 0, 8, 0, -8, 0, -8, 0, 0, 0, 16, 0, 0, 0, 0, 0, -8, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -8, 8, 0, 0, 8, 0, -8, 0, -8, 0, 0, 16, -16, 0, 0, 0, 0, 0, -8, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -8, 8, -8, 8, 0, 0, 8, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 8, -8, 0, -8, 0, 0, 0, 0],
    ![0, 8, -8, -8, 8, -16, 8, 8, 0, 16, 0, 0, -16, 0, 0, -8, 0, 0, 8, 8, -8, 0, 0, 0, 0, 16, 0, 8, -16, 0, 0, 0, -8],
    ![0, -8, 8, 0, 0, 8, 0, -8, 0, -8, 0, 0, 16, -16, 0, 8, 0, 0, -8, -8, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
    ![0, 0, 0, 8, -8, 8, -8, 0, 0, -8, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 8, 0, 8, 0, 0, 0, 0],
    ![0, -16, 16, -8, 8, 8, -8, 0, 0, -8, 0, 16, 16, -48, 0, 0, 0, 16, -16, 0, 0, 0, 0, 0, 0, -8, 8, 0, 8, 0, 0, 0, 0],
    ![0, 0, 0, -8, 8, 8, -8, 0, 0, -8, 0, 16, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 8, 0, 8, 0, 0, 0, 0],
    ![0, 0, 0, -8, 8, -8, 8, 0, 0, 8, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 0, 16, 0, -8],
    ![0, 0, 0, 8, -8, 8, -8, 0, 0, -8, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 8, 0, 0, 0, 8],
    ![0, -8, 8, 0, 0, 8, 0, -8, 0, -8, 0, 0, 16, -16, 0, 8, 0, 0, -8, -8, 8, 0, 0, 0, 0, -8, 8, -8, 8, 0, 0, 0, 8],
    ![0, -8, 8, 0, 0, 8, -16, 8, 0, -8, 0, 16, 0, -16, 0, 8, 0, 0, -8, -8, 8, 0, 0, 0, 0, -8, 8, -8, 8, 0, 0, 0, 8],
    ![0, -8, 8, 0, 0, 8, -16, -8, 16, -8, 0, 16, 16, -48, 0, 8, 0, 0, -8, -8, 8, 0, 0, 0, 0, -8, 8, -8, 8, 0, 0, 0, 8],
    ![0, 0, 0, -8, 8, -8, 8, 0, 0, 8, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 0, 0, 16, -8],
    ![0, 8, -8, -8, 8, -16, 8, 8, 0, 16, 0, 0, -16, 0, 0, -8, 0, 0, 8, 8, -8, 0, 0, 0, 0, 8, -8, 16, -16, 0, 0, 0, 0],
    ![0, -8, 8, 8, -8, -16, 8, 8, 0, 16, 0, -16, 0, 0, 0, -8, 0, 0, 8, 8, -8, 16, -16, 0, 0, 8, -8, 0, 0, 0, 0, 0, 0],
    ![0, 8, -8, 8, -8, -16, 8, 8, 0, 16, 0, -16, -16, 32, 0, -8, 0, 0, 8, 8, -8, 0, 0, 0, 0, 8, -8, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -8, 8, -8, 8, 0, 0, 8, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 0, -8, 16, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, -16, -16, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -8, 8, 0, 0, -8, 0, 8, 0, 8, 0, 0, 0, -16, 0, 0, 0, 0, 0, 8, -8, 0, -8, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- A small integer multiplication certificate, independent of determinant expansion. -/
theorem cubicMinor_mul_certificate :
    cubicMinor * minorCofactorCertificate = 16 • (1 : Matrix (Fin 33) (Fin 33) ℤ) := by
  decide +kernel

/-- Twice the lower triangular LU factor (diagonal entries two). -/
def lowerCertificate : Matrix (Fin 33) (Fin 33) ℤ :=
  ![![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -2, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -2, -2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 0, 0, 1, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 4, -2, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 8, -4, 4, 2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, -4, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 1, 0, -1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0],
    ![0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

/-- Twice the upper triangular LU factor. -/
def upperCertificate : Matrix (Fin 33) (Fin 33) ℤ :=
  ![![2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, -2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 2, 0, -2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -2, 4, 2, -4, 0, 0, -4, 4, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 4, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 2, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 2, -4, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, -2, 4, 0, -2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -2, 2, 0, -1, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, -2, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, -4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 2, 2, -4, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 4, 0, -2, 4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, -4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2, -2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]]

/-- Row permutation used by the LU certificate. -/
noncomputable def luPermutation : Equiv.Perm (Fin 33) :=
  Equiv.ofBijective (![0, 1, 3, 5, 6, 4, 2, 9, 14, 15, 19, 16, 17, 7, 21, 24, 25, 20, 18, 10, 27, 30, 22, 23, 8, 31, 32, 28, 12, 29, 26, 11, 13]) (by decide +kernel)

/-- Exact LU certificate with integer entries only. -/
theorem cubicMinor_LU :
    lowerCertificate * upperCertificate =
      4 • cubicMinor.submatrix luPermutation id := by
  decide +kernel

/-- Reconstruction from the thirty-three selected support equations. -/
def kernelReconstruction : Matrix (Fin 36) (Fin 33) ℤ :=
  ![![48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 24, 24, 0, 0, -24, 0, 24, 0, 24, 0, 0, -48, 0, 0, 0, 0, 0, 0, 24, -24, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 24, 24, -24, 24, 0, 0, 24, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, -24, 0, -24, 0, 0, 0, 0],
    ![0, 24, -24, 0, 0, -24, 48, 24, 0, 24, 0, -48, -48, 96, 0, -24, 0, 0, 24, 24, -24, 0, 0, 0, 0, 24, -24, 24, -24, 0, 0, 0, -24],
    ![0, -24, 24, -24, 24, 48, -24, -24, 0, 0, 0, 48, 48, -144, 0, 24, 0, 0, -24, -24, 24, 0, 0, 0, 0, -24, 24, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -24, 24, 0, 0, -24, 0, 24, 0, 24, 0, 0, 0, -48, 48, 0, 0, 0, 0, 24, -24, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 24, -24, 24, -24, -48, 24, 24, 0, 48, 0, -48, -48, 96, 0, 0, 0, 0, 48, 24, -24, 0, -24, 0, 0, 24, -24, 0, -24, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -48, 48, 0, 0, 48, 0, -48, 0, 0, 0, -24, 0, 0, 24, 48, 0, 0, -24, 0, 0, 24, -24, 24, -24, 0, 0, 0, -24],
    ![0, 0, 0, -24, 24, 24, -24, 0, 0, -24, 0, 48, 0, -48, 0, 24, 0, 0, -24, 0, 0, 0, 24, 0, 0, -24, 24, 0, 0, 0, 0, 0, 0],
    ![0, -24, 24, -48, 48, 24, 0, -24, 0, -24, 0, 48, 48, -144, 0, 0, 48, 0, -48, -24, 24, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 24, -24, 0, 0, 24, 0, -24, 0, -24, 0, 0, 0, 48, 0, 0, 0, 0, 0, -24, 24, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -24, 24, 0, 0, 24, 0, -24, 0, -24, 0, 0, 48, -48, 0, 0, 0, 0, 0, -24, 24, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -24, 24, -24, 24, 0, 0, 24, 0, 0, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 24, -24, 0, -24, 0, 0, 0, 0],
    ![0, 24, -24, -24, 24, -48, 24, 24, 0, 48, 0, 0, -48, 0, 0, -24, 0, 0, 24, 24, -24, 0, 0, 0, 0, 48, 0, 24, -48, 0, 0, 0, -24],
    ![0, -24, 24, 0, 0, 24, 0, -24, 0, -24, 0, 0, 48, -48, 0, 24, 0, 0, -24, -24, 24, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0],
    ![0, 0, 0, 24, -24, 24, -24, 0, 0, -24, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 24, 0, 24, 0, 0, 0, 0],
    ![0, -48, 48, -24, 24, 24, -24, 0, 0, -24, 0, 48, 48, -144, 0, 0, 0, 48, -48, 0, 0, 0, 0, 0, 0, -24, 24, 0, 24, 0, 0, 0, 0],
    ![0, 0, 0, -24, 24, 24, -24, 0, 0, -24, 0, 48, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 24, 0, 24, 0, 0, 0, 0],
    ![0, 0, 0, -24, 24, -24, 24, 0, 0, 24, 0, 0, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, -24, 0, 48, 0, -24],
    ![0, 0, 0, 24, -24, 24, -24, 0, 0, -24, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 24, 0, 0, 0, 24],
    ![0, -24, 24, 0, 0, 24, 0, -24, 0, -24, 0, 0, 48, -48, 0, 24, 0, 0, -24, -24, 24, 0, 0, 0, 0, -24, 24, -24, 24, 0, 0, 0, 24],
    ![0, -24, 24, 0, 0, 24, -48, 24, 0, -24, 0, 48, 0, -48, 0, 24, 0, 0, -24, -24, 24, 0, 0, 0, 0, -24, 24, -24, 24, 0, 0, 0, 24],
    ![0, -24, 24, 0, 0, 24, -48, -24, 48, -24, 0, 48, 48, -144, 0, 24, 0, 0, -24, -24, 24, 0, 0, 0, 0, -24, 24, -24, 24, 0, 0, 0, 24],
    ![0, 0, 0, -24, 24, -24, 24, 0, 0, 24, 0, 0, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, -24, 0, 0, 48, -24],
    ![0, 24, -24, -24, 24, -48, 24, 24, 0, 48, 0, 0, -48, 0, 0, -24, 0, 0, 24, 24, -24, 0, 0, 0, 0, 24, -24, 48, -48, 0, 0, 0, 0],
    ![0, -24, 24, 24, -24, -48, 24, 24, 0, 48, 0, -48, 0, 0, 0, -24, 0, 0, 24, 24, -24, 48, -48, 0, 0, 24, -24, 0, 0, 0, 0, 0, 0],
    ![0, 24, -24, 24, -24, -48, 24, 24, 0, 48, 0, -48, -48, 96, 0, -24, 0, 0, 24, 24, -24, 0, 0, 0, 0, 24, -24, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -24, 24, -24, 24, 0, 0, 24, 0, 0, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, -24, 0, -24, 48, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, -48, -48, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -24, 24, 0, 0, -24, 0, 24, 0, 24, 0, 0, 0, -48, 0, 0, 0, 0, 0, 24, -24, 0, -24, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Three times the coordinates obtained from the three free monomials. -/
def kernelCoordinates : Matrix (Fin 3) (Fin 36) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1]]

/-- This identity certifies the entire kernel, not just the displayed minor. -/
theorem kernel_reconstruction_certificate :
    kernelReconstruction * cubicConstraintMat.submatrix minorRows id +
      16 • (oppositeQuadratics * kernelCoordinates) =
        48 • (1 : Matrix (Fin 36) (Fin 36) ℤ) := by
  decide +kernel

/-- The exact determinant is obtained from triangular factors, without expanding it. -/
theorem cubicMinor_det : cubicMinor.det = -16 := by
  have hl : lowerCertificate.IsLowerTriangular := by decide +kernel
  have hu : upperCertificate.IsUpperTriangular := by decide +kernel
  have hld : (∏ i : Fin 33, lowerCertificate i i) = 8589934592 := by decide +kernel
  have hud : (∏ i : Fin 33, upperCertificate i i) = -137438953472 := by decide +kernel
  have hs : Equiv.Perm.sign luPermutation = 1 := by decide +kernel
  have h := congrArg Matrix.det cubicMinor_LU
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hl,
    Matrix.det_of_isUpperTriangular hu, hld, hud, Matrix.det_smul_of_tower,
    Matrix.det_permute, hs] at h
  norm_num at h
  linarith

/-! ## Scalar extension and the complete kernel -/

private theorem cast_reconstruction (K : Type*) [CommRing K] :
    kernelReconstruction.map (Int.castRingHom K) *
        (cubicConstraintMat.submatrix minorRows id).map (Int.castRingHom K) +
      (16 : K) • (oppositeQuadratics.map (Int.castRingHom K) *
        kernelCoordinates.map (Int.castRingHom K)) =
      (48 : K) • (1 : Matrix (Fin 36) (Fin 36) K) := by
  ext i j
  have h := congrFun (congrFun kernel_reconstruction_certificate i) j
  simp only [Matrix.add_apply, Matrix.smul_apply] at h ⊢
  simp only [Matrix.mul_apply, smul_eq_mul, nsmul_eq_mul,
    Matrix.one_apply, Matrix.map_apply] at h ⊢
  simpa using congrArg (Int.castRingHom K) h

/-- Square support of the cubic obtained by multiplying by the total linear form.
Each row is precisely an unsupported ordinary monomial coefficient. -/
def SquareSupportedProduct {K : Type*} [CommRing K] (q : Fin 36 → K) : Prop :=
  (cubicConstraintMat.map (Int.castRingHom K)).mulVec q = 0

/-- The three universal quadratics over the coefficient ring. -/
def oppositeQuadratic {K : Type*} [CommRing K] (d : Fin 3) : Fin 36 → K :=
  fun j ↦ oppositeQuadratics j d

private theorem cast_inclusion (K : Type*) [CommRing K] :
    cubicConstraintMat.map (Int.castRingHom K) *
      oppositeQuadratics.map (Int.castRingHom K) = 0 := by
  ext i j
  have h := congrFun (congrFun cubic_kernel_inclusion i) j
  simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.map_apply] at h ⊢
  simpa using congrArg (Int.castRingHom K) h

/-- Exact kernel characterization, in ordinary monomial coordinates. -/
theorem cubic_kernel_iff {K : Type*} [Field K] [CharZero K] (q : Fin 36 → K) :
    SquareSupportedProduct q ↔
      ∃ c : Fin 3 → K, q = (oppositeQuadratics.map (Int.castRingHom K)).mulVec c := by
  let V := oppositeQuadratics.map (Int.castRingHom K)
  let T := kernelCoordinates.map (Int.castRingHom K)
  constructor
  · intro h
    have hn : ((cubicConstraintMat.submatrix minorRows id).map
        (Int.castRingHom K)).mulVec q = 0 := by
      funext i
      exact congrFun h (minorRows i)
    have he := congrArg (fun M ↦ M.mulVec q) (cast_reconstruction K)
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hn, Matrix.mulVec_zero,
      zero_add, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    refine ⟨(1 / 3 : K) • T.mulVec q, ?_⟩
    rw [Matrix.mulVec_smul]
    funext j
    have hj := congrFun he j
    change (16 : K) * (V.mulVec (T.mulVec q)) j = 48 * q j at hj
    change q j = (1 / 3 : K) * (V.mulVec (T.mulVec q)) j
    linear_combination -(1 / 48 : K) * hj
  · rintro ⟨c, rfl⟩
    change (cubicConstraintMat.map (Int.castRingHom K)).mulVec (V.mulVec c) = 0
    rw [Matrix.mulVec_mulVec, cast_inclusion, Matrix.zero_mulVec]

/-- Every explicit opposite-square quadratic is square-supported after multiplication. -/
theorem oppositeQuadratic_squareSupported {K : Type*} [CommRing K] (d : Fin 3) :
    SquareSupportedProduct (oppositeQuadratic (K := K) d) := by
  funext r
  exact congrFun (congrFun (cast_inclusion K) r) d

/-- Intrinsic span formulation of the universal single-face kernel. -/
theorem cubic_kernel_eq_span {K : Type*} [Field K] [CharZero K] (q : Fin 36 → K) :
    SquareSupportedProduct q ↔
      q ∈ Submodule.span K (Set.range (oppositeQuadratic (K := K))) := by
  rw [cubic_kernel_iff, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  have hv : (oppositeQuadratics.map (Int.castRingHom K)).mulVec c =
      ∑ d, c d • oppositeQuadratic d := by
    funext j
    simp [oppositeQuadratic, Matrix.mulVec, dotProduct, mul_comm]
  rw [hv, eq_comm]

/-- The minor remains nonzero over every field of characteristic other than two. -/
theorem cubicMinor_det_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (cubicMinor.map (Int.castRingHom K)).det ≠ 0 := by
  change ((Int.castRingHom K).mapMatrix cubicMinor).det ≠ 0
  rw [← (Int.castRingHom K).map_det, cubicMinor_det]
  have h16 : (16 : K) = 2 ^ 4 := by ring
  simp only [map_neg, map_ofNat, neg_ne_zero]
  rw [h16]
  exact pow_ne_zero 4 h2

private theorem opposite_injective {K : Type*} [Field K] [CharZero K] :
    Function.Injective (oppositeQuadratics.map (Int.castRingHom K)).mulVec := by
  have hc : kernelCoordinates * oppositeQuadratics =
      3 • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide +kernel
  have ht : kernelCoordinates.map (Int.castRingHom K) *
      oppositeQuadratics.map (Int.castRingHom K) =
      (3 : K) • (1 : Matrix (Fin 3) (Fin 3) K) := by
    ext i j
    have h := congrFun (congrFun hc i) j
    simp only [Matrix.smul_apply] at h ⊢
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply,
      smul_eq_mul, nsmul_eq_mul] at h ⊢
    simpa using congrArg (Int.castRingHom K) h
  intro a b hab
  have h := congrArg (kernelCoordinates.map (Int.castRingHom K)).mulVec hab
  simp only [Matrix.mulVec_mulVec, ht, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  funext i
  have hi := congrFun h i
  change (3 : K) * a i = 3 * b i at hi
  exact mul_left_cancel₀ (by norm_num : (3 : K) ≠ 0) hi

/-- The universal constraint matrix has exact rank thirty-three. -/
theorem cubicConstraintMat_rank {K : Type*} [Field K] [CharZero K] :
    (cubicConstraintMat.map (Int.castRingHom K)).rank = 33 := by
  let A := cubicConstraintMat.map (Int.castRingHom K)
  let V := oppositeQuadratics.map (Int.castRingHom K)
  have hk : A.mulVecLin.ker = V.mulVecLin.range := by
    ext q
    change SquareSupportedProduct q ↔ ∃ c, V.mulVec c = q
    simpa only [eq_comm] using cubic_kernel_iff q
  have hv : Module.finrank K V.mulVecLin.range = 3 := by
    rw [LinearMap.finrank_range_of_inj opposite_injective]
    simp
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hk, hv] at h
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  change Module.finrank K A.mulVecLin.range = 33
  omega

/-! ## Polynomial values and rescaled normals -/

/-- The quadratic represented by ordinary monomial coefficients, after scalar extension. -/
def quadraticValue {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (q : Fin 36 → K) (x : Fin 8 → R) : R :=
  ∑ j, algebraMap K R (q j) * x (quadraticPairs j).1 * x (quadraticPairs j).2

/-- The sum on one coordinate square. -/
def squareSum {R : Type*} [CommRing R] (d : Fin 3) (s : Fin 2) (x : Fin 8 → R) : R :=
  ∑ v, if v.val / 2 ^ d.val % 2 = s.val then x v else 0

/-- The explicit kernel vectors really are the three opposite-square quadratic forms. -/
theorem oppositeQuadratic_value {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (d : Fin 3) (x : Fin 8 → R) :
    quadraticValue (oppositeQuadratic (K := K) d) x =
      squareSum d 0 x ^ 2 - squareSum d 0 x * squareSum d 1 x + squareSum d 1 x ^ 2 := by
  fin_cases d <;>
    norm_num [quadraticValue, oppositeQuadratic, oppositeQuadratics, quadraticPairs,
      squareSum, Fin.sum_univ_succ, map_ofNat] <;> ring

private theorem quadraticValue_combination {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (c : Fin 3 → K) (x : Fin 8 → R) :
    quadraticValue ((oppositeQuadratics.map (Int.castRingHom K)).mulVec c) x =
      ∑ d, algebraMap K R (c d) * quadraticValue (oppositeQuadratic (K := K) d) x := by
  simp only [quadraticValue, Matrix.mulVec, dotProduct, map_sum, map_mul,
    sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro j _
  change algebraMap K R (oppositeQuadratics j d : K) * algebraMap K R (c d) *
    x (quadraticPairs j).1 * x (quadraticPairs j).2 = _
  simp only [oppositeQuadratic]
  ring

private theorem total_eq_squares {R : Type*} [CommRing R] (d : Fin 3) (x : Fin 8 → R) :
    (∑ v, x v) = squareSum d 0 x + squareSum d 1 x := by
  fin_cases d <;> simp [squareSum, Fin.sum_univ_succ] <;> ring

/-- The opposite-square cancellation as an identity in every coefficient algebra. -/
theorem opposite_square_cubic {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (d : Fin 3) (x : Fin 8 → R) :
    (∑ v, x v) * quadraticValue (oppositeQuadratic (K := K) d) x =
      squareSum d 0 x ^ 3 + squareSum d 1 x ^ 3 := by
  rw [oppositeQuadratic_value, total_eq_squares d x, opposite_cube_identity]

/-- The classified cubic identity holds in every coefficient algebra, including
an algebra of polynomials in eight independent variables. -/
theorem cubic_decomposition {K : Type*} [Field K] [CharZero K]
    (q : Fin 36 → K) (hq : SquareSupportedProduct q) :
    ∃ c : Fin 3 → K, ∀ (R : Type*) [CommRing R] [Algebra K R] (x : Fin 8 → R),
      (∑ v, x v) * quadraticValue q x =
        ∑ d, algebraMap K R (c d) * (squareSum d 0 x ^ 3 + squareSum d 1 x ^ 3) := by
  obtain ⟨c, rfl⟩ := (cubic_kernel_iff q).mp hq
  refine ⟨c, ?_⟩
  intro R _ _ x
  rw [quadraticValue_combination, mul_sum]
  apply sum_congr rfl
  intro d _
  rw [oppositeQuadratic_value, total_eq_squares d x]
  ring


/-- Unsupported coefficients for multiplication by a weighted linear form. -/
def weightedConstraintMat {K : Type*} [CommRing K] (n : Fin 8 → K) :
    Matrix (Fin 40) (Fin 36) K := fun r j ↦
  let (a, b, c) := unsupportedTriples r
  let (i, k) := quadraticPairs j
  if i = a ∧ k = b then n c else
  if i = a ∧ k = c then n b else
  if i = b ∧ k = c then n a else 0

private theorem weighted_entry {K : Type*} [Field K] (n : Fin 8 → K)
    (hn : ∀ v, n v ≠ 0) (r : Fin 40) (j : Fin 36) :
    weightedConstraintMat n r j =
      (n (unsupportedTriples r).1 * n (unsupportedTriples r).2.1 *
        n (unsupportedTriples r).2.2) * (cubicConstraintMat r j : K) /
          (n (quadraticPairs j).1 * n (quadraticPairs j).2) := by
  dsimp only [weightedConstraintMat, cubicConstraintMat]
  generalize unsupportedTriples r = t
  rcases t with ⟨a, b, c⟩
  generalize quadraticPairs j = v
  rcases v with ⟨i, k⟩
  dsimp only
  by_cases h1 : i = a ∧ k = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp
    field_simp [hn]
  · by_cases h2 : i = a ∧ k = c
    · rcases h2 with ⟨rfl, rfl⟩
      simp
      field_simp [hn]
      simp_all
    · by_cases h3 : i = b ∧ k = c
      · rcases h3 with ⟨rfl, rfl⟩
        simp
        field_simp [hn]
        simp_all
      · simp [h1, h2, h3]
/-- Dividing out the normal weights is the diagonal change of quadratic coordinates. -/
def normalizeQuadratic {K : Type*} [Field K] (n : Fin 8 → K) (q : Fin 36 → K) :
    Fin 36 → K := fun j ↦ q j / (n (quadraticPairs j).1 * n (quadraticPairs j).2)

private theorem weighted_normalization {K : Type*} [Field K] (n : Fin 8 → K)
    (hn : ∀ v, n v ≠ 0) (q : Fin 36 → K)
    (hq : (weightedConstraintMat n).mulVec q = 0) :
    SquareSupportedProduct (normalizeQuadratic n q) := by
  have hs : (weightedConstraintMat n).mulVec q = fun r ↦
      (n (unsupportedTriples r).1 * n (unsupportedTriples r).2.1 *
        n (unsupportedTriples r).2.2) *
        ((cubicConstraintMat.map (Int.castRingHom K)).mulVec
          (normalizeQuadratic n q)) r := by
    funext r
    dsimp only [Matrix.mulVec, dotProduct]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [weighted_entry n hn r j]
    simp only [normalizeQuadratic, Matrix.map_apply]
    change (_ * (cubicConstraintMat r j : K) / _) * q j =
      _ * ((cubicConstraintMat r j : K) * (q j / _))
    ring
  change (cubicConstraintMat.map (Int.castRingHom K)).mulVec
    (normalizeQuadratic n q) = 0
  funext r
  have hr := congrFun (hs.symm.trans hq) r
  exact (mul_eq_zero.mp hr).resolve_left
    (mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _))
/-- Weighted single-face classification. The support hypothesis is on the
actual coefficients of the weighted linear form times the given quadratic. -/
theorem weighted_cubic_decomposition {K : Type*} [Field K] [CharZero K]
    (n : Fin 8 → K) (hn : ∀ v, n v ≠ 0) (q : Fin 36 → K)
    (hq : (weightedConstraintMat n).mulVec q = 0) :
    ∃ c : Fin 3 → K, ∀ (R : Type*) [CommRing R] [Algebra K R] (x : Fin 8 → R),
      (∑ v, algebraMap K R (n v) * x v) * quadraticValue q x =
        ∑ d, algebraMap K R (c d) *
          (squareSum d 0 (fun v ↦ algebraMap K R (n v) * x v) ^ 3 +
            squareSum d 1 (fun v ↦ algebraMap K R (n v) * x v) ^ 3) := by
  obtain ⟨c, hc⟩ := cubic_decomposition (normalizeQuadratic n q)
    (weighted_normalization n hn q hq)
  refine ⟨c, ?_⟩
  intro R _ _ x
  have hv : quadraticValue (normalizeQuadratic n q)
      (fun v ↦ algebraMap K R (n v) * x v) = quadraticValue q x := by
    apply sum_congr rfl
    intro j _
    have hj : normalizeQuadratic n q j * n (quadraticPairs j).1 *
        n (quadraticPairs j).2 = q j := by
      dsimp only [normalizeQuadratic]
      field_simp [hn]
    calc
      _ = algebraMap K R (normalizeQuadratic n q j * n (quadraticPairs j).1 *
          n (quadraticPairs j).2) * x (quadraticPairs j).1 * x (quadraticPairs j).2 := by
        simp only [map_mul]
        ring
      _ = _ := by rw [hj]
  have h := hc R (fun v ↦ algebraMap K R (n v) * x v)
  rw [hv] at h
  exact h

/-- Equality of the four distinct-vertex triple coefficients forces the two
restricted normals on a shared square to be proportional. -/
theorem coupled_proportionality {K : Type*} [Field K] (n m : Fin 4 → K)
    (hn : ∀ i, n i ≠ 0) (hm : ∀ i, m i ≠ 0) (c₁ c₂ : K) (hc₁ : c₁ ≠ 0)
    (h : ∀ i : Fin 4,
      c₁ * (∏ j ∈ univ.erase i, n j) = c₂ * (∏ j ∈ univ.erase i, m j)) :
    ∃ lam : K, lam ≠ 0 ∧ ∀ i, m i = lam * n i := by
  have hnP : c₁ * ∏ j, n j ≠ 0 := mul_ne_zero hc₁ (prod_ne_zero_iff.mpr (by simpa using hn))
  let lam := (c₂ * ∏ j, m j) / (c₁ * ∏ j, n j)
  have hlam (i : Fin 4) : m i = lam * n i := by
    have hi := congrArg (fun z ↦ z * n i * m i) (h i)
    have hpn := prod_erase_mul (univ : Finset (Fin 4)) n (mem_univ i)
    have hpm := prod_erase_mul (univ : Finset (Fin 4)) m (mem_univ i)
    have he : (c₁ * ∏ j, n j) * m i = (c₂ * ∏ j, m j) * n i := by
      calc
        _ = c₁ * ((∏ j ∈ univ.erase i, n j) * n i) * m i := by rw [hpn]
        _ = c₂ * ((∏ j ∈ univ.erase i, m j) * m i) * n i := by linear_combination hi
        _ = _ := by rw [hpm]
    dsimp [lam]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hnP).2
    simpa only [mul_comm] using he
  refine ⟨lam, ?_, hlam⟩
  intro hzero
  have := hlam 0
  rw [hzero, zero_mul] at this
  exact hm 0 this

/-! ## Height-one pole removal -/

section PoleRemoval
variable {R K : Type*} [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The differential obstruction lowers every common pole bound. -/
theorem pole_removal_of_cleared_denominator {m : ℕ} (p : R) (hp : Prime p)
    (hn : ∀ k : ℕ, 0 < k → ¬ p ∣ (k : R))
    (D : Derivation ℤ R R) (DK : Derivation ℤ K K)
    (hD : ∀ r, DK (algebraMap R K r) = algebraMap R K (D r))
    (hdp : ¬ p ∣ D p) (A : Fin m → Fin m → R) (b : Fin m → R)
    (Y : Fin m → K)
    (hY : ∀ i, DK (Y i) = ∑ j, algebraMap R K (A i j) * Y j +
      algebraMap R K (b i)) :
    ∀ k : ℕ, (∃ u : Fin m → R, ∀ i,
      algebraMap R K (u i) = algebraMap R K p ^ k * Y i) →
      ∀ i, ∃ r : R, algebraMap R K r = Y i := by
  intro k
  induction k with
  | zero =>
    rintro ⟨u, hu⟩ i
    exact ⟨u i, by simpa using hu i⟩
  | succ k ih =>
    rintro ⟨u, hu⟩
    have hdiv (i : Fin m) : p ∣ u i := by
      have hd := congrArg DK (hu i)
      rw [hD, Derivation.leibniz, Derivation.leibniz_pow, hD, hY] at hd
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul] at hd
      have hs : algebraMap R K p ^ (k + 1) *
          (∑ j, algebraMap R K (A i j) * Y j) =
          algebraMap R K (∑ j, A i j * u j) := by
        simp only [map_sum, map_mul, mul_sum]
        apply sum_congr rfl
        intro j _
        rw [mul_left_comm, ← hu j]
      have he : (k + 1 : R) * D p * u i =
          p * (D (u i) - ∑ j, A i j * u j - p ^ (k + 1) * b i) := by
        apply IsFractionRing.injective R K
        simp only [map_mul, map_sub, map_pow, map_natCast, map_add, map_one]
        simp only [pow_succ, Nat.cast_add, Nat.cast_one] at hd hs ⊢
        linear_combination (k + 1 : K) * algebraMap R K (D p) * hu i -
          algebraMap R K p * hd - algebraMap R K p * hs
      have h : p ∣ (k + 1 : R) * D p * u i := ⟨_, he⟩
      exact (hp.dvd_mul.mp h).resolve_left
        (fun h ↦ (hp.dvd_mul.mp h).elim
          (fun h ↦ hn (k + 1) (by omega) (by simpa using h)) hdp)
    choose v hv using hdiv
    apply ih
    refine ⟨v, ?_⟩
    intro i
    have h := hu i
    rw [hv i, map_mul, pow_succ'] at h
    have hpK : algebraMap R K p ≠ 0 := by
      simpa using (IsFractionRing.injective R K).ne hp.ne_zero
    apply mul_left_cancel₀ hpK
    simpa only [mul_assoc] using h

end PoleRemoval

private theorem clear_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : R) (hp : Prime p) (y : K) :
    ∃ k : ℕ, ∃ u : R, (algebraMap R K p) ^ k * y = algebraMap R K u := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) y
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) hp.irreducible
  refine ⟨k, a * ↑u⁻¹, ?_⟩
  have hpK : algebraMap R K p ≠ 0 := by
    simpa using (IsFractionRing.injective R K).ne hp.ne_zero
  simp only [map_mul, map_pow, map_units_inv]
  field_simp

private theorem clear_vector {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {m : ℕ} (p : R) (hp : Prime p) (Y : Fin m → K) :
    ∃ k : ℕ, ∃ u : Fin m → R, ∀ i,
      algebraMap R K (u i) = (algebraMap R K p) ^ k * Y i := by
  classical
  choose k u hu using fun i ↦ clear_one p hp (Y i)
  refine ⟨univ.sup k, fun i ↦ p ^ (univ.sup k - k i) * u i, ?_⟩
  intro i
  rw [map_mul, map_pow, ← hu i, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (le_sup (mem_univ i))]

/-- Pole removal in a height-one local ring. Here `R` is the local DVR and
`K` its fraction field. Regular PDE coefficients are represented by elements
of `R`. The derivations agree on `R`; residue characteristic zero is expressed
by `hn`. No valuation, analytic, or global geometric assumptions are used. -/
theorem height_one_pole_removal {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {m : ℕ} (p : R) (hp : Prime p)
    (hn : ∀ k : ℕ, 0 < k → ¬ p ∣ (k : R))
    (D : Derivation ℤ R R) (DK : Derivation ℤ K K)
    (hD : ∀ r, DK (algebraMap R K r) = algebraMap R K (D r))
    (hdp : ¬ p ∣ D p) (A : Fin m → Fin m → R) (b : Fin m → R)
    (Y : Fin m → K)
    (hY : ∀ i, DK (Y i) = ∑ j, algebraMap R K (A i j) * Y j +
      algebraMap R K (b i)) :
    ∀ i, ∃ r : R, algebraMap R K r = Y i := by
  obtain ⟨k, u, hu⟩ := clear_vector p hp Y
  exact pole_removal_of_cleared_denominator p hp hn D DK hD hdp A b Y hY k ⟨u, hu⟩

/-- In a DVR containing the rationals, the residue-characteristic hypothesis
is automatic. This covers the formal and analytic local rings in the report. -/
theorem height_one_pole_removal_rat {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {m : ℕ} (p : R) (hp : Prime p)
    (D : Derivation ℤ R R) (DK : Derivation ℤ K K)
    (hD : ∀ r, DK (algebraMap R K r) = algebraMap R K (D r))
    (hdp : ¬ p ∣ D p) (A : Fin m → Fin m → R) (b : Fin m → R)
    (Y : Fin m → K)
    (hY : ∀ i, DK (Y i) = ∑ j, algebraMap R K (A i j) * Y j +
      algebraMap R K (b i)) :
    ∀ i, ∃ r : R, algebraMap R K r = Y i := by
  apply height_one_pole_removal p hp ?_ D DK hD hdp A b Y hY
  intro k hk hd
  have hu : IsUnit (k : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk.ne')
  have huR : IsUnit (k : R) := by
    simpa only [map_natCast] using hu.map (algebraMap ℚ R)
  exact hp.not_isUnit (isUnit_of_dvd_unit hd huR)

end IntegrableSystems.Variational.VBKP.ConjH.CoupledCubicMinor
