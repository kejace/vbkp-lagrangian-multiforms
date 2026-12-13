module

public import IntegrableSystems.Variational.VBKP.LinearCensusFormula
public import IntegrableSystems.Variational.VBKP.O2CensusGluing
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The linear census: the actual eighty skew equations

This module concerns the finite pair-value system (G) in the referee report,
not an identification with a quotient of arbitrary formal densities. Directions
are numbered `0,1,2,3`. A column `(k,j,s)` means the coefficient `h_{lk}(s)`
where `l = other k j`. Its character is the product of the two signs outside
`{l,k}`. Rows are precisely the eighty unordered vertex pairs of distance one
or two. All matrix entries are polynomials in the three rule parameters.

The proof uses the referee's equations (D), obtained by adding and subtracting
the two double-flip rows. Their six coefficients in each mode are determined
by one scalar. The singleton rows impose the two additional middle-mode tests.
The final dimension statement concerns this explicitly defined matrix kernel.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalCensusLinear

open Matrix

/-- A missing character direction, one of the other three faces, and a side. -/
abbrev Col := Fin 4 × Fin 3 × Fin 2

/-- The three directions other than `k`, in increasing order. -/
def other : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]

/-- Binary coordinates of a vertex, with direction zero the least significant bit. -/
def bit : Fin 16 → Fin 4 → ℕ :=
  ![![0, 0, 0, 0],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![1, 1, 0, 0],
    ![0, 0, 1, 0],
    ![1, 0, 1, 0],
    ![0, 1, 1, 0],
    ![1, 1, 1, 0],
    ![0, 0, 0, 1],
    ![1, 0, 0, 1],
    ![0, 1, 0, 1],
    ![1, 1, 0, 1],
    ![0, 0, 1, 1],
    ![1, 0, 1, 1],
    ![0, 1, 1, 1],
    ![1, 1, 1, 1]]

/-- The eighty unordered pairs at Hamming distance one or two. -/
def rowPair : Fin 80 → Fin 16 × Fin 16 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (0, 8), (0, 9), (0, 10), (0, 12), (1, 2), (1, 3),
    (1, 4), (1, 5), (1, 7), (1, 8), (1, 9), (1, 11),
    (1, 13), (2, 3), (2, 4), (2, 6), (2, 7), (2, 8),
    (2, 10), (2, 11), (2, 14), (3, 5), (3, 6), (3, 7),
    (3, 9), (3, 10), (3, 11), (3, 15), (4, 5), (4, 6),
    (4, 7), (4, 8), (4, 12), (4, 13), (4, 14), (5, 6),
    (5, 7), (5, 9), (5, 12), (5, 13), (5, 15), (6, 7),
    (6, 10), (6, 12), (6, 14), (6, 15), (7, 11), (7, 13),
    (7, 14), (7, 15), (8, 9), (8, 10), (8, 11), (8, 12),
    (8, 13), (8, 14), (9, 10), (9, 11), (9, 12), (9, 13),
    (9, 15), (10, 11), (10, 12), (10, 14), (10, 15), (11, 13),
    (11, 14), (11, 15), (12, 13), (12, 14), (12, 15), (13, 14),
    (13, 15), (14, 15)]

/-- A total lookup; only eligible pairs use its values. -/
def rowLookup : Fin 16 → Fin 16 → Fin 80 :=
  ![![0, 0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 0, 9, 0, 0, 0],
    ![0, 0, 10, 11, 12, 13, 0, 14, 15, 16, 0, 17, 0, 18, 0, 0],
    ![0, 0, 0, 19, 20, 0, 21, 22, 23, 0, 24, 25, 0, 0, 26, 0],
    ![0, 0, 0, 0, 0, 27, 28, 29, 0, 30, 31, 32, 0, 0, 0, 33],
    ![0, 0, 0, 0, 0, 34, 35, 36, 37, 0, 0, 0, 38, 39, 40, 0],
    ![0, 0, 0, 0, 0, 0, 41, 42, 0, 43, 0, 0, 44, 45, 0, 46],
    ![0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 48, 0, 49, 0, 50, 51],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 0, 53, 54, 55],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 57, 58, 59, 60, 61, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 63, 64, 65, 0, 66],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 68, 0, 69, 70],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 71, 72, 73],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 75, 76],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 77, 78],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The unordered pairs specified by (G). -/
def Eligible (v w : Fin 16) : Prop :=
  v < w ∧ (List.finRange 4).countP (fun i ↦ bit v i != bit w i) ∈ [1, 2]

/-- These rows enumerate each required unordered pair exactly once. The
inverse lookup avoids a quadratic search inside the finite kernel check. -/
theorem rowPair_complete : Function.Injective rowPair ∧
    ∀ v w : Fin 16, Eligible v w ↔ ∃ e, rowPair e = (v, w) := by
  have hi : Function.LeftInverse (fun p ↦ rowLookup p.1 p.2) rowPair := by
    decide +kernel
  have hc : ∀ v w : Fin 16, Eligible v w ↔ rowPair (rowLookup v w) = (v, w) := by
    unfold Eligible
    decide +kernel
  have hr : ∀ e, Eligible (rowPair e).1 (rowPair e).2 := by
    unfold Eligible
    decide +kernel
  refine ⟨hi.injective, fun v w ↦ ⟨fun h ↦ ⟨_, (hc v w).mp h⟩, ?_⟩⟩
  rintro ⟨e, he⟩
  simpa only [he] using hr e

variable {K : Type*} [Field K]

/-- Positional coefficient of direction `i` on the face omitting `l`.
The diagonal is unused. -/
def a (p q r : K) : Fin 4 → Fin 4 → K :=
  ![![0, p, q, r], ![p, 0, q, r], ![p, q, 0, r], ![p, q, r, 0]]

/-- The sign `(-1)^v_i`. -/
def z (v : Fin 16) (i : Fin 4) : K := (-1) ^ bit v i

/-- Face normal coefficient at a cube vertex. -/
def normal (p q r : K) (l : Fin 4) (v : Fin 16) : K :=
  ![p ^ bit v 1 * q ^ bit v 2 * r ^ bit v 3,
    p ^ bit v 0 * q ^ bit v 2 * r ^ bit v 3,
    p ^ bit v 0 * q ^ bit v 1 * r ^ bit v 3,
    p ^ bit v 0 * q ^ bit v 1 * r ^ bit v 2] l

/-- The even two-bit character outside distinct directions `l,k`.
The diagonal value is one and is unused in the matrix. -/
def character (l k : Fin 4) (v : Fin 16) : K :=
  ![![1, z v 2 * z v 3, z v 1 * z v 3, z v 1 * z v 2],
    ![z v 2 * z v 3, 1, z v 0 * z v 3, z v 0 * z v 2],
    ![z v 1 * z v 3, z v 0 * z v 3, 1, z v 0 * z v 1],
    ![z v 1 * z v 2, z v 0 * z v 2, z v 0 * z v 1, 1]] l k

/-- The explicit polynomial `80 × 24` matrix (G). The boundary convention here
is `(-1)^l z_l`, as in the referee's formula; a global sign has no effect. -/
def Z (p q r : K) : Matrix (Fin 80) Col K := fun e c ↦
  let v := (rowPair e).1
  let w := (rowPair e).2
  let l := other c.1 c.2.1
  if bit v l = bit w l ∧ bit v l = c.2.2.val then
    (-1) ^ l.val * z v l * normal p q r l v * normal p q r l w *
      (character l c.1 v - character l c.1 w)
  else 0

/-- The row functional, with no quotient or geometric assumptions. -/
def glue (p q r : K) (h : Col → K) (e : Fin 80) : K :=
  ∑ c, Z p q r e c * h c

/-- The coefficient space in the statement is exactly this matrix kernel. -/
def censusKernel (p q r : K) : Submodule K (Col → K) :=
  LinearMap.ker (Z p q r).mulVecLin

/-- Membership is the conjunction of the eighty explicit equations (G). -/
theorem mem_censusKernel (p q r : K) (h : Col → K) :
    h ∈ censusKernel p q r ↔ ∀ e, glue p q r h e = 0 := by
  simp only [censusKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct, glue]

/-- The invertible coefficient normalization `H_l(s)=(-1)^l a_lk h_lk(s)`. -/
def normalize (p q r : K) (h : Col → K) (k : Fin 4) (j : Fin 3) (s : Fin 2) : K :=
  (-1) ^ (other k j).val * a p q r (other k j) k * h (k, j, s)

/-- Two remaining local indices, after removing one of three indices. -/
def rest : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

/-- The two side bits in a double-flip equation. -/
def side : Fin 4 → Fin 2 → Fin 2 := ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]

/-- Equation (D), with `i` indexing the flipped direction other than `k` and
`b` indexing the two fixed side bits. It is linear in the normalized coefficients. -/
def D (p q r : K) (H : Fin 4 → Fin 3 → Fin 2 → K)
    (k : Fin 4) (i : Fin 3) (b : Fin 4) : K :=
  let j := rest i 0
  let l := rest i 1
  a p q r (other k l) (other k i) *
      a p q r (other k l) (other k j) ^ (2 * (side b 0).val) * H k l (side b 1) +
    a p q r (other k j) (other k i) *
      a p q r (other k j) (other k l) ^ (2 * (side b 1).val) * H k j (side b 0)

/-- Double-flip row with both flipped bits initially zero. -/
def plusRow : Fin 4 → Fin 3 → Fin 4 → Fin 80 :=
  ![![![2, 36, 58, 76], ![4, 22, 60, 70], ![7, 25, 39, 51]],
    ![![2, 36, 58, 76], ![5, 14, 61, 66], ![8, 17, 40, 46]],
    ![![4, 22, 60, 70], ![5, 14, 61, 66], ![9, 18, 26, 33]],
    ![![7, 25, 39, 51], ![8, 17, 40, 46], ![9, 18, 26, 33]]]

/-- Companion double-flip row, with bit `k` initially one, in increasing vertex order. -/
def minusRow : Fin 4 → Fin 3 → Fin 4 → Fin 80 :=
  ![![![10, 41, 62, 77], ![12, 28, 64, 72], ![15, 31, 44, 54]],
    ![![10, 41, 62, 77], ![20, 27, 68, 71], ![23, 30, 49, 53]],
    ![![12, 28, 64, 72], ![20, 27, 68, 71], ![37, 43, 48, 52]],
    ![![15, 31, 44, 54], ![23, 30, 49, 53], ![37, 43, 48, 52]]]

set_option maxHeartbeats 4000000 in
/-- Adding the two double-flip rows separates their two character modes.
This is a polynomial identity, including at degenerate parameter values. -/
theorem double_row_identity (p q r : K) (h : Col → K)
    (k : Fin 4) (i : Fin 3) (b : Fin 4) :
    4 * D p q r (normalize p q r h) k i b =
      (-1 : K) ^ ((side b 0).val + (side b 1).val) *
        (glue p q r h (plusRow k i b) +
          (if other k i < k then -1 else 1) * glue p q r h (minusRow k i b)) := by
  fin_cases k <;> fin_cases i <;> fin_cases b <;>
    simp only [glue, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;>
    dsimp [D, normalize, plusRow, minusRow, Z, rowPair, other, rest, side,
      a, z, normal, character, bit] <;> norm_num <;> ring

/-- Every gluing solution satisfies all forty-eight equations (D). -/
theorem D_of_glue [CharZero K] (p q r : K) (h : Col → K)
    (hh : h ∈ censusKernel p q r) :
    ∀ k i b, D p q r (normalize p q r h) k i b = 0 := by
  intro k i b
  have he := double_row_identity p q r h k i b
  simp only [(mem_censusKernel p q r h).mp hh _, zero_add, mul_zero] at he
  have h4 : (4 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp (by simpa using he)).resolve_left h4

/-- The alternating signs in a mode's three-face solution. -/
def modeSign : Fin 3 → K := ![1, -1, 1]

/-- Side-one scaling forced by (D), in increasing face order. -/
def scale (p q r : K) : Fin 4 → Fin 3 → K :=
  ![![q, r, r], ![p, r, r], ![p, q, r], ![p, q, q]]

/-- The cancellation factor forced by the zero-side equations (D). -/
def cancellation (p q r : K) : Fin 4 → K := ![q + r, q + r, p + q, p + q]

/-- All six normalized coefficients reconstructed from each mode's one scalar. -/
def shape (p q r : K) (t : Fin 4 → K) (k : Fin 4) (j : Fin 3) (s : Fin 2) : K :=
  modeSign j * scale p q r k j ^ (2 * s.val) * t k

private theorem six_equations (A B U V u v w : K) (hA : A ≠ 0) (hB : B ≠ 0)
    (H : Fin 3 → Fin 2 → K)
    (e0 : A * (H 2 0 + H 1 0) = 0) (e2 : B * (H 1 0 + H 0 0) = 0)
    (e1 : U * H 2 0 + V * H 0 0 = 0)
    (s0 : B * (u ^ 2 * H 1 0 + H 0 1) = 0)
    (s1 : A * (v ^ 2 * H 2 0 + H 1 1) = 0)
    (s2 : A * (H 2 1 + w ^ 2 * H 1 0) = 0) :
    (H 0 0 = H 2 0 ∧ H 1 0 = -H 2 0 ∧
      H 0 1 = u ^ 2 * H 2 0 ∧ H 1 1 = -v ^ 2 * H 2 0 ∧
      H 2 1 = w ^ 2 * H 2 0) ∧ (U + V) * H 2 0 = 0 := by
  have e0' := (mul_eq_zero.mp e0).resolve_left hA
  have e2' := (mul_eq_zero.mp e2).resolve_left hB
  have s0' := (mul_eq_zero.mp s0).resolve_left hB
  have s1' := (mul_eq_zero.mp s1).resolve_left hA
  have s2' := (mul_eq_zero.mp s2).resolve_left hA
  have h10 : H 1 0 = -H 2 0 := by linear_combination e0'
  have h00 : H 0 0 = H 2 0 := by linear_combination e2' - e0'
  refine ⟨⟨h00, h10, ?_, ?_, ?_⟩, ?_⟩
  · linear_combination s0' - u ^ 2 * e0'
  · linear_combination s1'
  · linear_combination s2' - w ^ 2 * e0'
  · linear_combination e1 - V * h00

/-- For nonzero rule parameters, (D) permits at most one scalar per mode.
It determines every coefficient, including both sides, and forces the indicated
cancellation factor to annihilate that scalar. This is an upper-bound statement;
the singleton equations are imposed separately below. -/
theorem D_solution (p q r : K) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (H : Fin 4 → Fin 3 → Fin 2 → K) (hD : ∀ k i b, D p q r H k i b = 0) :
    (∀ k j s, H k j s = shape p q r (fun k ↦ H k 2 0) k j s) ∧
      ∀ k, cancellation p q r k * H k 2 0 = 0 := by
  have mode (k : Fin 4) :
      (∀ j s, H k j s = shape p q r (fun k ↦ H k 2 0) k j s) ∧
        cancellation p q r k * H k 2 0 = 0 := by
    have e0 := hD k 0 0
    have e2 := hD k 2 0
    have e1 := hD k 1 0
    have s0 := hD k 2 1
    have s1 := hD k 0 1
    have s2 := hD k 0 2
    fin_cases k
    · simp [D, a, other, rest, side] at e0 e2 e1 s0 s1 s2
      have hs := six_equations q r r q q r r hq hr (H 0)
        (by linear_combination e0) (by linear_combination e2) e1
        (by linear_combination s0) (by linear_combination s1)
        (by linear_combination s2)
      refine ⟨?_, ?_⟩
      · intro j s
        fin_cases j <;> fin_cases s <;>
          simp [shape, modeSign, scale, hs.1.1, hs.1.2.1, hs.1.2.2.1,
            hs.1.2.2.2.1, hs.1.2.2.2.2]
      · simpa [cancellation, add_comm] using hs.2
    · simp [D, a, other, rest, side] at e0 e2 e1 s0 s1 s2
      have hs := six_equations p r r q p r r hp hr (H 1)
        (by linear_combination e0) (by linear_combination e2) e1
        (by linear_combination s0) (by linear_combination s1)
        (by linear_combination s2)
      refine ⟨?_, ?_⟩
      · intro j s
        fin_cases j <;> fin_cases s <;>
          simp [shape, modeSign, scale, hs.1.1, hs.1.2.1, hs.1.2.2.1,
            hs.1.2.2.2.1, hs.1.2.2.2.2]
      · simpa [cancellation, add_comm] using hs.2
    · simp [D, a, other, rest, side] at e0 e2 e1 s0 s1 s2
      have hs := six_equations p r q p p q r hp hr (H 2)
        (by linear_combination e0) (by linear_combination e2) e1
        (by linear_combination s0) (by linear_combination s1)
        (by linear_combination s2)
      refine ⟨?_, ?_⟩
      · intro j s
        fin_cases j <;> fin_cases s <;>
          simp [shape, modeSign, scale, hs.1.1, hs.1.2.1, hs.1.2.2.1,
            hs.1.2.2.2.1, hs.1.2.2.2.2]
      · simpa [cancellation, add_comm] using hs.2
    · simp [D, a, other, rest, side] at e0 e2 e1 s0 s1 s2
      have hs := six_equations p q q p p q q hp hq (H 3)
        (by linear_combination e0) (by linear_combination e2) e1
        (by linear_combination s0) (by linear_combination s1)
        (by linear_combination s2)
      refine ⟨?_, ?_⟩
      · intro j s
        fin_cases j <;> fin_cases s <;>
          simp [shape, modeSign, scale, hs.1.1, hs.1.2.1, hs.1.2.2.1,
            hs.1.2.2.2.1, hs.1.2.2.2.2]
      · simpa [cancellation, add_comm] using hs.2
  exact ⟨fun k ↦ (mode k).1, fun k ↦ (mode k).2⟩

/-- Cofactor `p*q*r/a_lk`, expressed polynomially rather than using division. -/
def cofactor (p q r : K) : Fin 4 → Fin 4 → K :=
  ![![0, q * r, p * r, p * q], ![q * r, 0, p * r, p * q],
    ![q * r, p * r, 0, p * q], ![q * r, p * r, p * q, 0]]

/-- Polynomial parametrization of the four candidate modes. Its normalization
is `p*q*r` times `shape`; the nonzero product makes this harmless. -/
def encode (p q r : K) : (Fin 4 → K) →ₗ[K] (Col → K) where
  toFun t c := (-1) ^ (other c.1 c.2.1).val * modeSign c.2.1 *
    cofactor p q r (other c.1 c.2.1) c.1 *
      scale p q r c.1 c.2.1 ^ (2 * c.2.2.val) * t c.1
  map_add' t u := by ext c; dsimp; ring
  map_smul' c t := by ext i; dsimp; ring

/-- Extract the scalar in each mode, with the inverse common scaling. -/
def decode (p q r : K) : (Col → K) →ₗ[K] (Fin 4 → K) where
  toFun h k := normalize p q r h k 2 0 / (p * q * r)
  map_add' h g := by ext k; simp [normalize, mul_add, add_div]
  map_smul' c h := by ext k; simp [normalize]; ring

/-- Normalizing the polynomial parametrization introduces only a common factor. -/
theorem normalize_encode (p q r : K) (t : Fin 4 → K)
    (k : Fin 4) (j : Fin 3) (s : Fin 2) :
    normalize p q r (encode p q r t) k j s = p * q * r * shape p q r t k j s := by
  fin_cases k <;> fin_cases j <;> fin_cases s <;>
    dsimp [normalize, encode, shape, modeSign, scale, cofactor, other, a] <;>
    norm_num <;> ring

/-- The scalar extraction is a left inverse at every nondegenerate triple. -/
theorem decode_encode (p q r : K) (hpqr : p * q * r ≠ 0) (t : Fin 4 → K) :
    decode p q r (encode p q r t) = t := by
  ext k
  change normalize p q r (encode p q r t) k 2 0 / (p * q * r) = t k
  rw [normalize_encode]
  simp [shape, modeSign, hpqr]

/-- Nonzero slopes make the change to normalized coefficients injective. -/
theorem normalize_injective (p q r : K) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h g : Col → K) (he : ∀ k j s,
      normalize p q r h k j s = normalize p q r g k j s) : h = g := by
  funext c
  obtain ⟨k, j, s⟩ := c
  have hn : (-1 : K) ^ (other k j).val * a p q r (other k j) k ≠ 0 := by
    fin_cases k <;> fin_cases j <;> simp [a, other, hp, hq, hr]
  exact mul_left_cancel₀ hn (he k j s)

/-- At nonzero `p*q*r` in characteristic zero, the four extracted scalars
reconstruct every gluing solution. The proof uses the double-flip consequences
of the stated matrix-kernel hypothesis. -/
theorem encode_decode [CharZero K] (p q r : K) (hpqr : p * q * r ≠ 0)
    (h : Col → K) (hh : h ∈ censusKernel p q r) :
    encode p q r (decode p q r h) = h := by
  have hp := LinearCensusFormula.left_ne_zero_of_triple hpqr
  have hq := LinearCensusFormula.mid_ne_zero_of_triple hpqr
  have hr := LinearCensusFormula.right_ne_zero_of_triple hpqr
  obtain ⟨hs, _⟩ := D_solution p q r hp hq hr _ (D_of_glue p q r h hh)
  apply normalize_injective p q r hp hq hr
  intro k j s
  rw [normalize_encode, hs k j s]
  dsimp [shape, decode]
  field_simp [hpqr]

/-- Exactly the four survival conditions in the referee's mode table. -/
def Survives (p q r : K) : Fin 4 → Prop :=
  ![q + r = 0, q + r = 0 ∧ p = q, p + q = 0 ∧ q = r, p + q = 0]

/-- The singleton row `(0,1)` isolates the third mode's additional condition. -/
theorem singleton_first (p q r : K) (t : Fin 4 → K) :
    glue p q r (encode p q r t) 0 = 2 * p ^ 2 * (q - r) * t 2 := by
  simp only [glue, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  dsimp [Z, encode, rowPair, other, z, normal, character, bit, modeSign, scale, cofactor]
  norm_num
  ring

/-- The singleton row `(0,8)` isolates the second mode's additional condition. -/
theorem singleton_last (p q r : K) (t : Fin 4 → K) :
    glue p q r (encode p q r t) 6 = -2 * r ^ 2 * (p - q) * t 1 := by
  simp only [glue, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  dsimp [Z, encode, rowPair, other, z, normal, character, bit, modeSign, scale, cofactor]
  norm_num
  ring

/-- A gluing solution has zero scalar in every mode that fails its stated
survival condition. Both cancellation and singleton constraints are used. -/
theorem decode_supported [CharZero K] (p q r : K) (hpqr : p * q * r ≠ 0)
    (h : Col → K) (hh : h ∈ censusKernel p q r) :
    ∀ k, ¬Survives p q r k → decode p q r h k = 0 := by
  have hp := LinearCensusFormula.left_ne_zero_of_triple hpqr
  have hq := LinearCensusFormula.mid_ne_zero_of_triple hpqr
  have hr := LinearCensusFormula.right_ne_zero_of_triple hpqr
  have hd := (D_solution p q r hp hq hr _ (D_of_glue p q r h hh)).2
  have hc (k) : cancellation p q r k * decode p q r h k = 0 := by
    change cancellation p q r k * (normalize p q r h k 2 0 / (p * q * r)) = 0
    rw [← mul_div_assoc, hd k, zero_div]
  have hf := (mem_censusKernel p q r h).mp hh 0
  have hl := (mem_censusKernel p q r h).mp hh 6
  rw [← encode_decode p q r hpqr h hh, singleton_first] at hf
  rw [← encode_decode p q r hpqr h hh, singleton_last] at hl
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hx : (q - r) * decode p q r h 2 = 0 := by
    apply (mul_eq_zero.mp (show (2 * p ^ 2) *
      ((q - r) * decode p q r h 2) = 0 by linear_combination hf)).resolve_left
      (mul_ne_zero h2 (pow_ne_zero _ hp))
  have hy : (p - q) * decode p q r h 1 = 0 := by
    apply (mul_eq_zero.mp (show (-2 * r ^ 2) *
      ((p - q) * decode p q r h 1) = 0 by linear_combination hl)).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero _ hr))
  intro k hk
  by_contra ht
  have hhcan := (mul_eq_zero.mp (hc k)).resolve_right ht
  apply hk
  fin_cases k
  · exact hhcan
  · exact ⟨hhcan, sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right ht)⟩
  · exact ⟨hhcan, sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right ht)⟩
  · exact hhcan

/-- Expanding a single input mode leaves only its six face-side columns. -/
theorem glue_single (p q r : K) (k : Fin 4) (e : Fin 80) :
    glue p q r (encode p q r (Pi.single k 1)) e =
      ∑ j : Fin 3, ∑ s : Fin 2,
        Z p q r e (k, j, s) * ((-1) ^ (other k j).val * modeSign j *
          cofactor p q r (other k j) k * scale p q r k j ^ (2 * s.val)) := by
  classical
  simp [glue, encode, Fintype.sum_prod_type, Pi.single_apply, mul_ite]

set_option maxHeartbeats 4000000 in
private theorem mode_0_mem (p q r : K) (hs : Survives p q r 0) :
    encode p q r (Pi.single 0 1) ∈ censusKernel p q r := by
  change q + r = 0 at hs
  have he : r = -q := eq_neg_of_add_eq_zero_right hs
  subst r
  apply (mem_censusKernel _ _ _ _).mpr
  intro e
  rw [glue_single]
  fin_cases e <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;>
    dsimp [Z, rowPair, other, z, normal, character, bit, modeSign, scale, cofactor] <;>
    norm_num <;> ring

set_option maxHeartbeats 4000000 in
private theorem mode_1_mem (p q r : K) (hs : Survives p q r 1) :
    encode p q r (Pi.single 1 1) ∈ censusKernel p q r := by
  change q + r = 0 ∧ p = q at hs
  obtain ⟨hc, hpq⟩ := hs
  subst p
  have he : r = -q := eq_neg_of_add_eq_zero_right hc
  subst r
  apply (mem_censusKernel _ _ _ _).mpr
  intro e
  rw [glue_single]
  fin_cases e <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;>
    dsimp [Z, rowPair, other, z, normal, character, bit, modeSign, scale, cofactor] <;>
    norm_num <;> ring

set_option maxHeartbeats 4000000 in
private theorem mode_2_mem (p q r : K) (hs : Survives p q r 2) :
    encode p q r (Pi.single 2 1) ∈ censusKernel p q r := by
  change p + q = 0 ∧ q = r at hs
  obtain ⟨hc, hqr⟩ := hs
  subst q
  have he : p = -r := eq_neg_of_add_eq_zero_left hc
  subst p
  apply (mem_censusKernel _ _ _ _).mpr
  intro e
  rw [glue_single]
  fin_cases e <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;>
    dsimp [Z, rowPair, other, z, normal, character, bit, modeSign, scale, cofactor] <;>
    norm_num <;> ring

set_option maxHeartbeats 4000000 in
private theorem mode_3_mem (p q r : K) (hs : Survives p q r 3) :
    encode p q r (Pi.single 3 1) ∈ censusKernel p q r := by
  change p + q = 0 at hs
  have he : p = -q := eq_neg_of_add_eq_zero_left hs
  subst p
  apply (mem_censusKernel _ _ _ _).mpr
  intro e
  rw [glue_single]
  fin_cases e <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;>
    dsimp [Z, rowPair, other, z, normal, character, bit, modeSign, scale, cofactor] <;>
    norm_num <;> ring

/-- Every surviving mode is actually in the full eighty-row kernel. Thus the
mode tests are sufficient, including all singleton rows and both face sides. -/
theorem mode_mem (p q r : K) (k : Fin 4) (hs : Survives p q r k) :
    encode p q r (Pi.single k 1) ∈ censusKernel p q r := by
  fin_cases k
  · exact mode_0_mem p q r hs
  · exact mode_1_mem p q r hs
  · exact mode_2_mem p q r hs
  · exact mode_3_mem p q r hs

/-- Any scalar vector supported on the surviving modes gives a gluing solution. -/
theorem encode_mem (p q r : K) (t : Fin 4 → K)
    (ht : ∀ k, ¬Survives p q r k → t k = 0) :
    encode p q r t ∈ censusKernel p q r := by
  classical
  have he : encode p q r t = ∑ k, t k • encode p q r (Pi.single k 1) := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext k
    simp [Pi.single_apply, Finset.sum_apply, mul_ite]
  rw [he]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : Survives p q r k
  · exact Submodule.smul_mem _ _ (mode_mem p q r k hk)
  · simp [ht k hk]

/-- Complete parametrization of the kernel: each mode has one scalar and survives
exactly under its displayed condition. This is stronger than a dimension bound. -/
theorem mem_kernel_iff [CharZero K] (p q r : K) (hpqr : p * q * r ≠ 0)
    (h : Col → K) : h ∈ censusKernel p q r ↔
      ∃ t : Fin 4 → K, (∀ k, ¬Survives p q r k → t k = 0) ∧ encode p q r t = h := by
  constructor
  · intro hh
    exact ⟨decode p q r h, decode_supported p q r hpqr h hh,
      encode_decode p q r hpqr h hh⟩
  · rintro ⟨t, ht, rfl⟩
    exact encode_mem p q r t ht

/-- Extend the scalar function on surviving modes by zero on the other modes. -/
def includeParams (p q r : K) :
    ({k : Fin 4 // Survives p q r k} → K) →ₗ[K] (Fin 4 → K) := by
  classical
  exact
    { toFun := fun f k ↦ if hk : Survives p q r k then f ⟨k, hk⟩ else 0
      map_add' := by intros; ext k; dsimp; split_ifs <;> simp
      map_smul' := by intros; ext k; dsimp; split_ifs <;> simp }

/-- The surviving scalar functions map linearly into the actual matrix kernel. -/
def parameterMap (p q r : K) :
    ({k : Fin 4 // Survives p q r k} → K) →ₗ[K] censusKernel p q r :=
  ((encode p q r).comp (includeParams p q r)).codRestrict _ (by
    intro f
    apply encode_mem
    intro k hk
    classical
    simp [includeParams, hk])

/-- No surviving scalar is lost under the parametrization at nonzero `p*q*r`. -/
theorem parameterMap_injective (p q r : K) (hpqr : p * q * r ≠ 0) :
    Function.Injective (parameterMap p q r) := by
  intro f g he
  have he' := congrArg (fun h : censusKernel p q r ↦ decode p q r h.val) he
  change decode p q r (encode p q r (includeParams p q r f)) =
    decode p q r (encode p q r (includeParams p q r g)) at he'
  rw [decode_encode p q r hpqr, decode_encode p q r hpqr] at he'
  funext k
  have h := congrFun he' k.val
  classical
  simpa [includeParams, k.property] using h

/-- Every matrix-kernel vector is realized by its surviving scalar function. -/
theorem parameterMap_surjective [CharZero K] (p q r : K) (hpqr : p * q * r ≠ 0) :
    Function.Surjective (parameterMap p q r) := by
  intro h
  refine ⟨fun k ↦ decode p q r h.val k.val, ?_⟩
  apply Subtype.ext
  change encode p q r (includeParams p q r (fun k ↦ decode p q r h.val k.val)) = h.val
  calc
    _ = encode p q r (decode p q r h.val) := by
      congr 1
      funext k
      classical
      by_cases hk : Survives p q r k
      · simp [includeParams, hk]
      · simp [includeParams, hk, decode_supported p q r hpqr h.val h.property k hk]
    _ = h.val := encode_decode p q r hpqr h.val h.property

/-- An explicit linear equivalence identifies the kernel with one copy of `K`
for each surviving mode. It needs characteristic zero and nonzero `p*q*r`. -/
def parameterEquiv [CharZero K] (p q r : K) (hpqr : p * q * r ≠ 0) :
    ({k : Fin 4 // Survives p q r k} → K) ≃ₗ[K] censusKernel p q r :=
  LinearEquiv.ofBijective (parameterMap p q r)
    ⟨parameterMap_injective p q r hpqr, parameterMap_surjective p q r hpqr⟩

/-- The middle modes are disjoint and their union is the third census indicator.
Nonzero `q` and characteristic zero are essential for disjointness. -/
theorem middle_indicators [CharZero K] [DecidableEq K] (p q r : K) (hq : q ≠ 0) :
    (if q + r = 0 ∧ p = q then 1 else 0 : ℕ) +
      (if p + q = 0 ∧ q = r then 1 else 0) =
        if p + r = 0 ∧ (p = q ∨ q = r) then 1 else 0 := by
  have hu : (p + r = 0 ∧ (p = q ∨ q = r)) ↔
      (q + r = 0 ∧ p = q) ∨ (p + q = 0 ∧ q = r) := by
    constructor
    · rintro ⟨e, f | f⟩
      · exact Or.inl ⟨by linear_combination e - f, f⟩
      · exact Or.inr ⟨by linear_combination e + f, f⟩
    · rintro (⟨e, f⟩ | ⟨e, f⟩)
      · exact ⟨by linear_combination e + f, Or.inl f⟩
      · exact ⟨by linear_combination e - f, Or.inr f⟩
  have hd : ¬((q + r = 0 ∧ p = q) ∧ (p + q = 0 ∧ q = r)) := by
    rintro ⟨h, h'⟩
    exact LinearCensusFormula.not_add_eq_zero_of_eq hq (by norm_num) h.1 h'.2
  by_cases h₁ : q + r = 0 ∧ p = q
  · have hn : ¬(p + q = 0 ∧ q = r) := fun h₂ ↦ hd ⟨h₁, h₂⟩
    have hc := hu.mpr (Or.inl h₁)
    rw [ite_eq_left h₁, ite_eq_right hn, ite_eq_left hc]
  · by_cases h₂ : p + q = 0 ∧ q = r
    · have hc := hu.mpr (Or.inr h₂)
      rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_left hc]
    · have hc : ¬(p + r = 0 ∧ (p = q ∨ q = r)) :=
        fun h ↦ (hu.mp h).elim h₁ h₂
      rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right hc]

/-- **Linear census dimension theorem.** Over a characteristic-zero field, for
`p*q*r ≠ 0`, the kernel of the explicitly defined polynomial `80 × 24` skew
gluing matrix (G) has dimension exactly the indicator `N(p,q,r)`. This theorem
counts pair-value coefficient vectors; it does not assert the analytic or
formal-density quotient identification. -/
theorem linear_census_finrank [CharZero K] [DecidableEq K]
    (p q r : K) (hpqr : p * q * r ≠ 0) :
    Module.finrank K (LinearMap.ker (Z p q r).mulVecLin) =
      LinearCensusFormula.linearCensusCount p q r := by
  let : DecidablePred (Survives p q r) :=
    Fin.cases (inferInstanceAs (Decidable (q + r = 0)))
      (Fin.cases (inferInstanceAs (Decidable (q + r = 0 ∧ p = q)))
        (Fin.cases (inferInstanceAs (Decidable (p + q = 0 ∧ q = r)))
          (Fin.cases (inferInstanceAs (Decidable (p + q = 0))) (fun i ↦ Fin.elim0 i))))
  change Module.finrank K (censusKernel p q r) = _
  rw [← (parameterEquiv p q r hpqr).finrank_eq, Module.finrank_pi,
    Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Survives, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  change (if q + r = 0 then 1 else 0 : ℕ) +
    ((if q + r = 0 ∧ p = q then 1 else 0) +
      ((if p + q = 0 ∧ q = r then 1 else 0) + (if p + q = 0 then 1 else 0))) = _
  have hm := middle_indicators p q r (LinearCensusFormula.mid_ne_zero_of_triple hpqr)
  unfold LinearCensusFormula.linearCensusCount
  omega

/-- Every encoded unit-mode vector is nonzero when `p*q*r` is nonzero. -/
theorem mode_ne_zero (p q r : K) (hpqr : p * q * r ≠ 0) (k : Fin 4) :
    encode p q r (Pi.single k 1) ≠ 0 := by
  intro he
  have hh := congrArg (decode p q r) he
  rw [decode_encode p q r hpqr, map_zero] at hh
  have := congrFun hh k
  simp at this

/-- Antipodal slot in the O2 ordering used by the explicit multipliers. -/
def antipode : Fin 8 → Fin 8 := ![7, 6, 5, 4, 3, 2, 1, 0]

/-- Pair value of a linear multiplier: the sum of its two antipodal
coefficients after division by the corresponding coefficients of the rule.
Adding a constant pair value does not change any skew equation (G). -/
def multiplierPair (p q r : K) (g : Fin 4 → (Fin 8 → K) → K)
    (l : Fin 4) (v : Fin 8) : K :=
  g l (Pi.single v 1) / O2CensusGluing.ell p q r (Pi.single v 1) +
    g l (Pi.single (antipode v) 1) /
      O2CensusGluing.ell p q r (Pi.single (antipode v) 1)

/-- Family A's nonconstant pair values are exactly the fourth character mode.
The displayed constant on the second face is discarded by (G). This calculation
uses the actual `multiplierA` definition and requires its nonzero parameter. -/
theorem multiplierA_pair (r : K) (hr : r ≠ 0) (l : Fin 4) (v : Fin 8) :
    multiplierPair 1 (-1) r (O2CensusGluing.multiplierA r) l v =
      (![0, 1, 0, 0] l : K) +
        if l = 3 then 0 else character l 3 (O2CensusGluing.lowerSlots l v) := by
  fin_cases l <;> fin_cases v <;>
    simp [multiplierPair, O2CensusGluing.multiplierA, O2CensusGluing.ell,
      O2CensusGluing.lowerSlots, antipode, character, z, bit, hr] <;>
    field_simp <;> ring

/-- Family B's nonconstant pair values are exactly minus the first character
mode. This also records explicitly the irrelevant constant on the third face. -/
theorem multiplierB_pair (r : K) (hr : r ≠ 0) (l : Fin 4) (v : Fin 8) :
    multiplierPair r (-1) 1 (O2CensusGluing.multiplierB r) l v =
      (![0, 0, -1, 0] l : K) +
        if l = 0 then 0 else -character l 0 (O2CensusGluing.lowerSlots l v) := by
  fin_cases l <;> fin_cases v <;>
    simp [multiplierPair, O2CensusGluing.multiplierB, O2CensusGluing.ell,
      O2CensusGluing.lowerSlots, antipode, character, z, bit, hr] <;>
    field_simp <;> ring

/-- On A's normalization the fourth encoded scalar is its pair coefficient
vector: all three containing faces and both sides have coefficient one. -/
theorem encode_A (r : K) (c : Col) :
    encode 1 (-1) r (Pi.single 3 (-1)) c = if c.1 = 3 then 1 else 0 := by
  obtain ⟨k, j, s⟩ := c
  fin_cases k <;> fin_cases j <;> fin_cases s <;>
    simp [encode, other, modeSign, cofactor, scale]

/-- On B's normalization the first encoded scalar is its pair coefficient
vector: all three containing faces and both sides have coefficient minus one. -/
theorem encode_B (r : K) (c : Col) :
    encode r (-1) 1 (Pi.single 0 (-1)) c = if c.1 = 0 then -1 else 0 := by
  obtain ⟨k, j, s⟩ := c
  fin_cases k <;> fin_cases j <;> fin_cases s <;>
    norm_num [encode, other, modeSign, cofactor, scale]

/-- The nonzero pair vector realized by `multiplierA` lies in the actual
matrix kernel for every nonzero normalized parameter. At the two special
values it need not span the whole kernel. -/
theorem multiplierA_kernel (r : K) (hr : r ≠ 0) :
    encode 1 (-1) r (Pi.single 3 (-1)) ∈ censusKernel 1 (-1) r ∧
      encode 1 (-1) r (Pi.single 3 (-1)) ≠ 0 := by
  constructor
  · apply encode_mem
    intro k hk
    by_cases he : k = 3
    · subst k
      exact (hk (by simp [Survives])).elim
    · simp [he]
  · intro he
    have hh := congrArg (decode 1 (-1) r) he
    rw [decode_encode 1 (-1) r (by simp [hr]), map_zero] at hh
    have hscalar := congrFun hh 3
    simp at hscalar

/-- The direction-reversed explicit witness realizes the nonzero first mode.
The two middle modes have no separately named multiplier in `O2CensusGluing`;
their coefficient vectors are supplied by `mode_mem` and `mode_ne_zero`. -/
theorem multiplierB_kernel (r : K) (hr : r ≠ 0) :
    encode r (-1) 1 (Pi.single 0 (-1)) ∈ censusKernel r (-1) 1 ∧
      encode r (-1) 1 (Pi.single 0 (-1)) ≠ 0 := by
  constructor
  · apply encode_mem
    intro k hk
    by_cases he : k = 0
    · subst k
      exact (hk (by simp [Survives])).elim
    · simp [he]
  · intro he
    have hh := congrArg (decode r (-1) 1) he
    rw [decode_encode r (-1) 1 (by simp [hr]), map_zero] at hh
    have hscalar := congrFun hh 0
    simp at hscalar

end IntegrableSystems.Variational.VBKP.FormalCensusLinear
