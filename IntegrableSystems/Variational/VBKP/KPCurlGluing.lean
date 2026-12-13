module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-!
# Explicit KP four-cube LNQ cancellation and curl gluing

The faces and decimal vertex masks follow `scripts/cas/vbkp-conjh/common.py`.
Faces are ordered by omitted direction, lower before upper; their six active
slots are `(i,j,k,ij,ik,jk)` with `i < j < k`. The local log variables are
`(a,b,c,d,e,h)` in that order.

Section 3.3 of `docs/research/V-BKP/audits/20261212-conjh-phase1-astra63-audit.md`
specifies a common normalization of the LNQ log-gradient. Its signed embeddings
cancel as an entire matrix. Seven entries of the antisymmetric part force every
face constant to agree over any commutative ring.

The bridge below assumes symmetric matrices for the potential Hessians and the
differentiated ambient corner identities. Constructing analytic potentials or
deriving those identities from on-shell data is a separate obligation.
-/

public section

namespace IntegrableSystems.Variational.VBKP

open scoped BigOperators

/-- The six active slots of each three-face, encoded as four-cube vertex masks. -/
def kpFaceSlot : Fin 8 → Fin 6 → Fin 16 :=
  ![![2, 4, 8, 6, 10, 12], ![3, 5, 9, 7, 11, 13],
    ![1, 4, 8, 5, 9, 12], ![3, 6, 10, 7, 11, 14],
    ![1, 2, 8, 3, 9, 10], ![5, 6, 12, 7, 13, 14],
    ![1, 2, 4, 3, 5, 6], ![9, 10, 12, 11, 13, 14]]

/-- Boundary signs `(-1)^(l-1) * (2s-1)` for omitted direction `l` and side `s`. -/
def kpFaceEps : Fin 8 → ℤ := ![-1, 1, 1, -1, -1, 1, 1, -1]

/-- Coefficients of the normalized extended log-gradient
`(b-c-d+e, c+d-b-h, h-e, h-e, e-h, 0)`. -/
def lnqGradMat : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, -1, -1, 1, 0;
     0, -1, 1, 1, 0, -1;
     0, 0, 0, 0, -1, 1;
     0, 0, 0, 0, -1, 1;
     0, 0, 0, 0, 1, -1;
     0, 0, 0, 0, 0, 0]

/-- Extend a face's coefficient matrix by zero to all sixteen global vertices. -/
def embeddedLnqGradMat (f : Fin 8) : Matrix (Fin 16) (Fin 16) ℤ :=
  fun v w ↦ ∑ i : Fin 6, ∑ j : Fin 6,
    if kpFaceSlot f i = v ∧ kpFaceSlot f j = w then lnqGradMat i j else 0

/-- All 256 coefficients cancel, including the inactive vertices `0` and `15`.
Consequently the uniform normalized LNQ cochain solves every corner equation. -/
theorem lnq_global_corner_sum_eq_zero (v w : Fin 16) :
    ∑ f : Fin 8, kpFaceEps f * embeddedLnqGradMat f v w = 0 := by
  revert v w
  decide +kernel

variable {K : Type*} [CommRing K]

/-- Exact corner cancellation persists after casting the integer coefficients to `K`. -/
theorem lnq_global_corner_sum_eq_zero_ring (v w : Fin 16) :
    ∑ f : Fin 8, (kpFaceEps f : K) * (embeddedLnqGradMat f v w : K) = 0 := by
  have h := congrArg (fun z : ℤ ↦ (z : K)) (lnq_global_corner_sum_eq_zero v w)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using h

/-- Weighted antisymmetric part of the signed, globally embedded LNQ blocks. -/
def globalCurl (c : Fin 8 → K) (v w : Fin 16) : K :=
  ∑ f : Fin 8, c f * (kpFaceEps f : K) *
    ((embeddedLnqGradMat f v w - embeddedLnqGradMat f w v : ℤ) : K)

/-- Every constant cochain has zero global curl, by the stronger corner cancellation. -/
theorem globalCurl_const (a : K) (v w : Fin 16) :
    globalCurl (fun _ ↦ a) v w = 0 := by
  calc
    globalCurl (fun _ ↦ a) v w =
        a * ((∑ f : Fin 8, (kpFaceEps f : K) * (embeddedLnqGradMat f v w : K)) -
          ∑ f : Fin 8, (kpFaceEps f : K) * (embeddedLnqGradMat f w v : K)) := by
      simp only [globalCurl, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    _ = 0 := by simp only [lnq_global_corner_sum_eq_zero_ring, sub_self, mul_zero]

/-- The differentiated ambient corner sum for LNQ blocks plus potential Hessians `H`. -/
def kpCornerJacobian (c : Fin 8 → K) (H : Fin 8 → Matrix (Fin 16) (Fin 16) K) :
    Matrix (Fin 16) (Fin 16) K :=
  fun v w ↦ ∑ f : Fin 8, (kpFaceEps f : K) *
    (c f * (embeddedLnqGradMat f v w : K) + H f v w)

/-- Symmetric Hessians contribute nothing to the antisymmetric corner equations.
Only symmetry is used; no choice of triangle potentials enters the curl. -/
theorem globalCurl_eq_cornerJacobian_sub (c : Fin 8 → K)
    (H : Fin 8 → Matrix (Fin 16) (Fin 16) K)
    (hH : ∀ f v w, H f v w = H f w v) (v w : Fin 16) :
    globalCurl c v w = kpCornerJacobian c H v w - kpCornerJacobian c H w v := by
  unfold globalCurl kpCornerJacobian
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [hH f v w, Int.cast_sub]
  ring

/-- Differentiated corner identities with symmetric Hessians imply zero curl everywhere. -/
theorem globalCurl_eq_zero_of_cornerJacobian_eq_zero (c : Fin 8 → K)
    (H : Fin 8 → Matrix (Fin 16) (Fin 16) K)
    (hH : ∀ f v w, H f v w = H f w v)
    (hcorner : ∀ v w, kpCornerJacobian c H v w = 0) (v w : Fin 16) :
    globalCurl c v w = 0 := by
  rw [globalCurl_eq_cornerJacobian_sub c H hH, hcorner v w, hcorner w v, sub_self]

/-- The seven ordered vertex pairs in the audit's curl calculation. -/
def kpCurlPairs : Fin 7 → Fin 16 × Fin 16 :=
  ![(2, 4), (2, 8), (4, 8), (6, 10), (6, 12), (10, 12), (3, 5)]

private def kpCurlCoeffs : Matrix (Fin 7) (Fin 8) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 1, 0;
     1, 0, 0, 0, -1, 0, 0, 0;
     -1, 0, 1, 0, 0, 0, 0, 0;
     1, 0, 0, -1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, -1;
     0, 1, 0, 0, 0, 0, -1, 0]

private theorem kpCurlCoeffs_spec (i : Fin 7) (f : Fin 8) :
    kpFaceEps f * (embeddedLnqGradMat f (kpCurlPairs i).1 (kpCurlPairs i).2 -
      embeddedLnqGradMat f (kpCurlPairs i).2 (kpCurlPairs i).1) = kpCurlCoeffs i f := by
  fin_cases i <;> fin_cases f <;> decide +kernel

/-- All seven curl evaluations, with their signs, over an arbitrary commutative ring. -/
theorem globalCurl_witness_evaluation (c : Fin 8 → K) (i : Fin 7) :
    globalCurl c (kpCurlPairs i).1 (kpCurlPairs i).2 =
      ![-c 0 + c 6, c 0 - c 4, -c 0 + c 2, c 0 - c 3,
        -c 0 + c 5, c 0 - c 7, c 1 - c 6] i := by
  simp only [globalCurl, mul_assoc, ← Int.cast_mul, kpCurlCoeffs_spec]
  fin_cases i <;> simp [kpCurlCoeffs, Fin.sum_univ_succ, sub_eq_add_neg]

/-- The first curl equation links faces `0` and `6`. -/
theorem globalCurl_2_4 (c : Fin 8 → K) : globalCurl c 2 4 = -c 0 + c 6 := by
  simpa [kpCurlPairs] using globalCurl_witness_evaluation c 0

/-- The second curl equation links faces `0` and `4`. -/
theorem globalCurl_2_8 (c : Fin 8 → K) : globalCurl c 2 8 = c 0 - c 4 := by
  simpa [kpCurlPairs] using globalCurl_witness_evaluation c 1

/-- The third curl equation links faces `0` and `2`. -/
theorem globalCurl_4_8 (c : Fin 8 → K) : globalCurl c 4 8 = -c 0 + c 2 := by
  simpa [kpCurlPairs] using globalCurl_witness_evaluation c 2

/-- The fourth curl equation links faces `0` and `3`. -/
theorem globalCurl_6_10 (c : Fin 8 → K) : globalCurl c 6 10 = c 0 - c 3 := by
  simpa [kpCurlPairs] using globalCurl_witness_evaluation c 3

/-- The fifth curl equation links faces `0` and `5`. -/
theorem globalCurl_6_12 (c : Fin 8 → K) : globalCurl c 6 12 = -c 0 + c 5 := by
  simpa [kpCurlPairs] using globalCurl_witness_evaluation c 4

/-- The sixth curl equation links faces `0` and `7`. -/
theorem globalCurl_10_12 (c : Fin 8 → K) : globalCurl c 10 12 = c 0 - c 7 := by
  simpa [kpCurlPairs] using globalCurl_witness_evaluation c 5

/-- The last curl equation links the remaining face `1` to face `6`. -/
theorem globalCurl_3_5 (c : Fin 8 → K) : globalCurl c 3 5 = c 1 - c 6 := by
  simpa [kpCurlPairs] using globalCurl_witness_evaluation c 6

/-- Astra's explicit curl-gluing theorem: seven ambient curl equations force
all eight normalized LNQ coefficients to agree. No characteristic assumption is needed. -/
theorem kp_curl_gluing_forces_equal_constants (c : Fin 8 → K)
    (h24 : globalCurl c 2 4 = 0) (h28 : globalCurl c 2 8 = 0)
    (h48 : globalCurl c 4 8 = 0) (h610 : globalCurl c 6 10 = 0)
    (h612 : globalCurl c 6 12 = 0) (h1012 : globalCurl c 10 12 = 0)
    (h35 : globalCurl c 3 5 = 0) : ∀ f g : Fin 8, c f = c g := by
  rw [globalCurl_2_4] at h24
  rw [globalCurl_2_8] at h28
  rw [globalCurl_4_8] at h48
  rw [globalCurl_6_10] at h610
  rw [globalCurl_6_12] at h612
  rw [globalCurl_10_12] at h1012
  rw [globalCurl_3_5] at h35
  have h : ∀ f : Fin 8, c f = c 0 := by
    intro f
    fin_cases f
    · rfl
    · change c 1 = c 0
      linear_combination h35 + h24
    · change c 2 = c 0
      linear_combination h48
    · change c 3 = c 0
      linear_combination -h610
    · change c 4 = c 0
      linear_combination -h28
    · change c 5 = c 0
      linear_combination h612
    · change c 6 = c 0
      linear_combination h24
    · change c 7 = c 0
      linear_combination -h1012
  exact fun f g ↦ (h f).trans (h g).symm

/-- The full zero-curl condition is equivalent to constancy of the face cochain. -/
theorem globalCurl_eq_zero_iff_constants (c : Fin 8 → K) :
    (∀ v w, globalCurl c v w = 0) ↔ ∀ f g : Fin 8, c f = c g := by
  constructor
  · intro h
    exact kp_curl_gluing_forces_equal_constants c
      (h 2 4) (h 2 8) (h 4 8) (h 6 10) (h 6 12) (h 10 12) (h 3 5)
  · intro h v w
    have hc : c = fun _ ↦ c 0 := funext fun f ↦ h f 0
    rw [hc]
    exact globalCurl_const (c 0) v w

/-- Apply curl gluing directly to differentiated ambient corner equations.
The Hessians may come from any potentials with symmetric mixed derivatives. -/
theorem kp_cornerJacobian_forces_equal_constants (c : Fin 8 → K)
    (H : Fin 8 → Matrix (Fin 16) (Fin 16) K)
    (hH : ∀ f v w, H f v w = H f w v)
    (hcorner : ∀ v w, kpCornerJacobian c H v w = 0) :
    ∀ f g : Fin 8, c f = c g := by
  exact (globalCurl_eq_zero_iff_constants c).mp
    (globalCurl_eq_zero_of_cornerJacobian_eq_zero c H hH hcorner)

end IntegrableSystems.Variational.VBKP
