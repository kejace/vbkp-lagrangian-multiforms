module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic

/-!
# Miwa and octahedron obstruction matrices

The matrices are those of N3 and N4 in §2.4(c) and §3 of
`docs/literature-search/fable-sprint/gp-b2-vbkp-audit-opus-20261210.md`.
The Miwa matrix consists of rows r1, r2, r3, r4, r6 of the dossier.
All results here concern these explicit matrices. Identifying their kernels with
analytic cell classes, or constructing the LNQ density, requires separate bridge results.
-/

public section

namespace IntegrableSystems.Variational.VBKP

open Matrix Module

variable {K : Type*} [Field K]

/-- The two-dimensional octahedron obstruction. -/
def octOb (k0 k1 k2 : K) : Matrix (Fin 2) (Fin 2) K :=
  !![-k1, -k2; -k0, k0 + k2]

/-- The octahedron determinant as a quadratic polynomial. -/
theorem det_octOb (k0 k1 k2 : K) :
    (octOb k0 k1 k2).det = -(k0 * k1 + k0 * k2 + k1 * k2) := by
  simp only [octOb, Matrix.det_fin_two, Matrix.of_apply]
  dsimp
  ring

/-- Inverse pair-products turn the determinant into the quadric's constant term. -/
theorem det_octOb_inv (p0 p1 p2 c : K) (h0 : p0 ≠ 0) (h1 : p1 ≠ 0)
    (h2 : p2 ≠ 0) (hc : p0 + p1 + p2 = c) :
    (octOb p0⁻¹ p1⁻¹ p2⁻¹).det = -c * p0⁻¹ * p1⁻¹ * p2⁻¹ := by
  rw [det_octOb, ← hc]
  field_simp
  ring

/-- The determinant identity with the six octahedron vertices explicitly named. -/
theorem det_octOb_quadric (c0 c1 c2 a0 a1 a2 a3 a4 a5 c : K)
    (h0 : c0 * a0 * a5 ≠ 0) (h1 : c1 * a1 * a4 ≠ 0) (h2 : c2 * a2 * a3 ≠ 0)
    (hc : c0 * a0 * a5 + c1 * a1 * a4 + c2 * a2 * a3 = c) :
    (octOb (c0 * a0 * a5)⁻¹ (c1 * a1 * a4)⁻¹ (c2 * a2 * a3)⁻¹).det =
      -c * (c0 * a0 * a5)⁻¹ * (c1 * a1 * a4)⁻¹ * (c2 * a2 * a3)⁻¹ :=
  det_octOb_inv _ _ _ _ h0 h1 h2 hc

/-- The sharp homogeneous criterion, with no genericity qualification. -/
theorem det_octOb_inv_eq_zero_iff (p0 p1 p2 c : K)
    (h0 : p0 ≠ 0) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hc : p0 + p1 + p2 = c) :
    (octOb p0⁻¹ p1⁻¹ p2⁻¹).det = 0 ↔ c = 0 := by
  rw [det_octOb_inv _ _ _ _ h0 h1 h2 hc]
  simp [h0, h1, h2]

/-- A canonical vector spanning the singular octahedron kernel. -/
def octKernelVector (k1 k2 : K) : Fin 2 → K := ![-k2, k1]

private lemma oct_mulVec_eq_zero_aux (k0 k1 k2 : K) (x : Fin 2 → K) :
    (octOb k0 k1 k2).mulVec x = 0 ↔
      -k1 * x 0 - k2 * x 1 = 0 ∧ -k0 * x 0 + (k0 + k2) * x 1 = 0 := by
  simp [octOb, dotProduct, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two,
    sub_eq_add_neg]

/-- At determinant zero, every kernel vector is an explicit scalar multiple. -/
theorem octOb_kernel_param (k0 k1 k2 : K) (h1 : k1 ≠ 0)
    (hd : (octOb k0 k1 k2).det = 0) (x : Fin 2 → K) :
    (octOb k0 k1 k2).mulVec x = 0 ↔
      ∃ t : K, x = t • octKernelVector k1 k2 := by
  rw [oct_mulVec_eq_zero_aux]
  constructor
  · rintro ⟨hx, _⟩
    refine ⟨x 1 / k1, ?_⟩
    ext i
    fin_cases i
    · change x 0 = x 1 / k1 * -k2
      apply (mul_left_cancel₀ h1)
      field_simp
      linear_combination -hx
    · simp [octKernelVector, h1]
  · rintro ⟨t, rfl⟩
    rw [det_octOb] at hd
    simp only [Pi.smul_apply, octKernelVector, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    constructor
    · ring
    · linear_combination -t * hd

/-- The singular octahedron kernel is exactly one line. -/
theorem octOb_ker_eq_span (k0 k1 k2 : K) (h1 : k1 ≠ 0)
    (hd : (octOb k0 k1 k2).det = 0) :
    (octOb k0 k1 k2).mulVecLin.ker = K ∙ octKernelVector k1 k2 := by
  ext x
  simpa only [LinearMap.mem_ker, Matrix.coe_mulVecLin, Submodule.mem_span_singleton]
    using (octOb_kernel_param k0 k1 k2 h1 hd x).trans
      (exists_congr fun _ ↦ eq_comm)

/-- A nonzero entry excludes a two-dimensional kernel even on the singular locus. -/
theorem octOb_finrank_ker (k0 k1 k2 : K) (h1 : k1 ≠ 0)
    (hd : (octOb k0 k1 k2).det = 0) :
    finrank K (octOb k0 k1 k2).mulVecLin.ker = 1 := by
  rw [octOb_ker_eq_span k0 k1 k2 h1 hd]
  apply finrank_span_singleton
  intro h
  have := congrFun h 1
  exact h1 (by simpa [octKernelVector] using this)

/-- On a homogeneous quadric the obstruction has a one-dimensional kernel. -/
theorem octOb_inv_finrank_ker (p0 p1 p2 : K)
    (h0 : p0 ≠ 0) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hc : p0 + p1 + p2 = 0) :
    finrank K (octOb p0⁻¹ p1⁻¹ p2⁻¹).mulVecLin.ker = 1 :=
  octOb_finrank_ker _ _ _ (inv_ne_zero h1)
    ((det_octOb_inv_eq_zero_iff _ _ _ _ h0 h1 h2 hc).mpr rfl)

/-- On an inhomogeneous quadric the obstruction is injective. -/
theorem octOb_inv_injective (p0 p1 p2 c : K)
    (h0 : p0 ≠ 0) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hc : p0 + p1 + p2 = c)
    (hne : c ≠ 0) : Function.Injective (octOb p0⁻¹ p1⁻¹ p2⁻¹).mulVec := by
  apply Matrix.mulVec_injective_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact fun h ↦ hne ((det_octOb_inv_eq_zero_iff _ _ _ _ h0 h1 h2 hc).mp h)

/-- Singularity is equivalent to homogeneity, expressed as failure of injectivity. -/
theorem octOb_inv_not_injective_iff (p0 p1 p2 c : K)
    (h0 : p0 ≠ 0) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hc : p0 + p1 + p2 = c) :
    ¬Function.Injective (octOb p0⁻¹ p1⁻¹ p2⁻¹).mulVec ↔ c = 0 := by
  constructor
  · intro hn
    by_contra hne
    exact hn (octOb_inv_injective _ _ _ _ h0 h1 h2 hc hne)
  · intro hz hinj
    have hd := (det_octOb_inv_eq_zero_iff _ _ _ _ h0 h1 h2 hc).mpr hz
    have hv := (octOb_kernel_param _ _ _ (inv_ne_zero h1) hd
      (octKernelVector p1⁻¹ p2⁻¹)).mpr ⟨1, by simp⟩
    have he := hinj (hv.trans (Matrix.mulVec_zero _).symm)
    have hlast := congrFun he 1
    exact (inv_ne_zero h1) (by simpa [octKernelVector] using hlast)

/-- The kernel is one-dimensional exactly for the homogeneous quadric. -/
theorem octOb_inv_finrank_ker_eq_one_iff (p0 p1 p2 c : K)
    (h0 : p0 ≠ 0) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hc : p0 + p1 + p2 = c) :
    finrank K (octOb p0⁻¹ p1⁻¹ p2⁻¹).mulVecLin.ker = 1 ↔ c = 0 := by
  constructor
  · intro hd
    by_contra hne
    have hbot : (octOb p0⁻¹ p1⁻¹ p2⁻¹).mulVecLin.ker = ⊥ :=
      LinearMap.ker_eq_bot.mpr (octOb_inv_injective _ _ _ _ h0 h1 h2 hc hne)
    rw [hbot, finrank_bot] at hd
    exact Nat.zero_ne_one hd
  · intro hz
    exact octOb_inv_finrank_ker _ _ _ h0 h1 h2 (hc.trans hz)

/-- Rank one on the homogeneous locus and rank two everywhere else. -/
theorem rank_octOb_inv [DecidableEq K] (p0 p1 p2 c : K)
    (h0 : p0 ≠ 0) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hc : p0 + p1 + p2 = c) :
    (octOb p0⁻¹ p1⁻¹ p2⁻¹).rank = if c = 0 then 1 else 2 := by
  split_ifs with hz
  · have hk := octOb_inv_finrank_ker _ _ _ h0 h1 h2 (hc.trans hz)
    have hdim := (octOb p0⁻¹ p1⁻¹ p2⁻¹).mulVecLin.finrank_range_add_finrank_ker
    change (octOb p0⁻¹ p1⁻¹ p2⁻¹).rank + _ = _ at hdim
    rw [hk] at hdim
    simp only [finrank_pi, Fintype.card_fin] at hdim
    omega
  · have hd : (octOb p0⁻¹ p1⁻¹ p2⁻¹).det ≠ 0 :=
      fun h ↦ hz ((det_octOb_inv_eq_zero_iff _ _ _ _ h0 h1 h2 hc).mp h)
    simpa using Matrix.rank_of_det_ne_zero hd

/-- Five rows of the Miwa obstruction, with three excess first-order coordinates. -/
def miwaOb (k : Fin 4 → K) : Matrix (Fin 5) (Fin 3) K :=
  !![-k 0, k 0, k 3 - k 2;
     -k 0, 0, k 0 + k 3;
     -k 1, k 1, k 2 - k 3;
     0, k 1, k 2;
     -k 0, k 3 - k 1, k 0]

private lemma miwa_equations_aux (k : Fin 4 → K) (x : Fin 3 → K)
    (h : (miwaOb k).mulVec x = 0) :
    (-k 0 * x 0 + k 0 * x 1 + (k 3 - k 2) * x 2 = 0) ∧
    (-k 0 * x 0 + (k 0 + k 3) * x 2 = 0) ∧
    (-k 1 * x 0 + k 1 * x 1 + (k 2 - k 3) * x 2 = 0) ∧
    (k 1 * x 1 + k 2 * x 2 = 0) ∧
    (-k 0 * x 0 + (k 3 - k 1) * x 1 + k 0 * x 2 = 0) := by
  simpa [miwaOb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, funext_iff,
    Fin.forall_fin_succ] using h

private lemma miwa_gamma_zero_aux (a b c d x y z : K) (ha : a ≠ 0)
    (hc : c ≠ 0) (h1 : -a * x + a * y + (d - c) * z = 0)
    (h2 : -a * x + (a + d) * z = 0) (h3 : -b * x + b * y + (c - d) * z = 0)
    (h4 : b * y + c * z = 0) (h6 : -a * x + (d - b) * y + a * z = 0) : z = 0 := by
  by_contra hz
  have hf : (d - c) * (a + b) * z = 0 := by
    linear_combination b * h1 - a * h3
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hz) with hd | hab
  · have hdc : d = c := sub_eq_zero.mp hd
    subst d
    have hyx : y = x := by
      have hh : a * (y - x) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)
    subst y
    have hrel : (a * b + b * c + a * c) * z = 0 := by
      linear_combination b * h2 + a * h4
    have hrel' : c * (a + c) * z = 0 := by
      linear_combination hrel + a * h6 + (c - b - a) * h2
    have hac : a + c = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hrel').resolve_right hz)).resolve_left hc
    have hx : x = 0 := by
      rw [hac, zero_mul, add_zero, neg_mul] at h2
      exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left ha
    rw [hx, mul_zero, zero_add] at h4
    exact hc ((mul_eq_zero.mp h4).resolve_right hz)
  · have hh : a * z = 0 := by
      linear_combination -h1 + h2 - h4 + y * hab
    exact ha ((mul_eq_zero.mp hh).resolve_right hz)

/-- The right kernel vanishes everywhere on the parameter torus. -/
theorem miwaOb_mulVec_eq_zero (k : Fin 4 → K) (hk : ∀ i, k i ≠ 0)
    (x : Fin 3 → K) (h : (miwaOb k).mulVec x = 0) : x = 0 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := miwa_equations_aux k x h
  have hz := miwa_gamma_zero_aux _ _ _ _ _ _ _ (hk 0) (hk 2) h1 h2 h3 h4 h6
  have hx : x 0 = 0 := by
    rw [hz, mul_zero, add_zero, neg_mul] at h2
    exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left (hk 0)
  have hy : x 1 = 0 := by
    rw [hz, mul_zero, add_zero] at h4
    exact (mul_eq_zero.mp h4).resolve_left (hk 1)
  ext i
  fin_cases i <;> assumption

/-- Injectivity needs neither characteristic zero nor a homogeneity relation. -/
theorem miwaOb_injective (k : Fin 4 → K) (hk : ∀ i, k i ≠ 0) :
    Function.Injective (miwaOb k).mulVec := by
  apply (miwaOb k).mulVecLin.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  exact miwaOb_mulVec_eq_zero k hk

/-- The linear-map kernel of the Miwa obstruction is the zero subspace. -/
theorem ker_miwaOb (k : Fin 4 → K) (hk : ∀ i, k i ≠ 0) :
    (miwaOb k).mulVecLin.ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (miwaOb_injective k hk)

/-- The Miwa obstruction has full column rank at every nonzero parameter tuple. -/
theorem rank_miwaOb (k : Fin 4 → K) (hk : ∀ i, k i ≠ 0) : (miwaOb k).rank = 3 := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (miwaOb_injective k hk)]
  simp

end IntegrableSystems.Variational.VBKP
