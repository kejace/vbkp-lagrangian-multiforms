module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Tactic

/-!
# KP four-cube charts, polynomial separation, and gluing

The active vertices have weights one, two, and three. Faces are ordered by omitted
direction, with the lower face followed by the upper face, as in
`scripts/cas/vbkp-conjh/kp_4cube_chart_check.py`.

Both star charts satisfy all eight homogeneous Hirota–Miwa equations over any field.
The mixed-partial separation statements concern polynomials over a characteristic-zero
field; this hypothesis is essential for detecting monomials by differentiation.
Dependence on a triangle means that the polynomial's `vars` are contained in its vertices.
The final gluing statement assumes equality on adjacent faces. Deriving those equalities
from analytic corner equations, and analytic or stencil exactness, are separate obligations.
-/

public section

namespace IntegrableSystems.Variational.VBKP

open MvPolynomial

/-- The fourteen active vertices of the four-cube, named by their nonzero directions. -/
inductive KPActiveVertex
  | x1 | x2 | x3 | x4
  | x12 | x13 | x14 | x23 | x24 | x34
  | x123 | x124 | x134 | x234
  deriving DecidableEq

open KPActiveVertex

instance : Fintype KPActiveVertex where
  elems := {x1, x2, x3, x4, x12, x13, x14, x23, x24, x34, x123, x124, x134, x234}
  complete v := by cases v <;> simp

/-- The cube directions present at an active vertex (directions are numbered from zero). -/
def kpVertexDirections : KPActiveVertex → Finset (Fin 4)
  | x1 => {0}
  | x2 => {1}
  | x3 => {2}
  | x4 => {3}
  | x12 => {0, 1}
  | x13 => {0, 2}
  | x14 => {0, 3}
  | x23 => {1, 2}
  | x24 => {1, 3}
  | x34 => {2, 3}
  | x123 => {0, 1, 2}
  | x124 => {0, 1, 3}
  | x134 => {0, 2, 3}
  | x234 => {1, 2, 3}

/-- There are exactly fourteen active vertices. -/
theorem kpActiveVertex_card : Fintype.card KPActiveVertex = 14 := by decide

/-- Every active vertex has weight one, two, or three. -/
theorem kpVertexDirections_weight (v : KPActiveVertex) :
    1 ≤ (kpVertexDirections v).card ∧ (kpVertexDirections v).card ≤ 3 := by
  cases v <;> decide

/-- The six octahedron slots on each of the eight three-faces, in increasing directions. -/
def kpFaceVertices : Fin 8 → Fin 6 → KPActiveVertex :=
  ![![x2, x3, x4, x23, x24, x34], ![x12, x13, x14, x123, x124, x134],
    ![x1, x3, x4, x13, x14, x34], ![x12, x23, x24, x123, x124, x234],
    ![x1, x2, x4, x12, x14, x24], ![x13, x23, x34, x123, x134, x234],
    ![x1, x2, x3, x12, x13, x23], ![x14, x24, x34, x124, x134, x234]]

variable {K : Type*} [Field K]

/-- The homogeneous Hirota–Miwa polynomial `X₁X₆ - X₂X₅ + X₃X₄` on face `f`. -/
noncomputable def kpFacePolynomial (K : Type*) [Field K] (f : Fin 8) :
    MvPolynomial KPActiveVertex K :=
  let v := kpFaceVertices f
  X (v 0) * X (v 5) - X (v 1) * X (v 4) + X (v 2) * X (v 3)

/-- The weight-two star chart at `x12`; every dependent coordinate divides only by `x12`. -/
def kpWeight2Chart (a1 a2 a12 a13 a14 a23 a24 a123 a124 : K) : KPActiveVertex → K
  | x1 => a1
  | x2 => a2
  | x3 => (a2 * a13 - a1 * a23) / a12
  | x4 => (a2 * a14 - a1 * a24) / a12
  | x12 => a12
  | x13 => a13
  | x14 => a14
  | x23 => a23
  | x24 => a24
  | x34 => (a13 * a24 - a14 * a23) / a12
  | x123 => a123
  | x124 => a124
  | x134 => (a13 * a124 - a14 * a123) / a12
  | x234 => (a23 * a124 - a24 * a123) / a12

/-- All eight face equations vanish on the weight-two chart, assuming only `x12 ≠ 0`. -/
theorem kpWeight2Chart_satisfies_all_faces (a1 a2 a12 a13 a14 a23 a24 a123 a124 : K)
    (h12 : a12 ≠ 0) (f : Fin 8) :
    eval (kpWeight2Chart a1 a2 a12 a13 a14 a23 a24 a123 a124)
      (kpFacePolynomial K f) = 0 := by
  fin_cases f <;> simp [kpFacePolynomial, kpFaceVertices, kpWeight2Chart] <;>
    field_simp <;> ring

/-- The weight-one star chart at `x1`, with free upper coordinates `x123, x124`. -/
def kpWeight1Chart (a1 a2 a3 a4 a12 a13 a14 a123 a124 : K) : KPActiveVertex → K
  | x1 => a1
  | x2 => a2
  | x3 => a3
  | x4 => a4
  | x12 => a12
  | x13 => a13
  | x14 => a14
  | x23 => (a2 * a13 - a3 * a12) / a1
  | x24 => (a2 * a14 - a4 * a12) / a1
  | x34 => (a3 * a14 - a4 * a13) / a1
  | x123 => a123
  | x124 => a124
  | x134 => (a13 * a124 - a14 * a123) / a12
  | x234 => (((a2 * a13 - a3 * a12) / a1) * a124 -
      ((a2 * a14 - a4 * a12) / a1) * a123) / a12

/-- All eight face equations vanish on the weight-one chart. -/
theorem kpWeight1Chart_satisfies_all_faces (a1 a2 a3 a4 a12 a13 a14 a123 a124 : K)
    (h1 : a1 ≠ 0) (h12 : a12 ≠ 0) (f : Fin 8) :
    eval (kpWeight1Chart a1 a2 a3 a4 a12 a13 a14 a123 a124)
      (kpFacePolynomial K f) = 0 := by
  fin_cases f <;> simp [kpFacePolynomial, kpFaceVertices, kpWeight1Chart] <;>
    field_simp <;> ring

section Separation

variable {σ : Type*} [DecidableEq σ]

private theorem kp_mixed_coeff_zero [CharZero K] (p : MvPolynomial σ K)
    {i j : σ} (hij : i ≠ j)
    (h : pderiv i (pderiv j p) = 0) (d : σ →₀ ℕ) (hi : d i ≠ 0) (hj : d j ≠ 0) :
    p.coeff d = 0 := by
  let m := d - Finsupp.single i 1 - Finsupp.single j 1
  have hm : m + Finsupp.single i 1 + Finsupp.single j 1 = d := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [m, hij]
      omega
    · by_cases hkj : k = j
      · subst k
        simp [m, Ne.symm hij]
        omega
      · simp [m, hki, hkj]
  have hz := congrArg (fun q : MvPolynomial σ K ↦ q.coeff m) h
  simp only [coeff_pderiv, hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz
  have hn₁ : (m i : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hn₂ : ((m + Finsupp.single i 1 : σ →₀ ℕ) j : K) + 1 ≠ 0 := by
    exact Nat.cast_add_one_ne_zero _
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn₁)).resolve_right hn₂

private noncomputable def kpPart (s : Finset σ) (p : MvPolynomial σ K) :
    MvPolynomial σ K :=
  .ofCoeff (p.coeff.filter fun d ↦ d.support ⊆ s)

private theorem kpPart_coeff (s : Finset σ) (p : MvPolynomial σ K) (d : σ →₀ ℕ) :
    (kpPart s p).coeff d = if d.support ⊆ s then p.coeff d else 0 := rfl

private theorem kpPart_vars (s : Finset σ) (p : MvPolynomial σ K) :
    (kpPart s p).vars ⊆ s := by
  intro i hi
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
  have hc := mem_support_iff.mp hd
  by_cases hs : d.support ⊆ s
  · exact hs hid
  · exact False.elim (hc (by simp [kpPart_coeff, hs]))

private theorem kp_remainder_vars (s t : Finset σ) (p : MvPolynomial σ K)
    (h : ∀ d, p.coeff d ≠ 0 → d.support ⊆ s ∨ d.support ⊆ t) :
    (p - kpPart s p).vars ⊆ t := by
  intro i hi
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
  have hc := mem_support_iff.mp hd
  by_cases hs : d.support ⊆ s
  · exact False.elim (hc (by simp [kpPart_coeff, hs]))
  · have hp : p.coeff d ≠ 0 := by simpa [kpPart_coeff, hs] using hc
    exact ((h d hp).resolve_left hs) hid

private theorem kp_support_dichotomy [CharZero K] (s t : Finset σ)
    (p : MvPolynomial σ K) (hst : p.vars ⊆ s ∪ t)
    (h : ∀ i ∈ s \ t, ∀ j ∈ t \ s, pderiv i (pderiv j p) = 0)
    (d : σ →₀ ℕ) (hd : p.coeff d ≠ 0) : d.support ⊆ s ∨ d.support ⊆ t := by
  by_contra hn
  push Not at hn
  obtain ⟨j, hj, hjs⟩ := Finset.not_subset.mp hn.1
  obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp hn.2
  have hdv := support_subset_vars_of_mem_support (mem_support_iff.mpr hd)
  have his : i ∈ s := by
    exact (Finset.mem_union.mp (hst (hdv hi))).resolve_right hit
  have hjt : j ∈ t := by
    exact (Finset.mem_union.mp (hst (hdv hj))).resolve_left hjs
  have hij : i ≠ j := fun he ↦ hjs (he ▸ his)
  exact hd (kp_mixed_coeff_zero p hij
    (h i (Finset.mem_sdiff.mpr ⟨his, hit⟩) j (Finset.mem_sdiff.mpr ⟨hjt, hjs⟩)) d
    (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj))

variable [CharZero K]

/-- Weight-one triangle additivity, with variable order `(x1, x3, x4, x13, x14)`.
The four mixed partials exclude every monomial meeting both triangles away from `x1`. -/
theorem kpWeight1_triangle_additivity (p : MvPolynomial (Fin 5) K)
    (h34 : pderiv 1 (pderiv 2 p) = 0) (h3_14 : pderiv 1 (pderiv 4 p) = 0)
    (h13_4 : pderiv 3 (pderiv 2 p) = 0) (h13_14 : pderiv 3 (pderiv 4 p) = 0) :
    ∃ A B : MvPolynomial (Fin 5) K,
      A.vars ⊆ {0, 1, 3} ∧ B.vars ⊆ {0, 2, 4} ∧ p = A + B := by
  refine ⟨kpPart {0, 1, 3} p, p - kpPart {0, 1, 3} p, kpPart_vars _ _, ?_, ?_⟩
  · apply kp_remainder_vars
    apply kp_support_dichotomy
    · intro i _
      fin_cases i <;> decide
    · intro i hi j hj
      fin_cases i <;> simp at hi
      all_goals fin_cases j <;> simp at hj
      all_goals assumption
  · abel

/-- Weight-two triangle additivity, with variable order `(x12, x13, x14, x123, x124)`.
The first term lives on the upper triangle and the other two on its incident edges. -/
theorem kpWeight2_triangle_additivity (p : MvPolynomial (Fin 5) K)
    (h13_14 : pderiv 1 (pderiv 2 p) = 0) (h13_124 : pderiv 1 (pderiv 4 p) = 0)
    (h14_123 : pderiv 2 (pderiv 3 p) = 0) (h13_123 : pderiv 1 (pderiv 3 p) = 0)
    (h14_124 : pderiv 2 (pderiv 4 p) = 0) :
    ∃ A B C : MvPolynomial (Fin 5) K,
      A.vars ⊆ {0, 3, 4} ∧ B.vars ⊆ {0, 1} ∧ C.vars ⊆ {0, 2} ∧ p = A + B + C := by
  let A := kpPart {0, 3, 4} p
  let q := p - A
  have hA : A.vars ⊆ {0, 3, 4} := kpPart_vars _ _
  have hq : q.vars ⊆ {0, 1, 2} := by
    apply kp_remainder_vars
    apply kp_support_dichotomy
    · intro i _
      fin_cases i <;> decide
    · intro i hi j hj
      fin_cases i <;> simp at hi
      all_goals fin_cases j <;> simp at hj
      all_goals rwa [pderiv_comm]
  have hA2 : pderiv 2 A = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    have := hA hm
    norm_num at this
  have hq12 : pderiv 1 (pderiv 2 q) = 0 := by
    dsimp [q]
    simp only [map_sub, hA2, sub_zero, h13_14]
  let B := kpPart {0, 1} q
  let C := q - B
  refine ⟨A, B, C, hA, kpPart_vars _ _, ?_, ?_⟩
  · apply kp_remainder_vars
    apply kp_support_dichotomy
    · convert hq using 1
      decide
    · intro i hi j hj
      fin_cases i <;> simp at hi
      fin_cases j <;> simp at hj
      exact hq12
  · dsimp [C, B, q]
    abel

end Separation

/-- Two distinct three-faces share a two-face exactly when their omitted directions differ.
The opposite pairs in our ordering are `(0,1)`, `(2,3)`, `(4,5)`, and `(6,7)`. -/
def kpFacesAdjacent (f g : Fin 8) : Prop := f.val / 2 ≠ g.val / 2

/-- Equality across every adjacent pair forces all eight face constants to agree.
This graph-theoretic statement holds for constants in any type. -/
theorem kpFaceConstants_gluing {α : Type*} (c : Fin 8 → α)
    (hc : ∀ f g, kpFacesAdjacent f g → c f = c g) : ∀ f g, c f = c g := by
  intro f g
  by_cases hfg : kpFacesAdjacent f g
  · exact hc f g hfg
  · have he : f.val / 2 = g.val / 2 := not_ne_iff.mp hfg
    by_cases hf : f.val / 2 = 0
    · exact (hc f 2 (by change f.val / 2 ≠ 1; omega)).trans
        (hc 2 g (by change 1 ≠ g.val / 2; omega))
    · exact (hc f 0 (by change f.val / 2 ≠ 0; exact hf)).trans
        (hc 0 g (by change 0 ≠ g.val / 2; omega))

end IntegrableSystems.Variational.VBKP
