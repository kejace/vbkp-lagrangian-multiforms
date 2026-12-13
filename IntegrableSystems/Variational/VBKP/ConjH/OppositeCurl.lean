module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic

/-!
# Explicit opposite-power curl correction

This is the algebraic core of design §5.1, before integration. The three
vector spaces are the degrees `n`, `n - 1`, and `n - 2`; they can be spaces
of homogeneous polynomials or tuples of such polynomials. Coordinates are
`Fin 11`, in the star's increasing decimal mask order. The finite power
index may include the opposite-pair index, so independence is imposed on
the actual tuple powers, rather than on powers from different pairs in
one polynomial ring.

The inputs are derivative commutation, the two power derivative formulas,
independence in the two lower degrees, and an expansion of the curl. The
correction is constructed by a separate coordinate pivot for each power.
No integration or solvability assumption is used. Membership of the top
powers in a boundary submodule proves preservation of the remainder.

The final lemmas give the annihilation repair R1: symmetry transfers an
annihilating direction to every gradient component. Euler's identity then
forces a positive homogeneous polynomial, or a tuple of them, to vanish.
The concrete opposite-space and boundary-space identifications remain
inputs to applications of this generic module.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeCurl

open scoped BigOperators

variable {K : Type*} [Field K]
variable {E F G : Type*}
variable [AddCommGroup E] [Module K E]
variable [AddCommGroup F] [Module K F]
variable [AddCommGroup G] [Module K G]
variable {A : Type*} [Fintype A]

/-- Coordinate curl of a vector-valued one-form. -/
def curl (D : Fin 11 → E →ₗ[K] F) (a : Fin 11 → E)
    (i j : Fin 11) : F := D i (a j) - D j (a i)

theorem curl_self (D : Fin 11 → E →ₗ[K] F) (a : Fin 11 → E)
    (i : Fin 11) : curl D a i i = 0 := sub_self _

theorem curl_swap (D : Fin 11 → E →ₗ[K] F) (a : Fin 11 → E)
    (i j : Fin 11) : curl D a j i = -curl D a i j := by
  simp only [curl]
  abel

/-- The cyclic identity uses only commuting second derivatives. -/
theorem curl_cyclic (D : Fin 11 → E →ₗ[K] F) (d : Fin 11 → F →ₗ[K] G)
    (commute : ∀ i j x, d i (D j x) = d j (D i x))
    (a : Fin 11 → E) (i j k : Fin 11) :
    d i (curl D a j k) + d j (curl D a k i) + d k (curl D a i j) = 0 := by
  simp only [curl, map_sub]
  rw [commute i j, commute j k, commute k i]
  abel

/-- The opposite lift's curl lies in the boundary/opposite intersection.
The symmetry assumption here is on the original gradient, not on the lift. -/
theorem curl_mem_intersection
    (D : Fin 11 → E →ₗ[K] F) (B O : Submodule K E) (B₁ O₁ : Submodule K F)
    (boundary_deriv : ∀ i x, x ∈ B → D i x ∈ B₁)
    (opposite_deriv : ∀ i x, x ∈ O → D i x ∈ O₁)
    (h a : Fin 11 → E) (symmetric : ∀ i j, D i (h j) = D j (h i))
    (ha : ∀ i, a i ∈ O) (remainder : ∀ i, h i - a i ∈ B)
    (i j : Fin 11) : curl D a i j ∈ B₁ ⊓ O₁ := by
  constructor
  · have hm := B₁.sub_mem (boundary_deriv i _ (remainder j))
      (boundary_deriv j _ (remainder i))
    have he : D i (h j - a j) - D j (h i - a i) = -curl D a i j := by
      simp only [map_sub, curl]
      rw [symmetric i j]
      abel
    rw [he] at hm
    exact (B₁.neg_mem_iff).mp hm
  · exact O₁.sub_mem (opposite_deriv i _ (ha j)) (opposite_deriv j _ (ha i))

/-- The intersection computation supplies a curl expansion; this requires
only containment in the power span, not a choice of coefficient function. -/
theorem curl_expansion_of_intersection
    (D : Fin 11 → E →ₗ[K] F) (B O : Submodule K E) (B₁ O₁ : Submodule K F)
    (boundary_deriv : ∀ i x, x ∈ B → D i x ∈ B₁)
    (opposite_deriv : ∀ i x, x ∈ O → D i x ∈ O₁)
    (Q : A → F) (intersection : B₁ ⊓ O₁ ≤ Submodule.span K (Set.range Q))
    (h a : Fin 11 → E) (symmetric : ∀ i j, D i (h j) = D j (h i))
    (ha : ∀ i, a i ∈ O) (remainder : ∀ i, h i - a i ∈ B)
    (i j : Fin 11) : ∃ c : A → K, curl D a i j = ∑ v, c v • Q v := by
  have hm := intersection
    (curl_mem_intersection D B O B₁ O₁ boundary_deriv opposite_deriv h a symmetric ha
      remainder i j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  exact ⟨c, hc.symm⟩

/-- Uniqueness of coefficients in a finite independent family. -/
theorem coefficients_unique (Q : A → F) (independent : LinearIndependent K Q)
    (x y : A → K) (h : ∑ u, x u • Q u = ∑ u, y u • Q u) : x = y := by
  apply funext
  have hz : ∑ u, (x u - y u) • Q u = 0 := by
    simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h
  intro u
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp independent) _ hz u)

/-- The unique expansion coefficients inherit antisymmetry. -/
theorem coefficients_swap (D : Fin 11 → E →ₗ[K] F) (a : Fin 11 → E)
    (Q : A → F) (independent : LinearIndependent K Q)
    (c : Fin 11 → Fin 11 → A → K)
    (expansion : ∀ i j, curl D a i j = ∑ u, c i j u • Q u)
    (i j : Fin 11) (u : A) : c j i u = -c i j u := by
  have h : (c j i) = fun v => -c i j v := coefficients_unique Q independent _ _ (by
    rw [← expansion, curl_swap, expansion]
    simp only [neg_smul, Finset.sum_neg_distrib])
  exact congrFun h u

theorem coefficients_self (D : Fin 11 → E →ₗ[K] F) (a : Fin 11 → E)
    (Q : A → F) (independent : LinearIndependent K Q)
    (c : Fin 11 → Fin 11 → A → K)
    (expansion : ∀ i j, curl D a i j = ∑ u, c i j u • Q u)
    (i : Fin 11) (u : A) : c i i u = 0 := by
  apply (Fintype.linearIndependent_iff.mp independent) (c i i)
  rw [← expansion, curl_self]

/-- Independence in degree `n - 2` extracts the coefficientwise cyclic identity.
The scalar `m` is `n - 1` in the homogeneous polynomial application. -/
theorem coefficients_cyclic
    (D : Fin 11 → E →ₗ[K] F) (d : Fin 11 → F →ₗ[K] G)
    (commute : ∀ i j x, d i (D j x) = d j (D i x))
    (a : Fin 11 → E) (Q : A → F) (R : A → G)
    (independent : LinearIndependent K R)
    (u : A → Fin 11 → K) (m : K) (hm : m ≠ 0)
    (power_deriv : ∀ i v, d i (Q v) = (m * u v i) • R v)
    (c : Fin 11 → Fin 11 → A → K)
    (expansion : ∀ i j, curl D a i j = ∑ v, c i j v • Q v)
    (i j k : Fin 11) (v : A) :
    u v i * c j k v + u v j * c k i v + u v k * c i j v = 0 := by
  have hc := curl_cyclic D d commute a i j k
  simp_rw [expansion, map_sum, map_smul, power_deriv, smul_smul] at hc
  have hs : ∑ v, (c j k v * (m * u v i) + c k i v * (m * u v j) +
      c i j v * (m * u v k)) • R v = 0 := by
    simpa only [add_smul, Finset.sum_add_distrib] using hc
  have hv := (Fintype.linearIndependent_iff.mp independent) _ hs v
  have he : m * (u v i * c j k v + u v j * c k i v + u v k * c i j v) = 0 := by
    calc
      _ = c j k v * (m * u v i) + c k i v * (m * u v j) +
          c i j v * (m * u v k) := by ring
      _ = 0 := hv
  exact (mul_eq_zero.mp he).resolve_left hm

omit [Fintype A] in
/-- A coordinate pivot solves each scalar alternating cocycle explicitly. -/
theorem pivot_identity (u : A → Fin 11 → K)
    (c : Fin 11 → Fin 11 → A → K)
    (swap : ∀ i j v, c j i v = -c i j v)
    (cyclic : ∀ i j k v,
      u v i * c j k v + u v j * c k i v + u v k * c i j v = 0)
    (pivot : A → Fin 11) (nonzero : ∀ v, u v (pivot v) ≠ 0)
    (i j : Fin 11) (v : A) :
    u v i * (c (pivot v) j v / u v (pivot v)) -
      u v j * (c (pivot v) i v / u v (pivot v)) = c i j v := by
  have h := cyclic (pivot v) i j v
  rw [swap (pivot v) j v] at h
  field_simp [nonzero v]
  linear_combination -h

/-- The correction in degree `n`, with a different pivot for every power. -/
def correction (P : A → E) (u : A → Fin 11 → K)
    (c : Fin 11 → Fin 11 → A → K) (pivot : A → Fin 11) (n : K)
    (j : Fin 11) : E := ∑ v, (c (pivot v) j v / (n * u v (pivot v))) • P v

/-- The derivative of the explicit correction has the prescribed coefficient. -/
theorem derivative_correction
    (D : Fin 11 → E →ₗ[K] F) (P : A → E) (Q : A → F)
    (u : A → Fin 11 → K) (c : Fin 11 → Fin 11 → A → K)
    (pivot : A → Fin 11)
    (n : K) (hn : n ≠ 0)
    (power_deriv : ∀ i v, D i (P v) = (n * u v i) • Q v)
    (i j : Fin 11) :
    D i (correction P u c pivot n j) =
      ∑ v, (u v i * (c (pivot v) j v / u v (pivot v))) • Q v := by
  simp only [correction, map_sum, map_smul, power_deriv, smul_smul]
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  field_simp

/-- The constructed correction has exactly the original curl. -/
theorem correction_curl
    (D : Fin 11 → E →ₗ[K] F) (a : Fin 11 → E)
    (P : A → E) (Q : A → F) (u : A → Fin 11 → K)
    (c : Fin 11 → Fin 11 → A → K)
    (expansion : ∀ i j, curl D a i j = ∑ v, c i j v • Q v)
    (swap : ∀ i j v, c j i v = -c i j v)
    (cyclic : ∀ i j k v,
      u v i * c j k v + u v j * c k i v + u v k * c i j v = 0)
    (pivot : A → Fin 11) (nonzero : ∀ v, u v (pivot v) ≠ 0)
    (n : K) (hn : n ≠ 0)
    (power_deriv : ∀ i v, D i (P v) = (n * u v i) • Q v)
    (i j : Fin 11) : curl D (correction P u c pivot n) i j = curl D a i j := by
  rw [curl, derivative_correction D P Q u c pivot n hn power_deriv,
    derivative_correction D P Q u c pivot n hn power_deriv,
    expansion, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [← sub_smul, pivot_identity u c swap cyclic pivot nonzero]

/-- Subtracting the correction gives a symmetric coordinate Jacobian. -/
theorem corrected_curl_zero
    (D : Fin 11 → E →ₗ[K] F) (a b : Fin 11 → E)
    (h : ∀ i j, curl D b i j = curl D a i j) (i j : Fin 11) :
    curl D (fun k => a k - b k) i j = 0 := by
  have h' := h i j
  simp only [curl, map_sub] at h' ⊢
  calc
    _ = (D i (a j) - D j (a i)) - (D i (b j) - D j (b i)) := by abel
    _ = 0 := sub_eq_zero.mpr h'.symm

theorem correction_mem (B : Submodule K E) (P : A → E)
    (powers_mem : ∀ v, P v ∈ B) (u : A → Fin 11 → K)
    (c : Fin 11 → Fin 11 → A → K) (pivot : A → Fin 11) (n : K)
    (j : Fin 11) : correction P u c pivot n j ∈ B := by
  exact B.sum_mem fun v _ => B.smul_mem _ (powers_mem v)

/-- Boundary remainders survive subtraction of a correction in the boundary. -/
theorem remainder_mem (B : Submodule K E) (h a b : Fin 11 → E)
    (remainder : ∀ i, h i - a i ∈ B) (hb : ∀ i, b i ∈ B) (i : Fin 11) :
    h i - (a i - b i) ∈ B := by
  have he : h i - (a i - b i) = (h i - a i) + b i := by abel
  rw [he]
  exact B.add_mem (remainder i) (hb i)

/-- Full curl correction, before Euler integration. All hypotheses are
finite linear derivative and power data; curl solvability is a conclusion. -/
theorem exists_corrected_lift
    (D : Fin 11 → E →ₗ[K] F) (d : Fin 11 → F →ₗ[K] G)
    (commute : ∀ i j x, d i (D j x) = d j (D i x))
    (B O : Submodule K E) (h a : Fin 11 → E)
    (ha : ∀ i, a i ∈ O) (remainder : ∀ i, h i - a i ∈ B)
    (P : A → E) (Q : A → F) (R : A → G)
    (powers_boundary : ∀ v, P v ∈ B) (powers_opposite : ∀ v, P v ∈ O)
    (independentQ : LinearIndependent K Q) (independentR : LinearIndependent K R)
    (u : A → Fin 11 → K) (n m : K) (hn : n ≠ 0) (hm : m ≠ 0)
    (top_deriv : ∀ i v, D i (P v) = (n * u v i) • Q v)
    (lower_deriv : ∀ i v, d i (Q v) = (m * u v i) • R v)
    (expansion : ∀ i j, ∃ c : A → K, curl D a i j = ∑ v, c v • Q v)
    (nonzero : ∀ v, ∃ i, u v i ≠ 0) :
    ∃ a' : Fin 11 → E, (∀ i, a' i ∈ O) ∧
      (∀ i, h i - a' i ∈ B) ∧ (∀ i j, curl D a' i j = 0) := by
  classical
  choose c expansion using expansion
  choose pivot hp using nonzero
  have swap := coefficients_swap D a Q independentQ c expansion
  have cyclic := coefficients_cyclic D d commute a Q R independentR u m hm lower_deriv
    c expansion
  let b := correction P u c pivot n
  refine ⟨fun i => a i - b i, ?_, ?_, ?_⟩
  · intro i
    exact O.sub_mem (ha i) (correction_mem O P powers_opposite u c pivot n i)
  · exact remainder_mem B h a b remainder
      (correction_mem B P powers_boundary u c pivot n)
  · exact corrected_curl_zero D a b
      (correction_curl D a P Q u c expansion swap cyclic pivot hp n hn top_deriv)

/-- Design §5.1 in degree `n ≥ 4`. Here `P`, `Q`, and `R` are indexed
powers in degrees `n`, `n - 1`, and `n - 2`. The intersection and
independence inputs are exactly the lower-degree opposite-space facts;
the expansion and the corrected lift are both constructed in the proof. -/
theorem degree_curl_correction [CharZero K] (n : ℕ) (degree : 4 ≤ n)
    (D : Fin 11 → E →ₗ[K] F) (d : Fin 11 → F →ₗ[K] G)
    (commute : ∀ i j x, d i (D j x) = d j (D i x))
    (B O : Submodule K E) (B₁ O₁ : Submodule K F)
    (boundary_deriv : ∀ i x, x ∈ B → D i x ∈ B₁)
    (opposite_deriv : ∀ i x, x ∈ O → D i x ∈ O₁)
    (h a : Fin 11 → E) (symmetric : ∀ i j, D i (h j) = D j (h i))
    (ha : ∀ i, a i ∈ O) (remainder : ∀ i, h i - a i ∈ B)
    (P : A → E) (Q : A → F) (R : A → G)
    (powers_boundary : ∀ v, P v ∈ B) (powers_opposite : ∀ v, P v ∈ O)
    (intersection : B₁ ⊓ O₁ ≤ Submodule.span K (Set.range Q))
    (independentQ : LinearIndependent K Q) (independentR : LinearIndependent K R)
    (u : A → Fin 11 → K)
    (top_deriv : ∀ i v, D i (P v) = ((n : K) * u v i) • Q v)
    (lower_deriv : ∀ i v, d i (Q v) = (((n - 1 : ℕ) : K) * u v i) • R v)
    (nonzero : ∀ v, ∃ i, u v i ≠ 0) :
    ∃ a' : Fin 11 → E, (∀ i, a' i ∈ O) ∧
      (∀ i, h i - a' i ∈ B) ∧ (∀ i j, curl D a' i j = 0) := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : ((n - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact exists_corrected_lift D d commute B O h a ha remainder P Q R powers_boundary
    powers_opposite independentQ independentR u (n : K) ((n - 1 : ℕ) : K) hn hm
    top_deriv lower_deriv
    (curl_expansion_of_intersection D B O B₁ O₁ boundary_deriv opposite_deriv Q intersection
      h a symmetric ha remainder) nonzero

/-- Directional derivative in the fixed star coordinate basis. -/
def directional (D : Fin 11 → E →ₗ[K] F) (t : Fin 11 → K) (x : E) : F :=
  ∑ i, t i • D i x

/-- Symmetry moves an annihilating direction to each coordinate derivative. -/
theorem annihilation_gradient (D : Fin 11 → E →ₗ[K] F)
    (a : Fin 11 → E) (symmetric : ∀ i j, D i (a j) = D j (a i))
    (t : Fin 11 → K) (annihilates : ∀ i, directional D t (a i) = 0)
    (j : Fin 11) : D j (∑ i, t i • a i) = 0 := by
  simp only [map_sum, map_smul]
  simp_rw [symmetric j]
  exact annihilates j

/-- R1 with an explicit positive-degree gradient test. The polynomial test
is proved below using Euler, rather than postulated in that representation. -/
theorem annihilation_of_gradient_test (D : Fin 11 → E →ₗ[K] F)
    (a : Fin 11 → E) (H : Submodule K E) (ha : ∀ i, a i ∈ H)
    (gradient_test : ∀ x ∈ H, (∀ i, D i x = 0) → x = 0)
    (symmetric : ∀ i j, D i (a j) = D j (a i))
    (t : Fin 11 → K) (annihilates : ∀ i, directional D t (a i) = 0) :
    ∑ i, t i • a i = 0 := by
  apply gradient_test _ (H.sum_mem fun i _ => H.smul_mem _ (ha i))
  exact annihilation_gradient D a symmetric t annihilates

/-- Euler supplies the positive homogeneous gradient test required by R1. -/
theorem homogeneous_eq_zero_of_pderiv_eq_zero [CharZero K] {r n : ℕ}
    (p : MvPolynomial (Fin r) K) (homogeneous : p.IsHomogeneous n)
    (positive : 0 < n) (derivatives : ∀ i, MvPolynomial.pderiv i p = 0) : p = 0 := by
  have he := homogeneous.sum_X_mul_pderiv
  simp only [derivatives, mul_zero, Finset.sum_const_zero] at he
  have hn : n ≠ 0 := Nat.ne_of_gt positive
  exact (smul_eq_zero.mp he.symm).resolve_left hn

/-- R1 for ordinary partial derivatives of homogeneous polynomials. -/
theorem polynomial_annihilation [CharZero K] {n : ℕ}
    (a : Fin 11 → MvPolynomial (Fin 11) K)
    (homogeneous : ∀ i, (a i).IsHomogeneous n) (positive : 0 < n)
    (symmetric : ∀ i j, MvPolynomial.pderiv i (a j) = MvPolynomial.pderiv j (a i))
    (t : Fin 11 → K)
    (annihilates : ∀ j, ∑ i, t i • MvPolynomial.pderiv i (a j) = 0) :
    ∑ i, t i • a i = 0 := by
  refine homogeneous_eq_zero_of_pderiv_eq_zero _ ?_ positive ?_
  · exact (MvPolynomial.homogeneousSubmodule (Fin 11) K n).sum_mem
      fun i _ => (MvPolynomial.homogeneousSubmodule (Fin 11) K n).smul_mem _ (homogeneous i)
  · intro j
    simp only [map_sum, Derivation.map_smul]
    simp_rw [symmetric j]
    exact annihilates j

/-- R1 acts separately in each opposite pair, without a finite slot hypothesis. -/
theorem polynomial_tuple_annihilation [CharZero K] {L : Type*} {n : ℕ}
    (a : Fin 11 → L → MvPolynomial (Fin 11) K)
    (homogeneous : ∀ i l, (a i l).IsHomogeneous n) (positive : 0 < n)
    (symmetric : ∀ i j l,
      MvPolynomial.pderiv i (a j l) = MvPolynomial.pderiv j (a i l))
    (t : Fin 11 → K)
    (annihilates : ∀ j l, ∑ i, t i • MvPolynomial.pderiv i (a j l) = 0) :
    ∀ l, ∑ i, t i • a i l = 0 := by
  intro l
  exact polynomial_annihilation (fun i => a i l) (fun i => homogeneous i l) positive
    (fun i j => symmetric i j l) t (fun j => annihilates j l)

end IntegrableSystems.Variational.VBKP.ConjH.OppositeCurl
