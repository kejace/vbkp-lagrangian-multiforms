module

public import IntegrableSystems.Variational.VBKP.FormalKP4CubeUniqueness

/-!
# Formal primitives of hypersurface-closed KP forms

Coefficient Poincare integration and the continuous formal chain rule construct
an ambient density with prescribed differential modulo the normalized equation.
All constructions take place in the six-variable formal series ring.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace FormalKPPrimitive

open Finset MvPowerSeries FormalOctahedron
open scoped MvPowerSeries.WithPiTopology

variable {K : Type*} [Field K] [CharZero K]

/-- Euler integration of all homogeneous jets, assembled coefficientwise. -/
def poincare (p : Fin 6 → Series K) : Series K :=
  assemble (fun n ↦ octEulerPrimitive n (fun i ↦ jet n (p i)))

/-- Coefficient Poincare lemma for an ambient closed formal one-form. -/
theorem poincare_derivative (p : Fin 6 → Series K)
    (hp : ∀ i j, pderiv i (p j) = pderiv j (p i)) (i : Fin 6) :
    pderiv i (poincare p) = p i := by
  have hj (n : ℕ) (a b : Fin 6) :
      octExterior (fun i ↦ jet n (p i)) a b = 0 := by
    cases n with
    | zero => simp [octExterior, jet_zero]
    | succ n =>
      simp only [octExterior, jet_pderiv, hp a b, sub_self]
  ext d
  rw [poincare, coeff_pderiv_assemble,
    oct_euler_homotopy _ _ (fun i ↦ jet_homogeneous _ (p i)) (hj _)]
  simp [coeff_jet]

/-- Set the distinguished coordinate to zero, retaining all tangential series. -/
def project : Series K →ₐ[K] Series K :=
  rescaleAlgHom (fun i ↦ if i = 0 then 0 else 1)

omit [CharZero K] in
/-- Coefficients of the tangential restriction. -/
theorem coeff_project (P : Series K) (d : Fin 6 →₀ ℕ) :
    coeff d (project P) = if d 0 = 0 then coeff d P else 0 := by
  classical
  rw [project, rescaleAlgHom_apply, coeff_rescale]
  by_cases hd : d 0 = 0
  · rw [ite_eq_left hd]
    have hprod : d.prod (fun i n ↦ (if i = 0 then (0 : K) else 1) ^ n) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hi0 : i ≠ 0 := by intro he; subst i; simp [hd] at hi
      simp [hi0]
    rw [hprod, one_mul]
  · rw [ite_eq_right hd]
    have hprod : d.prod (fun i n ↦ (if i = 0 then (0 : K) else 1) ^ n) = 0 := by
      apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hd)
      simp [hd]
    rw [hprod, zero_mul]

omit [CharZero K] in
/-- The projected series is independent of the transverse coordinate. -/
theorem project_transverse (P : Series K) : pderiv 0 (project P) = 0 := by
  ext d
  simp [coeff_pderiv, coeff_project, Finsupp.add_apply]

omit [CharZero K] in
/-- Projection commutes with every tangential partial derivative. -/
theorem project_derivative (P : Series K) (i : Fin 6) (hi : i ≠ 0) :
    pderiv i (project P) = project (pderiv i P) := by
  ext d
  simp only [coeff_pderiv, coeff_project, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (Ne.symm hi), add_zero]
  split_ifs <;> simp

omit [CharZero K] in
/-- The transverse variable restricts to zero. -/
@[simp] theorem project_X_zero : project (X 0 : Series K) = 0 := by
  rw [project, rescaleAlgHom, substAlgHom_X]
  simp

omit [CharZero K] in
/-- Subtracting the restriction leaves a transverse multiple. -/
theorem transverse_dvd_sub_project (P : Series K) :
    (X 0 : Series K) ∣ P - project P := by
  apply X_dvd_iff.mpr
  intro d hd
  simp [coeff_project, hd]

omit [CharZero K] in
/-- Zero tangential restriction is exactly divisibility by the transverse variable. -/
theorem transverse_dvd_of_project_zero (P : Series K) (hP : project P = 0) :
    (X 0 : Series K) ∣ P := by
  simpa only [hP, sub_zero] using transverse_dvd_sub_project P

/-- Restrict a one-form tangentially, discarding its transverse component. -/
def tangent (p : Fin 6 → Series K) (i : Fin 6) : Series K :=
  if i = 0 then 0 else project (p i)

omit [CharZero K] in
/-- A form whose tangential curls restrict to zero has a closed tangential part. -/
theorem tangent_closed (p : Fin 6 → Series K)
    (hp : ∀ i j, i ≠ 0 → j ≠ 0 → project (curl p i j) = 0) :
    ∀ i j, pderiv i (tangent p j) = pderiv j (tangent p i) := by
  intro i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; rfl
    · simp [tangent, hj, project_transverse]
  · by_cases hj : j = 0
    · subst j; simp [tangent, hi, project_transverse]
    · simp only [tangent, ite_eq_right hi, ite_eq_right hj,
        project_derivative _ i hi, project_derivative _ j hj]
      exact sub_eq_zero.mp (by simpa only [curl, map_sub] using hp i j hi hj)

/-- The transverse first jet completes a tangential primitive to all components. -/
theorem straight_primitive (p : Fin 6 → Series K)
    (hp : ∀ i j, i ≠ 0 → j ≠ 0 → project (curl p i j) = 0) :
    ∃ H : Series K, ∀ i, (X 0 : Series K) ∣ pderiv i H - p i := by
  let M := poincare (tangent p)
  have hM := poincare_derivative (tangent p) (tangent_closed p hp)
  refine ⟨M + X 0 * project (p 0), fun i ↦ ?_⟩
  apply transverse_dvd_of_project_zero
  rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hM,
    map_sub, map_add, map_add, map_mul, map_mul, project_X_zero, zero_mul, zero_add]
  by_cases hi : i = 0
  · subst i
    simp only [tangent, ite_true, map_zero, pderiv_X_self, map_one,
      mul_one, zero_add]
    have hid : project (project (p 0)) = project (p 0) := by
      ext d; by_cases hd : d 0 = 0 <;> simp [coeff_project, hd]
    rw [hid, sub_self]
  · rw [pderiv_X_of_ne (Ne.symm hi), map_zero, mul_zero, add_zero]
    simp only [tangent, ite_eq_right hi]
    have hid : project (project (p i)) = project (p i) := by
      ext d; by_cases hd : d 0 = 0 <;> simp [coeff_project, hd]
    rw [hid, sub_self]

omit [CharZero K] in
/-- Formal mixed partials commute coefficient by coefficient. -/
theorem partial_comm (P : Series K) (i j : Fin 6) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  ext d
  simp only [coeff_pderiv, Finsupp.add_apply]
  by_cases h : i = j
  · subst j; rfl
  · simp [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h),
      add_right_comm d (Finsupp.single i 1), mul_right_comm]

/-- A continuous change of formal coordinates pulls back covectors. -/
def pullForm (e : Series K ≃ₐ[K] Series K) (p : Fin 6 → Series K)
    (i : Fin 6) : Series K :=
  ∑ a, e (p a) * pderiv i (e (X a))

omit [CharZero K] in
/-- Chain rule, expressed as the pullback of a gradient. -/
theorem pullForm_gradient [UniformSpace K] [DiscreteUniformity K]
    (e : Series K ≃ₐ[K] Series K) (he : Continuous e) (H : Series K) (i : Fin 6) :
    pullForm e (fun a ↦ pderiv a H) i = pderiv i (e H) := by
  exact (FormalCorner.continuous_endomorphism_chain_rule e.toAlgHom he H i).symm

omit [CharZero K] in
/-- Exterior differentiation commutes with continuous formal coordinate changes. -/
theorem pullForm_curl [UniformSpace K] [DiscreteUniformity K]
    (e : Series K ≃ₐ[K] Series K) (he : Continuous e)
    (p : Fin 6 → Series K) (i j : Fin 6) :
    curl (pullForm e p) i j =
      ∑ a, ∑ b, e (curl p a b) * pderiv i (e (X a)) * pderiv j (e (X b)) := by
  have hc (P : Series K) (k : Fin 6) : pderiv k (e P) =
      ∑ a, e (pderiv a P) * pderiv k (e (X a)) :=
    FormalCorner.continuous_endomorphism_chain_rule e.toAlgHom he P k
  have hd (i j : Fin 6) : pderiv i (pullForm e p j) =
      (∑ a, ∑ b, e (pderiv b (p a)) * pderiv i (e (X b)) *
        pderiv j (e (X a))) +
      ∑ a, e (p a) * pderiv i (pderiv j (e (X a))) := by
    simp only [pullForm, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [hc (p a) i, mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  rw [curl, hd, hd]
  simp only [curl, map_sub, sub_mul, sum_sub_distrib]
  have hm : (∑ a, e (p a) * pderiv i (pderiv j (e (X a)))) =
      ∑ a, e (p a) * pderiv j (pderiv i (e (X a))) := by
    apply sum_congr rfl
    intro a _
    rw [partial_comm]
  rw [hm]
  rw [add_sub_add_right_eq_sub]
  apply congrArg₂ (fun x y : Series K ↦ x - y)
  · rw [sum_comm]
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring

omit [CharZero K] in
/-- Closedness modulo a hypersurface is preserved by formal coordinate changes. -/
theorem pullForm_closed [UniformSpace K] [DiscreteUniformity K]
    (e : Series K ≃ₐ[K] Series K) (he : Continuous e)
    (F : Series K) (p : Fin 6 → Series K) (hp : Closed F p) :
    Closed (e F) (pullForm e p) := by
  obtain ⟨a, b, hab⟩ := hp
  refine ⟨pullForm e a, fun i j ↦
    ∑ v, ∑ w, e (b v w) * pderiv i (e (X v)) * pderiv j (e (X w)), ?_⟩
  intro i j
  rw [pullForm_curl e he, ← pullForm_gradient e he F i,
    ← pullForm_gradient e he F j]
  simp only [hab, map_add, map_sub, map_mul, pullForm, sum_mul, mul_sum,
    add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  apply congrArg₂ (fun x y : Series K ↦ x + y)
  · apply congrArg₂ (fun x y : Series K ↦ x - y)
    · rw [sum_comm]
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro w _
      ring
    · apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro w _
      ring
  · apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    ring

omit [CharZero K] in
/-- Pulling a covector back by inverse coordinate changes recovers it. -/
theorem pullForm_inverse [UniformSpace K] [DiscreteUniformity K]
    (e : Series K ≃ₐ[K] Series K) (he : Continuous e)
    (p : Fin 6 → Series K) (i : Fin 6) :
    pullForm e (pullForm e.symm p) i = p i := by
  have hx (b : Fin 6) :
      (∑ a, e (pderiv a (e.symm (X b))) * pderiv i (e (X a))) =
        pderiv i (X b : Series K) := by
    rw [← pullForm, pullForm_gradient e he, AlgEquiv.apply_symm_apply]
  simp only [pullForm, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ b, p b * ∑ a, e (pderiv a (e.symm (X b))) * pderiv i (e (X a)) := by
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      simp only [AlgEquiv.apply_symm_apply]
      ring
    _ = p i := by simp [hx, pderiv_X, Pi.single_apply]

omit [CharZero K] in
/-- Pulling back an error divisible by the transverse coordinate gives an error
in the original equation ideal. -/
theorem unstraighten_primitive [UniformSpace K] [DiscreteUniformity K]
    (e : Series K ≃ₐ[K] Series K) (he : Continuous e)
    (F : Series K) (hF : e (X 0) = F) (p : Fin 6 → Series K)
    (H : Series K)
    (hH : ∀ i, (X 0 : Series K) ∣ pderiv i H - pullForm e.symm p i) :
    ∀ i, F ∣ pderiv i (e H) - p i := by
  intro i
  rw [← pullForm_gradient e he, ← pullForm_inverse e he p i]
  simp only [pullForm, ← sum_sub_distrib, ← sub_mul, ← map_sub]
  apply Finset.dvd_sum
  intro a _
  obtain ⟨r, hr⟩ := hH a
  change F ∣ e (pderiv a H - pullForm e.symm p a) * pderiv i (e (X a))
  rw [hr, map_mul, hF]
  exact dvd_mul_right _ _ |>.mul_right _

/-- Every hypersurface-closed formal form has an ambient density primitive
modulo the hypersurface equation. Regularity is supplied by normalization. -/
theorem exists_primitive (F : Series K) (hF : Normalized F)
    (p : Fin 6 → Series K) (hp : Closed F p) :
    ∃ L : Series K, ∀ i, F ∣ pderiv i L - p i := by
  let : UniformSpace K := ⊥
  let e := formalStraightening 0 F hF.constant (normalized_unit hF 0)
  have he := formalStraightening_continuous 0 F hF.constant (normalized_unit hF 0)
  have hX : e (X 0) = F := formalStraightening_X _ _ _ _
  have hFX : e.symm F = X 0 := by rw [← hX, AlgEquiv.symm_apply_apply]
  have hc := pullForm_closed e.symm he.2 F p hp
  rw [hFX] at hc
  have ht (i j : Fin 6) (hi : i ≠ 0) (hj : j ≠ 0) :
      project (curl (pullForm e.symm p) i j) = 0 := by
    obtain ⟨a, b, hab⟩ := hc
    rw [hab, pderiv_X_of_ne (Ne.symm hi), pderiv_X_of_ne (Ne.symm hj)]
    simp
  obtain ⟨H, hH⟩ := straight_primitive (pullForm e.symm p) ht
  exact ⟨e H, unstraighten_primitive e he.1 F hX p H hH⟩

/-- The explicit KP LNQ derivative block is realized by a formal density. -/
theorem reference_primitive (D : FormalKP.CellData K) (f : Fin 8) :
    ∃ L : Series K, ∀ i, D.equation f ∣ pderiv i L - reference (D.kappa f) i :=
  exists_primitive (D.equation f) (D.normalized f)
    (reference (D.kappa f)) (D.reference_closed f)

/-- A fixed choice of formal LNQ reference densities, constructed for every face. -/
def density (D : FormalKP.CellData K) (f : Fin 8) : Series K :=
  (reference_primitive D f).choose

/-- The constructed reference density has the required derivative classes. -/
theorem density_derivative (D : FormalKP.CellData K) (f : Fin 8) (i : Fin 6) :
    D.equation f ∣ pderiv i (density D f) - reference (D.kappa f) i :=
  (reference_primitive D f).choose_spec i

end FormalKPPrimitive
end IntegrableSystems.Variational.VBKP

end
