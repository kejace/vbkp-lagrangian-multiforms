module

public import IntegrableSystems.Variational.VBKP.ConjH.WitnessBoundary

/-!
# Normal divisibility on the actual face tangent hyperplanes

A polynomial vanishing on the common linear star vanishes on the entire
face tangent hyperplane, because the actual face projection is surjective.
A polynomial retraction onto that hyperplane then proves divisibility by
its ordinary linear normal. Taking a homogeneous component gives a quotient
of one lower degree.

The signed-sum consequence is the structural input to design §3 O: subtract
an ambient boundary lift, divide the remainder on each face, and use the
vanishing signed ambient sum of the lift. This module contains no finite
matrix assertion and requires no injectivity assumption on the semantic W.

All local variables are increasing decimal masks; the distinguished coordinate
in the elementary division argument is local mask zero. The ambient embeddings
and signs are the committed `MaskCharts` conventions.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.NormalDivisibility

open MvPolynomial Finset
open FacePrimitiveSupport (normal)

noncomputable section

variable {K : Type*} [Field K]

/-- A linear polynomial retraction onto the hyperplane of `normal n`.
Only the zero coordinate changes; its slope must be nonzero for the
retraction to have image in the hyperplane. -/
def retract (n : Fin 8 → K) (i : Fin 8) : MvPolynomial (Fin 8) K :=
  X i - C (if i = 0 then (n 0)⁻¹ else 0) * normal n

/-- Each coordinate changes by a multiple of the ordinary normal. -/
theorem normal_dvd_X_sub_retract (n : Fin 8 → K) (i : Fin 8) :
    normal n ∣ X i - retract n i := by
  refine ⟨C (if i = 0 then (n 0)⁻¹ else 0), ?_⟩
  dsimp [retract]
  ring

/-- Substitution by a map congruent to the coordinates modulo a polynomial
preserves every polynomial modulo that same divisor. -/
theorem dvd_sub_aeval {σ : Type*} (N : MvPolynomial σ K)
    (u : σ → MvPolynomial σ K) (hu : ∀ i, N ∣ X i - u i)
    (P : MvPolynomial σ K) : N ∣ P - aeval u P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simpa only [map_add, add_sub_add_comm] using dvd_add hP hQ
  | mul_X P i hP =>
    rw [map_mul, aeval_X]
    have he : P * X i - aeval u P * u i =
        (P - aeval u P) * X i + aeval u P * (X i - u i) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right (hu i) _)

/-- Division with remainder given by the explicit linear retraction. -/
theorem normal_dvd_sub_retract (n : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    normal n ∣ P - aeval (retract n) P :=
  dvd_sub_aeval _ _ (normal_dvd_X_sub_retract n) P

/-- Evaluating the normal is the ordinary tangent equation. -/
theorem eval_normal (n y : Fin 8 → K) :
    eval y (normal n) = ∑ i, n i * y i := by
  simp [normal]

/-- Evaluation of the retraction on an arbitrary ambient vector. -/
theorem eval_retract (n y : Fin 8 → K) (i : Fin 8) :
    eval y (retract n i) =
      y i - (if i = 0 then (n 0)⁻¹ else 0) * eval y (normal n) := by
  simp [retract]

/-- Every value of the retraction lies in the tangent hyperplane. -/
theorem retract_tangent (n : Fin 8 → K) (hn : n 0 ≠ 0) (y : Fin 8 → K) :
    ∑ i, n i * eval y (retract n i) = 0 := by
  simp only [eval_retract, mul_sub, sum_sub_distrib]
  have he : (∑ i : Fin 8,
      n i * ((if i = 0 then (n 0)⁻¹ else 0) * eval y (normal n))) =
      eval y (normal n) := by
    simp [mul_ite, hn]
  rw [he, eval_normal, sub_self]

/-- Evaluation commutes with polynomial substitution, in the usual field-valued
form needed to use tangent-hyperplane surjectivity. -/
theorem eval_aeval {σ τ : Type*} (y : τ → K)
    (u : σ → MvPolynomial τ K) (P : MvPolynomial σ K) :
    eval y (aeval u P) = eval (fun i => eval y (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, eval_X, hP]

variable [CharZero K]

/-- A polynomial that vanishes on a regular linear hyperplane is divisible
by its defining normal. No homogeneity is needed in this division step. -/
theorem normal_dvd_of_eval_zero (n : Fin 8 → K) (hn : n 0 ≠ 0)
    (P : MvPolynomial (Fin 8) K)
    (hP : ∀ y : Fin 8 → K, (∑ i, n i * y i) = 0 → eval y P = 0) :
    normal n ∣ P := by
  have hz : aeval (retract n) P = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [eval_aeval, map_zero]
    exact hP _ (retract_tangent n hn y)
  simpa only [hz, sub_zero] using normal_dvd_sub_retract n P

omit [CharZero K] in
/-- A homogeneous polynomial divisible by a homogeneous linear form has
an explicitly homogeneous quotient in every positive degree. -/
theorem exists_homogeneous_quotient {σ : Type*}
    {N P : MvPolynomial σ K} {d : ℕ} (hd : 0 < d)
    (hN : N.IsHomogeneous 1) (hP : P.IsHomogeneous d) (hdiv : N ∣ P) :
    ∃ q : MvPolynomial σ K, q.IsHomogeneous (d - 1) ∧ P = N * q := by
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨homogeneousComponent (d - 1) q, homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hc := congrArg (homogeneousComponent d) hq
  rw [homogeneousComponent_eq_self hP] at hc
  have hm : homogeneousComponent d (N * q) = N * homogeneousComponent (d - 1) q := by
    rw [mul_comm N q]
    have h := weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hN
      (show 1 ≤ d by omega) (f := q)
    simpa only [homogeneousComponent, mul_comm] using h
  exact hc.trans hm

/-- Restriction of one actual face polynomial to the common linear star. -/
abbrev faceRestriction (f : Fin 8) (P : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 11) K :=
  aeval (NormalPowers.linearCoordinates (fun a i =>
    BoundaryProlongation.slopeMatrix WitnessTangent.dx a (MaskCharts.faceMask f i))) P

omit [CharZero K] in
/-- The single-polynomial interface agrees literally with tuple restriction. -/
theorem faceRestriction_eq (P : BoundaryProlongation.FaceTuple K) (f : Fin 8) :
    faceRestriction f (P f) = BoundaryProlongation.restriction WitnessTangent.dx P f := rfl

/-- A vanishing global restriction vanishes on every vector of the actual
face tangent hyperplane. Surjectivity is proved at the committed witness. -/
theorem eval_zero_of_faceRestriction_zero (f : Fin 8)
    {P : MvPolynomial (Fin 8) K} (hr : faceRestriction f P = 0)
    (y : Fin 8 → K) (hy : ∑ i, WitnessTangent.slope f i * y i = 0) :
    eval y P = 0 := by
  obtain ⟨t, ht⟩ := WitnessTangent.faceMap_lift f y hy
  have he := congrArg (eval t) hr
  rw [faceRestriction, eval_aeval, map_zero] at he
  have hu : (fun i => eval t
      (NormalPowers.linearCoordinates (fun a j =>
        BoundaryProlongation.slopeMatrix WitnessTangent.dx a (MaskCharts.faceMask f j)) i)) =
      y := by
    funext i
    rw [CubicRestriction.eval_linearCoordinates]
    change NormalPowers.projectDirection
      (BoundaryProlongation.slopeMatrix WitnessTangent.dx) t (MaskCharts.faceMask f i) = y i
    rw [BoundaryProlongation.projectDirection_slopeMatrix]
    exact ht i
  simpa only [hu] using he

/-- Unrestricted-degree divisibility on each actual face, with no finite
certificate or additional geometric assumption. -/
theorem normal_dvd_of_faceRestriction_zero (f : Fin 8)
    {P : MvPolynomial (Fin 8) K} (hr : faceRestriction f P = 0) :
    normal (WitnessTangent.slope f) ∣ P :=
  normal_dvd_of_eval_zero _ (WitnessTangent.slope_ne_zero f 0) P
    (eval_zero_of_faceRestriction_zero f hr)

/-- Positive-degree homogeneous normal division at the actual witness. -/
theorem homogeneous_normal_division (f : Fin 8) {d : ℕ} (hd : 0 < d)
    {P : MvPolynomial (Fin 8) K} (hP : P.IsHomogeneous d)
    (hr : faceRestriction f P = 0) :
    ∃ q : MvPolynomial (Fin 8) K, q.IsHomogeneous (d - 1) ∧
      P = normal (WitnessTangent.slope f) * q :=
  exists_homogeneous_quotient hd (FacePrimitiveSupport.normal_homogeneous _) hP
    (normal_dvd_of_faceRestriction_zero f hr)

/-- The cubic-base prerequisite in design §3 O. -/
theorem cubic_normal_division (f : Fin 8)
    {P : MvPolynomial (Fin 8) K} (hP : P.IsHomogeneous 3)
    (hr : faceRestriction f P = 0) :
    ∃ q : MvPolynomial (Fin 8) K, q.IsHomogeneous 2 ∧
      P = normal (WitnessTangent.slope f) * q :=
  homogeneous_normal_division f (by decide) hP hr

/-- Boundary membership of restricted homogeneous ambient lifts puts their
signed ambient sum in the sum of the face-normal multiples. The boundary
representative is supplied by membership in the actual submodule B. -/
theorem signedSum_eq_normal_multiples {d : ℕ} (hd : 0 < d)
    (P : BoundaryProlongation.FaceTuple K) (hP : ∀ f, (P f).IsHomogeneous d)
    (hB : (fun f => BoundaryProlongation.restriction WitnessTangent.dx P f) ∈
      WitnessBoundary.B d) :
    ∃ q : BoundaryProlongation.FaceTuple K,
      (∀ f, (q f).IsHomogeneous (d - 1)) ∧
      AmbientCancellation.signedSum P = AmbientCancellation.signedSum
        (fun f => normal (WitnessTangent.slope f) * q f) := by
  obtain ⟨A, hA, hrA⟩ := WitnessBoundary.mem_B_iff.mp hB
  have hdiv (f : Fin 8) : ∃ q : MvPolynomial (Fin 8) K,
      q.IsHomogeneous (d - 1) ∧
        (P - A) f = normal (WitnessTangent.slope f) * q := by
    apply homogeneous_normal_division f hd ((hP f).sub (hA.1 f))
    change BoundaryProlongation.restriction WitnessTangent.dx (P - A) f = 0
    rw [BoundaryProlongation.restriction_sub, hrA f, sub_self]
  choose q hq heq using hdiv
  refine ⟨q, hq, ?_⟩
  have hs : AmbientCancellation.signedSum (P - A) = AmbientCancellation.signedSum P := by
    have hz := BoundaryProlongation.cycle_signedSum hA
    simp only [AmbientCancellation.signedSum] at hz ⊢
    simp only [Pi.sub_apply, map_sub, smul_sub, sum_sub_distrib, hz, sub_zero]
  rw [← hs]
  exact congrArg AmbientCancellation.signedSum (funext heq)

/-- Cubic ambient lifts of an actual boundary have a signed sum represented
by ordinary face normals times homogeneous quadratics. -/
theorem cubic_signedSum_eq_normal_multiples
    (P : BoundaryProlongation.FaceTuple K) (hP : ∀ f, (P f).IsHomogeneous 3)
    (hB : (fun f => BoundaryProlongation.restriction WitnessTangent.dx P f) ∈
      WitnessBoundary.B 3) :
    ∃ q : BoundaryProlongation.FaceTuple K,
      (∀ f, (q f).IsHomogeneous 2) ∧
      AmbientCancellation.signedSum P = AmbientCancellation.signedSum
        (fun f => normal (WitnessTangent.slope f) * q f) :=
  signedSum_eq_normal_multiples (by decide) P hP hB

end

end IntegrableSystems.Variational.VBKP.ConjH.NormalDivisibility
