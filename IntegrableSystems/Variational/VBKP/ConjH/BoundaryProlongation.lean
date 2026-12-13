module

public import IntegrableSystems.Variational.VBKP.ConjH.AmbientCancellation

/-!
# Prolongation of actual ambient boundaries

This is design §5.2 with its derivative-lifting hypothesis stated only on
the eleven coordinate directions. The lifts are extended linearly. Their
ambient projected derivatives are symmetric because their difference is an
ambient cycle of degree at least three whose restriction vanishes. Thus
symmetry, descent to a face tangent space, and existence of a primitive are
conclusions, rather than extra hypotheses.

The only finite input is injectivity of simultaneous ambient restriction in
degree three. The common tangent map is injective, satisfies all eight face
equations, and has nonzero slopes. All masks and signs are the committed
`MaskCharts` conventions: increasing local masks and signs `-++- -++-`.
The conclusion identifies the primitive with the given homogeneous star
tuple by equality of ordinary partial derivatives.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.BoundaryProlongation

open MvPolynomial Finset
open FacePrimitiveSupport (SquareSupported)
open NormalPowers (derivative AmbientCycle ambientRestriction ambientDirectional)

variable {K : Type*} [Field K]

/-- The common eleven-dimensional space, with the prescribed star order. -/
abbrev Star (K : Type*) := Fin 11 → K

/-- Eight original ambient face polynomials, before tangent restriction. -/
abbrev FaceTuple (K : Type*) [CommSemiring K] := Fin 8 → MvPolynomial (Fin 8) K

/-- The matrix of a common tangent map in the ordinary coordinate basis. -/
def slopeMatrix (dx : Star K →ₗ[K] (Fin 16 → K)) (a : Fin 11) : Fin 16 → K :=
  dx (Pi.single a 1)

/-- Square-supported cycles with the actual increasing-mask embeddings and signs. -/
abbrev Cycle (d : ℕ) (P : FaceTuple K) : Prop :=
  AmbientCycle MaskCharts.faceMask (MaskCharts.faceSign (K := K)) d P

/-- Simultaneous linear restriction to the common star coordinates. -/
abbrev restriction (dx : Star K →ₗ[K] (Fin 16 → K)) (P : FaceTuple K)
    (f : Fin 8) : MvPolynomial (Fin 11) K :=
  ambientRestriction MaskCharts.faceMask (slopeMatrix dx) P f

/-- The sole finite injectivity input to boundary prolongation. -/
def InjectiveThree (dx : Star K →ₗ[K] (Fin 16 → K)) : Prop :=
  ∀ P : FaceTuple K, Cycle 3 P → (∀ f, restriction dx P f = 0) → P = 0

/-- The matrix and bundled tangent map project every direction identically. -/
theorem projectDirection_slopeMatrix (dx : Star K →ₗ[K] (Fin 16 → K))
    (t : Star K) (v : Fin 16) :
    NormalPowers.projectDirection (slopeMatrix dx) t v = dx t v := by
  have ht : (∑ a : Fin 11, t a • Pi.single a (1 : K)) = t := by
    ext i
    simp [Pi.single_apply, apply_ite]
  have h := congrArg (fun u => dx u v) ht
  simpa [NormalPowers.projectDirection, slopeMatrix, map_sum] using h

/-- Coordinate differentiation is ordinary partial differentiation. -/
theorem derivative_coordinate {r : ℕ} (i : Fin r) (p : MvPolynomial (Fin r) K) :
    derivative (Pi.single i (1 : K)) p = pderiv i p := by
  simp [NormalPowers.derivative_apply, Pi.single_apply, apply_ite, ite_mul]

/-- Constant-coefficient derivatives commute in the original polynomial ring. -/
theorem derivative_comm {r : ℕ} (s t : Fin r → K) (p : MvPolynomial (Fin r) K) :
    derivative s (derivative t p) = derivative t (derivative s p) := by
  simp only [NormalPowers.derivative_apply, map_sum, pderiv_C_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pderiv_comm]
  ring

/-- The matrix-based ambient derivative is the committed geometric face derivative. -/
theorem ambientDirectional_eq (dx : Star K →ₗ[K] (Fin 16 → K))
    (t : Star K) (P : FaceTuple K) (f : Fin 8) :
    ambientDirectional MaskCharts.faceMask (slopeMatrix dx) t P f =
      FacePrimitiveSupport.directional (TangentStars.faceMap dx f t) (P f) := by
  simp only [ambientDirectional, projectDirection_slopeMatrix,
    NormalPowers.derivative_face]
  rfl

/-- The chain rule for restriction uses one common ambient direction on every face. -/
theorem restriction_directional (dx : Star K →ₗ[K] (Fin 16 → K))
    (t : Star K) (P : FaceTuple K) (f : Fin 8) :
    restriction dx (ambientDirectional MaskCharts.faceMask (slopeMatrix dx) t P) f =
      derivative t (restriction dx P f) := by
  symm
  exact NormalPowers.derivative_linear_pullback _ t (P f)

/-- Linear restriction commutes with subtraction of face tuples. -/
theorem restriction_sub (dx : Star K →ₗ[K] (Fin 16 → K))
    (P Q : FaceTuple K) (f : Fin 8) :
    restriction dx (P - Q) f = restriction dx P f - restriction dx Q f := by
  exact map_sub (aeval _) (P f) (Q f)

/-- Signed summation here and in `AmbientCancellation` are literally the same map. -/
theorem cycle_signedSum {d : ℕ} {P : FaceTuple K} (hP : Cycle d P) :
    AmbientCancellation.signedSum P = 0 := by
  simpa only [AmbientCancellation.signedSum, smul_eq_C_mul] using hP.2.2

/-- Conversely, homogeneous square-supported tuples with zero signed sum are cycles. -/
theorem cycle_of_signedSum {d : ℕ} {P : FaceTuple K}
    (hp : ∀ f, (P f).IsHomogeneous d) (hs : ∀ f, SquareSupported (P f))
    (hz : AmbientCancellation.signedSum P = 0) : Cycle d P := by
  exact ⟨hp, hs, by
    simpa only [AmbientCancellation.signedSum, smul_eq_C_mul] using hz⟩

/-- Square support is stable under scalar multiplication. -/
theorem squareSupported_smul {p : MvPolynomial (Fin 8) K}
    (hp : SquareSupported p) (c : K) : SquareSupported (c • p) := by
  intro m hm
  apply hp m
  intro hz
  exact hm (by simp [hz])

/-- Square support is stable under addition. -/
theorem squareSupported_add {p q : MvPolynomial (Fin 8) K}
    (hp : SquareSupported p) (hq : SquareSupported q) : SquareSupported (p + q) := by
  intro m hm
  by_cases hpm : p.coeff m = 0
  · apply hq m
    intro hqm
    exact hm (by simp [hpm, hqm])
  · exact hp m hpm

/-- Finite sums of square-supported polynomials remain square-supported. -/
theorem squareSupported_sum {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial (Fin 8) K) (hp : ∀ i ∈ s, SquareSupported (p i)) :
    SquareSupported (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FacePrimitiveSupport.SquareSupported]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact squareSupported_add (hp i (mem_insert_self _ _))
      (ih fun j hj => hp j (mem_insert_of_mem hj))

/-- Differences of cycles remain actual ambient cycles in the same degree. -/
theorem cycle_sub {d : ℕ} {P Q : FaceTuple K} (hP : Cycle d P) (hQ : Cycle d Q) :
    Cycle d (P - Q) := by
  refine ⟨fun f => (hP.1 f).sub (hQ.1 f),
    fun f => FaceIntegration.squareSupported_sub (hP.2.1 f) (hQ.2.1 f), ?_⟩
  simp only [Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]
  rw [hP.2.2, hQ.2.2, sub_self]

variable [CharZero K]

/-- The degree-three input implies injectivity in every degree at least three.
Face tangent surjectivity is derived from the stated regular tangent equations. -/
theorem restriction_injective_tail
    (dx : Star K →ₗ[K] (Fin 16 → K)) (hdx : Function.Injective dx)
    (n : Fin 8 → Fin 8 → K) (hn : ∀ f i, n f i ≠ 0)
    (heq : TangentStars.TangentEquations dx n) (hbase : InjectiveThree dx)
    {d : ℕ} (hd : 3 ≤ d) {P : FaceTuple K} (hP : Cycle d P)
    (hr : ∀ f, restriction dx P f = 0) : P = 0 := by
  apply NormalPowers.ambientInjectiveTail MaskCharts.faceMask
    (MaskCharts.faceSign (K := K)) (slopeMatrix dx) n hn ?_ hbase hd hP hr
  intro f t ht
  obtain ⟨s, hs⟩ := TangentStars.faceMap_lift dx hdx n hn heq f t
    (by simpa only [NormalPowers.Tangent, mul_comm] using ht)
  refine ⟨s, fun i => ?_⟩
  rw [projectDirection_slopeMatrix]
  exact hs i

/-- Two ambient cycles are equal when their simultaneous restrictions agree. -/
theorem cycle_ext
    (dx : Star K →ₗ[K] (Fin 16 → K)) (hdx : Function.Injective dx)
    (n : Fin 8 → Fin 8 → K) (hn : ∀ f i, n f i ≠ 0)
    (heq : TangentStars.TangentEquations dx n) (hbase : InjectiveThree dx)
    {d : ℕ} (hd : 3 ≤ d) {P Q : FaceTuple K} (hP : Cycle d P) (hQ : Cycle d Q)
    (hr : ∀ f, restriction dx P f = restriction dx Q f) : P = Q := by
  apply sub_eq_zero.mp
  apply restriction_injective_tail dx hdx n hn heq hbase hd (cycle_sub hP hQ)
  intro f
  rw [restriction_sub, hr f, sub_self]

/-- Extend chosen coordinate lifts linearly to all eleven star directions. -/
def coordinateLift (P : Fin 11 → FaceTuple K) (f : Fin 8) :
    Star K →ₗ[K] MvPolynomial (Fin 8) K :=
  ∑ a : Fin 11, (LinearMap.proj a).smulRight (P a f)

omit [CharZero K] in
/-- Explicit ordinary coordinate expansion of the linear lift. -/
theorem coordinateLift_apply (P : Fin 11 → FaceTuple K) (f : Fin 8) (t : Star K) :
    coordinateLift P f t = ∑ a, t a • P a f := by
  simp [coordinateLift]

omit [CharZero K] in
/-- Extending coordinate cycles linearly preserves degree, support and ambient cancellation. -/
theorem coordinateLift_cycle {d : ℕ} (P : Fin 11 → FaceTuple K)
    (hP : ∀ a, Cycle d (P a)) (t : Star K) :
    Cycle d (fun f => coordinateLift P f t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    change (coordinateLift P f t).IsHomogeneous d
    rw [coordinateLift_apply]
    apply IsHomogeneous.sum
    intro a _
    rw [smul_eq_C_mul]
    exact ((hP a).1 f).C_mul _
  · intro f
    change SquareSupported (coordinateLift P f t)
    rw [coordinateLift_apply]
    exact squareSupported_sum _ _ fun a _ => squareSupported_smul ((hP a).2.1 f) _
  · simp only [coordinateLift_apply, smul_eq_C_mul, map_sum, map_mul, rename_C, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    calc
      (∑ f, C (MaskCharts.faceSign (K := K) f) *
          (C (t a) * rename (MaskCharts.faceMask f) (P a f))) =
          C (t a) * ∑ f, C (MaskCharts.faceSign (K := K) f) *
            rename (MaskCharts.faceMask f) (P a f) := by
        rw [mul_sum]
        exact sum_congr rfl fun f _ => by ring
      _ = 0 := by rw [(hP a).2.2, mul_zero]

omit [CharZero K] in
/-- Coordinate lifts of the partial derivatives restrict to every directional derivative. -/
theorem coordinateLift_restriction (dx : Star K →ₗ[K] (Fin 16 → K))
    (P : Fin 11 → FaceTuple K) (w : Fin 8 → MvPolynomial (Fin 11) K)
    (hP : ∀ a f, restriction dx (P a) f = pderiv a (w f)) (t : Star K) (f : Fin 8) :
    restriction dx (fun f => coordinateLift P f t) f = derivative t (w f) := by
  change aeval _ (coordinateLift P f t) = _
  rw [coordinateLift_apply, map_sum, NormalPowers.derivative_apply]
  apply sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_C_mul]
  exact congrArg (C (t a) * ·) (hP a f)

/-- Ambient symmetry follows from commutation of restricted derivatives and
injectivity in degree `d - 1`; it is not imposed on the chosen lifts. -/
theorem lift_symmetric
    (dx : Star K →ₗ[K] (Fin 16 → K)) (hdx : Function.Injective dx)
    (n : Fin 8 → Fin 8 → K) (hn : ∀ f i, n f i ≠ 0)
    (heq : TangentStars.TangentEquations dx n) (hbase : InjectiveThree dx)
    {d : ℕ} (hd : 4 ≤ d)
    (b : Fin 8 → Star K →ₗ[K] MvPolynomial (Fin 8) K)
    (hb : ∀ t, Cycle d (fun f => b f t))
    (w : Fin 8 → MvPolynomial (Fin 11) K)
    (hr : ∀ t f, restriction dx (fun f => b f t) f = derivative t (w f)) :
    ∀ f, FaceIntegration.SymmetricAlong (TangentStars.faceMap dx f) (b f) := by
  intro f s t
  have hcycle := cycle_sub ((hb t).directional (slopeMatrix dx) s)
    ((hb s).directional (slopeMatrix dx) t)
  have hz := restriction_injective_tail dx hdx n hn heq hbase
    (by omega : 3 ≤ d - 1) hcycle (fun g => by
      rw [restriction_sub, restriction_directional, restriction_directional,
        hr, hr, derivative_comm, sub_self])
  have hf := congrFun hz f
  exact sub_eq_zero.mp (by
    simpa only [Pi.sub_apply, Pi.zero_apply, ambientDirectional_eq] using hf)

omit [CharZero K] in
/-- Linear coordinate substitution preserves the homogeneous degree. -/
theorem restriction_homogeneous (dx : Star K →ₗ[K] (Fin 16 → K))
    {P : FaceTuple K} {d : ℕ} (hP : ∀ f, (P f).IsHomogeneous d) (f : Fin 8) :
    (restriction dx P f).IsHomogeneous d := by
  have hlin (i : Fin 8) :
      (NormalPowers.linearCoordinates
        (fun a j => slopeMatrix dx a (MaskCharts.faceMask f j)) i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro a _
    exact (isHomogeneous_X K a).C_mul _
  simpa only [restriction, ambientRestriction, one_mul] using (hP f).aeval _ hlin

/-- Design §5.2: homogeneous star tuples whose coordinate partials lift to
actual square-supported ambient cycles have a unique ambient cycle lift in
the next degree. No ambient lift of the tuple, symmetry of derivative lifts,
or compatibility assumption is required. -/
theorem boundaryProlongation
    (dx : Star K →ₗ[K] (Fin 16 → K)) (hdx : Function.Injective dx)
    (n : Fin 8 → Fin 8 → K) (hn : ∀ f i, n f i ≠ 0)
    (heq : TangentStars.TangentEquations dx n) (hbase : InjectiveThree dx)
    {d : ℕ} (hd : 4 ≤ d) (w : Fin 8 → MvPolynomial (Fin 11) K)
    (hw : ∀ f, (w f).IsHomogeneous (d + 1))
    (hpartials : ∀ a : Fin 11, ∃ P : FaceTuple K,
      Cycle d P ∧ ∀ f, restriction dx P f = pderiv a (w f)) :
    ∃! P : FaceTuple K, Cycle (d + 1) P ∧ ∀ f, restriction dx P f = w f := by
  choose P hP hr using hpartials
  let b := coordinateLift P
  have hb : ∀ t, Cycle d (fun f => b f t) := coordinateLift_cycle P hP
  have hres : ∀ t f, restriction dx (fun f => b f t) f = derivative t (w f) :=
    coordinateLift_restriction dx P w hr
  have hsym := lift_symmetric dx hdx n hn heq hbase hd b hb w hres
  obtain ⟨q, ⟨hq, hcancel⟩, _⟩ :=
    AmbientCancellation.tangentStar_face_primitives_cancel dx hdx n hn heq hd b
      (fun f t => (hb t).1 f) (fun f t => (hb t).2.1 f) hsym
      (fun t => cycle_signedSum (hb t))
  have hqcycle : Cycle (d + 1) q :=
    cycle_of_signedSum (fun f => (hq f).1) (fun f => (hq f).2.1) hcancel
  have hrestrict : ∀ f, restriction dx q f = w f := by
    intro f
    apply TangentPrimitive.fullPrimitive_unique (by omega)
      (restriction_homogeneous dx (fun f => (hq f).1) f) (hw f)
    intro a
    rw [← derivative_coordinate a (restriction dx q f), ← restriction_directional]
    have he : ambientDirectional MaskCharts.faceMask (slopeMatrix dx)
        (Pi.single a 1) q = fun f => b f (Pi.single a 1) := by
      funext g
      rw [ambientDirectional_eq, (hq g).2.2]
    rw [he, hres, derivative_coordinate]
  refine ⟨q, ⟨hqcycle, hrestrict⟩, ?_⟩
  intro q' hq'
  exact cycle_ext dx hdx n hn heq hbase (by omega) hq'.1 hqcycle
    (fun f => (hq'.2 f).trans (hrestrict f).symm)

end IntegrableSystems.Variational.VBKP.ConjH.BoundaryProlongation
