module

public import IntegrableSystems.Variational.VBKP.ConjH.TangentIntegration
public import IntegrableSystems.Variational.VBKP.ConjH.NormalPowers
public import IntegrableSystems.Variational.VBKP.ConjH.TangentStars
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Integration of a single ambient face lift

This is design §5.2, steps 1–4. A closed linear lift on the eleven star
directions is proved to vanish on the kernel of the face projection. Its
descent to the actual tangent hyperplane is constructed, rather than assumed.
Tangent integration followed by the normal-power support correction gives a
unique homogeneous square-supported primitive in the original eight variables.

All local masks are in increasing decimal order. The concrete corollary uses
the common ambient tangent map and the face maps of `TangentStars`. The tuple
result assembles independent face primitives; signed ambient cancellation is
the separate step 5 and is not asserted here.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.FaceIntegration

open MvPolynomial Finset
open FacePrimitiveSupport (SquareSupported directional normal)

variable {K : Type*} [Field K] [CharZero K]

/-- The eleven common star directions, in the convention of `TangentStars`. -/
abbrev Star (K : Type*) := Fin 11 → K

/-- The eight original local face coordinates. -/
abbrev Vertex := Fin 8

/-- A face projection whose range is the actual normal hyperplane. -/
def HasTangentRange (A : Star K →ₗ[K] (Vertex → K)) (n : Vertex → K) : Prop :=
  LinearMap.range A = TangentIntegration.Tangent n

omit [CharZero K] in
/-- Every projected direction satisfies the ordinary scalar tangent equation. -/
theorem projected_tangent {A : Star K →ₗ[K] (Vertex → K)} {n : Vertex → K}
    (hA : HasTangentRange A n) (t : Star K) :
    ∑ i, A t i * n i = 0 := by
  have h : A t ∈ TangentIntegration.Tangent n := hA ▸ A.mem_range_self t
  exact h

/-- Symmetric ambient derivatives are the closedness condition on the lift.
All directions use the same linear face projection. -/
def SymmetricAlong (A : Star K →ₗ[K] (Vertex → K))
    (b : Star K →ₗ[K] MvPolynomial Vertex K) : Prop :=
  ∀ s t, directional (A s) (b t) = directional (A t) (b s)

/-- Step 1: kernel vanishing is a consequence of closedness, homogeneity and
square support. It is not a descent hypothesis. Degree two already suffices. -/
theorem vanishes_on_kernel {A : Star K →ₗ[K] (Vertex → K)} {n : Vertex → K}
    (hA : HasTangentRange A n) (hn : ∀ i, n i ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) (b : Star K →ₗ[K] MvPolynomial Vertex K)
    (hb : ∀ t, (b t).IsHomogeneous d) (hs : ∀ t, SquareSupported (b t))
    (hclosed : SymmetricAlong A b) {t : Star K} (ht : A t = 0) : b t = 0 := by
  apply NormalPowers.eq_zero_of_squareSupported_tangentInvariant hn hd (hb t) (hs t)
  intro u hu
  have hur : u ∈ LinearMap.range A := by
    rw [hA]
    exact hu
  obtain ⟨s, rfl⟩ := hur
  rw [hclosed s t, ht]
  simp [directional]

/-- The lift takes the same value on any two directions with the same image. -/
theorem equal_on_fibers {A : Star K →ₗ[K] (Vertex → K)} {n : Vertex → K}
    (hA : HasTangentRange A n) (hn : ∀ i, n i ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) (b : Star K →ₗ[K] MvPolynomial Vertex K)
    (hb : ∀ t, (b t).IsHomogeneous d) (hs : ∀ t, SquareSupported (b t))
    (hclosed : SymmetricAlong A b) {s t : Star K} (hst : A s = A t) :
    b s = b t := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact vanishes_on_kernel hA hn hd b hb hs hclosed (by rw [map_sub, hst, sub_self])

/-- The original face projection with codomain restricted to the tangent space. -/
def tangentProjection {A : Star K →ₗ[K] (Vertex → K)} {n : Vertex → K}
    (hA : HasTangentRange A n) : Star K →ₗ[K] TangentIntegration.Tangent n :=
  A.codRestrict _ fun t => projected_tangent hA t

omit [CharZero K] in
/-- Range equality gives surjectivity onto the bundled tangent hyperplane. -/
theorem tangentProjection_surjective {A : Star K →ₗ[K] (Vertex → K)}
    {n : Vertex → K} (hA : HasTangentRange A n) :
    Function.Surjective (tangentProjection hA) := by
  intro u
  have hur : u.val ∈ LinearMap.range A := by rw [hA]; exact u.property
  obtain ⟨t, ht⟩ := hur
  exact ⟨t, Subtype.ext ht⟩

/-- The closed lift descends uniquely, with its homogeneity, square support
and symmetric tangent Jacobian. No derivative transverse to the tangent
hyperplane is prescribed (the audit's R2 clarification). -/
theorem exists_unique_descent {A : Star K →ₗ[K] (Vertex → K)} {n : Vertex → K}
    (hA : HasTangentRange A n) (hn : ∀ i, n i ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) (b : Star K →ₗ[K] MvPolynomial Vertex K)
    (hb : ∀ t, (b t).IsHomogeneous d) (hs : ∀ t, SquareSupported (b t))
    (hclosed : SymmetricAlong A b) :
    ∃! c : TangentIntegration.Tangent n →ₗ[K] MvPolynomial Vertex K,
      (∀ t, c (tangentProjection hA t) = b t) ∧
      (∀ u, (c u).IsHomogeneous d) ∧ (∀ u, SquareSupported (c u)) ∧
      ∀ u v, directional u.val (c v) = directional v.val (c u) := by
  have hker : LinearMap.ker (tangentProjection hA) ≤ LinearMap.ker b := by
    intro t ht
    apply vanishes_on_kernel hA hn hd b hb hs hclosed
    exact congrArg Subtype.val ht
  let c := (tangentProjection hA).liftOfSurjective
    (tangentProjection_surjective hA) ⟨b, hker⟩
  have hc : ∀ t, c (tangentProjection hA t) = b t := by
    intro t
    exact LinearMap.equivOfSurjective_apply _ _
  refine ⟨c, ⟨hc, ?_, ?_, ?_⟩, ?_⟩
  · intro u
    obtain ⟨t, rfl⟩ := tangentProjection_surjective hA u
    rw [hc]
    exact hb t
  · intro u
    obtain ⟨t, rfl⟩ := tangentProjection_surjective hA u
    rw [hc]
    exact hs t
  · intro u v
    obtain ⟨s, rfl⟩ := tangentProjection_surjective hA u
    obtain ⟨t, rfl⟩ := tangentProjection_surjective hA v
    rw [hc, hc]
    exact hclosed s t
  · intro c' hc'
    apply LinearMap.ext
    intro u
    obtain ⟨t, rfl⟩ := tangentProjection_surjective hA u
    rw [hc'.1, hc]

omit [CharZero K] in
/-- Square support is stable under subtraction in the original face ring. -/
theorem squareSupported_sub {p q : MvPolynomial Vertex K}
    (hp : SquareSupported p) (hq : SquareSupported q) : SquareSupported (p - q) := by
  intro m hm
  by_cases hpm : p.coeff m = 0
  · apply hq m
    intro hqm
    exact hm (by simp [hpm, hqm])
  · exact hp m hpm

/-- A square-supported homogeneous primitive is determined by all its
projected derivatives. This removes the normal-power integration freedom. -/
theorem primitive_unique {A : Star K →ₗ[K] (Vertex → K)} {n : Vertex → K}
    (hA : HasTangentRange A n) (hn : ∀ i, n i ≠ 0)
    {e : ℕ} (he : 2 ≤ e) {p q : MvPolynomial Vertex K}
    (hp : p.IsHomogeneous e) (hq : q.IsHomogeneous e)
    (hps : SquareSupported p) (hqs : SquareSupported q)
    (heq : ∀ t, directional (A t) p = directional (A t) q) : p = q := by
  apply sub_eq_zero.mp
  apply NormalPowers.eq_zero_of_squareSupported_tangentInvariant hn he
    (hp.sub hq) (squareSupported_sub hps hqs)
  intro u hu
  have hur : u ∈ LinearMap.range A := by rw [hA]; exact hu
  obtain ⟨t, rfl⟩ := hur
  simp only [directional, map_sub, mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr (heq t)

/-- Steps 1–4 for one face: integrate the original eleven-direction lift to
a unique square-supported homogeneous ambient polynomial. Descent and all
normal-power mixed-derivative conditions are proved internally. -/
theorem exists_unique_primitive {A : Star K →ₗ[K] (Vertex → K)} {n : Vertex → K}
    (hA : HasTangentRange A n) (hn : ∀ i, n i ≠ 0)
    {d : ℕ} (hd : 4 ≤ d) (b : Star K →ₗ[K] MvPolynomial Vertex K)
    (hb : ∀ t, (b t).IsHomogeneous d) (hs : ∀ t, SquareSupported (b t))
    (hclosed : SymmetricAlong A b) :
    ∃! p : MvPolynomial Vertex K, p.IsHomogeneous (d + 1) ∧
      SquareSupported p ∧ ∀ t, directional (A t) p = b t := by
  obtain ⟨c, hc, _⟩ := exists_unique_descent hA hn (by omega) b hb hs hclosed
  obtain ⟨p, hp, hgrad⟩ := TangentIntegration.exists_primitive_of_nonzero_coefficients
    n hn c hc.2.1 hc.2.2.2
  have htSupport : ∀ u, NormalPowers.Tangent n u → SquareSupported (directional u p) := by
    intro u hu
    rw [hgrad ⟨u, hu⟩]
    exact hc.2.2.1 _
  obtain ⟨a, hhom, hsquare⟩ :=
    NormalPowers.exists_squareSupported_correction_of_tangent_support hn
      (by omega : 5 ≤ d + 1) hp htSupport
  have hfinal : ∀ t, directional (A t) (p - C a * normal n ^ (d + 1)) = b t := by
    intro t
    rw [FacePrimitiveSupport.directional_sub_normal _ _ (projected_tangent hA t)]
    exact (hgrad (tangentProjection hA t)).trans (hc.1 t)
  refine ⟨p - C a * normal n ^ (d + 1), ⟨hhom, hsquare, hfinal⟩, ?_⟩
  intro q hq
  exact primitive_unique hA hn (by omega) hq.1 hhom hq.2.1 hsquare
    (fun t => (hq.2.2 t).trans (hfinal t).symm)

/-- Facewise assembly of steps 1–4 for eight faces. This statement imposes
no signed cycle equation; that equation belongs to the subsequent ambient
cancellation argument. -/
theorem exists_unique_face_primitives (A : Fin 8 → Star K →ₗ[K] (Vertex → K))
    (n : Fin 8 → Vertex → K) (hA : ∀ f, HasTangentRange (A f) (n f))
    (hn : ∀ f i, n f i ≠ 0) {d : ℕ} (hd : 4 ≤ d)
    (b : Fin 8 → Star K →ₗ[K] MvPolynomial Vertex K)
    (hb : ∀ f t, (b f t).IsHomogeneous d)
    (hs : ∀ f t, SquareSupported (b f t))
    (hclosed : ∀ f, SymmetricAlong (A f) (b f)) :
    ∃! p : Fin 8 → MvPolynomial Vertex K,
      ∀ f, (p f).IsHomogeneous (d + 1) ∧ SquareSupported (p f) ∧
        ∀ t, directional (A f t) (p f) = b f t := by
  have hex := fun f => exists_unique_primitive (hA f) (hn f) hd (b f) (hb f) (hs f)
    (hclosed f)
  choose p hp using fun f => (hex f).exists
  refine ⟨p, hp, ?_⟩
  intro q hq
  funext f
  exact (hex f).unique (hq f) (hp f)

omit [CharZero K] in
/-- The normals in the two committed interfaces define the same linear map:
`TangentStars` writes the scalar factors in the reverse order. -/
theorem faceNormal_eq_normalLinear (n : Vertex → K) :
    TangentStars.faceNormal n = TangentIntegration.normalLinear n := by
  ext t
  simp [TangentStars.faceNormal, TangentIntegration.normalLinear, mul_comm]

omit [CharZero K] in
/-- The committed tangent-star geometry supplies the range hypothesis used
above, for every face in the prescribed mask convention. -/
theorem faceMap_hasTangentRange (dx : Star K →ₗ[K] (Fin 16 → K))
    (hdx : Function.Injective dx) (n : Fin 8 → Vertex → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentStars.TangentEquations dx n) (f : Fin 8) :
    HasTangentRange (TangentStars.faceMap dx f) (n f) := by
  rw [HasTangentRange, TangentStars.faceMap_range dx hdx n hn heq f,
    faceNormal_eq_normalLinear]

/-- On a common tangent star, every face of a closed homogeneous square lift
has a unique supported primitive. No separate face-surjectivity or descent
assumption remains in this concrete geometric form. -/
theorem tangentStar_face_primitives (dx : Star K →ₗ[K] (Fin 16 → K))
    (hdx : Function.Injective dx) (n : Fin 8 → Vertex → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentStars.TangentEquations dx n)
    {d : ℕ} (hd : 4 ≤ d) (b : Fin 8 → Star K →ₗ[K] MvPolynomial Vertex K)
    (hb : ∀ f t, (b f t).IsHomogeneous d)
    (hs : ∀ f t, SquareSupported (b f t))
    (hclosed : ∀ f, SymmetricAlong (TangentStars.faceMap dx f) (b f)) :
    ∃! p : Fin 8 → MvPolynomial Vertex K,
      ∀ f, (p f).IsHomogeneous (d + 1) ∧ SquareSupported (p f) ∧
        ∀ t, directional (TangentStars.faceMap dx f t) (p f) = b f t :=
  exists_unique_face_primitives (TangentStars.faceMap dx) n
    (faceMap_hasTangentRange dx hdx n hn heq) hn hd b hb hs hclosed

end IntegrableSystems.Variational.VBKP.ConjH.FaceIntegration
