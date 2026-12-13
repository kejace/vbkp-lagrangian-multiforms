module

public import IntegrableSystems.Variational.VBKP.ConjH.FaceIntegration
public import IntegrableSystems.Variational.VBKP.ConjH.TangentStars
public import IntegrableSystems.Variational.VBKP.ConjH.MaskCharts

/-!
# Ambient cancellation of square-supported face primitives

This is design §5.2, step 5. Ordinary partials of a signed square-supported
face sum depend only on the radius-two star about the differentiated vertex.
If every tangent-star projection is surjective, tangent invariance therefore
forces each such partial to have zero full gradient. Positive homogeneous
degree removes the constants, and Euler's identity removes the original sum.

The final theorem integrates a closed eight-face lift using the committed
`FaceIntegration` theorem and proves its signed ambient cancellation from the
actual signed cancellation of the input. Every direction uses the same `dx`.
Face masks and signs are exactly those of `MaskCharts`; local masks are in
increasing decimal order. No finite rank certificate is an input here.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.AmbientCancellation

open MvPolynomial Finset
open FacePrimitiveSupport (SquareSupported)

variable {K : Type*} [Field K]

/-- Ordinary constant-coefficient differentiation in any finite coordinate space. -/
def directional {r : ℕ} (u : Fin r → K) (p : MvPolynomial (Fin r) K) :
    MvPolynomial (Fin r) K := ∑ i, C (u i) * pderiv i p

/-- Directional differentiation is additive in the polynomial. -/
theorem directional_add {r : ℕ} (u : Fin r → K) (p q : MvPolynomial (Fin r) K) :
    directional u (p + q) = directional u p + directional u q := by
  simp [directional, mul_add, sum_add_distrib]

/-- The ordinary product rule in any finite coordinate space. -/
theorem directional_mul {r : ℕ} (u : Fin r → K) (p q : MvPolynomial (Fin r) K) :
    directional u (p * q) = directional u p * q + p * directional u q := by
  simp only [directional, pderiv_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
  congr 1 <;> exact sum_congr rfl (fun i _ => by ring)

/-- Scalar multiplication commutes with the directional operator. -/
theorem directional_smul {r : ℕ} (u : Fin r → K) (a : K)
    (p : MvPolynomial (Fin r) K) : directional u (a • p) = a • directional u p := by
  simp only [directional, Derivation.map_smul, mul_smul_comm, ← Finset.smul_sum]

/-- The operator commutes with finite sums. -/
theorem directional_sum {r : ℕ} {ι : Type*} (s : Finset ι) (u : Fin r → K)
    (p : ι → MvPolynomial (Fin r) K) :
    directional u (∑ i ∈ s, p i) = ∑ i ∈ s, directional u (p i) := by
  simp only [directional, map_sum, mul_sum]
  exact Finset.sum_comm

/-- Coordinate functions have their usual constant directional derivative. -/
@[simp] theorem directional_X {r : ℕ} (u : Fin r → K) (i : Fin r) :
    directional u (X i) = C (u i) := by
  simp [directional, pderiv_X, Pi.single_apply, mul_ite]

/-- The rename chain rule restricts one common direction to the local coordinates. -/
theorem directional_rename {r s : ℕ} (f : Fin r → Fin s) (u : Fin s → K)
    (p : MvPolynomial (Fin r) K) :
    directional u (rename f p) = rename f (directional (fun i => u (f i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [directional]
  | add p q hp hq => simp only [map_add, directional_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, directional_mul, directional_X, hp, map_add, rename_C]

/-- Ordinary partials commute with every constant-coefficient direction. -/
theorem directional_pderiv {r : ℕ} (u : Fin r → K) (p : MvPolynomial (Fin r) K)
    (v : Fin r) : directional u (pderiv v p) = pderiv v (directional u p) := by
  simp only [directional, map_sum, pderiv_C_mul]
  exact sum_congr rfl fun i _ => congrArg (C (u i) * ·) (pderiv_comm i v p)

/-- The polynomial signed face sum, in the sixteen ambient variables. -/
def signedSum (p : Fin 8 → MvPolynomial (Fin 8) K) : MvPolynomial (Fin 16) K :=
  ∑ f, MaskCharts.faceSign (K := K) f • rename (MaskCharts.faceMask f) (p f)

/-- The two committed geometric interfaces use identical increasing mask tables. -/
theorem faceMask_eq_faceVertex : MaskCharts.faceMask = TangentStars.faceVertex := rfl

/-- A face has only its antipode outside the radius-two ball about a local vertex. -/
theorem far_in_face : ∀ (f i j : Fin 8),
    MaskCharts.faceMask f j ∉ TangentStars.ballSet (MaskCharts.faceMask f i) →
      j = FacePrimitiveSupport.antipode i := by
  decide +kernel

/-- A variable outside the image of a renaming has zero ordinary partial. -/
theorem pderiv_rename_outside {r s : ℕ} (f : Fin r → Fin s)
    (p : MvPolynomial (Fin r) K) {v : Fin s} (hv : v ∉ Set.range f) :
    pderiv v (rename f p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i, _, hi⟩ := mem_vars_rename f p h
  exact hv ⟨i, hi⟩

/-- Square support kills a mixed ambient partial whose vertices are distance
at least three apart. The argument also covers vertices outside the face. -/
theorem face_mixed_far_zero (f : Fin 8) {p : MvPolynomial (Fin 8) K}
    (hs : SquareSupported p) (v w : Fin 16) (hw : w ∉ TangentStars.ballSet v) :
    pderiv w (pderiv v (rename (MaskCharts.faceMask f) p)) = 0 := by
  by_cases hv : v ∈ Set.range (MaskCharts.faceMask f)
  · obtain ⟨i, rfl⟩ := hv
    rw [pderiv_rename (MaskCharts.faceMask_injective f)]
    by_cases hwf : w ∈ Set.range (MaskCharts.faceMask f)
    · obtain ⟨j, rfl⟩ := hwf
      have hz : pderiv (FacePrimitiveSupport.antipode i) (pderiv i p) = 0 :=
        FacePrimitiveSupport.partials_zero_of_squareSupported hs
          [i, FacePrimitiveSupport.antipode i]
          (by simpa using FacePrimitiveSupport.antipodes_not_in_square i)
      rw [pderiv_rename (MaskCharts.faceMask_injective f), far_in_face f i j hw,
        hz, map_zero]
    · exact pderiv_rename_outside _ _ hwf
  · rw [pderiv_rename_outside _ _ hv, map_zero]

/-- The partial at `v` of the signed sum has zero partial at every vertex
outside its radius-two star. This is a consequence of face support. -/
theorem signedSum_mixed_far_zero (p : Fin 8 → MvPolynomial (Fin 8) K)
    (hs : ∀ f, SquareSupported (p f)) (v w : Fin 16)
    (hw : w ∉ TangentStars.ballSet v) : pderiv w (pderiv v (signedSum p)) = 0 := by
  simp only [signedSum, map_sum, Derivation.map_smul]
  exact sum_eq_zero fun f _ => by rw [face_mixed_far_zero f (hs f) v w hw, smul_zero]

/-- Tangent differentiation of the signed ambient sum is signed summation
of the face derivatives, with exactly the same ambient tangent vector. -/
theorem directional_signedSum (dx : (Fin 11 → K) →ₗ[K] (Fin 16 → K))
    (p : Fin 8 → MvPolynomial (Fin 8) K) (t : Fin 11 → K) :
    directional (dx t) (signedSum p) = signedSum (fun f =>
      FacePrimitiveSupport.directional (TangentStars.faceMap dx f t) (p f)) := by
  unfold signedSum
  rw [directional_sum]
  apply sum_congr rfl
  intro f _
  rw [directional_smul, directional_rename]
  rfl

/-- Homogeneous face polynomials give a homogeneous signed ambient sum. -/
theorem signedSum_homogeneous {p : Fin 8 → MvPolynomial (Fin 8) K} {d : ℕ}
    (hp : ∀ f, (p f).IsHomogeneous d) : (signedSum p).IsHomogeneous d := by
  unfold signedSum
  apply IsHomogeneous.sum
  intro f _
  rw [smul_eq_C_mul]
  exact ((hp f).rename_isHomogeneous).C_mul _

/-- If all partials outside one star vanish, a directional derivative uses
only the eleven star coordinates, in their specified order. -/
theorem directional_eq_star (c : Fin 16) (q : MvPolynomial (Fin 16) K)
    (hq : ∀ w, w ∉ TangentStars.ballSet c → pderiv w q = 0) (u : Fin 16 → K) :
    directional u q = ∑ i, C (u (TangentStars.ballVertex c i)) *
      pderiv (TangentStars.ballVertex c i) q := by
  calc
    directional u q = ∑ w ∈ TangentStars.ballSet c, C (u w) * pderiv w q := by
      symm
      apply sum_subset (subset_univ _)
      intro w _ hw
      rw [hq w hw, mul_zero]
    _ = _ := by
      rw [TangentStars.ballSet, sum_image]
      exact fun i _ j _ hij => TangentStars.ballVertex_injective c hij

/-- Surjectivity of one star projection detects every partial in that star.
The locality and tangent-invariance assumptions are on the same polynomial. -/
theorem pderiv_zero_of_star_invariant
    (dx : (Fin 11 → K) →ₗ[K] (Fin 16 → K)) (c : Fin 16)
    (hstar : Function.Surjective (TangentStars.starMap dx c))
    (q : MvPolynomial (Fin 16) K)
    (hlocal : ∀ w, w ∉ TangentStars.ballSet c → pderiv w q = 0)
    (hinvariant : ∀ t, directional (dx t) q = 0) (w : Fin 16) : pderiv w q = 0 := by
  by_cases hw : w ∈ TangentStars.ballSet c
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    obtain ⟨t, ht⟩ := hstar (Pi.single i (1 : K))
    have hcoords (j : Fin 11) : dx t (TangentStars.ballVertex c j) =
        Pi.single (M := fun _ : Fin 11 => K) i 1 j :=
      congrFun ht j
    have hz := hinvariant t
    rw [directional_eq_star c q hlocal] at hz
    simpa [hcoords, Pi.single_apply, apply_ite, ite_mul] using hz
  · exact hlocal w hw

variable [CharZero K]

/-- Literal variable support follows from vanishing ordinary partials outside
a set, in characteristic zero. -/
theorem vars_subset_of_partials_outside_zero {r : ℕ} (q : MvPolynomial (Fin r) K)
    (s : Finset (Fin r)) (hq : ∀ w, w ∉ s → pderiv w q = 0) : q.vars ⊆ s := by
  intro w hw
  by_contra hws
  obtain ⟨m, hm, hwm⟩ := (mem_vars_iff_mem_support w).mp hw
  exact (mem_support_iff.mp hm) (TangentPrimitive.coeff_eq_zero_of_pderiv_eq_zero
    (hq w hws) m (Finsupp.mem_support_iff.mp hwm))

/-- Every variable of the ordinary partial of a square-supported signed face
sum belongs to its radius-two star. No tangent invariance is needed. -/
theorem signedSum_pderiv_vars_subset (p : Fin 8 → MvPolynomial (Fin 8) K)
    (hs : ∀ f, SquareSupported (p f)) (v : Fin 16) :
    (pderiv v (signedSum p)).vars ⊆ TangentStars.ballSet v :=
  vars_subset_of_partials_outside_zero _ _ (signedSum_mixed_far_zero p hs v)

/-- A square-supported signed ambient sum of degree at least two vanishes
when all its derivatives along the common tangent map vanish. Only star
surjectivity is required; the stated bijective-star corollary follows below. -/
theorem signedSum_eq_zero_of_star_surjective
    (dx : (Fin 11 → K) →ₗ[K] (Fin 16 → K))
    (hstar : ∀ c, Function.Surjective (TangentStars.starMap dx c))
    (p : Fin 8 → MvPolynomial (Fin 8) K) {d : ℕ} (hd : 2 ≤ d)
    (hp : ∀ f, (p f).IsHomogeneous d) (hs : ∀ f, SquareSupported (p f))
    (hz : ∀ t, directional (dx t) (signedSum p) = 0) : signedSum p = 0 := by
  have hhom := signedSum_homogeneous hp
  apply TangentPrimitive.eq_zero_of_pderiv_eq_zero (by omega) hhom
  intro v
  apply TangentPrimitive.eq_zero_of_pderiv_eq_zero (by omega) hhom.pderiv
  apply pderiv_zero_of_star_invariant dx v (hstar v) _
    (signedSum_mixed_far_zero p hs v)
  intro t
  rw [directional_pderiv, hz t, map_zero]

/-- Step 5 in the design's bijective-star formulation. No face equation,
normal or rank certificate is assumed in this cancellation statement. -/
theorem signedSum_eq_zero
    (dx : (Fin 11 → K) →ₗ[K] (Fin 16 → K))
    (hstar : ∀ c, Function.Bijective (TangentStars.starMap dx c))
    (p : Fin 8 → MvPolynomial (Fin 8) K) {d : ℕ} (hd : 2 ≤ d)
    (hp : ∀ f, (p f).IsHomogeneous d) (hs : ∀ f, SquareSupported (p f))
    (hz : ∀ t, directional (dx t) (signedSum p) = 0) : signedSum p = 0 :=
  signedSum_eq_zero_of_star_surjective dx (fun c => (hstar c).surjective) p hd hp hs hz

/-- Any supported homogeneous primitives of a signed-zero input cancel in
the actual ambient polynomial ring. The primitive property is expressed in
the exact `FaceIntegration` representation. -/
theorem face_primitives_cancel
    (dx : (Fin 11 → K) →ₗ[K] (Fin 16 → K))
    (hstar : ∀ c, Function.Bijective (TangentStars.starMap dx c))
    (b : Fin 8 → (Fin 11 → K) →ₗ[K] MvPolynomial (Fin 8) K)
    (p : Fin 8 → MvPolynomial (Fin 8) K) {d : ℕ} (hd : 2 ≤ d)
    (hp : ∀ f, (p f).IsHomogeneous d) (hs : ∀ f, SquareSupported (p f))
    (hgrad : ∀ f t, FacePrimitiveSupport.directional
      (TangentStars.faceMap dx f t) (p f) = b f t)
    (hcycle : ∀ t, signedSum (fun f => b f t) = 0) : signedSum p = 0 := by
  apply signedSum_eq_zero dx hstar p hd hp hs
  intro t
  rw [directional_signedSum]
  simpa only [hgrad] using hcycle t

/-- Steps 1–5: the unique primitives produced by committed face integration
have zero signed ambient sum whenever the input does. All star
bijections are derived internally from the regular tangent-face equations. -/
theorem tangentStar_face_primitives_cancel
    (dx : (Fin 11 → K) →ₗ[K] (Fin 16 → K)) (hdx : Function.Injective dx)
    (n : Fin 8 → Fin 8 → K) (hn : ∀ f i, n f i ≠ 0)
    (heq : TangentStars.TangentEquations dx n) {d : ℕ} (hd : 4 ≤ d)
    (b : Fin 8 → (Fin 11 → K) →ₗ[K] MvPolynomial (Fin 8) K)
    (hb : ∀ f t, (b f t).IsHomogeneous d)
    (hs : ∀ f t, SquareSupported (b f t))
    (hclosed : ∀ f, FaceIntegration.SymmetricAlong (TangentStars.faceMap dx f) (b f))
    (hcycle : ∀ t, signedSum (fun f => b f t) = 0) :
    ∃! p : Fin 8 → MvPolynomial (Fin 8) K,
      (∀ f, (p f).IsHomogeneous (d + 1) ∧ SquareSupported (p f) ∧
        ∀ t, FacePrimitiveSupport.directional (TangentStars.faceMap dx f t) (p f) = b f t) ∧
      signedSum p = 0 := by
  obtain ⟨p, hp, huniq⟩ := FaceIntegration.tangentStar_face_primitives
    dx hdx n hn heq hd b hb hs hclosed
  refine ⟨p, ⟨hp, ?_⟩, fun q hq => huniq q hq.1⟩
  exact face_primitives_cancel dx (TangentStars.starMap_bijective dx hdx n hn heq)
    b p (by omega) (fun f => (hp f).1) (fun f => (hp f).2.1)
    (fun f => (hp f).2.2) hcycle

end IntegrableSystems.Variational.VBKP.ConjH.AmbientCancellation
