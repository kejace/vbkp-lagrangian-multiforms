module

public import IntegrableSystems.Variational.VBKP.ConjH.TangentStars
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeIntersection

/-!
# Cotangent spaces as spaces of polynomial linear forms

The coordinate realization sends a covector to the sum of its values on the
coordinate vectors times the polynomial variables. Its image is precisely the
degree-one homogeneous submodule. The construction is valid in any finite
number of coordinates and does not require characteristic zero.

For the BKP star we transport the committed `TangentStars` results through this
injective map. The coordinates retain their increasing decimal-mask order
`0,1,2,3,4,5,6,8,9,10,12`. Face slots are `2*l+s`; local face slots are in
increasing mask order, and the seven retained slots are `0,...,6`.

The hypotheses are an injective tangent map, the eight linear face equations,
and nonzero slopes. No concrete tangent map or numerical witness is supplied.
The final theorem specializes the derivative-error result of
`OppositeIntersection` with all its geometric subspace conditions proved here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.TangentPolynomialSpaces

open MvPolynomial Module
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Coordinate realization of a covector as an ordinary polynomial linear form. -/
def coordinatePolynomial {r : ℕ} :
    Dual K (Fin r → K) →ₗ[K] MvPolynomial (Fin r) K where
  toFun a := ∑ i, a (Pi.single i 1) • X i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [smul_smul, Finset.smul_sum]

/-- The coordinate realization has the specified coefficient formula. -/
theorem coordinatePolynomial_apply {r : ℕ} (a : Dual K (Fin r → K)) :
    coordinatePolynomial a = ∑ i, a (Pi.single i 1) • X i := rfl

/-- Polynomial evaluation on a coordinate vector recovers that covector entry. -/
@[simp] theorem aeval_coordinatePolynomial_single {r : ℕ}
    (a : Dual K (Fin r → K)) (i : Fin r) :
    aeval (Pi.single i (1 : K)) (coordinatePolynomial a) = a (Pi.single i 1) := by
  simp [coordinatePolynomial, Pi.single_apply]

/-- Covectors are determined by their coordinate polynomials. -/
theorem coordinatePolynomial_injective {r : ℕ} :
    Function.Injective (coordinatePolynomial (K := K) (r := r)) := by
  intro a b hab
  apply (Pi.basisFun K (Fin r)).ext
  intro i
  have h := congrArg (aeval (Pi.single i (1 : K))) hab
  simpa using h

/-- Coordinate covectors become the corresponding polynomial variables. -/
@[simp] theorem coordinatePolynomial_proj {r : ℕ} (i : Fin r) :
    coordinatePolynomial (LinearMap.proj i : Dual K (Fin r → K)) = X i := by
  simp [coordinatePolynomial, Pi.single_apply]

/-- Every realized covector is homogeneous of degree one. -/
theorem coordinatePolynomial_homogeneous {r : ℕ} (a : Dual K (Fin r → K)) :
    (coordinatePolynomial a).IsHomogeneous 1 := by
  apply Submodule.sum_mem (homogeneousSubmodule (Fin r) K 1)
  intro i _
  exact Submodule.smul_mem _ _ (isHomogeneous_X K i)

/-- The range consists of all, and only, homogeneous polynomial linear forms. -/
theorem range_coordinatePolynomial {r : ℕ} :
    LinearMap.range (coordinatePolynomial (K := K) (r := r)) =
      homogeneousSubmodule (Fin r) K 1 := by
  apply le_antisymm
  · rintro p ⟨a, rfl⟩
    exact coordinatePolynomial_homogeneous a
  · rw [homogeneousSubmodule_one_eq_span_X]
    apply Submodule.span_le.mpr
    rintro p ⟨i, rfl⟩
    exact ⟨LinearMap.proj i, coordinatePolynomial_proj i⟩

/-- Realization preserves the dimension of every covector subspace. -/
theorem finrank_map_coordinatePolynomial {r : ℕ}
    (S : Submodule K (Dual K (Fin r → K))) :
    finrank K (S.map coordinatePolynomial) = finrank K S :=
  (Submodule.equivMapOfInjective coordinatePolynomial
    coordinatePolynomial_injective S).finrank_eq.symm

/-- Injectivity makes realization commute with intersections. -/
theorem map_inf_coordinatePolynomial {r : ℕ}
    (S T : Submodule K (Dual K (Fin r → K))) :
    (S ⊓ T).map coordinatePolynomial =
      S.map coordinatePolynomial ⊓ T.map coordinatePolynomial :=
  Submodule.map_inf coordinatePolynomial coordinatePolynomial_injective

/-- Every realized subspace consists of homogeneous linear forms. -/
theorem map_le_homogeneous {r : ℕ} (S : Submodule K (Dual K (Fin r → K))) :
    S.map coordinatePolynomial ≤ homogeneousSubmodule (Fin r) K 1 := by
  rintro p ⟨a, _, rfl⟩
  exact coordinatePolynomial_homogeneous a

/-- All eleven star covectors, realized as ordinary polynomials. -/
abbrev StarDual (K : Type*) [Field K] := Dual K (TangentStars.Tangent K)

/-- The polynomial ring of the eleven increasing-mask star coordinates. -/
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 11) K

/-- The ambient vertex coordinate pulled back along the tangent map. -/
def vertexForm (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K))
    (v : TangentStars.Vertex) : Poly K :=
  coordinatePolynomial (TangentStars.row dx v)

/-- Explicit coefficients of a pulled-back ambient coordinate. -/
theorem vertexForm_eq_sum
    (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K))
    (v : TangentStars.Vertex) :
    vertexForm dx v = ∑ i, dx (Pi.single i 1) v • X i := rfl

/-- The polynomial space generated by the coordinate rows of an ambient vertex set. -/
def vertexSpace (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K))
    (S : Finset TangentStars.Vertex) : Submodule K (Poly K) :=
  (TangentStars.rowSpan dx S).map coordinatePolynomial

/-- A face cotangent space realized as polynomial linear forms. -/
def F (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K))
    (f : Fin 8) : Submodule K (Poly K) :=
  (TangentStars.faceSpace dx f).map coordinatePolynomial

/-- The opposite intersection uses exactly the two slots `2*l` and `2*l+1`. -/
def U (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K))
    (l : Fin 4) : Submodule K (Poly K) :=
  F dx (OppositeIntersection.minusFace l) ⊓ F dx (OppositeIntersection.plusFace l)

/-- Polynomial realization commutes with taking the span of coordinate rows. -/
theorem vertexSpace_eq_span
    (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K))
    (S : Finset TangentStars.Vertex) :
    vertexSpace dx S = Submodule.span K (vertexForm dx '' (S : Set TangentStars.Vertex)) := by
  rw [vertexSpace, TangentStars.rowSpan, Submodule.map_span]
  congr 1
  exact Set.image_image _ _ _

/-- The realized face is the span of its eight pulled-back coordinate polynomials. -/
theorem F_eq_vertexSpace
    (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K)) (f : Fin 8) :
    F dx f = vertexSpace dx (TangentStars.faceSet f) := rfl

/-- Every face generator is a homogeneous linear form. -/
theorem F_le_homogeneous
    (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K)) (f : Fin 8) :
    F dx f ≤ homogeneousSubmodule (Fin 11) K 1 :=
  map_le_homogeneous _

/-- The opposite intersection embeds in both face subspaces. -/
theorem U_le_faces
    (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K)) (l : Fin 4) :
    U dx l ≤ F dx (OppositeIntersection.minusFace l) ⊓
      F dx (OppositeIntersection.plusFace l) := le_rfl

/-- Opposite intersection generators are homogeneous linear forms. -/
theorem U_le_homogeneous
    (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K)) (l : Fin 4) :
    U dx l ≤ homogeneousSubmodule (Fin 11) K 1 :=
  inf_le_left.trans (F_le_homogeneous dx _)

/-- The xor opposite convention agrees with the two-slot opposite convention. -/
theorem opposite_minusFace (l : Fin 4) :
    TangentStars.opposite (OppositeIntersection.minusFace l) =
      OppositeIntersection.plusFace l := by
  fin_cases l <;> decide

section Geometry

variable (dx : TangentStars.Tangent K →ₗ[K] (TangentStars.Vertex → K))
    (hdx : Function.Injective dx) (n : Fin 8 → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentStars.TangentEquations dx n)

include hdx hn heq

/-- Every realized face space has dimension seven. -/
theorem F_finrank (f : Fin 8) : finrank K (F dx f) = 7 := by
  rw [F, finrank_map_coordinatePolynomial]
  exact TangentStars.faceSpace_finrank dx hdx n hn heq f

/-- The two opposite polynomial face spaces exhaust all linear forms. -/
theorem opposite_sup (f : Fin 8) :
    F dx f ⊔ F dx (TangentStars.opposite f) = homogeneousSubmodule (Fin 11) K 1 := by
  rw [F, F, ← Submodule.map_sup, TangentStars.opposite_sup dx hdx n hn heq,
    Submodule.map_top, range_coordinatePolynomial]

/-- The spanning input required by the derivative-error lemma, with its exact slots. -/
theorem opposite_span (l : Fin 4) :
    homogeneousSubmodule (Fin 11) K 1 ≤
      F dx (OppositeIntersection.minusFace l) ⊔ F dx (OppositeIntersection.plusFace l) := by
  have h := opposite_sup dx hdx n hn heq (OppositeIntersection.minusFace l)
  rw [opposite_minusFace] at h
  exact h.ge

omit hdx hn heq in
/-- Opposite intersections transport from the actual tangent covector spaces. -/
theorem U_eq_map (l : Fin 4) :
    U dx l = (TangentStars.faceSpace dx (OppositeIntersection.minusFace l) ⊓
      TangentStars.faceSpace dx (TangentStars.opposite
        (OppositeIntersection.minusFace l))).map coordinatePolynomial := by
  rw [opposite_minusFace, map_inf_coordinatePolynomial]
  rfl

/-- Each realized opposite cotangent intersection has dimension three. -/
theorem U_finrank (l : Fin 4) : finrank K (U dx l) = 3 := by
  rw [U_eq_map, finrank_map_coordinatePolynomial]
  exact TangentStars.opposite_intersection_finrank dx hdx n hn heq _

/-- Adjacent polynomial face spaces intersect exactly in their four common rows. -/
theorem adjacent_intersection (f g : Fin 8) (hfg : TangentStars.Adjacent f g) :
    F dx f ⊓ F dx g = vertexSpace dx (TangentStars.faceSet f ∩ TangentStars.faceSet g) := by
  rw [F, F, ← map_inf_coordinatePolynomial,
    TangentStars.adjacent_intersection dx hdx n hn heq f g hfg]
  rfl

/-- Adjacent intersections have dimension four. -/
theorem adjacent_intersection_finrank (f g : Fin 8) (hfg : TangentStars.Adjacent f g) :
    finrank K ↥(F dx f ⊓ F dx g) = 4 := by
  rw [F, F, ← map_inf_coordinatePolynomial, finrank_map_coordinatePolynomial]
  exact TangentStars.adjacent_intersection_finrank dx hdx n hn heq f g hfg

/-- The seven local generators retain precisely the face slots zero through six. -/
theorem F_eq_span_localSeven (f : Fin 8) :
    F dx f = Submodule.span K (Set.range (fun i : Fin 7 =>
      vertexForm dx (TangentStars.faceVertex f i.castSucc))) := by
  rw [F, TangentStars.faceSpace_eq_localSeven dx hdx n hn heq,
    Submodule.map_span, ← Set.range_comp]
  rfl

/-- Those seven local polynomial generators are linearly independent. -/
theorem localSeven_independent (f : Fin 8) :
    LinearIndependent K (fun i : Fin 7 =>
      vertexForm dx (TangentStars.faceVertex f i.castSucc)) := by
  have h := TangentStars.face_free_rows_independent dx hdx n hn heq f (Fin.last 7)
  simpa only [Fin.succAbove_last, Function.comp_def, vertexForm] using h.map' coordinatePolynomial
    (LinearMap.ker_eq_bot.mpr coordinatePolynomial_injective)

/-- The actual derivative-error membership with the geometric conditions discharged.
The remaining inputs are quadratic correction factors, constant differentiation
directions, and a positive-degree tuple in the actual opposite polynomial space. -/
theorem derivativeError_mem_faceSum
    (Δ : Fin 4 → Fin 3 → Poly K) (hΔ : ∀ l k, (Δ l k).IsHomogeneous 2)
    (w : Fin 4 → Fin 3 → Fin 11 → K)
    {d : ℕ} (hd : 1 ≤ d) {p : OppositeIntersection.Tuple K}
    (hp : p ∈ OppositeIntersection.oppositeSpace (U dx) d) (i : Fin 11) :
    OppositeIntersection.derivativeError Δ w i p ∈ OppositeIntersection.faceSum (F dx) d :=
  OppositeIntersection.derivativeError_mem_faceSum (F_le_homogeneous dx) (U_le_faces dx)
    (opposite_span dx hdx n hn heq) Δ hΔ w hd hp i

end Geometry

end IntegrableSystems.Variational.VBKP.ConjH.TangentPolynomialSpaces
