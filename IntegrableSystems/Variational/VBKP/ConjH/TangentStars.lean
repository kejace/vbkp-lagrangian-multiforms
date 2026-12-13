module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

/-!
# Tangent stars of the BKP four-cube

The only geometric inputs are an injective eleven-dimensional tangent map,
eight linear face equations, and nonzero coefficients in every face equation.
All masks, including the eleven radius-two coordinates, use increasing decimal
order. The face number is twice its fixed direction plus its side. No base
point, nonlinear chart, or computational witness is part of this module.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.TangentStars

open Finset Submodule Module

/-- Cube vertices, in increasing decimal mask order. -/
abbrev Vertex := Fin 16

/-- Three-faces, with number `2 * direction + side`. -/
abbrev Face := Fin 8

/-- The local slots of each face, in increasing local mask order. -/
def faceVertex : Face → Fin 8 → Vertex :=
  ![![0, 2, 4, 6, 8, 10, 12, 14], ![1, 3, 5, 7, 9, 11, 13, 15],
    ![0, 1, 4, 5, 8, 9, 12, 13], ![2, 3, 6, 7, 10, 11, 14, 15],
    ![0, 1, 2, 3, 8, 9, 10, 11], ![4, 5, 6, 7, 12, 13, 14, 15],
    ![0, 1, 2, 3, 4, 5, 6, 7], ![8, 9, 10, 11, 12, 13, 14, 15]]

/-- The star ordering required by the formal Conjecture H design. -/
def starMask : Fin 11 → Vertex := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12]

/-- The radius-two ball about a cube vertex. Translation is Boolean xor. -/
def ballVertex (c : Vertex) (i : Fin 11) : Vertex := c ^^^ starMask i

/-- The four vertices at distance three from the center. -/
def thirdVertex (c : Vertex) (i : Fin 4) : Vertex := c ^^^ ![7, 11, 13, 14] i

/-- The unique vertex at distance four from the center. -/
def antipode (c : Vertex) : Vertex := c ^^^ 15

/-- The eight vertices of a three-face. -/
def faceSet (f : Face) : Finset Vertex := univ.image (faceVertex f)

/-- The eleven vertices in a radius-two ball. -/
def ballSet (c : Vertex) : Finset Vertex := univ.image (ballVertex c)

/-- Opposite faces differ only in their side. -/
def opposite (f : Face) : Face := f ^^^ 1

/-- Adjacent faces fix distinct directions. -/
def Adjacent (f g : Face) : Prop := f.val / 2 ≠ g.val / 2

/-- Every local slot labels a distinct vertex. -/
theorem faceVertex_injective : ∀ f, Function.Injective (faceVertex f) := by decide

/-- Radius-two labels have no repetitions. -/
theorem ballVertex_injective : ∀ c, Function.Injective (ballVertex c) := by decide

/-- Four incident face equations individually solve the four third-layer entries. -/
theorem third_solve : ∀ c i, ∃ f j, faceVertex f j = thirdVertex c i ∧
    ∀ k, k ≠ j → ∃ s, faceVertex f k = ballVertex c s := by decide +kernel

/-- A fifth face equation solves the antipode once the first three layers vanish. -/
theorem antipode_solve : ∀ c, ∃ f j, faceVertex f j = antipode c ∧
    ∀ k, k ≠ j → (∃ s, faceVertex f k = ballVertex c s) ∨
      (∃ i, faceVertex f k = thirdVertex c i) := by decide +kernel

/-- The three layers used by the four-plus-one solve exhaust the cube. -/
theorem layers_exhaust : ∀ c v, (∃ s, v = ballVertex c s) ∨
    (∃ i, v = thirdVertex c i) ∨ v = antipode c := by decide

/-- A face through a star center has seven near vertices. -/
theorem face_near_card : ∀ f c, c ∈ faceSet f →
    (faceSet f ∩ ballSet c).card = 7 := by decide +kernel

/-- There is exactly one far vertex of a face through a given center. -/
theorem face_far_unique : ∀ f c, c ∈ faceSet f → ∃ j,
    faceVertex f j ∉ ballSet c ∧
      ∀ k, k ≠ j → faceVertex f k ∈ ballSet c := by decide +kernel

/-- Adjacent faces have a common vertex and four common near coordinates. -/
theorem adjacent_combinatorics : ∀ f g, Adjacent f g → ∃ c,
    c ∈ faceSet f ∧ c ∈ faceSet g ∧
    faceSet f ∩ faceSet g ⊆ ballSet c ∧
    (faceSet f ∩ faceSet g).card = 4 ∧
    ((faceSet f ∩ ballSet c) ∪ (faceSet g ∩ ballSet c)).card = 10 := by
  unfold Adjacent
  decide +kernel

/-- The two opposite faces partition all sixteen vertices. -/
theorem opposite_cover : ∀ f, faceSet f ∪ faceSet (opposite f) = univ := by decide

section Linear

variable {K : Type*} [Field K]

/-- The eleven-dimensional abstract tangent space. -/
abbrev Tangent (K : Type*) := Fin 11 → K

/-- A single ambient coordinate pulled back to the tangent space. -/
def row (dx : Tangent K →ₗ[K] (Vertex → K)) (v : Vertex) :
    Module.Dual K (Tangent K) := (LinearMap.proj v).comp dx

/-- Projection of the tangent map to a radius-two ball. -/
def starMap (dx : Tangent K →ₗ[K] (Vertex → K)) (c : Vertex) :
    Tangent K →ₗ[K] (Fin 11 → K) := LinearMap.pi fun i => row dx (ballVertex c i)

/-- The explicit face tangent equations, with all eight slopes retained. -/
def TangentEquations (dx : Tangent K →ₗ[K] (Vertex → K))
    (n : Face → Fin 8 → K) : Prop :=
  ∀ f t, ∑ i, n f i * dx t (faceVertex f i) = 0

/-- A finite set of pulled-back coordinate rows. -/
def rowSpan (dx : Tangent K →ₗ[K] (Vertex → K)) (S : Finset Vertex) :
    Submodule K (Module.Dual K (Tangent K)) := span K (row dx '' (S : Set Vertex))

/-- The cotangent space generated by all eight rows of one face. -/
def faceSpace (dx : Tangent K →ₗ[K] (Vertex → K)) (f : Face) := rowSpan dx (faceSet f)

/-- Nonzero slope solves a face equation when its other seven entries vanish. -/
theorem solve_entry (n : Fin 8 → K) (hn : ∀ i, n i ≠ 0) (x : Fin 8 → K)
    (h : ∑ i, n i * x i = 0) (j : Fin 8) (hx : ∀ i, i ≠ j → x i = 0) : x j = 0 := by
  have hs : ∑ i, n i * x i = n j * x j := by
    apply Finset.sum_eq_single j
    · intro i _ hij
      rw [hx i hij, mul_zero]
    · simp
  rw [hs] at h
  exact (mul_eq_zero.mp h).resolve_left (hn j)

/-- Four-plus-one elimination: a tangent vector vanishing on a ball is zero. -/
theorem tangent_zero_of_ball_zero (dx : Tangent K →ₗ[K] (Vertex → K))
    (n : Face → Fin 8 → K) (hn : ∀ f i, n f i ≠ 0)
    (heq : TangentEquations dx n) (c : Vertex) (t : Tangent K)
    (ht : ∀ i, dx t (ballVertex c i) = 0) : dx t = 0 := by
  have hthird : ∀ i, dx t (thirdVertex c i) = 0 := by
    intro i
    obtain ⟨f, j, hj, hrest⟩ := third_solve c i
    rw [← hj]
    apply solve_entry (n f) (hn f) _ (heq f t) j
    intro k hk
    obtain ⟨s, hs⟩ := hrest k hk
    rw [hs]
    exact ht s
  have hlast : dx t (antipode c) = 0 := by
    obtain ⟨f, j, hj, hrest⟩ := antipode_solve c
    rw [← hj]
    apply solve_entry (n f) (hn f) _ (heq f t) j
    intro k hk
    rcases hrest k hk with ⟨s, hs⟩ | ⟨i, hi⟩
    · rw [hs]; exact ht s
    · rw [hi]; exact hthird i
  funext v
  rcases layers_exhaust c v with ⟨s, rfl⟩ | ⟨i, rfl⟩ | rfl
  · exact ht s
  · exact hthird i
  · exact hlast

/-- Every radius-two projection is bijective, using only the face equations. -/
theorem starMap_bijective (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n) (c : Vertex) :
    Function.Bijective (starMap dx c) := by
  have hi : Function.Injective (starMap dx c) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    apply hdx
    rw [map_zero]
    apply tangent_zero_of_ball_zero dx n hn heq c t
    intro i
    exact congrFun ht i
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

/-- The radius-two coordinate rows form an independent family. -/
theorem star_rows_independent (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n) (c : Vertex) :
    LinearIndependent K (fun i => row dx (ballVertex c i)) := by
  have hi := LinearMap.dualMap_injective_of_surjective
    (starMap_bijective dx hdx n hn heq c).surjective
  have h := (Pi.basisFun K (Fin 11)).dualBasis.linearIndependent.map'
    (starMap dx c).dualMap (LinearMap.ker_eq_bot.mpr hi)
  convert h using 1
  funext i
  ext t
  simp [starMap, row]

/-- Inclusion of vertex sets gives inclusion of their row spaces. -/
theorem rowSpan_mono (dx : Tangent K →ₗ[K] (Vertex → K))
    {S U : Finset Vertex} (h : S ⊆ U) : rowSpan dx S ≤ rowSpan dx U := by
  apply span_mono
  exact Set.image_mono h

/-- A coordinate row belongs to the span of any set containing its vertex. -/
theorem row_mem_rowSpan (dx : Tangent K →ₗ[K] (Vertex → K))
    {S : Finset Vertex} {v : Vertex} (hv : v ∈ S) : row dx v ∈ rowSpan dx S :=
  subset_span ⟨v, hv, rfl⟩

/-- Spanning a union of vertex sets is the sum of the row spaces. -/
theorem rowSpan_union (dx : Tangent K →ₗ[K] (Vertex → K)) (S U : Finset Vertex) :
    rowSpan dx (S ∪ U) = rowSpan dx S ⊔ rowSpan dx U := by
  simp only [rowSpan, Finset.coe_union, Set.image_union, span_union]

/-- Every subset of a free radius-two ball has the expected row rank. -/
theorem rowSpan_finrank_of_subset_ball (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n)
    (c : Vertex) (S : Finset Vertex) (hS : S ⊆ ballSet c) :
    finrank K (rowSpan dx S) = S.card := by
  classical
  have hs : ∀ v : S, ∃ i, ballVertex c i = v := by
    intro v
    exact Finset.mem_image.mp (hS v.property) |>.imp fun i hi => hi.2
  let idx (v : S) : Fin 11 := Classical.choose (hs v)
  have hidx (v : S) : ballVertex c (idx v) = v := Classical.choose_spec (hs v)
  have hi : Function.Injective idx := by
    intro v w h
    apply Subtype.ext
    rw [← hidx v, ← hidx w, h]
  have hli : LinearIndependent K (fun v : S => row dx v) := by
    convert (star_rows_independent dx hdx n hn heq c).comp idx hi using 1
    funext v
    change row dx v = row dx (ballVertex c (idx v))
    rw [hidx]
  have hset : (Set.range fun v : S => row dx v) = row dx '' (S : Set Vertex) := by
    ext x
    simp
  rw [rowSpan, ← hset]
  simpa using finrank_span_eq_card hli

/-- On a face through the center, its seven near rows span all eight rows. -/
theorem faceSpace_eq_near (dx : Tangent K →ₗ[K] (Vertex → K))
    (n : Face → Fin 8 → K) (hn : ∀ f i, n f i ≠ 0)
    (heq : TangentEquations dx n) (f : Face) (c : Vertex) (hc : c ∈ faceSet f) :
    faceSpace dx f = rowSpan dx (faceSet f ∩ ballSet c) := by
  classical
  apply le_antisymm
  · obtain ⟨j, hj, hrest⟩ := face_far_unique f c hc
    have hrel : ∑ i, n f i • row dx (faceVertex f i) = 0 := by
      apply LinearMap.ext
      intro t
      simpa [row] using heq f t
    have hsum : (∑ i ∈ univ.erase j, n f i • row dx (faceVertex f i)) ∈
        rowSpan dx (faceSet f ∩ ballSet c) := by
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.smul_mem
      apply row_mem_rowSpan
      exact mem_inter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩,
        hrest i (mem_erase.mp hi).1⟩
    have hjrow : row dx (faceVertex f j) ∈ rowSpan dx (faceSet f ∩ ballSet c) := by
      apply (Submodule.smul_mem_iff _ (hn f j)).mp
      have hr : n f j • row dx (faceVertex f j) =
          -(∑ i ∈ univ.erase j, n f i • row dx (faceVertex f i)) := by
        apply eq_neg_of_add_eq_zero_left
        rw [Finset.add_sum_erase univ (fun i => n f i • row dx (faceVertex f i)) (mem_univ j)]
        exact hrel
      rw [hr]
      exact Submodule.neg_mem _ hsum
    apply span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    by_cases hi : i = j
    · simpa [hi] using hjrow
    · apply row_mem_rowSpan
      exact mem_inter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, hrest i hi⟩
  · exact rowSpan_mono dx inter_subset_left

/-- Every three-face cotangent space has dimension seven. -/
theorem faceSpace_finrank (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n) (f : Face) :
    finrank K (faceSpace dx f) = 7 := by
  have hc : faceVertex f 0 ∈ faceSet f := mem_image.mpr ⟨0, mem_univ _, rfl⟩
  rw [faceSpace_eq_near dx n hn heq f _ hc,
    rowSpan_finrank_of_subset_ball dx hdx n hn heq _ _ inter_subset_right,
    face_near_card f _ hc]

/-- The rows of all ambient vertices span the full cotangent space. -/
theorem rowSpan_univ (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n) :
    rowSpan dx univ = ⊤ := by
  have hfull : rowSpan dx (ballSet 0) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [rowSpan_finrank_of_subset_ball dx hdx n hn heq 0 _ (Subset.refl _)]
    simp [ballSet, card_image_of_injective _ (ballVertex_injective 0)]
  exact top_le_iff.mp (hfull ▸ rowSpan_mono dx (subset_univ _))

/-- Opposite faces together span the whole eleven-dimensional cotangent space. -/
theorem opposite_sup (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n) (f : Face) :
    faceSpace dx f ⊔ faceSpace dx (opposite f) = ⊤ := by
  rw [faceSpace, faceSpace, ← rowSpan_union, opposite_cover]
  exact rowSpan_univ dx hdx n hn heq

/-- The opposite-face cotangent intersection has dimension three. -/
theorem opposite_intersection_finrank (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n) (f : Face) :
    finrank K ↥(faceSpace dx f ⊓ faceSpace dx (opposite f)) = 3 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (faceSpace dx f) (faceSpace dx (opposite f))
  rw [opposite_sup dx hdx n hn heq, finrank_top,
    faceSpace_finrank dx hdx n hn heq, faceSpace_finrank dx hdx n hn heq] at h
  have hd : finrank K (Module.Dual K (Tangent K)) = 11 := by simp [Tangent]
  rw [hd] at h
  omega

/-- Adjacent face cotangent spaces intersect exactly in their four common rows. -/
theorem adjacent_intersection (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n)
    (f g : Face) (hfg : Adjacent f g) :
    faceSpace dx f ⊓ faceSpace dx g = rowSpan dx (faceSet f ∩ faceSet g) := by
  obtain ⟨c, hcf, hcg, hsub, hcard, hucard⟩ := adjacent_combinatorics f g hfg
  have hcommon := rowSpan_finrank_of_subset_ball dx hdx n hn heq c _ hsub
  rw [hcard] at hcommon
  have hsup : finrank K ↥(faceSpace dx f ⊔ faceSpace dx g) = 10 := by
    rw [faceSpace_eq_near dx n hn heq f c hcf,
      faceSpace_eq_near dx n hn heq g c hcg, ← rowSpan_union,
      rowSpan_finrank_of_subset_ball dx hdx n hn heq c _
        (union_subset inter_subset_right inter_subset_right), hucard]
  have hi := Submodule.finrank_sup_add_finrank_inf_eq (faceSpace dx f) (faceSpace dx g)
  rw [hsup, faceSpace_finrank dx hdx n hn heq,
    faceSpace_finrank dx hdx n hn heq] at hi
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact le_inf (rowSpan_mono dx inter_subset_left) (rowSpan_mono dx inter_subset_right)
  · omega

/-- Adjacent intersections have dimension four. -/
theorem adjacent_intersection_finrank (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n)
    (f g : Face) (hfg : Adjacent f g) :
    finrank K ↥(faceSpace dx f ⊓ faceSpace dx g) = 4 := by
  obtain ⟨c, _, _, hsub, hcard, _⟩ := adjacent_combinatorics f g hfg
  rw [adjacent_intersection dx hdx n hn heq f g hfg,
    rowSpan_finrank_of_subset_ball dx hdx n hn heq c _ hsub, hcard]

/-- Restriction of the ambient tangent vector to the eight face vertices. -/
def faceMap (dx : Tangent K →ₗ[K] (Vertex → K)) (f : Face) :
    Tangent K →ₗ[K] (Fin 8 → K) := LinearMap.pi fun i => row dx (faceVertex f i)

/-- The linear normal equation on one face, with ordinary slope coefficients. -/
def faceNormal (n : Fin 8 → K) : (Fin 8 → K) →ₗ[K] K :=
  ∑ i, n i • LinearMap.proj i

/-- Every solution of a face tangent equation lifts to an ambient tangent vector. -/
theorem faceMap_lift (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n)
    (f : Face) (x : Fin 8 → K) (hx : ∑ i, n f i * x i = 0) :
    ∃ t, ∀ i, dx t (faceVertex f i) = x i := by
  classical
  let c := faceVertex f 0
  have hc : c ∈ faceSet f := mem_image.mpr ⟨0, mem_univ _, rfl⟩
  obtain ⟨j, _, hrest⟩ := face_far_unique f c hc
  obtain ⟨t, ht⟩ := (starMap_bijective dx hdx n hn heq c).surjective
    (fun s => x (Function.invFun (faceVertex f) (ballVertex c s)))
  have hnear (k : Fin 8) (hk : k ≠ j) : dx t (faceVertex f k) = x k := by
    obtain ⟨s, _, hs⟩ := mem_image.mp (hrest k hk)
    have hts : dx t (ballVertex c s) =
        x (Function.invFun (faceVertex f) (ballVertex c s)) := congrFun ht s
    rw [hs, Function.leftInverse_invFun (faceVertex_injective f) k] at hts
    exact hts
  have hz : ∑ i, n f i * (dx t (faceVertex f i) - x i) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, heq f t, hx, sub_self]
  have hj := solve_entry (n f) (hn f) _ hz j (fun k hk => sub_eq_zero.mpr (hnear k hk))
  refine ⟨t, fun k => ?_⟩
  by_cases hk : k = j
  · subst k
    exact sub_eq_zero.mp hj
  · exact hnear k hk

/-- Restricting the tangent map to any face surjects onto its tangent hyperplane. -/
theorem faceMap_range (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n) (f : Face) :
    LinearMap.range (faceMap dx f) = LinearMap.ker (faceNormal (n f)) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    simpa [faceNormal, faceMap, row] using heq f t
  · intro hx
    obtain ⟨t, ht⟩ := faceMap_lift dx hdx n hn heq f x
      (by simpa [faceNormal] using hx)
    exact ⟨t, funext ht⟩

/-- The seven-coordinate face map obtained by deleting any chosen local slot. -/
def faceFreeMap (dx : Tangent K →ₗ[K] (Vertex → K)) (f : Face) (j : Fin 8) :
    Tangent K →ₗ[K] (Fin 7 → K) :=
  LinearMap.pi fun i => row dx (faceVertex f (j.succAbove i))

/-- Any seven coordinates of a face are free; in particular one may omit local slot seven. -/
theorem faceFreeMap_surjective (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n)
    (f : Face) (j : Fin 8) : Function.Surjective (faceFreeMap dx f j) := by
  intro y
  let a : K := -(∑ i, n f (j.succAbove i) * y i) / n f j
  let x : Fin 8 → K := j.insertNth a y
  have hx : ∑ i, n f i * x i = 0 := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [x, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    dsimp [a]
    field_simp [hn f j]
    ring
  obtain ⟨t, ht⟩ := faceMap_lift dx hdx n hn heq f x hx
  refine ⟨t, ?_⟩
  funext i
  change dx t (faceVertex f (j.succAbove i)) = y i
  rw [ht]
  simp [x]

/-- The rows of any seven local face coordinates are linearly independent. -/
theorem face_free_rows_independent (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n)
    (f : Face) (j : Fin 8) :
    LinearIndependent K (fun i : Fin 7 => row dx (faceVertex f (j.succAbove i))) := by
  have hi := LinearMap.dualMap_injective_of_surjective
    (faceFreeMap_surjective dx hdx n hn heq f j)
  have h := (Pi.basisFun K (Fin 7)).dualBasis.linearIndependent.map'
    (faceFreeMap dx f j).dualMap (LinearMap.ker_eq_bot.mpr hi)
  convert h using 1
  funext i
  ext t
  simp [faceFreeMap, row]

/-- The full face space agrees with the span after deleting any one local slot. -/
theorem faceSpace_eq_seven (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n)
    (f : Face) (j : Fin 8) :
    faceSpace dx f = span K (Set.range
      (fun i : Fin 7 => row dx (faceVertex f (j.succAbove i)))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact row_mem_rowSpan dx (mem_image.mpr ⟨j.succAbove i, mem_univ _, rfl⟩)
  · rw [finrank_span_eq_card (face_free_rows_independent dx hdx n hn heq f j),
      faceSpace_finrank dx hdx n hn heq]
    rfl

/-- In the design's seven-coordinate chart, the retained slots are exactly zero through six. -/
theorem faceSpace_eq_localSeven (dx : Tangent K →ₗ[K] (Vertex → K))
    (hdx : Function.Injective dx) (n : Face → Fin 8 → K)
    (hn : ∀ f i, n f i ≠ 0) (heq : TangentEquations dx n) (f : Face) :
    faceSpace dx f = span K (Set.range
      (fun i : Fin 7 => row dx (faceVertex f i.castSucc))) := by
  simpa only [Fin.succAbove_last] using faceSpace_eq_seven dx hdx n hn heq f (Fin.last 7)

end Linear

end IntegrableSystems.Variational.VBKP.ConjH.TangentStars
