module

public import IntegrableSystems.Variational.VBKP.PlanarEL3DSeparation

/-!
# BKP four-cube star chart and polynomial vertex-star separation

Vertices are bitmasks, with bit `d` representing direction `d : Fin 4`.
The eleven free coordinates are ordered as
`x0, x1, x2, x3, x4, x12, x13, x14, x23, x24, x34`.
The explicit Pfaffian completion satisfies all eight three-face equations over
every field. This asserts a completion with the given free coordinates, rather
than a description of every component of the eight-quadric zero locus.

For separation, each incident lower face uses its seven non-antipode free
coordinates. The seven Stanley–Reisner operators isolate the face omitting
direction four in an oriented corner relation. Over coefficients without
additive natural-number torsion, the planar decomposition theorem then gives
three two-face polynomials. Locality of the corner summands is an explicit
hypothesis; no analytic or variational bridge is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Finset MvPolynomial

noncomputable section

/-- The sixteen bitmask vertices of the four-cube. -/
abbrev BKPVertex := Fin 16

/-- A three-face fixes a direction and its Boolean side. -/
abbrev BKPThreeFace := Fin 4 × Bool

/-- The eight three-faces of the four-cube. -/
def FACES4 : Finset BKPThreeFace := univ

/-- Weight is the number of occupied directions in a vertex bitmask. -/
def bkpWeight (v : BKPVertex) : ℕ :=
  (univ.filter fun d : Fin 4 ↦ v.val.testBit d.val).card

/-- Slot maps use the increasing order of the three unfixed directions. -/
def sm (f : BKPThreeFace) : Fin 8 → BKPVertex :=
  if f.2 then
    ![![1, 3, 5, 7, 9, 11, 13, 15], ![2, 3, 6, 7, 10, 11, 14, 15],
      ![4, 5, 6, 7, 12, 13, 14, 15], ![8, 9, 10, 11, 12, 13, 14, 15]] f.1
  else
    ![![0, 2, 4, 6, 8, 10, 12, 14], ![0, 1, 4, 5, 8, 9, 12, 13],
      ![0, 1, 2, 3, 8, 9, 10, 11], ![0, 1, 2, 3, 4, 5, 6, 7]] f.1

/-- The slot map is a bijection onto the vertices on the prescribed side. -/
theorem sm_face_vertices : ∀ f : BKPThreeFace,
    Function.Injective (sm f) ∧
      ∀ v : BKPVertex, (∃ i, sm f i = v) ↔ v.val.testBit f.1.val = f.2 := by
  decide

/-- Indices of the eleven free coordinates in the sixteen-vertex field. -/
def bkpStarVertex : Fin 11 → BKPVertex := ![0, 1, 2, 4, 8, 3, 5, 9, 6, 10, 12]

/-- Precisely the vertices of weight at most two are free. -/
theorem bkpStarVertex_range : ∀ v : BKPVertex,
    (∃ i, bkpStarVertex i = v) ↔ bkpWeight v ≤ 2 := by
  decide

/-- Distinct star coordinates label distinct cube vertices. -/
theorem bkpStarVertex_injective : Function.Injective bkpStarVertex := by
  decide

section Chart

variable {K : Type*} [Field K]

/-- The boundary orientation, with lower-face signs `-1, 1, -1, 1`. -/
def bkpFaceSign (f : BKPThreeFace) : K :=
  (-1) ^ f.1.val * if f.2 then 1 else -1

/-- Multiplication by a face orientation is invertible, also in characteristic two. -/
theorem bkpFaceSign_sq (f : BKPThreeFace) : bkpFaceSign (K := K) f * bkpFaceSign f = 1 := by
  obtain ⟨l, t⟩ := f
  fin_cases l <;> cases t <;> norm_num [bkpFaceSign]

/-- The BKP quadric in binary slot order. -/
def Q_BKP (X : Fin 8 → K) : K := X 0 * X 7 - X 1 * X 6 + X 2 * X 5 - X 3 * X 4

/-- All eight BKP equations on a sixteen-vertex field. -/
def BKP4Solution (X : BKPVertex → K) : Prop :=
  ∀ f ∈ FACES4, Q_BKP (X ∘ sm f) = 0

/-- The four triple vertices and the final Pfaffian vertex, in bitmask order. -/
def bkpStarChart (x : Fin 11 → K) : BKPVertex → K :=
  ![x 0, x 1, x 2, x 5, x 3, x 6, x 8,
    (x 1 * x 8 - x 2 * x 6 + x 3 * x 5) / x 0,
    x 4, x 7, x 9, (x 1 * x 9 - x 2 * x 7 + x 4 * x 5) / x 0,
    x 10, (x 1 * x 10 - x 3 * x 7 + x 4 * x 6) / x 0,
    (x 2 * x 10 - x 3 * x 9 + x 4 * x 8) / x 0,
    (x 5 * x 10 - x 6 * x 9 + x 7 * x 8) / x 0]

/-- Restricting the completion to its star recovers the initial data. -/
@[simp] theorem bkpStarChart_free (x : Fin 11 → K) (i : Fin 11) :
    bkpStarChart x (bkpStarVertex i) = x i := by
  fin_cases i <;> rfl

/-- The eleven initial values are independent: completion is injective. -/
theorem bkpStarChart_injective : Function.Injective (bkpStarChart (K := K)) := by
  intro x y h
  funext i
  simpa using congrFun h (bkpStarVertex i)

/-- The Pfaffian star completion satisfies every lower and upper BKP face equation. -/
theorem bkpStarChart_satisfies_all_faces (x : Fin 11 → K) (h0 : x 0 ≠ 0) :
    BKP4Solution (bkpStarChart x) := by
  intro ⟨l, t⟩ _
  fin_cases l <;> cases t <;>
    simp [Q_BKP, sm, bkpStarChart] <;> field_simp <;> ring

end Chart

/-- The seven non-antipode free slots of each lower face, in planar slot order. -/
def bkpLowerSlot : Fin 4 → Fin 7 → Fin 11 :=
  ![![0, 2, 3, 4, 8, 9, 10], ![0, 1, 3, 4, 6, 7, 10],
    ![0, 1, 2, 4, 5, 7, 9], ![0, 1, 2, 3, 5, 6, 8]]

/-- The seven cube slots after dropping the triple vertex in slot seven. -/
def bkpNonAntipodeSlot : Fin 7 → Fin 8 := ![0, 1, 2, 4, 3, 5, 6]

/-- Lower-face free coordinates are the actual non-antipode face vertices. -/
theorem bkpLowerSlot_vertices : ∀ l : Fin 4, ∀ i : Fin 7,
    bkpStarVertex (bkpLowerSlot l i) = sm (l, false) (bkpNonAntipodeSlot i) := by
  decide

/-- Eliminating a lower-face antipode leaves precisely its seven free chart variables. -/
@[simp] theorem bkpStarChart_lower_free {K : Type*} [Field K] (x : Fin 11 → K)
    (l : Fin 4) (i : Fin 7) :
    bkpStarChart x (sm (l, false) (bkpNonAntipodeSlot i)) = x (bkpLowerSlot l i) := by
  rw [← bkpLowerSlot_vertices]
  exact bkpStarChart_free x _

/-- Every non-antipode vertex of every incident lower face has weight at most two. -/
theorem bkpLowerSlot_weight : ∀ l : Fin 4, ∀ i : Fin 7,
    bkpWeight (bkpStarVertex (bkpLowerSlot l i)) ≤ 2 := by
  decide

/-- Each lower face has seven distinct free coordinates. -/
theorem bkpLowerSlot_injective : ∀ l : Fin 4, Function.Injective (bkpLowerSlot l) := by
  decide

/-- The free-coordinate stencil of a lower three-face through vertex zero. -/
def bkpLowerStencil (l : Fin 4) : Finset (Fin 11) := univ.image (bkpLowerSlot l)

/-- Face `(3, 0)` uses `x0, x1, x2, x3, x12, x13, x23`. -/
theorem bkpLowerStencil_target : bkpLowerStencil 3 = {0, 1, 2, 3, 5, 6, 8} := by
  decide

/-- Each forbidden subset of the selected face is absent from every other lower face. -/
theorem bkpNonface_unique_lower : ∀ k : Fin 7, ∀ l : Fin 4,
    (∀ i ∈ planarNonface k, bkpLowerSlot 3 i ∈ bkpLowerStencil l) ↔ l = 3 := by
  decide

/-- Intersections with the other lower faces are exactly the three coordinate squares. -/
theorem bkpLowerStencil_intersections : ∀ j : Fin 3,
    bkpLowerStencil 3 ∩ bkpLowerStencil (![2, 1, 0] j) =
      (planarFace j).image (bkpLowerSlot 3) := by
  decide

section Separation

variable {K : Type*} [Field K]

/-- The oriented corner equation at zero, expressed in the eleven free coordinates. -/
def BKPStarCornerEquation (p : Fin 4 → MvPolynomial (Fin 11) K) : Prop :=
  ∑ l, bkpFaceSign (K := K) (l, false) • p l = 0

/-- Every Stanley–Reisner operator of face `(3, 0)` kills the other three summands. -/
theorem bkp4Cube_other_lower_annihilated (p : Fin 4 → MvPolynomial (Fin 11) K)
    (hlocal : ∀ l v, v ∉ bkpLowerStencil l → pderiv v (p l) = 0)
    (k : Fin 7) (l : Fin 4) (hl : l ≠ 3) :
    mixedPartial ((planarNonface k).map (bkpLowerSlot 3)) (p l) = 0 := by
  have h : ¬∀ i ∈ planarNonface k, bkpLowerSlot 3 i ∈ bkpLowerStencil l :=
    fun h ↦ hl ((bkpNonface_unique_lower k l).mp h)
  push Not at h
  obtain ⟨i, hi, hnot⟩ := h
  apply mixedPartial_eq_zero_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact hlocal l _ hnot

/-- Applying the seven mixed operators to the corner relation isolates the selected face. -/
theorem bkp4Cube_corner_annihilated (p : Fin 4 → MvPolynomial (Fin 11) K)
    (hlocal : ∀ l v, v ∉ bkpLowerStencil l → pderiv v (p l) = 0)
    (hsum : BKPStarCornerEquation p) : PlanarAnnihilated (bkpLowerSlot 3) (p 3) := by
  intro k
  have h := congrArg (mixedPartial ((planarNonface k).map (bkpLowerSlot 3))) hsum
  rw [map_sum, map_zero, sum_eq_single 3] at h
  · simpa [map_smul, bkpFaceSign] using h
  · intro l _ hl
    simp only [map_smul, bkp4Cube_other_lower_annihilated p hlocal k l hl, smul_zero]
  · simp

/-- The isolated equations in the named coordinate order: `12, 13, 23, 1, 2, 3`. -/
theorem bkp4Cube_corner_seven_operators (p : Fin 4 → MvPolynomial (Fin 11) K)
    (hlocal : ∀ l v, v ∉ bkpLowerStencil l → pderiv v (p l) = 0)
    (hsum : BKPStarCornerEquation p) :
    pderiv 5 (pderiv 6 (p 3)) = 0 ∧
      pderiv 5 (pderiv 8 (p 3)) = 0 ∧
      pderiv 6 (pderiv 8 (p 3)) = 0 ∧
      pderiv 5 (pderiv 3 (p 3)) = 0 ∧
      pderiv 6 (pderiv 2 (p 3)) = 0 ∧
      pderiv 8 (pderiv 1 (p 3)) = 0 ∧
      pderiv 1 (pderiv 2 (pderiv 3 (p 3))) = 0 := by
  simpa [bkpLowerSlot] using (planarAnnihilated_iff (bkpLowerSlot 3) (p 3)).mp
    (bkp4Cube_corner_annihilated p hlocal hsum)

/-- The space `P_0` of sums of the three two-face polynomials inside lower face `(3, 0)`.
The equality lives in the full eleven-coordinate polynomial ring. -/
def BKPVertexZeroSpace : Set (MvPolynomial (Fin 11) K) :=
  {p | ∃ f₁ f₂ f₃ : MvPolynomial (Fin 7) K,
    p = rename (bkpLowerSlot 3) f₁ + rename (bkpLowerSlot 3) f₂ +
      rename (bkpLowerSlot 3) f₃ ∧
    FaceSupported (planarFace 0) f₁ ∧ FaceSupported (planarFace 1) f₂ ∧
      FaceSupported (planarFace 2) f₃}

/-- Differential separation forces the selected corner summand into `P_0`.
The torsion hypothesis is used when passing from derivatives to monomial support. -/
theorem bkp4Cube_separates_into_twoFaceSum [NoZeroSMulDivisors ℕ K]
    (p : Fin 4 → MvPolynomial (Fin 11) K)
    (hlocal : ∀ l v, v ∉ bkpLowerStencil l → pderiv v (p l) = 0)
    (hsum : BKPStarCornerEquation p) : p 3 ∈ BKPVertexZeroSpace := by
  have hv := vars_subset_of_pderiv_eq_zero (p 3) (bkpLowerStencil 3) (hlocal 3)
  have hr : ↑(p 3).vars ⊆ Set.range (bkpLowerSlot 3) := by
    intro v hv'
    obtain ⟨i, _, hi⟩ := mem_image.mp (hv hv')
    exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := exists_rename_eq_of_vars_subset_range (p 3)
    (bkpLowerSlot 3) (bkpLowerSlot_injective 3) hr
  have ha := bkp4Cube_corner_annihilated p hlocal hsum
  have hfa : PlanarAnnihilated id f := by
    intro k
    apply rename_injective (bkpLowerSlot 3) (bkpLowerSlot_injective 3)
    simpa only [List.map_id, map_zero, ← mixedPartial_rename (bkpLowerSlot 3)
      (bkpLowerSlot_injective 3), hf] using ha k
  obtain ⟨f₁, f₂, f₃, he, h₁, h₂, h₃⟩ := stanleyReisner_twoFace_decomposition f hfa
  refine ⟨f₁, f₂, f₃, ?_, h₁, h₂, h₃⟩
  rw [← hf, he, map_add, map_add]

/-- Polynomial stencil locality supplies the differential locality hypotheses. -/
theorem bkp4Cube_vertexStar_separation [NoZeroSMulDivisors ℕ K]
    (p : Fin 4 → MvPolynomial (Fin 11) K)
    (hlocal : ∀ l, (p l).vars ⊆ bkpLowerStencil l)
    (hsum : BKPStarCornerEquation p) : p 3 ∈ BKPVertexZeroSpace := by
  apply bkp4Cube_separates_into_twoFaceSum p _ hsum
  intro l v hv
  exact pderiv_eq_zero_of_notMem_vars (fun hm ↦ hv (hlocal l hm))

end Separation

end

end IntegrableSystems.Variational.VBKP
