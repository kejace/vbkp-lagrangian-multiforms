module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Universal diagonal gluing for edge quadrics

We formalize the basis-independent eight-coordinate test in §4.3 of
`docs/research/V-BKP/audits/20261212-conjh-phase1-astra63-audit.md`.
Vertices of the four-cube are decimal bitmasks; local cube slots are ordered
`000, 100, 010, 001, 110, 101, 011, 111`, as in `scripts/cas/vbkp-conjh/common.py`.

The surviving pair vector is `(-1, 1, -1, 1)` on `(07, 16, 25, 34)`.
Eight antisymmetric coordinate functionals kill symmetric matrices and give a
diagonal gluing matrix for arbitrary face slopes. Its determinant is exactly
`2^8` times the product of the sixteen selected slopes. Over a field with
`2 ≠ 0`, nonzero slopes therefore give injectivity and rank eight.

The algebraic theorem needs no point, parameter, obstruction basis, or numerical
certificate. Its application to `E(1,r,0)` and `E(1,-1,1)` uses the surviving
cell representative identified in the audit. The identification of that cell
line, and the subsequent analytic no-go implications, are separate statements.
-/

public section

namespace IntegrableSystems.Variational.VBKP

open scoped Matrix

/-- Three-face embeddings, in order `(1,0), (1,1), …, (4,0), (4,1)`. -/
def faceVerts : Fin 8 → Fin 8 → Fin 16 :=
  ![![0, 2, 4, 8, 6, 10, 12, 14],
    ![1, 3, 5, 9, 7, 11, 13, 15],
    ![0, 1, 4, 8, 5, 9, 12, 13],
    ![2, 3, 6, 10, 7, 11, 14, 15],
    ![0, 1, 2, 8, 3, 9, 10, 11],
    ![4, 5, 6, 12, 7, 13, 14, 15],
    ![0, 1, 2, 4, 3, 5, 6, 7],
    ![8, 9, 10, 12, 11, 13, 14, 15]]

/-- Boundary orientations `(-1)^(l-1) * (if side = 1 then 1 else -1)`. -/
def faceEps : Fin 8 → ℤ := ![-1, 1, 1, -1, -1, 1, 1, -1]

/-- Slot signs of the true surviving edge-quadric cell class. -/
def edgeSlotSign : Fin 8 → ℤ := ![-1, 1, -1, 1, 1, -1, 1, -1]

/-- Locate a vertex in a face; vertices outside the face have no local slot. -/
def faceSlot (f : Fin 8) (v : Fin 16) : Option (Fin 8) :=
  Fin.find? (fun s ↦ faceVerts f s == v)

/-- Each local slot is unique within its face. -/
theorem faceVerts_injective (f : Fin 8) : Function.Injective (faceVerts f) := by
  revert f
  decide

/-- Lookup succeeds exactly at the slot whose image is the given vertex. -/
theorem faceSlot_eq_some_iff (f : Fin 8) (v : Fin 16) (s : Fin 8) :
    faceSlot f v = some s ↔ faceVerts f s = v := by
  revert f v s
  decide +kernel

/-- The eight ordered vertex pairs used as antisymmetric gluing functionals. -/
def diagPairs : Fin 8 → Fin 16 × Fin 16 :=
  ![(0, 2), (1, 3), (0, 5), (2, 7), (0, 10), (4, 14), (0, 4), (8, 12)]

/-- Local slots of the two selected vertices in their designated face. -/
def diagSlots : Fin 8 → Fin 8 × Fin 8 :=
  ![(0, 1), (0, 1), (0, 4), (0, 4), (0, 6), (0, 6), (0, 3), (0, 3)]

/-- Signed factors, including face orientations, in the diagonal entries. -/
def diagCoeff : Fin 8 → ℤ := ![2, -2, -2, 2, 2, -2, -2, 2]

-- These finite combinatorial checks concern only embeddings, lookups, and signs.
-- All slopes remain arbitrary in the algebraic proofs below.
private theorem diag_lookup (f : Fin 8) :
    faceSlot f (diagPairs f).1 = some (diagSlots f).1 ∧
    faceSlot f (diagPairs f).2 = some (diagSlots f).2 ∧
    faceEps f * (edgeSlotSign (diagSlots f).1 - edgeSlotSign (diagSlots f).2) =
      diagCoeff f := by
  revert f
  decide

private theorem offDiag_signs (i f : Fin 8) (h : i ≠ f) :
    (match faceSlot f (diagPairs i).1, faceSlot f (diagPairs i).2 with
    | some sv, some sw => edgeSlotSign sv == edgeSlotSign sw
    | _, _ => true) = true := by
  revert i f
  decide

variable {K : Type*} [CommRing K]

/-- Evaluation of `r_vw - r_wv` on one face's surviving gluing column.
The formula extends to all vertex pairs; we select only distance-one/two pairs. -/
def glueEntry (n : Fin 8 → Fin 8 → K) (f : Fin 8) (v w : Fin 16) : K :=
  match faceSlot f v, faceSlot f w with
  | some sv, some sw =>
      (faceEps f : K) * n f sv * n f sw * ((edgeSlotSign sv - edgeSlotSign sw : ℤ) : K)
  | _, _ => 0

/-- The gluing entry on two vertices belonging to the same face. -/
theorem glueEntry_of_slots (n : Fin 8 → Fin 8 → K) (f sv sw : Fin 8) :
    glueEntry n f (faceVerts f sv) (faceVerts f sw) =
      (faceEps f : K) * n f sv * n f sw * ((edgeSlotSign sv - edgeSlotSign sw : ℤ) : K) := by
  simp [glueEntry, (faceSlot_eq_some_iff f _ sv).mpr rfl,
    (faceSlot_eq_some_iff f _ sw).mpr rfl]

/-- The eight selected antisymmetric functionals applied to the eight face columns. -/
def edgeDiagGluingMat (n : Fin 8 → Fin 8 → K) : Matrix (Fin 8) (Fin 8) K :=
  fun i f ↦ glueEntry n f (diagPairs i).1 (diagPairs i).2

/-- Every off-diagonal entry vanishes, for arbitrary slopes. -/
theorem edgeDiagGluingMat_offDiag (n : Fin 8 → Fin 8 → K) (i f : Fin 8)
    (h : i ≠ f) : edgeDiagGluingMat n i f = 0 := by
  have hs := offDiag_signs i f h
  unfold edgeDiagGluingMat glueEntry
  cases hv : faceSlot f (diagPairs i).1 with
  | none => rfl
  | some sv =>
    cases hw : faceSlot f (diagPairs i).2 with
    | none => rfl
    | some sw =>
      simp only [hv, hw, beq_iff_eq] at hs
      simp [hs]

/-- The diagonal is `(+2, -2, -2, +2, +2, -2, -2, +2)` times the selected slopes. -/
theorem edgeDiagGluingMat_diag (n : Fin 8 → Fin 8 → K) (f : Fin 8) :
    edgeDiagGluingMat n f f =
      (diagCoeff f : K) * n f (diagSlots f).1 * n f (diagSlots f).2 := by
  obtain ⟨hv, hw, hc⟩ := diag_lookup f
  simp only [edgeDiagGluingMat, glueEntry, hv, hw]
  calc
    _ = ((faceEps f * (edgeSlotSign (diagSlots f).1 -
          edgeSlotSign (diagSlots f).2) : ℤ) : K) *
          n f (diagSlots f).1 * n f (diagSlots f).2 := by
      push_cast
      ring
    _ = _ := by rw [hc]

/-- The combinatorial calculation identifies the entire matrix with a diagonal matrix. -/
theorem edgeDiagGluingMat_eq_diagonal (n : Fin 8 → Fin 8 → K) :
    edgeDiagGluingMat n = Matrix.diagonal
      (fun f ↦ (diagCoeff f : K) * n f (diagSlots f).1 * n f (diagSlots f).2) := by
  ext i f
  by_cases h : i = f
  · subst f
    simp [edgeDiagGluingMat_diag]
  · simpa [Matrix.diagonal, h] using edgeDiagGluingMat_offDiag n i f h

/-- The four negative signs cancel, leaving a positive factor `2^8`. -/
theorem edgeDiagGluingMat_det (n : Fin 8 → Fin 8 → K) :
    (edgeDiagGluingMat n).det =
      (2 : K) ^ 8 * ∏ f, (n f (diagSlots f).1 * n f (diagSlots f).2) := by
  rw [edgeDiagGluingMat_eq_diagonal, Matrix.det_diagonal]
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib]
  have hc : (∏ f : Fin 8, (diagCoeff f : K)) = (2 : K) ^ 8 := by
    norm_num [Fin.prod_univ_succ, diagCoeff]
  rw [hc]

/-- Every antisymmetric coordinate functional annihilates every symmetric matrix. -/
theorem antisym_kills_symmetric {ι : Type*} (S : Matrix ι ι K)
    (hS : ∀ v w, S v w = S w v) (v w : ι) : S v w - S w v = 0 := by
  rw [hS v w, sub_self]

section Regular

variable {F : Type*} [Field F]

/-- At regular slopes in characteristic different from two, the determinant is nonzero. -/
theorem edgeDiagGluingMat_det_ne_zero (n : Fin 8 → Fin 8 → F)
    (h2 : (2 : F) ≠ 0) (hn : ∀ f s, n f s ≠ 0) :
    (edgeDiagGluingMat n).det ≠ 0 := by
  rw [edgeDiagGluingMat_det]
  exact mul_ne_zero (pow_ne_zero _ h2)
    (Finset.prod_ne_zero_iff.mpr fun f _ ↦ mul_ne_zero (hn f _) (hn f _))

/-- The universal diagonal edge-quadric gluing map is injective at every regular point. -/
theorem edgeDiagGluingMat_mulVec_injective (n : Fin 8 → Fin 8 → F)
    (h2 : (2 : F) ≠ 0) (hn : ∀ f s, n f s ≠ 0) :
    Function.Injective (edgeDiagGluingMat n).mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero (edgeDiagGluingMat_det_ne_zero n h2 hn)

/-- Consequently, every vector of face coefficients in the gluing kernel is zero. -/
theorem edgeDiagGluingMat_mulVec_eq_zero (n : Fin 8 → Fin 8 → F)
    (h2 : (2 : F) ≠ 0) (hn : ∀ f s, n f s ≠ 0) (x : Fin 8 → F)
    (hx : edgeDiagGluingMat n *ᵥ x = 0) : x = 0 :=
  edgeDiagGluingMat_mulVec_injective n h2 hn (hx.trans (Matrix.mulVec_zero _).symm)

/-- The gluing rank is eight at all regular slopes, with no point certificates. -/
theorem edgeDiagGluingMat_rank (n : Fin 8 → Fin 8 → F)
    (h2 : (2 : F) ≠ 0) (hn : ∀ f s, n f s ≠ 0) :
    (edgeDiagGluingMat n).rank = 8 :=
  Matrix.rank_of_det_ne_zero (edgeDiagGluingMat_det_ne_zero n h2 hn)

/-- Symmetric trivial contributions cannot cancel a nonzero combination of face classes. -/
theorem edge_gluing_mod_symmetric (n : Fin 8 → Fin 8 → F)
    (h2 : (2 : F) ≠ 0) (hn : ∀ f s, n f s ≠ 0)
    (S : Matrix (Fin 16) (Fin 16) F) (hS : ∀ v w, S v w = S w v)
    (x : Fin 8 → F)
    (h : ∀ i, S (diagPairs i).1 (diagPairs i).2 - S (diagPairs i).2 (diagPairs i).1 +
      ∑ f, glueEntry n f (diagPairs i).1 (diagPairs i).2 * x f = 0) : x = 0 := by
  apply edgeDiagGluingMat_mulVec_eq_zero n h2 hn x
  funext i
  simpa [antisym_kills_symmetric S hS, Matrix.mulVec, dotProduct, edgeDiagGluingMat] using h i

end Regular

end IntegrableSystems.Variational.VBKP
