module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Function.DependsOn

/-!
# Trusted definitions for V-BKP Holomorphic Rigidity & Conjecture H

Imports ONLY Mathlib. Shared by `Challenge.lean` and `Solution.lean` so
`lake comparator` checks `VBKPChallenge.*` with zero definition-matching drift.
-/

@[expose] public section

namespace VBKPChallenge

open Function Finset
open scoped Topology

/-- The sixteen vertices of the four-cube as Boolean 4-tuples. -/
abbrev CubeVertex := Fin 4 → Bool

/-- A complex field on the sixteen vertices of the four-cube. -/
abbrev CubeField := CubeVertex → ℂ

/-- A three-face fixes one coordinate direction and its Boolean side. -/
abbrev ThreeFace := Fin 4 × Bool

/-- The eight vertices of a three-face. -/
def threeFaceVertices (f : ThreeFace) : Set CubeVertex := {v | v f.1 = f.2}

/-- A two-face fixes two distinct coordinate directions in increasing order. -/
abbrev TwoFace := {p : ThreeFace × ThreeFace // p.1.1 < p.2.1}

/-- The four vertices of a two-face. -/
def twoFaceVertices (q : TwoFace) : Set CubeVertex :=
  threeFaceVertices q.1.1 ∩ threeFaceVertices q.1.2

/-- Boundary orientation of a three-face in the oriented four-cube. -/
def faceSign (f : ThreeFace) : ℂ := (-1) ^ f.1.val * if f.2 then 1 else -1

/-- Face-local three-cochains on the four-cube. -/
def IsThreeCochain (M : ThreeFace → CubeField → ℂ) : Prop :=
  ∀ f, DependsOn (M f) (threeFaceVertices f)

/-- Square-local two-cochains on the four-cube. -/
def IsTwoCochain (m : TwoFace → CubeField → ℂ) : Prop :=
  ∀ q, DependsOn (m q) (twoFaceVertices q)

/-- Antisymmetric extension of a two-cochain to pairs of three-faces. -/
def pairExtension (m : TwoFace → CubeField → ℂ) (f g : ThreeFace) : CubeField → ℂ :=
  if h : f.1 < g.1 then m ⟨(f, g), h⟩
  else if h : g.1 < f.1 then -m ⟨(g, f), h⟩ else 0

/-- Horizontal cubical differential `d_h` from two-cochains to three-cochains. -/
def d_h (m : TwoFace → CubeField → ℂ) (f : ThreeFace) : CubeField → ℂ :=
  faceSign f • ∑ g, pairExtension m f g

/-- Alternating eight-face sum `d_top` on the four-cube. -/
def d_top (M : ThreeFace → CubeField → ℂ) : CubeField → ℂ :=
  ∑ f, faceSign f • M f

/-- Bitmask index (0..15) of a Boolean four-cube vertex. -/
def vertexIndex (v : CubeVertex) : Fin 16 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
    (if v 2 then 4 else 0) + (if v 3 then 8 else 0), by
      split_ifs <;> omega⟩

/-- The eleven radius-two star vertex bitmasks centered at `0`. -/
def bkpStarVertex : Fin 11 → Fin 16 := ![0, 1, 2, 4, 8, 3, 5, 9, 6, 10, 12]

/-- The discrete BKP (Miwa) eight-point quadric in binary slot order. -/
def Q_BKP (X : Fin 8 → ℂ) : ℂ := X 0 * X 7 - X 1 * X 6 + X 2 * X 5 - X 3 * X 4

/-- Face slot maps of the four-cube in increasing bitmask order. -/
def faceSlot (f : ThreeFace) : Fin 8 → Fin 16 :=
  if f.2 then
    ![![1, 3, 5, 7, 9, 11, 13, 15], ![2, 3, 6, 7, 10, 11, 14, 15],
      ![4, 5, 6, 7, 12, 13, 14, 15], ![8, 9, 10, 11, 12, 13, 14, 15]] f.1
  else
    ![![0, 2, 4, 6, 8, 10, 12, 14], ![0, 1, 4, 5, 8, 9, 12, 13],
      ![0, 1, 2, 3, 8, 9, 10, 11], ![0, 1, 2, 3, 4, 5, 6, 7]] f.1

/-- Explicit Pfaffian star parametrization of the eleven-dimensional BKP main chart. -/
noncomputable def bkpStarChart (x : Fin 11 → ℂ) : Fin 16 → ℂ :=
  ![x 0, x 1, x 2, x 5, x 3, x 6, x 8,
    (x 1 * x 8 - x 2 * x 6 + x 3 * x 5) / x 0,
    x 4, x 7, x 9, (x 1 * x 9 - x 2 * x 7 + x 4 * x 5) / x 0,
    x 10, (x 1 * x 10 - x 3 * x 7 + x 4 * x 6) / x 0,
    (x 2 * x 10 - x 3 * x 9 + x 4 * x 8) / x 0,
    (x 5 * x 10 - x 6 * x 9 + x 7 * x 8) / x 0]

/-- The Pfaffian star parametrization reindexed as a Boolean-vertex field. -/
noncomputable def bkpParamCube (z : Fin 11 → ℂ) : CubeField :=
  fun v ↦ bkpStarChart z (vertexIndex v)

/-- The rational BKP witness `a*` in bitmask order. -/
def aStar : Fin 16 → ℂ :=
  ![1, 2, 3, 5, 7, 11, 13, 28, 17, 19, 23, 74, 29, 112, 147, 139]

/-- The rational BKP witness `a*` as a Boolean-vertex field. -/
def aStarCube : CubeField := fun v ↦ aStar (vertexIndex v)

/-- The eleven star coordinates of `a*` centered at vertex `0`. -/
def zStar : Fin 11 → ℂ := fun i ↦ aStar (bkpStarVertex i)

/-- The torus part of the Pfaffian BKP main chart in `ℂ^16`. -/
def bkpMainChart : Set (Fin 16 → ℂ) :=
  {x | (∃ z : Fin 11 → ℂ, z 0 ≠ 0 ∧ bkpStarChart z = x) ∧ ∀ v, x v ≠ 0}

/-- Radius-two star bitmasks centered at vertex `v`. -/
def starMask (v : Fin 16) (i : Fin 11) : Fin 16 :=
  ⟨(v.val ^^^ (bkpStarVertex i).val) % 16, Nat.mod_lt _ (by decide)⟩

/-- Eleven-coordinate star projection centered at vertex `v`. -/
def bkpStarProjection (v : Fin 16) (x : Fin 16 → ℂ) : Fin 11 → ℂ :=
  fun i ↦ x (starMask v i)

/-- Five pivot three-faces supplying transverse BKP constraints at vertex `v`. -/
def bkpPivotFace (v : Fin 16) (j : Fin 5) : ThreeFace :=
  if h : j.val < 4 then (⟨j.val, h⟩, v.val.testBit j.val)
  else (0, !(v.val.testBit 0))

/-- The five transverse BKP quadric residuals at vertex `v`. -/
def bkpTransverseConstraints (v : Fin 16) (x : Fin 16 → ℂ) : Fin 5 → ℂ :=
  fun j ↦ Q_BKP (x ∘ faceSlot (bkpPivotFace v j))

/-- Each of the 64 seven-coordinate face projections (omitting one local vertex). -/
def bkpFaceProjection (j : ThreeFace × Fin 8) (x : Fin 16 → ℂ) : Fin 7 → ℂ :=
  fun i ↦ x (faceSlot j.1 (j.2.succAbove i))

end VBKPChallenge
