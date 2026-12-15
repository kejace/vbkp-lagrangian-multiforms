module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Function.DependsOn

/-!
# Comparator challenge: V-BKP Holomorphic Rigidity & Closure-Only Exactness at `a*`

Standalone statement of the four flagship holomorphic theorems of
*Local rigidity of eight-point BKP multiforms and uniqueness for lattice KP*
(`paper/lagrangian-multiforms-kp-bkp.tex`), importing ONLY Mathlib,
judged by `lake comparator` (Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

@[expose] public section

namespace VBKPChallenge

open Function Finset Filter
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
  Fin.ofNat 16 ((if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
    (if v 2 then 4 else 0) + (if v 3 then 8 else 0))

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
  Fin.ofNat 16 (v.val ^^^ (bkpStarVertex i).val)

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

/-- **Theorem 7.2 (single-germ case at `a*`, constant closure).**
Every face-local holomorphic eight-point 3-form `L` near the rational BKP witness `a*`
whose signed on-shell closure along the Pfaffian star parametrization equals a constant `c`
on a neighborhood of `z*` is locally exact modulo face constants summing to `c`:
`L f (bkpParamCube z) = b f + d_h m f (bkpParamCube z)` near `z*`, for an analytic
two-face primitive `m` with `d_top (d_h m) = 0`. (The Zariski-open neighborhood extension
`U_cl` around `a*` in Theorem 7.2 is a paper proof/computation in the manuscript and not
formalized here; extending to arbitrary regular torus germs remains open.) -/
theorem thm_holomorphic_conjectureH_at_star
    (L : ThreeFace → CubeField → ℂ) (hL : IsThreeCochain L)
    (ha : ∀ f, AnalyticAt ℂ (L f) aStarCube) (c : ℂ)
    (hc : (fun z ↦ ∑ f : ThreeFace, faceSign f * L f (bkpParamCube z))
      =ᶠ[𝓝 zStar] fun _ ↦ c) :
    ∃ (m : TwoFace → CubeField → ℂ) (b : ThreeFace → ℂ),
      IsTwoCochain m ∧ (∀ q, AnalyticAt ℂ (m q) aStarCube) ∧
      IsThreeCochain (d_h m) ∧ d_top (d_h m) = 0 ∧
      (∑ f : ThreeFace, faceSign f * b f) = c ∧
      ∀ f, (fun z ↦ L f (bkpParamCube z))
        =ᶠ[𝓝 zStar] (fun z ↦ b f + d_h m f (bkpParamCube z)) := by
  sorry

/-- **Theorem 7.2 (single-germ case at `a*`, literal zero closure).**
When the on-shell closure vanishes identically near `z*`, the face constants are
absorbed into the analytic two-face primitive `m`, giving literal local exactness
`L f (bkpParamCube z) = d_h m f (bkpParamCube z)`. (The Zariski-open extension `U_cl`
in Theorem 7.2 is a paper proof/computation and not formalized here.) -/
theorem thm_holomorphic_conjectureH_zero_at_star
    (L : ThreeFace → CubeField → ℂ) (hL : IsThreeCochain L)
    (ha : ∀ f, AnalyticAt ℂ (L f) aStarCube)
    (hc : (fun z ↦ ∑ f : ThreeFace, faceSign f * L f (bkpParamCube z))
      =ᶠ[𝓝 zStar] fun _ ↦ 0) :
    ∃ m : TwoFace → CubeField → ℂ,
      IsTwoCochain m ∧ (∀ q, AnalyticAt ℂ (m q) aStarCube) ∧
      IsThreeCochain (d_h m) ∧ d_top (d_h m) = 0 ∧
      ∀ f, (fun z ↦ L f (bkpParamCube z))
        =ᶠ[𝓝 zStar] (fun z ↦ d_h m f (bkpParamCube z)) := by
  sorry

/-- **Proposition 3.2 (holomorphic degree-3 zero-sum case: four-cube off-shell stencil exactness).**
For any complex four-cube field `a` and any face-local holomorphic three-cochain `M`
analytic at `a` whose alternating eight-face sum `d_top M` vanishes on a neighborhood
of `a`, there exists a holomorphic square-local two-cochain `m` analytic at `a`
with `d_h m f =ᶠ[𝓝 a] M f` for every three-face `f`. (Lower stencil cohomology degrees 0–2
and the constant off-shell sum `C` variant of Proposition 3.2 are paper proofs / outside
this compared declaration.) -/
theorem thm_holomorphic_stencil_exactness (a : CubeField)
    (M : ThreeFace → CubeField → ℂ) (hM : IsThreeCochain M)
    (hMa : ∀ f, AnalyticAt ℂ (M f) a)
    (htop : d_top M =ᶠ[𝓝 a] 0) :
    ∃ m : TwoFace → CubeField → ℂ,
      IsTwoCochain m ∧ (∀ q, AnalyticAt ℂ (m q) a) ∧
      ∀ f, d_h m f =ᶠ[𝓝 a] M f := by
  sorry

/-- **Section 2 (All 16 Holomorphic BKP Star Charts & 64 Face Submersions at `a*`).**
At the rational witness `a* ∈ bkpMainChart`, all sixteen ambient coordinates
`(bkpStarProjection v, bkpTransverseConstraints v)` admit local biholomorphic inverses
cutting out `bkpMainChart` as the zero fiber of the five transverse BKP quadrics, and
every one of the 64 seven-coordinate face projections is a holomorphic submersion on
each chart's zero fiber. -/
theorem thm_bkp_star_charts_at_star :
    aStar ∈ bkpMainChart ∧
    ∃ (source : Fin 16 → Set (Fin 16 → ℂ))
      (target : Fin 16 → Set ((Fin 11 → ℂ) × (Fin 5 → ℂ)))
      (inverse : Fin 16 → (Fin 11 → ℂ) × (Fin 5 → ℂ) → (Fin 16 → ℂ)),
      (∀ v, IsOpen (source v)) ∧
      (∀ v, IsOpen (target v)) ∧
      (∀ v, aStar ∈ source v) ∧
      (∀ v, AnalyticOnNhd ℂ (fun x ↦ (bkpStarProjection v x, bkpTransverseConstraints v x)) (source v)) ∧
      (∀ v, AnalyticOnNhd ℂ (inverse v) (target v)) ∧
      (∀ v x, x ∈ source v → (bkpStarProjection v x, bkpTransverseConstraints v x) ∈ target v) ∧
      (∀ v y, y ∈ target v → inverse v y ∈ source v) ∧
      (∀ v x, x ∈ source v → inverse v (bkpStarProjection v x, bkpTransverseConstraints v x) = x) ∧
      (∀ v y, y ∈ target v →
        (bkpStarProjection v (inverse v y), bkpTransverseConstraints v (inverse v y)) = y) ∧
      (∀ v x, x ∈ source v → (x ∈ bkpMainChart ↔ bkpTransverseConstraints v x = 0)) ∧
      (∀ v j z, (z, 0) ∈ target v →
        Function.Surjective (fderiv ℂ (fun w ↦ bkpFaceProjection j (inverse v (w, 0))) z)) := by
  sorry

end VBKPChallenge
