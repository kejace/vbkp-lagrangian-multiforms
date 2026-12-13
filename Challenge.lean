module

public import VBKPStatement

/-!
# Comparator challenge: V-BKP Holomorphic Rigidity & Conjecture H

Trusted statements of the four flagship holomorphic theorems of
*Local rigidity of eight-point BKP multiforms and uniqueness for lattice KP*
(all definitions in `VBKPStatement`, importing ONLY Mathlib),
judged by `lake comparator` (Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

@[expose] public section

namespace VBKPChallenge

open Filter
open scoped Topology

/-- **Theorem 7.1 (Unconditional Holomorphic Conjecture H at `a*`, constant closure).**
Every face-local holomorphic eight-point 3-form `L` near the rational BKP witness `a*`
whose signed on-shell closure along the Pfaffian star parametrization equals a constant `c`
on a neighborhood of `z*` is locally exact modulo face constants summing to `c`:
`L f (bkpParamCube z) = b f + d_h m f (bkpParamCube z)` near `z*`, for an analytic
two-face primitive `m` with `d_top (d_h m) = 0`. -/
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

/-- **Theorem 7.1 (Literal Zero-Closure Holomorphic Conjecture H at `a*`).**
When the on-shell closure vanishes identically near `z*`, the face constants are
absorbed into the analytic two-face primitive `m`, giving literal local exactness
`L f (bkpParamCube z) = d_h m f (bkpParamCube z)`. -/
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

/-- **Proposition 2.2 (Holomorphic Four-Cube Off-Shell Stencil Exactness).**
For any complex four-cube field `a` and any face-local holomorphic three-cochain `M`
analytic at `a` whose alternating eight-face sum `d_top M` vanishes on a neighborhood
of `a`, there exists a holomorphic square-local two-cochain `m` analytic at `a`
with `d_h m f =ᶠ[𝓝 a] M f` for every three-face `f`. -/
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
