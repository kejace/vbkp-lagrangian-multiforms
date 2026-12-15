module

public import VBKPStatement
import IntegrableSystems.Variational.VBKP.Analytic.HolomorphicConjectureH
import IntegrableSystems.Variational.VBKP.Analytic.PolydiscSeries
import IntegrableSystems.Variational.VBKP.Analytic.BKPStarChartsInstance

/-!
# Comparator solution: V-BKP Holomorphic Rigidity & Closure-Only Exactness at `a*`

Proves the four flagship theorems of `Challenge.lean` from the verified
pure-Mathlib proofs in `IntegrableSystems.Variational.VBKP.Analytic.*`.
-/

@[expose] public section

namespace VBKPChallenge

open Filter
open scoped Topology

private lemma vertexIndex_eq_symm (v : CubeVertex) :
    vertexIndex v = IntegrableSystems.Variational.VBKP.AnalyticBridge.vertexEquiv.symm v := by
  apply IntegrableSystems.Variational.VBKP.AnalyticBridge.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext i
  revert v i
  decide

private lemma aStar_eq :
    aStar = IntegrableSystems.Variational.VBKP.Analytic.aStar := by
  funext v; fin_cases v <;> rfl

private lemma aStarCube_eq :
    aStarCube = IntegrableSystems.Variational.VBKP.AnalyticBridge.cubeField
      IntegrableSystems.Variational.VBKP.Analytic.aStar := by
  funext v
  simp only [aStarCube, IntegrableSystems.Variational.VBKP.AnalyticBridge.cubeField,
    vertexIndex_eq_symm, aStar_eq]

private lemma zStar_eq :
    zStar = IntegrableSystems.Variational.VBKP.AnalyticBridge.bkpStarProjection 0
      IntegrableSystems.Variational.VBKP.Analytic.aStar := by
  funext i
  simp only [zStar, IntegrableSystems.Variational.VBKP.AnalyticBridge.bkpStarProjection,
    IntegrableSystems.Variational.VBKP.AnalyticBridge.starMask, aStar_eq]
  fin_cases i <;> rfl

private lemma bkpStarChart_eq (z : Fin 11 → ℂ) :
    bkpStarChart z = IntegrableSystems.Variational.VBKP.bkpStarChart z := by
  funext v; fin_cases v <;> rfl

private lemma bkpParamCube_eq (z : Fin 11 → ℂ) :
    bkpParamCube z = IntegrableSystems.Variational.VBKP.AnalyticBridge.cubeField
      (IntegrableSystems.Variational.VBKP.Analytic.bkpStarChartsAtStar.param 0 z) := by
  funext v
  simp only [bkpParamCube, IntegrableSystems.Variational.VBKP.AnalyticBridge.cubeField,
    IntegrableSystems.Variational.VBKP.Analytic.bkpStarChartsAtStar_param_zero,
    vertexIndex_eq_symm, bkpStarChart_eq]

private lemma faceSign_eq (f : ThreeFace) :
    faceSign f = IntegrableSystems.Variational.VBKP.faceSign (K := ℂ) f := rfl

private lemma isThreeCochain_eq (M : ThreeFace → CubeField → ℂ) :
    IsThreeCochain M ↔ IntegrableSystems.Variational.VBKP.IsThreeCochain M := Iff.rfl

private lemma isTwoCochain_eq (m : TwoFace → CubeField → ℂ) :
    IsTwoCochain m ↔ IntegrableSystems.Variational.VBKP.IsTwoCochain m := Iff.rfl

private lemma d_h_eq (m : TwoFace → CubeField → ℂ) :
    d_h m = IntegrableSystems.Variational.VBKP.d_h m := rfl

private lemma d_top_eq (M : ThreeFace → CubeField → ℂ) :
    d_top M = IntegrableSystems.Variational.VBKP.d_top M := rfl

private lemma bkpMainChart_eq :
    bkpMainChart = IntegrableSystems.Variational.VBKP.AnalyticBridge.bkpMainChart := by
  ext x
  simp only [bkpMainChart, IntegrableSystems.Variational.VBKP.AnalyticBridge.bkpMainChart,
    Set.mem_ofPred_eq, bkpStarChart_eq]

private lemma bkpStarProjection_eq (v : Fin 16) (x : Fin 16 → ℂ) :
    bkpStarProjection v x =
      IntegrableSystems.Variational.VBKP.AnalyticBridge.bkpStarProjection v x := by
  funext i; fin_cases v <;> fin_cases i <;> rfl

private lemma bkpTransverseConstraints_eq (v : Fin 16) (x : Fin 16 → ℂ) :
    bkpTransverseConstraints v x =
      IntegrableSystems.Variational.VBKP.AnalyticBridge.bkpTransverseConstraints v x := by
  funext j; fin_cases v <;> fin_cases j <;> rfl

private lemma bkpFaceProjection_eq (j : ThreeFace × Fin 8) (x : Fin 16 → ℂ) :
    bkpFaceProjection j x =
      IntegrableSystems.Variational.VBKP.AnalyticBridge.bkpFaceProjection j x := by
  funext i; rcases j with ⟨⟨d, b⟩, k⟩; fin_cases d <;> cases b <;> fin_cases k <;> fin_cases i <;> rfl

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
  rw [aStarCube_eq] at ha ⊢
  rw [zStar_eq] at hc ⊢
  simp_rw [bkpParamCube_eq, faceSign_eq] at hc ⊢
  exact IntegrableSystems.Variational.VBKP.Analytic.ambient_holomorphic_conjectureH_at_star
    L hL ha c hc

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
  rw [aStarCube_eq] at ha ⊢
  rw [zStar_eq] at hc ⊢
  simp_rw [bkpParamCube_eq, faceSign_eq] at hc ⊢
  exact IntegrableSystems.Variational.VBKP.Analytic.ambient_holomorphic_conjectureH_zero_at_star
    L hL ha hc

theorem thm_holomorphic_stencil_exactness (a : CubeField)
    (M : ThreeFace → CubeField → ℂ) (hM : IsThreeCochain M)
    (hMa : ∀ f, AnalyticAt ℂ (M f) a)
    (htop : d_top M =ᶠ[𝓝 a] 0) :
    ∃ m : TwoFace → CubeField → ℂ,
      IsTwoCochain m ∧ (∀ q, AnalyticAt ℂ (m q) a) ∧
      ∀ f, d_h m f =ᶠ[𝓝 a] M f :=
  IntegrableSystems.Variational.VBKP.Analytic.holomorphic_stencil_exactness a M hM hMa htop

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
  let h := IntegrableSystems.Variational.VBKP.Analytic.bkpStarChartsAtStar
  refine ⟨by rw [aStar_eq, bkpMainChart_eq]; exact h.base_solution,
    h.source, h.target, h.inverse,
    h.source_open, h.target_open,
    fun v ↦ by rw [aStar_eq]; exact h.base_source v,
    fun v ↦ by
      have hf := h.forward_analytic v
      convert hf using 1
      funext x
      exact Prod.ext (bkpStarProjection_eq v x) (bkpTransverseConstraints_eq v x),
    h.inverse_analytic,
    fun v x hx ↦ by
      rw [bkpStarProjection_eq, bkpTransverseConstraints_eq]
      exact h.forward_maps v x hx,
    h.inverse_maps,
    fun v x hx ↦ by
      rw [bkpStarProjection_eq, bkpTransverseConstraints_eq]
      exact h.left_inverse v x hx,
    fun v y hy ↦ by
      rw [bkpStarProjection_eq, bkpTransverseConstraints_eq]
      exact h.right_inverse v y hy,
    fun v x hx ↦ by
      rw [bkpMainChart_eq, bkpTransverseConstraints_eq]
      exact h.solution_iff v x hx,
    fun v j z hz ↦ by
      have hs := h.face_submersion v j z hz
      have hfn : (fun w ↦ bkpFaceProjection j (h.inverse v (w, 0))) =
          (fun w ↦ IntegrableSystems.Variational.VBKP.AnalyticBridge.bkpFaceProjection j
            (h.inverse v (w, 0))) :=
        funext fun w ↦ bkpFaceProjection_eq j (h.inverse v (w, 0))
      rw [hfn]
      exact hs⟩

end VBKPChallenge
