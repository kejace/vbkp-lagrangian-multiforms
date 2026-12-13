module

public import IntegrableSystems.Variational.VBKP.ConjH.ExactAtStar
public import IntegrableSystems.Variational.VBKP.Analytic.BKPStarChartsInstance
public import IntegrableSystems.Variational.VBKP.Analytic.HolomorphicConjectureHCore

/-!
# Holomorphic Conjecture H at the rational BKP witness

All coordinate maps in this module use the increasing-mask convention. The
completion parameters are centered at zero; face functions are centered at the
corresponding seven coordinates of the rational witness.

The cubic restriction and radial linear system prove convergence of the first
ambient jets. Holomorphic face sections descend that convergence to ambient
face series; radial integration and holomorphic stencil exactness then supply
a square-local analytic primitive. Both face-coordinate and ambient density
formulations are included, with literal exactness when closure is zero.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace IntegrableSystems.Variational.VBKP.Analytic

open Filter MvPowerSeries ConjH
open AnalyticBridge (CubeField cubeField)
open HolomorphicConjectureHCore (isConvergentSeries_of_supported_retraction
  supportedSubmodule supported_rename supported_pderiv pderiv_zero_of_supported)
open scoped Topology

private theorem analyticAt_coordinate {σ : Type*} [Fintype σ]
    (i : σ) (a : σ → ℂ) : AnalyticAt ℂ (fun y : σ → ℂ ↦ y i) a :=
  ((ContinuousLinearMap.proj i : (σ → ℂ) →L[ℂ] ℂ).analyticAt _).comp
    (f := id) analyticAt_id

/-- The seven independent coordinates of a face at the witness. -/
def face7Point (f : Fin 8) : Fin 7 → ℂ :=
  fun i ↦ aStar (MaskCharts.faceMask f i.castSucc)

/-- The seven independent face values on the centered completion chart. -/
def face7Map (f : Fin 8) (z : Fin 11 → ℂ) : Fin 7 → ℂ :=
  fun i ↦ completionMap z (MaskCharts.faceMask f i.castSucc)

/-- The centered completion takes zero to the rational witness. -/
theorem completionMap_zero : completionMap 0 = aStar := by
  funext v
  fin_cases v <;> norm_num [completionMap, MaskCharts.completion, MaskCharts.point,
    MaskCharts.starMask, aStar]

/-- The face coordinate map has the expected center. -/
theorem face7Map_zero (f : Fin 8) : face7Map f 0 = face7Point f := by
  exact congrArg (fun x : Fin 16 → ℂ ↦ fun i : Fin 7 ↦
    x (MaskCharts.faceMask f i.castSucc)) completionMap_zero

/-- Each seven-coordinate projection of the completion is analytic. -/
theorem face7Map_analyticAt_zero (f : Fin 8) : AnalyticAt ℂ (face7Map f) 0 :=
  AnalyticAt.pi fun i ↦ completionMap_analyticAt_zero (MaskCharts.faceMask f i.castSucc)

private theorem evalPolydisc_variable {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (a z : σ → ℂ) : evalPolydisc (X i) a z = z i - a i := by
  rw [evalPolydisc_eq, tsum_eq_single (Finsupp.single i 1)]
  · simp [mono, Finsupp.single_apply]
  · intro α hα
    simp [coeff_X, hα]

private theorem taylorMvSeries_coordinate {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) : taylorMvSeries (fun z : σ → ℂ ↦ z i) 0 = X i := by
  apply taylorMvSeries_eq_of_eventuallyEq (hasPolydiscRadius_X i one_pos)
  exact Eventually.of_forall fun z ↦ by simp [evalPolydisc_variable]

private theorem taylor_fun_add {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f g : (σ → ℂ) → ℂ} {a : σ → ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    taylorMvSeries (fun z ↦ f z + g z) a = taylorMvSeries f a + taylorMvSeries g a :=
  taylorMvSeries_add hf hg

private theorem taylor_fun_sub {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f g : (σ → ℂ) → ℂ} {a : σ → ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    taylorMvSeries (fun z ↦ f z - g z) a = taylorMvSeries f a - taylorMvSeries g a :=
  taylorMvSeries_sub hf hg

private theorem taylor_fun_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f g : (σ → ℂ) → ℂ} {a : σ → ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    taylorMvSeries (fun z ↦ f z * g z) a = taylorMvSeries f a * taylorMvSeries g a :=
  taylorMvSeries_mul hf hg

private theorem analyticAt_free_shift (i : Fin 11) :
    AnalyticAt ℂ (fun z : Fin 11 → ℂ ↦ freePoint i + z i) 0 :=
  analyticAt_const.add ((coordCLM i).analyticAt 0)

private theorem taylorMvSeries_free_shift (i : Fin 11) :
    taylorMvSeries (fun z : Fin 11 → ℂ ↦ freePoint i + z i) 0 =
      MaskCharts.initial i := by
  rw [taylor_fun_add (f := fun _ ↦ freePoint i) (g := fun z ↦ z i)
      analyticAt_const ((coordCLM i).analyticAt 0),
    taylorMvSeries_const, taylorMvSeries_coordinate]
  rfl

private theorem taylorMvSeries_central_inverse :
    taylorMvSeries (fun z : Fin 11 → ℂ ↦ (freePoint 0 + z 0)⁻¹) 0 =
      MaskCharts.centralInverse := by
  have hn : freePoint 0 + (0 : Fin 11 → ℂ) 0 ≠ 0 := by
    norm_num [freePoint, MaskCharts.point, MaskCharts.starMask]
  have ha := (analyticAt_free_shift 0).inv hn
  have he : (fun z : Fin 11 → ℂ ↦ (freePoint 0 + z 0) * (freePoint 0 + z 0)⁻¹)
      =ᶠ[𝓝 0] fun _ ↦ 1 := by
    filter_upwards [(analyticAt_free_shift 0).continuousAt.eventually_ne hn] with z hz
    exact mul_inv_cancel₀ hz
  have h := taylorMvSeries_congr he
  rw [taylor_fun_mul (g := fun z ↦ (freePoint 0 + z 0)⁻¹) (analyticAt_free_shift 0) ha,
    taylorMvSeries_free_shift, taylorMvSeries_const, map_one] at h
  apply (MaskCharts.initial_zero_isUnit (K := ℂ)).mul_left_cancel
  exact h.trans MaskCharts.centralInverse_mul.symm

/-- The formal Pfaffian chart is the Taylor series of the analytic completion. -/
theorem taylorMvSeries_completionMap (v : Fin 16) :
    taylorMvSeries (fun z ↦ completionMap z v) 0 = MaskCharts.tau v := by
  have ha := analyticAt_free_shift
  have hn : freePoint 0 + (0 : Fin 11 → ℂ) 0 ≠ 0 := by
    norm_num [freePoint, MaskCharts.point, MaskCharts.starMask]
  have hi := (ha 0).inv hn
  have hq (i j k l m n : Fin 11) :
      taylorMvSeries (quadFun i j k l m n) 0 =
        (MaskCharts.initial i * MaskCharts.initial j -
          MaskCharts.initial k * MaskCharts.initial l +
          MaskCharts.initial m * MaskCharts.initial n) * MaskCharts.centralInverse := by
    unfold quadFun
    rw [taylor_fun_mul
      (f := fun z ↦ (freePoint i + z i) * (freePoint j + z j) -
        (freePoint k + z k) * (freePoint l + z l) +
        (freePoint m + z m) * (freePoint n + z n))
      (g := fun z ↦ (freePoint 0 + z 0)⁻¹)
      (((ha i).mul (ha j)).sub ((ha k).mul (ha l)) |>.add
      ((ha m).mul (ha n))) hi,
      taylor_fun_add
        (f := fun z ↦ (freePoint i + z i) * (freePoint j + z j) -
          (freePoint k + z k) * (freePoint l + z l))
        (g := fun z ↦ (freePoint m + z m) * (freePoint n + z n))
        (((ha i).mul (ha j)).sub ((ha k).mul (ha l)))
        ((ha m).mul (ha n)),
      taylor_fun_sub
        (f := fun z ↦ (freePoint i + z i) * (freePoint j + z j))
        (g := fun z ↦ (freePoint k + z k) * (freePoint l + z l))
        ((ha i).mul (ha j)) ((ha k).mul (ha l)),
      taylor_fun_mul (ha i) (ha j), taylor_fun_mul (ha k) (ha l),
      taylor_fun_mul (ha m) (ha n)]
    simp only [taylorMvSeries_free_shift, taylorMvSeries_central_inverse]
  fin_cases v
  · exact taylorMvSeries_free_shift 0
  · exact taylorMvSeries_free_shift 1
  · exact taylorMvSeries_free_shift 2
  · exact taylorMvSeries_free_shift 3
  · exact taylorMvSeries_free_shift 4
  · exact taylorMvSeries_free_shift 5
  · exact taylorMvSeries_free_shift 6
  · exact hq 1 6 2 5 4 3
  · exact taylorMvSeries_free_shift 7
  · exact taylorMvSeries_free_shift 8
  · exact taylorMvSeries_free_shift 9
  · exact hq 1 9 2 8 7 3
  · exact taylorMvSeries_free_shift 10
  · exact hq 1 10 4 8 7 5
  · exact hq 2 10 4 9 7 6
  · exact hq 3 10 5 9 8 6

/-- The centered analytic completion has precisely `MaskCharts.x` as its Taylor series. -/
theorem taylorMvSeries_completion_deviation (v : Fin 16) :
    taylorMvSeries (fun z ↦ completionMap z v - aStar v) 0 = MaskCharts.x v := by
  rw [taylor_fun_sub (g := fun _ ↦ aStar v) (completionMap_analyticAt_zero v) analyticAt_const,
    taylorMvSeries_completionMap, taylorMvSeries_const]
  rfl

/-- All entries of the formal witness chart converge. -/
theorem maskCharts_x_convergent (v : Fin 16) : IsConvergentSeries (MaskCharts.x (K := ℂ) v) := by
  rw [← taylorMvSeries_completion_deviation]
  exact isConvergentSeries_taylorMvSeries
    ((completionMap_analyticAt_zero v).sub analyticAt_const)

/-- Taylor series identify the analytic Jacobian with the formal chart derivatives. -/
theorem taylorMvSeries_completionJac (a : Fin 11) (v : Fin 16) :
    taylorMvSeries (fun z ↦ completionJac z a v) 0 = pderiv a (MaskCharts.x v) := by
  change taylorMvSeries (fun z ↦ fderiv ℂ (fun w ↦ completionMap w v) z (Pi.single a 1)) 0 = _
  rw [taylorMvSeries_fderiv_basis (completionMap_analyticAt_zero v), taylorMvSeries_completionMap]
  simp [MaskCharts.x]

/-- The constant coefficients of the formal Jacobian are the committed witness tangent. -/
theorem constantCoeff_pderiv_maskCharts_x (a : Fin 11) (v : Fin 16) :
    constantCoeff (pderiv a (MaskCharts.x (K := ℂ) v)) = dxMatrix a v := by
  rw [← taylorMvSeries_completionJac]
  change coeff 0 (taylorMvSeries (fun z ↦ completionJac z a v) 0) = _
  rw [coeff_zero_taylorMvSeries (completionJac_analyticAt_zero a v), completionJac_zero_eq_dx]

private theorem mask_facePull_eq_subst (f : Fin 8) (F : MvPowerSeries (Fin 8) ℂ) :
    MaskCharts.facePull f F = subst (faceChart (MaskCharts.x (K := ℂ)) f) F := by
  simp only [MaskCharts.facePull, substAlgHom_apply]
  rfl

/-- Face pullback of an analytic germ agrees with the formal seven-variable pullback. -/
theorem taylorMvSeries_face7_comp (f : Fin 8) (r : (Fin 7 → ℂ) → ℂ)
    (hr : AnalyticAt ℂ r (face7Point f)) :
    taylorMvSeries (fun z ↦ r (face7Map f z)) 0 =
      MaskCharts.piPull f (taylorMvSeries r (face7Point f)) := by
  have ht := taylorMvSeries_comp (face7Map_analyticAt_zero f) (face7Map_zero f) hr
  simp only [Function.comp_def] at ht
  rw [ht]
  simp only [face7Map, face7Point, taylorMvSeries_completion_deviation,
    MaskCharts.piPull, substAlgHom_apply]
  rfl

/-- Constant holomorphic closure implies the exact formal closure identity required by Tier 1. -/
theorem formalClosure_of_holomorphic_closure
    (r : Fin 8 → (Fin 7 → ℂ) → ℂ)
    (hr : ∀ f, AnalyticAt ℂ (r f) (face7Point f)) (c : ℂ)
    (hc : (fun z ↦ ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * r f (face7Map f z))
      =ᶠ[𝓝 0] fun _ ↦ c) :
    SquarePullbacks.C (fun f ↦ taylorMvSeries (r f) (face7Point f)) = C c := by
  have ha (f : Fin 8) : AnalyticAt ℂ (fun z ↦ r f (face7Map f z)) 0 :=
    (face7Map_zero f ▸ hr f).comp (face7Map_analyticAt_zero f)
  have h := taylorMvSeries_congr hc
  rw [taylorMvSeries_const] at h
  rw [SquarePullbacks.C_apply]
  rw [← h]
  change _ = taylorMvSeries (∑ f : Fin 8,
    MaskCharts.faceSign (K := ℂ) f • (fun z ↦ r f (face7Map f z))) 0
  rw [taylorMvSeries_sum _ (fun f _ ↦ (ha f).const_smul)]
  exact Finset.sum_congr rfl fun f _ ↦ by
    rw [taylorMvSeries_smul _ (ha f), taylorMvSeries_face7_comp f (r f) (hr f)]

/-- Holomorphic constant closure supplies one common formal square primitive,
with the original face constants and the correct signed normalization. -/
theorem exists_formal_primitive_of_holomorphic_closure
    (r : Fin 8 → (Fin 7 → ℂ) → ℂ)
    (hr : ∀ f, AnalyticAt ℂ (r f) (face7Point f)) (c : ℂ)
    (hc : (fun z ↦ ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * r f (face7Map f z))
      =ᶠ[𝓝 0] fun _ ↦ c) :
    ∃ (m : FormalClosure.SquarePotentials ℂ) (b : Fin 8 → ℂ),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = r f (face7Point f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * b f) = c ∧
      (∀ f, taylorMvSeries (r f) (face7Point f) = C (b f) + SquarePullbacks.D m f) := by
  obtain ⟨m, b, hm, hb, hsum, he⟩ := formalClosureExactAtStar
    (fun f ↦ taylorMvSeries (r f) (face7Point f)) c
    (formalClosure_of_holomorphic_closure r hr c hc)
  refine ⟨m, b, hm, fun f ↦ ?_, hsum, he⟩
  exact (hb f).trans (coeff_zero_taylorMvSeries (hr f))

/-- The common formal square primitive, before restriction to the face quadrics. -/
def formalAmbientBoundary (m : FormalClosure.SquarePotentials ℂ) (f : Fin 8) :
    MvPowerSeries (Fin 8) ℂ :=
  ∑ q : Fin 24,
    ((if f = SquarePullbacks.firstFace q then
      SquarePullbacks.slotSign (K := ℂ) (SquarePullbacks.firstSlot q) •
        rename (SquarePullbacks.slotMask (SquarePullbacks.firstSlot q)) (m q) else 0) +
     (if f = SquarePullbacks.secondFace q then
      SquarePullbacks.slotSign (K := ℂ) (SquarePullbacks.secondSlot q) •
        rename (SquarePullbacks.slotMask (SquarePullbacks.secondSlot q)) (m q) else 0))

private theorem rhoPull_rename_square (f : Fin 8) (k : Fin 6)
    (p : MvPowerSeries (Fin 4) ℂ) :
    MaskCharts.rhoPull f (rename (SquarePullbacks.slotMask k) p) =
      SquarePullbacks.squarePull f k p := by
  simp only [MaskCharts.rhoPull, SquarePullbacks.squarePull, substAlgHom_apply]
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) (MaskCharts.rho_hasSubst f)]
  congr 1
  funext i
  rw [Function.comp_apply, subst_X (MaskCharts.rho_hasSubst f)]
  rfl

/-- Restricting the ambient formal boundary recovers exactly the Tier 1 differential. -/
theorem rhoPull_formalAmbientBoundary (m : FormalClosure.SquarePotentials ℂ) (f : Fin 8) :
    MaskCharts.rhoPull f (formalAmbientBoundary m f) = SquarePullbacks.D m f := by
  classical
  rw [formalAmbientBoundary, SquarePullbacks.D_apply, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_add]
  congr 1
  · split_ifs with h
    · subst f
      rw [map_smul, rhoPull_rename_square]
    · exact map_zero _
  · split_ifs with h
    · subst f
      rw [map_smul, rhoPull_rename_square]
    · exact map_zero _

private theorem ambientEmbed_eq_rename (f : Fin 8) (p : MvPowerSeries (Fin 8) ℂ) :
    ambientEmbed f p = rename (MaskCharts.faceMask f) p :=
  (rename_eq_subst _ _).symm

private theorem rename_second_square (q : Fin 24) (p : MvPowerSeries (Fin 4) ℂ) :
    rename (MaskCharts.faceMask (SquarePullbacks.secondFace q))
      (rename (SquarePullbacks.slotMask (SquarePullbacks.secondSlot q)) p) =
    rename (MaskCharts.faceMask (SquarePullbacks.firstFace q))
      (rename (SquarePullbacks.slotMask (SquarePullbacks.firstSlot q)) p) := by
  rw [rename_rename, rename_rename]
  exact congrArg (fun e : Fin 4 → Fin 16 ↦ rename e p)
    (funext fun i ↦ (SquarePullbacks.square_masks_agree q i).symm)

/-- The ambient boundary has identically zero signed sum, before any on-shell restriction. -/
theorem formalAmbientBoundary_vanishes (m : FormalClosure.SquarePotentials ℂ) :
    AmbientVanishes (formalAmbientBoundary m) := by
  classical
  let V := fun q : Fin 24 ↦ rename (MaskCharts.faceMask (SquarePullbacks.firstFace q))
    (rename (SquarePullbacks.slotMask (SquarePullbacks.firstSlot q)) (m q))
  have he (f : Fin 8) : ambientEmbed f (formalAmbientBoundary m f) =
      ∑ q : Fin 24,
        ((if f = SquarePullbacks.firstFace q then
          SquarePullbacks.slotSign (K := ℂ) (SquarePullbacks.firstSlot q) • V q else 0) +
         (if f = SquarePullbacks.secondFace q then
          SquarePullbacks.slotSign (K := ℂ) (SquarePullbacks.secondSlot q) • V q else 0)) := by
    rw [ambientEmbed_eq_rename, formalAmbientBoundary, map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_add]
    by_cases h : f = SquarePullbacks.firstFace q
    · subst f
      simp only [ite_true, SquarePullbacks.incident_faces_ne q, ite_false,
        map_zero, add_zero, map_smul]
      rfl
    · by_cases h' : f = SquarePullbacks.secondFace q
      · subst f
        simp only [h, ite_false, ite_true, map_zero, zero_add, map_smul]
        rw [rename_second_square]
      · simp [h, h']
  change ∑ f, MaskCharts.faceSign (K := ℂ) f • ambientEmbed f (formalAmbientBoundary m f) = 0
  simp only [he, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro q _
  simp only [smul_add, smul_ite, smul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [smul_smul, smul_smul, ← add_smul, SquarePullbacks.incidence_pairing, zero_smul]

/-- Reindex centered mask parameters as the uncentered parameters of the analytic bridge. -/
def uncenterStarParameters (z : Fin 11 → ℂ) : Fin 11 → ℂ :=
  fun i ↦ freePoint (starSlotEquiv i) + z (starSlotEquiv i)

/-- The inverse change from bridge parameters to centered mask parameters. -/
def centerStarParameters (w : Fin 11 → ℂ) : Fin 11 → ℂ :=
  fun i ↦ w (starSlotEquiv.symm i) - freePoint i

theorem uncenter_centerStarParameters (w : Fin 11 → ℂ) :
    uncenterStarParameters (centerStarParameters w) = w := by
  funext i
  simp [uncenterStarParameters, centerStarParameters]

theorem center_uncenterStarParameters (z : Fin 11 → ℂ) :
    centerStarParameters (uncenterStarParameters z) = z := by
  funext i
  simp [uncenterStarParameters, centerStarParameters]

/-- The centered completion and the bridge parametrization agree as total maps. -/
theorem param_uncenterStarParameters (z : Fin 11 → ℂ) :
    bkpStarChartsAtStar.param 0 (uncenterStarParameters z) = completionMap z := by
  rw [bkpStarChartsAtStar_param_zero_eq_completion]
  congr 1
  · funext i
    simp [uncenterStarParameters, freePoint]

theorem completionMap_centerStarParameters (w : Fin 11 → ℂ) :
    completionMap (centerStarParameters w) = bkpStarChartsAtStar.param 0 w := by
  rw [← param_uncenterStarParameters, uncenter_centerStarParameters]

theorem centerStarParameters_base :
    centerStarParameters (AnalyticBridge.bkpStarProjection 0 aStar) = 0 := by
  funext i
  change aStar (AnalyticBridge.starMask 0 (starSlotEquiv.symm i)) - freePoint i = 0
  have hv : AnalyticBridge.starMask 0 (starSlotEquiv.symm i) = MaskCharts.starMask i := by
    fin_cases i <;> decide
  rw [hv]
  exact sub_self _

private theorem centerStarParameters_analyticAt (w : Fin 11 → ℂ) :
    AnalyticAt ℂ centerStarParameters w := by
  apply AnalyticAt.pi
  intro i
  exact ((coordCLM (starSlotEquiv.symm i)).analyticAt w).sub analyticAt_const

/-- Convert mask-ordered face labels to the geometric stencil labels. -/
def toThreeFace : Fin 8 ≃ ThreeFace := FormalCorner.faceEquiv

private theorem faceMask_eq_sm (f i : Fin 8) :
    MaskCharts.faceMask f i = sm (toThreeFace f) i := by
  exact (show ∀ f i, MaskCharts.faceMask f i = sm (toThreeFace f) i by decide) f i

/-- A local holomorphic section in centered parameters, with all retained
face coordinates equal to their independent input deviations. -/
theorem exists_centered_face_section (f u : Fin 8) :
    ∃ s : (Fin 8 → ℂ) → (Fin 11 → ℂ), AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧
      ∀ i : Fin 8, i ≠ u →
        (fun w ↦ completionMap (s w) (MaskCharts.faceMask f i) - aStar (MaskCharts.faceMask f i))
          =ᶠ[𝓝 0] fun w ↦ w i := by
  let j : BKPThreeFace × Fin 8 := (toThreeFace f, u)
  let R : (Fin 8 → ℂ) → (Fin 7 → ℂ) := fun w i ↦
    aStar (sm j.1 (u.succAbove i)) + w (u.succAbove i)
  have hR : AnalyticAt ℂ R 0 := AnalyticAt.pi fun i ↦ analyticAt_const.add
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 8 ↦ ℂ)
      (u.succAbove i)).analyticAt 0)
  have hR0 : R 0 = AnalyticBridge.bkpFaceProjection j aStar := by
    funext i
    simp [R, j, AnalyticBridge.bkpFaceProjection]
  obtain ⟨σ, hσ, hσ0, hσe⟩ := exists_holomorphic_face_section j
  let s := fun w ↦ centerStarParameters (σ (R w))
  have hs0 : s 0 = 0 := by
    dsimp [s]
    rw [hR0, hσ0, centerStarParameters_base]
  have hs : AnalyticAt ℂ s 0 := (centerStarParameters_analyticAt _).comp
    ((hR0 ▸ hσ).comp hR)
  refine ⟨s, hs, hs0, fun i hi ↦ ?_⟩
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi
  have ht : Tendsto R (𝓝 0) (𝓝 (AnalyticBridge.bkpFaceProjection j aStar)) :=
    hR0 ▸ hR.continuousAt.tendsto
  filter_upwards [ht.eventually hσe] with w hw
  have hp (w : Fin 8 → ℂ) : completionMap (s w) = bkpStarChartsAtStar.param 0 (σ (R w)) := by
    dsimp only [s]
    rw [← param_uncenterStarParameters, uncenter_centerStarParameters]
  have h := congrFun hw k
  change bkpStarChartsAtStar.param 0 (σ (R w)) (sm j.1 (u.succAbove k)) = R w k at h
  rw [hp, faceMask_eq_sm, ← hk]
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

/-- A face series independent of one local vertex converges whenever its
pullback to the BKP star chart converges. -/
theorem isConvergentSeries_of_facePull_omitting (f u : Fin 8)
    (F : MvPowerSeries (Fin 8) ℂ)
    (hF : StencilExactnessSeries.Supported {i | i ≠ u} F)
    (hconv : IsConvergentSeries (MaskCharts.facePull f F)) : IsConvergentSeries F := by
  obtain ⟨s, hs, hs0, hse⟩ := exists_centered_face_section f u
  let Q := fun a : Fin 11 ↦ taylorMvSeries (fun w ↦ s w a) 0
  have hQ (a : Fin 11) : constantCoeff (Q a) = 0 := by
    change coeff 0 (taylorMvSeries (fun w ↦ s w a) 0) = 0
    rw [coeff_zero_taylorMvSeries ((analyticAt_pi_iff.mp hs) a), hs0]
    rfl
  rw [mask_facePull_eq_subst] at hconv
  apply isConvergentSeries_of_supported_retraction hF (faceChart MaskCharts.x f) Q
    (fun i ↦ MaskCharts.x_constant _) hQ
    (fun a ↦ isConvergentSeries_taylorMvSeries ((analyticAt_pi_iff.mp hs) a))
    _ hconv
  intro i hi
  have hg : AnalyticAt ℂ (fun z ↦ completionMap z (MaskCharts.faceMask f i) -
      aStar (MaskCharts.faceMask f i)) 0 :=
    (completionMap_analyticAt_zero _).sub analyticAt_const
  have h := taylorMvSeries_comp hs hs0 hg
  simp only [Pi.zero_apply, sub_zero, Function.comp_def,
    taylorMvSeries_completion_deviation] at h
  exact h.symm.trans ((taylorMvSeries_congr (hse i hi)).trans (taylorMvSeries_coordinate i))

/-- The antipodal local vertex in a mask-ordered three-cube. -/
def faceAntipode (i : Fin 8) : Fin 8 := ⟨7 - i.val, by omega⟩

private theorem square_omits_antipode : ∀ (k : Fin 6) (i : Fin 8),
    i ∈ Set.range (SquarePullbacks.slotMask k) →
      faceAntipode i ∉ Set.range (SquarePullbacks.slotMask k) := by decide

private theorem supported_square_derivative (k : Fin 6) (p : MvPowerSeries (Fin 4) ℂ)
    (i : Fin 8) :
    StencilExactnessSeries.Supported {v | v ≠ faceAntipode i}
      (pderiv i (rename (SquarePullbacks.slotMask k) p)) := by
  have hs := supported_rename (SquarePullbacks.slotMask k) p
  by_cases hi : i ∈ Set.range (SquarePullbacks.slotMask k)
  · intro α hα v hv he
    exact square_omits_antipode k i hi (he ▸ supported_pderiv hs i α hα hv)
  · rw [pderiv_zero_of_supported hs i hi]
    exact (supportedSubmodule _).zero_mem

/-- Each first derivative of the ambient square boundary omits its antipodal variable. -/
theorem formalAmbientBoundary_pderiv_supported (m : FormalClosure.SquarePotentials ℂ)
    (f i : Fin 8) :
    StencilExactnessSeries.Supported {v | v ≠ faceAntipode i}
      (pderiv i (formalAmbientBoundary m f)) := by
  classical
  unfold formalAmbientBoundary
  rw [map_sum]
  apply (supportedSubmodule _).sum_mem
  intro q _
  rw [map_add]
  apply (supportedSubmodule _).add_mem
  · split_ifs
    · rw [Derivation.map_smul]
      exact (supportedSubmodule _).smul_mem _ (supported_square_derivative _ _ i)
    · simp
  · split_ifs
    · rw [Derivation.map_smul]
      exact (supportedSubmodule _).smul_mem _ (supported_square_derivative _ _ i)
    · simp

/-- Convergence of the first ambient derivative jets suffices for convergence
of every ambient face boundary. -/
theorem formalAmbientBoundary_convergent_of_first_jets
    (m : FormalClosure.SquarePotentials ℂ)
    (h : ∀ f i, IsConvergentSeries (jetAlong (formalAmbientBoundary m) MaskCharts.x f [i])) :
    ∀ f, IsConvergentSeries (formalAmbientBoundary m f) := by
  intro f
  apply isConvergentSeries_of_pderiv
  intro i
  apply isConvergentSeries_of_facePull_omitting f (faceAntipode i) _
    (formalAmbientBoundary_pderiv_supported m f i)
  rw [mask_facePull_eq_subst]
  exact h f i

/-- Holomorphic closure gives a formal ambient cycle whose on-shell face
values are convergent and agree with the prescribed germs modulo constants. -/
theorem exists_formal_ambient_boundary_of_holomorphic_closure
    (r : Fin 8 → (Fin 7 → ℂ) → ℂ)
    (hr : ∀ f, AnalyticAt ℂ (r f) (face7Point f)) (c : ℂ)
    (hc : (fun z ↦ ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * r f (face7Map f z))
      =ᶠ[𝓝 0] fun _ ↦ c) :
    ∃ (m : FormalClosure.SquarePotentials ℂ) (b : Fin 8 → ℂ),
      (∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * b f) = c ∧
      AmbientVanishes (formalAmbientBoundary m) ∧
      (∀ f, IsConvergentSeries (jetAlong (formalAmbientBoundary m) MaskCharts.x f [])) ∧
      ∀ f, taylorMvSeries (fun z ↦ r f (face7Map f z)) 0 =
        C (b f) + jetAlong (formalAmbientBoundary m) MaskCharts.x f [] := by
  obtain ⟨m, b, _, _, hsum, he⟩ := exists_formal_primitive_of_holomorphic_closure r hr c hc
  have hp (f : Fin 8) : taylorMvSeries (fun z ↦ r f (face7Map f z)) 0 =
      C (b f) + jetAlong (formalAmbientBoundary m) MaskCharts.x f [] := by
    rw [taylorMvSeries_face7_comp f (r f) (hr f)]
    have h := congrArg (MaskCharts.piPull f) (he f)
    rw [map_add, MaskCharts.piPull_C, ← rhoPull_formalAmbientBoundary,
      MaskCharts.piPull_rhoPull] at h
    rw [mask_facePull_eq_subst] at h
    exact h
  refine ⟨m, b, hsum, formalAmbientBoundary_vanishes m, fun f ↦ ?_, hp⟩
  have ha : AnalyticAt ℂ (fun z ↦ r f (face7Map f z)) 0 :=
    (face7Map_zero f ▸ hr f).comp (face7Map_analyticAt_zero f)
  have h := (isConvergentSeries_taylorMvSeries ha).sub
    (show IsConvergentSeries (C (b f) : MvPowerSeries (Fin 11) ℂ) from
      ⟨1, hasPolydiscRadius_C _ one_pos⟩)
  have ht : taylorMvSeries (fun z ↦ r f (face7Map f z)) 0 - C (b f) =
      jetAlong (formalAmbientBoundary m) MaskCharts.x f [] := by rw [hp]; ring
  rwa [ht] at h

/-- The eight ambient coordinates of a mask-ordered face at the witness. -/
def face8Point (f : Fin 8) : Fin 8 → ℂ := fun i ↦ aStar (MaskCharts.faceMask f i)

/-- Read the eight vertices of a face from a Boolean-indexed cube field. -/
def face8Field (f : Fin 8) (w : CubeField) : Fin 8 → ℂ :=
  fun i ↦ w (AnalyticBridge.vertexEquiv (MaskCharts.faceMask f i))

private theorem face8Field_cubeField (f : Fin 8) (x : Fin 16 → ℂ) :
    face8Field f (cubeField x) = fun i ↦ x (MaskCharts.faceMask f i) := by
  funext i
  simp [face8Field, cubeField]

private theorem face8Field_base (f : Fin 8) : face8Field f (cubeField aStar) = face8Point f := by
  funext i
  simp [face8Field, cubeField, face8Point]

private theorem face8Field_analyticAt (f : Fin 8) (w : CubeField) :
    AnalyticAt ℂ (face8Field f) w := by
  exact AnalyticAt.pi fun i ↦ analyticAt_coordinate
    (AnalyticBridge.vertexEquiv (MaskCharts.faceMask f i)) w

private theorem taylorMvSeries_coordinate_deviation {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a : σ → ℂ) (i : σ) :
    taylorMvSeries (fun w ↦ w i - a i) a = X i := by
  apply taylorMvSeries_eq_of_eventuallyEq (hasPolydiscRadius_X i one_pos)
  exact Eventually.of_forall fun w ↦ (evalPolydisc_variable i a w).symm

private theorem face_vertex_mem (f i : Fin 8) :
    AnalyticBridge.vertexEquiv (MaskCharts.faceMask f i) ∈ threeFaceVertices (toThreeFace f) := by
  change AnalyticBridge.vertexEquiv (MaskCharts.faceMask f i) (toThreeFace f).1 = (toThreeFace f).2
  exact (show ∀ f i, AnalyticBridge.vertexEquiv (MaskCharts.faceMask f i)
    (toThreeFace f).1 = (toThreeFace f).2 by decide) f i

private theorem faceSign_toThreeFace (f : Fin 8) :
    faceSign (K := ℂ) (toThreeFace f) = MaskCharts.faceSign f := by
  fin_cases f <;> norm_num [faceSign, toThreeFace, FormalCorner.faceEquiv,
    FormalCorner.facet, MaskCharts.faceSign]

private theorem taylorMvSeries_eval_face (f : Fin 8) (F : MvPowerSeries (Fin 8) ℂ)
    (hF : IsConvergentSeries F) :
    taylorMvSeries (fun w ↦ evalPolydisc F (face8Point f) (face8Field f w)) (cubeField aStar) =
      rename (fun i ↦ AnalyticBridge.vertexEquiv (MaskCharts.faceMask f i)) F := by
  have h := taylorMvSeries_comp (face8Field_analyticAt f (cubeField aStar)) (face8Field_base f)
    (evalPolydisc_analyticAt hF.choose_spec (face8Point f))
  simp only [Function.comp_def, taylorMvSeries_evalPolydisc hF.choose_spec] at h
  rw [h, rename_eq_subst]
  congr 1
  funext i
  dsimp only [face8Field, Function.comp_def]
  have hb : face8Point f i = cubeField aStar
      (AnalyticBridge.vertexEquiv (MaskCharts.faceMask f i)) := by simp [cubeField, face8Point]
  rw [hb]
  exact taylorMvSeries_coordinate_deviation _ _

private theorem taylorMvSeries_eval_face_on_shell (f : Fin 8) (F : MvPowerSeries (Fin 8) ℂ)
    (hF : IsConvergentSeries F) :
    taylorMvSeries (fun z ↦ evalPolydisc F (face8Point f)
      (face8Field f (cubeField (completionMap z)))) 0 = MaskCharts.facePull f F := by
  have ha : AnalyticAt ℂ (fun z : Fin 11 → ℂ ↦ fun i : Fin 8 ↦
      completionMap z (MaskCharts.faceMask f i)) 0 :=
    AnalyticAt.pi fun i ↦ completionMap_analyticAt_zero _
  have hc : (fun i : Fin 8 ↦ completionMap 0 (MaskCharts.faceMask f i)) = face8Point f := by
    rw [completionMap_zero]
    rfl
  have h := taylorMvSeries_comp ha hc
    (evalPolydisc_analyticAt hF.choose_spec (face8Point f))
  simp only [Function.comp_def, taylorMvSeries_evalPolydisc hF.choose_spec,
    face8Point, taylorMvSeries_completion_deviation] at h
  simp only [face8Field_cubeField, MaskCharts.facePull, substAlgHom_apply]
  exact h

/-- A convergent formal ambient cycle admits an analytic square-local primitive
with exactly the same on-shell boundary Taylor series. -/
theorem exists_holomorphic_primitive_of_convergent_ambient_cycle
    (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (hM : AmbientVanishes M)
    (hconv : ∀ f, IsConvergentSeries (M f)) :
    ∃ m : TwoFace → CubeField → ℂ, IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) (cubeField aStar)) ∧
      ∀ f, taylorMvSeries (fun z ↦ d_h m (toThreeFace f) (cubeField (completionMap z))) 0 =
        jetAlong M MaskCharts.x f [] := by
  classical
  let Ma : ThreeFace → CubeField → ℂ := fun g w ↦
    evalPolydisc (M (toThreeFace.symm g)) (face8Point (toThreeFace.symm g))
      (face8Field (toThreeFace.symm g) w)
  have ha : ∀ g, AnalyticAt ℂ (Ma g) (cubeField aStar) := by
    intro g
    have h : AnalyticAt ℂ (evalPolydisc (M (toThreeFace.symm g)) (face8Point (toThreeFace.symm g)))
        (face8Field (toThreeFace.symm g) (cubeField aStar)) := by
      rw [face8Field_base]
      exact evalPolydisc_analyticAt (hconv _).choose_spec _
    exact h.comp (f := face8Field (toThreeFace.symm g)) (face8Field_analyticAt _ _)
  have hloc : IsThreeCochain Ma := by
    intro g w w' hw
    apply congrArg (evalPolydisc (M (toThreeFace.symm g)) (face8Point (toThreeFace.symm g)))
    apply funext
    intro i
    exact hw _ (by simpa using face_vertex_mem (toThreeFace.symm g) i)
  have ht : taylorMvSeries (d_top Ma) (cubeField aStar) = 0 := by
    have h := congrArg (rename AnalyticBridge.vertexEquiv) hM
    simp only [ambientEmbed_eq_rename, map_sum, map_smul,
      map_zero, rename_rename] at h
    rw [d_top, taylorMvSeries_sum _ (fun g _ ↦ (ha g).const_smul)]
    simp only [taylorMvSeries_smul _ (ha _)]
    have he := toThreeFace.sum_comp (fun g ↦ faceSign (K := ℂ) g •
      taylorMvSeries (Ma g) (cubeField aStar))
    rw [← he]
    simp only [Ma, Equiv.symm_apply_apply, faceSign_toThreeFace, taylorMvSeries_eval_face _ _ (hconv _)]
    exact h
  have htopa : AnalyticAt ℂ (d_top Ma) (cubeField aStar) :=
    Finset.analyticAt_sum _ fun g _ ↦ (ha g).const_smul
  have htop : d_top Ma =ᶠ[𝓝 (cubeField aStar)] 0 :=
    eventuallyEq_of_taylorMvSeries_eq htopa analyticAt_const
      (ht.trans (taylorMvSeries_zero _).symm)
  obtain ⟨m, hm, hma, hme⟩ := holomorphic_stencil_exactness _ Ma hloc ha htop
  refine ⟨m, hm, hma, fun f ↦ ?_⟩
  have hX : ContinuousAt (fun z ↦ cubeField (completionMap z)) 0 :=
    (AnalyticAt.pi fun v ↦ completionMap_analyticAt_zero (AnalyticBridge.vertexEquiv.symm v)).continuousAt
  have hc : cubeField (completionMap 0) = cubeField aStar := congrArg cubeField completionMap_zero
  have he := (hme (toThreeFace f)).comp_tendsto (hc ▸ hX.tendsto)
  have ht' := taylorMvSeries_congr he
  simp only [Function.comp_def] at ht'
  rw [ht']
  simpa only [Ma, Equiv.symm_apply_apply, jetAlong, iterPDeriv_nil, mask_facePull_eq_subst]
    using taylorMvSeries_eval_face_on_shell f (M f) (hconv f)

private def faceVertex (f : Fin 8) (i : Fin 8) : CubeVertex :=
  AnalyticBridge.vertexEquiv (MaskCharts.faceMask f i)

private theorem faceVertex_injective (f : Fin 8) : Function.Injective (faceVertex f) :=
  AnalyticBridge.vertexEquiv.injective.comp (MaskCharts.faceMask_injective f)

private theorem faceVertex_range (f : Fin 8) :
    Set.range (faceVertex f) = threeFaceVertices (toThreeFace f) := by
  ext v
  change (∃ i, faceVertex f i = v) ↔ v (toThreeFace f).1 = (toThreeFace f).2
  exact (show ∀ f v, (∃ i, faceVertex f i = v) ↔
    v (toThreeFace f).1 = (toThreeFace f).2 by decide) f v

private def face8Extend (f : Fin 8) (y : Fin 8 → ℂ) : CubeField :=
  Function.extend (faceVertex f) y (cubeField aStar)

private theorem face8Extend_base (f : Fin 8) : face8Extend f (face8Point f) = cubeField aStar := by
  classical
  funext v
  unfold face8Extend
  by_cases hv : ∃ i, faceVertex f i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [(faceVertex_injective f).extend_apply]
    simp [face8Point, faceVertex, cubeField]
  · rw [Function.extend_apply' _ _ _ hv]

private theorem face8Extend_analyticAt (f : Fin 8) (y : Fin 8 → ℂ) :
    AnalyticAt ℂ (face8Extend f) y := by
  classical
  apply AnalyticAt.pi
  intro v
  by_cases hv : ∃ i, faceVertex f i = v
  · obtain ⟨i, rfl⟩ := hv
    have he : (fun w : Fin 8 → ℂ ↦ face8Extend f w (faceVertex f i)) = fun w ↦ w i :=
      funext fun w ↦ (faceVertex_injective f).extend_apply w _ i
    rw [he]
    exact analyticAt_coordinate i y
  · simpa only [face8Extend, Function.extend_apply' _ _ _ hv] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : Fin 8 → ℂ ↦ cubeField aStar v) y)

private def faceDensity (L : ThreeFace → CubeField → ℂ) (f : Fin 8) (y : Fin 8 → ℂ) : ℂ :=
  L (toThreeFace f) (face8Extend f y)

private theorem faceDensity_analyticAt (L : ThreeFace → CubeField → ℂ)
    (ha : ∀ g, AnalyticAt ℂ (L g) (cubeField aStar)) (f : Fin 8) :
    AnalyticAt ℂ (faceDensity L f) (face8Point f) := by
  have h : AnalyticAt ℂ (L (toThreeFace f)) (face8Extend f (face8Point f)) := by
    rw [face8Extend_base]
    exact ha _
  exact h.comp (f := face8Extend f) (face8Extend_analyticAt f _)

private theorem faceDensity_read (L : ThreeFace → CubeField → ℂ)
    (hL : IsThreeCochain L) (f : Fin 8) (w : CubeField) :
    faceDensity L f (face8Field f w) = L (toThreeFace f) w := by
  apply hL (toThreeFace f)
  intro v hv
  rw [← faceVertex_range f] at hv
  obtain ⟨i, rfl⟩ := hv
  exact (faceVertex_injective f).extend_apply _ _ _

private theorem taylorMvSeries_face8_comp (f : Fin 8) (g : (Fin 8 → ℂ) → ℂ)
    (hg : AnalyticAt ℂ g (face8Point f)) :
    taylorMvSeries (fun z ↦ g (face8Field f (cubeField (completionMap z)))) 0 =
      MaskCharts.facePull f (taylorMvSeries g (face8Point f)) := by
  have ha : AnalyticAt ℂ (fun z : Fin 11 → ℂ ↦ fun i : Fin 8 ↦
      completionMap z (MaskCharts.faceMask f i)) 0 :=
    AnalyticAt.pi fun i ↦ completionMap_analyticAt_zero _
  have hc : (fun i : Fin 8 ↦ completionMap 0 (MaskCharts.faceMask f i)) = face8Point f := by
    rw [completionMap_zero]
    rfl
  have h := taylorMvSeries_comp ha hc hg
  simp only [Function.comp_def, face8Point, taylorMvSeries_completion_deviation] at h
  simp only [face8Field_cubeField, MaskCharts.facePull, substAlgHom_apply]
  exact h

/-- Ambient analytic face densities with constant centered on-shell closure
supply the same formal ambient cycle as the face-coordinate formulation. -/
theorem exists_formal_ambient_boundary_of_ambient_holomorphic_closure
    (L : ThreeFace → CubeField → ℂ) (hL : IsThreeCochain L)
    (ha : ∀ g, AnalyticAt ℂ (L g) (cubeField aStar)) (c : ℂ)
    (hc : (fun z ↦ ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f *
      L (toThreeFace f) (cubeField (completionMap z))) =ᶠ[𝓝 0] fun _ ↦ c) :
    ∃ (m : FormalClosure.SquarePotentials ℂ) (b : Fin 8 → ℂ),
      (∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * b f) = c ∧
      AmbientVanishes (formalAmbientBoundary m) ∧
      (∀ f, IsConvergentSeries (jetAlong (formalAmbientBoundary m) MaskCharts.x f [])) ∧
      ∀ f, taylorMvSeries (fun z ↦ L (toThreeFace f) (cubeField (completionMap z))) 0 =
        C (b f) + jetAlong (formalAmbientBoundary m) MaskCharts.x f [] := by
  let F := fun f ↦ taylorMvSeries (faceDensity L f) (face8Point f)
  have hcomp (f : Fin 8) :
      taylorMvSeries (fun z ↦ L (toThreeFace f) (cubeField (completionMap z))) 0 =
        MaskCharts.facePull f (F f) := by
    rw [← taylorMvSeries_face8_comp f _ (faceDensity_analyticAt L ha f)]
    congr 1
    funext z
    exact (faceDensity_read L hL f _).symm
  have hga (f : Fin 8) :
      AnalyticAt ℂ (fun z ↦ L (toThreeFace f) (cubeField (completionMap z))) 0 :=
    ((congrArg cubeField completionMap_zero).symm ▸ ha (toThreeFace f)).comp
      (f := fun z ↦ cubeField (completionMap z))
      (AnalyticAt.pi fun v ↦ completionMap_analyticAt_zero (AnalyticBridge.vertexEquiv.symm v))
  have hclosed : ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f • MaskCharts.facePull f (F f) = C c := by
    have h := taylorMvSeries_congr hc
    rw [taylorMvSeries_const] at h
    change taylorMvSeries (∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f •
      (fun z ↦ L (toThreeFace f) (cubeField (completionMap z)))) 0 = _ at h
    rw [taylorMvSeries_sum _ (fun f _ ↦ (hga f).const_smul)] at h
    simpa only [taylorMvSeries_smul _ (hga _), hcomp] using h
  obtain ⟨m, b, _, _, hsum, he⟩ := ambientFormalClosureExactAtStar F c hclosed
  have hp (f : Fin 8) :
      taylorMvSeries (fun z ↦ L (toThreeFace f) (cubeField (completionMap z))) 0 =
        C (b f) + jetAlong (formalAmbientBoundary m) MaskCharts.x f [] := by
    rw [hcomp, ← MaskCharts.piPull_rhoPull, he, map_add, MaskCharts.piPull_C,
      ← rhoPull_formalAmbientBoundary, MaskCharts.piPull_rhoPull]
    simp only [jetAlong, iterPDeriv_nil, mask_facePull_eq_subst]
  refine ⟨m, b, hsum, formalAmbientBoundary_vanishes m, fun f ↦ ?_, hp⟩
  have h := (isConvergentSeries_taylorMvSeries (hga f)).sub
    (show IsConvergentSeries (C (b f) : MvPowerSeries (Fin 11) ℂ) from
      ⟨1, hasPolydiscRadius_C _ one_pos⟩)
  have ht : taylorMvSeries (fun z ↦ L (toThreeFace f) (cubeField (completionMap z))) 0 - C (b f) =
      jetAlong (formalAmbientBoundary m) MaskCharts.x f [] := by rw [hp]; ring
  rwa [ht] at h

/-- Realization of convergent ambient cycles as equalities of holomorphic germs. -/
theorem holomorphic_exactness_of_convergent_ambient_cycle
    (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (hM : AmbientVanishes M)
    (hconv : ∀ f, IsConvergentSeries (M f))
    (g : Fin 8 → (Fin 11 → ℂ) → ℂ) (b : Fin 8 → ℂ)
    (hg : ∀ f, AnalyticAt ℂ (g f) 0)
    (ht : ∀ f, taylorMvSeries (g f) 0 = C (b f) + jetAlong M MaskCharts.x f []) :
    ∃ m : TwoFace → CubeField → ℂ, IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) (cubeField aStar)) ∧ IsThreeCochain (d_h m) ∧
      d_top (d_h m) = 0 ∧ ∀ f, g f =ᶠ[𝓝 0]
        (fun z ↦ b f + d_h m (toThreeFace f) (cubeField (completionMap z))) := by
  obtain ⟨m, hm, hma, hmt⟩ := exists_holomorphic_primitive_of_convergent_ambient_cycle M hM hconv
  have hX : AnalyticAt ℂ (fun z ↦ cubeField (completionMap z)) 0 :=
    AnalyticAt.pi fun v ↦ completionMap_analyticAt_zero (AnalyticBridge.vertexEquiv.symm v)
  refine ⟨m, hm, hma, d_h_local m hm, d_top_d_h m, fun f ↦ ?_⟩
  have hda : AnalyticAt ℂ (d_h m (toThreeFace f)) (cubeField (completionMap 0)) := by
    rw [completionMap_zero]
    exact AnalyticBridge.analyticAt_d_h m _ hma _
  have hd : AnalyticAt ℂ (fun z ↦ d_h m (toThreeFace f) (cubeField (completionMap z))) 0 := by
    simpa only [Function.comp_def] using hda.comp (f := fun z ↦ cubeField (completionMap z)) hX
  apply eventuallyEq_of_taylorMvSeries_eq (hg f) (analyticAt_const.add hd)
  rw [taylorMvSeries_add (f := fun _ ↦ b f)
    (g := fun z ↦ d_h m (toThreeFace f) (cubeField (completionMap z))) analyticAt_const hd,
    taylorMvSeries_const, hmt]
  exact ht f

private theorem d_h_add_functions (m n : TwoFace → CubeField → ℂ) (f : ThreeFace) (w : CubeField) :
    d_h (fun q x ↦ m q x + n q x) f w = d_h m f w + d_h n f w := by
  classical
  have hp (g : ThreeFace) : pairExtension (fun q x ↦ m q x + n q x) f g w =
      pairExtension m f g w + pairExtension n f g w := by
    unfold pairExtension
    split_ifs <;> simp; abel
  simp only [d_h, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp_rw [hp]
  rw [Finset.sum_add_distrib, mul_add]

/-- Face constants with zero signed sum can be absorbed into an analytic primitive. -/
theorem absorb_zero_closure_constants
    (g : Fin 8 → (Fin 11 → ℂ) → ℂ) (b : Fin 8 → ℂ)
    (hb : ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * b f = 0)
    (X : (Fin 11 → ℂ) → CubeField) (z₀ : Fin 11 → ℂ)
    (hX : ContinuousAt X z₀) (hcenter : X z₀ = cubeField aStar)
    (m : TwoFace → CubeField → ℂ) (hm : IsTwoCochain m)
    (hma : ∀ q, AnalyticAt ℂ (m q) (cubeField aStar))
    (he : ∀ f, g f =ᶠ[𝓝 z₀] (fun z ↦ b f + d_h m (toThreeFace f) (X z))) :
    ∃ n : TwoFace → CubeField → ℂ, IsTwoCochain n ∧
      (∀ q, AnalyticAt ℂ (n q) (cubeField aStar)) ∧ IsThreeCochain (d_h n) ∧
      d_top (d_h n) = 0 ∧ ∀ f, g f =ᶠ[𝓝 z₀] (fun z ↦ d_h n (toThreeFace f) (X z)) := by
  classical
  let B : ThreeFace → CubeField → ℂ := fun f _ ↦ b (toThreeFace.symm f)
  have hB : d_top B = 0 := by
    funext w
    change ∑ f : ThreeFace, faceSign (K := ℂ) f * b (toThreeFace.symm f) = 0
    rw [← toThreeFace.sum_comp (fun f ↦ faceSign (K := ℂ) f * b (toThreeFace.symm f))]
    simpa only [Equiv.symm_apply_apply, faceSign_toThreeFace] using hb
  obtain ⟨c, hc, hca, hce⟩ := holomorphic_stencil_exactness (cubeField aStar) B
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ analyticAt_const) (Eventually.of_forall (congrFun hB))
  let n : TwoFace → CubeField → ℂ := fun q w ↦ m q w + c q w
  have hn : IsTwoCochain n := by
    intro q w w' hw
    exact congrArg₂ (· + ·) (hm q hw) (hc q hw)
  have hna : ∀ q, AnalyticAt ℂ (n q) (cubeField aStar) := fun q ↦ (hma q).add (hca q)
  refine ⟨n, hn, hna, d_h_local n hn, d_top_d_h n, fun f ↦ ?_⟩
  have hcf := (hce (toThreeFace f)).comp_tendsto (hcenter ▸ hX.tendsto)
  filter_upwards [he f, hcf] with z hz hcz
  simp only [Function.comp_apply, B, Equiv.symm_apply_apply] at hcz
  rw [show n = (fun q w ↦ m q w + c q w) from rfl, d_h_add_functions, hcz]
  exact hz.trans (add_comm _ _)

/-- The formal ambient boundary supplied by Tier 1 always converges when its
on-shell face values converge. All chart and cubic injectivity inputs are discharged. -/
theorem formalAmbientBoundary_convergent (m : FormalClosure.SquarePotentials ℂ)
    (hG : ∀ f, IsConvergentSeries (jetAlong (formalAmbientBoundary m) MaskCharts.x f [])) :
    ∀ f, IsConvergentSeries (formalAmbientBoundary m f) :=
  formalAmbientBoundary_convergent_of_first_jets m
    (HolomorphicConjectureHCore.first_jets_convergent (formalAmbientBoundary m) MaskCharts.x
      (formalAmbientBoundary_vanishes m) MaskCharts.x_constant maskCharts_x_convergent
      constantCoeff_pderiv_maskCharts_x hG)

/-- Holomorphic Conjecture H at the rational witness, for seven-coordinate face germs. -/
theorem holomorphic_conjectureH_at_star
    (r : Fin 8 → (Fin 7 → ℂ) → ℂ)
    (hr : ∀ f, AnalyticAt ℂ (r f) (face7Point f)) (c : ℂ)
    (hc : (fun z ↦ ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * r f (face7Map f z))
      =ᶠ[𝓝 0] fun _ ↦ c) :
    ∃ (m : TwoFace → CubeField → ℂ) (b : Fin 8 → ℂ), IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) (cubeField aStar)) ∧ IsThreeCochain (d_h m) ∧
      d_top (d_h m) = 0 ∧ (∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * b f) = c ∧
      ∀ f, (fun z ↦ r f (face7Map f z)) =ᶠ[𝓝 0]
        (fun z ↦ b f + d_h m (toThreeFace f) (cubeField (completionMap z))) := by
  obtain ⟨p, b, hb, hM, hG, ht⟩ := exists_formal_ambient_boundary_of_holomorphic_closure r hr c hc
  obtain ⟨m, hm, hma, hml, hmc, he⟩ := holomorphic_exactness_of_convergent_ambient_cycle
    (formalAmbientBoundary p) hM (formalAmbientBoundary_convergent p hG)
    (fun f z ↦ r f (face7Map f z)) b
    (fun f ↦ (face7Map_zero f ▸ hr f).comp (face7Map_analyticAt_zero f)) ht
  exact ⟨m, b, hm, hma, hml, hmc, hb, he⟩

/-- Zero holomorphic closure gives literal exactness, with no residual face constants. -/
theorem holomorphic_conjectureH_zero_at_star
    (r : Fin 8 → (Fin 7 → ℂ) → ℂ)
    (hr : ∀ f, AnalyticAt ℂ (r f) (face7Point f))
    (hc : (fun z ↦ ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * r f (face7Map f z))
      =ᶠ[𝓝 0] fun _ ↦ 0) :
    ∃ m : TwoFace → CubeField → ℂ, IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) (cubeField aStar)) ∧ IsThreeCochain (d_h m) ∧
      d_top (d_h m) = 0 ∧ ∀ f, (fun z ↦ r f (face7Map f z)) =ᶠ[𝓝 0]
        (fun z ↦ d_h m (toThreeFace f) (cubeField (completionMap z))) := by
  obtain ⟨m, b, hm, hma, _, _, hb, he⟩ := holomorphic_conjectureH_at_star r hr 0 hc
  apply absorb_zero_closure_constants _ b hb _ 0 _ (congrArg cubeField completionMap_zero) m hm hma he
  exact (AnalyticAt.pi fun v ↦ completionMap_analyticAt_zero (AnalyticBridge.vertexEquiv.symm v)).continuousAt

/-- Ambient face-local holomorphic densities in centered completion coordinates. -/
theorem ambient_holomorphic_conjectureH_centered_at_star
    (L : ThreeFace → CubeField → ℂ) (hL : IsThreeCochain L)
    (ha : ∀ f, AnalyticAt ℂ (L f) (cubeField aStar)) (c : ℂ)
    (hc : (fun z ↦ ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f *
      L (toThreeFace f) (cubeField (completionMap z))) =ᶠ[𝓝 0] fun _ ↦ c) :
    ∃ (m : TwoFace → CubeField → ℂ) (b : Fin 8 → ℂ), IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) (cubeField aStar)) ∧ IsThreeCochain (d_h m) ∧
      d_top (d_h m) = 0 ∧ (∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * b f) = c ∧
      ∀ f, (fun z ↦ L (toThreeFace f) (cubeField (completionMap z))) =ᶠ[𝓝 0]
        (fun z ↦ b f + d_h m (toThreeFace f) (cubeField (completionMap z))) := by
  obtain ⟨p, b, hb, hM, hG, ht⟩ :=
    exists_formal_ambient_boundary_of_ambient_holomorphic_closure L hL ha c hc
  have hX : AnalyticAt ℂ (fun z ↦ cubeField (completionMap z)) 0 :=
    AnalyticAt.pi fun v ↦ completionMap_analyticAt_zero (AnalyticBridge.vertexEquiv.symm v)
  obtain ⟨m, hm, hma, hml, hmc, he⟩ := holomorphic_exactness_of_convergent_ambient_cycle
    (formalAmbientBoundary p) hM (formalAmbientBoundary_convergent p hG)
    (fun f z ↦ L (toThreeFace f) (cubeField (completionMap z))) b
    (fun f ↦ ((congrArg cubeField completionMap_zero).symm ▸ ha (toThreeFace f)).comp
      (f := fun z ↦ cubeField (completionMap z)) hX) ht
  exact ⟨m, b, hm, hma, hml, hmc, hb, he⟩

/-- Holomorphic Conjecture H for ambient analytic face densities on the actual
zero-star parametrization, without any formal or convergence hypotheses. -/
theorem ambient_holomorphic_conjectureH_at_star
    (L : ThreeFace → CubeField → ℂ) (hL : IsThreeCochain L)
    (ha : ∀ f, AnalyticAt ℂ (L f) (cubeField aStar)) (c : ℂ)
    (hc : (fun z ↦ ∑ f : ThreeFace, faceSign (K := ℂ) f *
      L f (cubeField (bkpStarChartsAtStar.param 0 z)))
      =ᶠ[𝓝 (AnalyticBridge.bkpStarProjection 0 aStar)] fun _ ↦ c) :
    ∃ (m : TwoFace → CubeField → ℂ) (b : ThreeFace → ℂ), IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) (cubeField aStar)) ∧ IsThreeCochain (d_h m) ∧
      d_top (d_h m) = 0 ∧ (∑ f : ThreeFace, faceSign (K := ℂ) f * b f) = c ∧
      ∀ f, (fun z ↦ L f (cubeField (bkpStarChartsAtStar.param 0 z)))
        =ᶠ[𝓝 (AnalyticBridge.bkpStarProjection 0 aStar)]
        (fun z ↦ b f + d_h m f (cubeField (bkpStarChartsAtStar.param 0 z))) := by
  have hU0 : uncenterStarParameters 0 = AnalyticBridge.bkpStarProjection 0 aStar := by
    have h := uncenter_centerStarParameters (AnalyticBridge.bkpStarProjection 0 aStar)
    rwa [centerStarParameters_base] at h
  have hUa : AnalyticAt ℂ uncenterStarParameters 0 := by
    exact AnalyticAt.pi fun i ↦ analyticAt_const.add (analyticAt_coordinate (starSlotEquiv i) 0)
  have hU : Tendsto uncenterStarParameters (𝓝 0) (𝓝 (AnalyticBridge.bkpStarProjection 0 aStar)) :=
    hU0 ▸ hUa.continuousAt.tendsto
  have hc' : (fun z ↦ ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f *
      L (toThreeFace f) (cubeField (completionMap z))) =ᶠ[𝓝 0] fun _ ↦ c := by
    filter_upwards [hU.eventually hc] with z hz
    rw [param_uncenterStarParameters] at hz
    rw [← toThreeFace.sum_comp] at hz
    simpa only [faceSign_toThreeFace] using hz
  obtain ⟨m, b, hm, hma, hml, hmc, hb, he⟩ :=
    ambient_holomorphic_conjectureH_centered_at_star L hL ha c hc'
  refine ⟨m, fun f ↦ b (toThreeFace.symm f), hm, hma, hml, hmc, ?_, fun f ↦ ?_⟩
  · rw [← toThreeFace.sum_comp]
    simpa only [Equiv.symm_apply_apply, faceSign_toThreeFace] using hb
  · have hT : Tendsto centerStarParameters
        (𝓝 (AnalyticBridge.bkpStarProjection 0 aStar)) (𝓝 0) := by
      have h := (centerStarParameters_analyticAt (AnalyticBridge.bkpStarProjection 0 aStar)).continuousAt.tendsto
      rwa [centerStarParameters_base] at h
    have h := (he (toThreeFace.symm f)).comp_tendsto hT
    simpa only [Function.comp_def, Equiv.apply_symm_apply, completionMap_centerStarParameters] using h

/-- Literal ambient holomorphic exactness when the on-shell closure is zero. -/
theorem ambient_holomorphic_conjectureH_zero_at_star
    (L : ThreeFace → CubeField → ℂ) (hL : IsThreeCochain L)
    (ha : ∀ f, AnalyticAt ℂ (L f) (cubeField aStar))
    (hc : (fun z ↦ ∑ f : ThreeFace, faceSign (K := ℂ) f *
      L f (cubeField (bkpStarChartsAtStar.param 0 z)))
      =ᶠ[𝓝 (AnalyticBridge.bkpStarProjection 0 aStar)] fun _ ↦ 0) :
    ∃ m : TwoFace → CubeField → ℂ, IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) (cubeField aStar)) ∧ IsThreeCochain (d_h m) ∧
      d_top (d_h m) = 0 ∧ ∀ f, (fun z ↦ L f (cubeField (bkpStarChartsAtStar.param 0 z)))
        =ᶠ[𝓝 (AnalyticBridge.bkpStarProjection 0 aStar)]
        (fun z ↦ d_h m f (cubeField (bkpStarChartsAtStar.param 0 z))) := by
  obtain ⟨m, b, hm, hma, _, _, hb, he⟩ := ambient_holomorphic_conjectureH_at_star L hL ha 0 hc
  have hb' : ∑ f : Fin 8, MaskCharts.faceSign (K := ℂ) f * b (toThreeFace f) = 0 := by
    rw [← toThreeFace.sum_comp] at hb
    simpa only [faceSign_toThreeFace] using hb
  obtain ⟨n, hn, hna, hnl, hnc, hne⟩ := absorb_zero_closure_constants
    (fun f z ↦ L (toThreeFace f) (cubeField (bkpStarChartsAtStar.param 0 z)))
    (fun f ↦ b (toThreeFace f)) hb' (fun z ↦ cubeField (bkpStarChartsAtStar.param 0 z))
    (AnalyticBridge.bkpStarProjection 0 aStar)
    (bkpStarChartsAtStar.cube_param_analyticAt 0).continuousAt
    (congrArg cubeField (bkpStarChartsAtStar.param_base 0)) m hm hma (fun f ↦ he (toThreeFace f))
  refine ⟨n, hn, hna, hnl, hnc, fun f ↦ ?_⟩
  simpa only [Equiv.apply_symm_apply] using hne (toThreeFace.symm f)

end IntegrableSystems.Variational.VBKP.Analytic

end
