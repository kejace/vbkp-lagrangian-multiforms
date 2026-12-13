module

public import IntegrableSystems.Variational.VBKP.VBKPAnalyticBridge
public import IntegrableSystems.Variational.VBKP.ConjH.MaskCharts

/-!
# Rational holomorphic BKP star charts

The five pivot equations are triangular in the five vertices outside a star.
Face sections use the star centered at the face antipode of the omitted vertex.
Every source is the coordinate torus; every target requires nonzero solving
denominators and nonzero reconstructed coordinates. The zero fibers are precisely
the Pfaffian main graph on these domains.

For a face section, insert the seven prescribed face values into the antipodal
star and hold its four other values fixed. Rational completion gives an analytic
section near every torus solution. Differentiating its local right-inverse identity
proves all the face submersions, without selecting Jacobian minors. The final
identities identify the vertex-zero parametrization with both existing completions.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.Analytic

open AnalyticBridge Filter Set
open scoped Topology

noncomputable section

/-- The rational, everywhere nonzero BKP witness. -/
def aStar : BKPAmbient := ConjH.MaskCharts.point (K := ℂ)

theorem aStar_mem_bkpMainChart : aStar ∈ bkpMainChart := by
  refine ⟨⟨bkpStarProjection 0 aStar, ?_, ?_⟩, ConjH.MaskCharts.point_ne_zero⟩
  · norm_num [bkpStarProjection, starMask, bkpStarVertex, aStar, ConjH.MaskCharts.point]
  · funext w
    fin_cases w <;>
      norm_num [bkpStarProjection, starMask, bkpStarVertex, bkpStarChart,
        aStar, ConjH.MaskCharts.point]

private def shift (v w : Fin 16) : Fin 16 :=
  ⟨(v.val ^^^ w.val) % 16, Nat.mod_lt _ (by decide)⟩

private theorem shift_shift : ∀ v w, shift v (shift v w) = w := by decide

private theorem shift_zero : ∀ w, shift 0 w = w := by decide

private theorem shift_star : ∀ v i, shift v (bkpStarVertex i) = starMask v i := by decide

private def reflect (v : Fin 16) (x : BKPAmbient) : BKPAmbient := fun w ↦ x (shift v w)

private theorem reflect_reflect (v : Fin 16) (x : BKPAmbient) :
    reflect v (reflect v x) = x := by
  funext w
  simp only [reflect, shift_shift]

private theorem projection_reflect (v : Fin 16) (x : BKPAmbient) :
    bkpStarProjection 0 (reflect v x) = bkpStarProjection v x := by
  funext i
  change x (shift v (starMask 0 i)) = x (starMask v i)
  have h : starMask 0 i = bkpStarVertex i := by
    rw [← shift_star, shift_zero]
  rw [h, shift_star]

private def reflectionSign (v : Fin 16) (d : Fin 4) : ℂ :=
  if v.val.testBit (if d = 0 then 1 else 0) ==
      v.val.testBit (if d = 3 then 2 else 3) then 1 else -1

private theorem reflectionSign_sq (v : Fin 16) (d : Fin 4) :
    reflectionSign v d * reflectionSign v d = 1 := by
  unfold reflectionSign
  split_ifs <;> norm_num

set_option maxHeartbeats 800000 in
private theorem residual_reflect (v : Fin 16) (f : BKPThreeFace) (x : BKPAmbient) :
    Q_BKP (reflect v x ∘ sm f) = reflectionSign v f.1 *
      Q_BKP (x ∘ sm (f.1, f.2 != v.val.testBit f.1.val)) := by
  obtain ⟨d, s⟩ := f
  fin_cases v <;> fin_cases d <;> cases s <;>
    norm_num [reflect, shift, reflectionSign, sm, Q_BKP, Nat.testBit_eq_decide_div_mod_eq] <;>
      ring

private theorem solution_reflect (v : Fin 16) {x : BKPAmbient}
    (hx : BKP4Solution x) : BKP4Solution (reflect v x) := by
  intro f _
  rw [residual_reflect, hx _ (Finset.mem_univ _), mul_zero]

private def pivotDirection (j : Fin 5) : Fin 4 := if h : j.val < 4 then ⟨j.val, h⟩ else 0

private def pivotScale (v : Fin 16) (t : Fin 5 → ℂ) : Fin 5 → ℂ :=
  fun j ↦ reflectionSign v (pivotDirection j) * t j

private theorem pivotScale_twice (v : Fin 16) (t : Fin 5 → ℂ) :
    pivotScale v (pivotScale v t) = t := by
  funext j
  simp only [pivotScale, ← mul_assoc, reflectionSign_sq, one_mul]

private theorem constraints_reflect (v : Fin 16) (x : BKPAmbient) :
    bkpTransverseConstraints v (reflect v x) = pivotScale v (bkpTransverseConstraints 0 x) := by
  funext j
  unfold bkpTransverseConstraints
  rw [residual_reflect]
  have h : ((bkpPivotFace v j).1,
      (bkpPivotFace v j).2 != v.val.testBit (bkpPivotFace v j).1.val) = bkpPivotFace 0 j := by
    fin_cases v <;> fin_cases j <;> decide
  rw [h]
  have hd : (bkpPivotFace v j).1 = pivotDirection j := by
    fin_cases j <;> rfl
  rw [hd]
  rfl

/-- Solve the four incident equations, then the opposite equation. -/
private def inverseZero (y : (Fin 11 → ℂ) × (Fin 5 → ℂ)) : BKPAmbient :=
  let z := y.1
  let t := y.2
  let p7 := (t 3 + z 1 * z 8 - z 2 * z 6 + z 3 * z 5) / z 0
  let p11 := (t 2 + z 1 * z 9 - z 2 * z 7 + z 4 * z 5) / z 0
  let p13 := (t 1 + z 1 * z 10 - z 3 * z 7 + z 4 * z 6) / z 0
  let p14 := (t 0 + z 2 * z 10 - z 3 * z 9 + z 4 * z 8) / z 0
  ![z 0, z 1, z 2, z 5, z 3, z 6, z 8, p7, z 4, z 7, z 9, p11, z 10, p13, p14,
    (z 5 * z 10 - z 6 * z 9 + z 7 * z 8) / z 0 +
      (t 4 * z 0 + z 5 * t 1 - z 6 * t 2 + t 3 * z 7) / (z 0 * z 1)]

private theorem inverseZero_projection (y : (Fin 11 → ℂ) × (Fin 5 → ℂ)) :
    bkpStarProjection 0 (inverseZero y) = y.1 := by
  funext i
  fin_cases i <;> rfl

private theorem inverseZero_constraints (y : (Fin 11 → ℂ) × (Fin 5 → ℂ))
    (h0 : y.1 0 ≠ 0) (h1 : y.1 1 ≠ 0) :
    bkpTransverseConstraints 0 (inverseZero y) = y.2 := by
  funext j
  fin_cases j <;> simp [bkpTransverseConstraints, bkpPivotFace, Q_BKP, sm, inverseZero] <;>
    field_simp <;> ring

private theorem inverseZero_left (x : BKPAmbient) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    inverseZero (bkpStarProjection 0 x, bkpTransverseConstraints 0 x) = x := by
  funext w
  fin_cases w <;>
    simp [inverseZero, bkpStarProjection, starMask, bkpStarVertex,
      bkpTransverseConstraints, bkpPivotFace, Q_BKP, sm] <;> field_simp <;> ring

private theorem inverseZero_zero (z : Fin 11 → ℂ) :
    inverseZero (z, 0) = bkpStarChart z := by
  funext w
  fin_cases w <;> simp [inverseZero, bkpStarChart]

/-- Rational ambient inverse at every star; only the central and first-edge values divide. -/
private def chartInverse (v : Fin 16) (y : (Fin 11 → ℂ) × (Fin 5 → ℂ)) : BKPAmbient :=
  reflect v (inverseZero (y.1, pivotScale v y.2))

private theorem chart_projection (v : Fin 16) (y : (Fin 11 → ℂ) × (Fin 5 → ℂ)) :
    bkpStarProjection v (chartInverse v y) = y.1 := by
  rw [chartInverse, ← projection_reflect, reflect_reflect, inverseZero_projection]

private theorem chart_constraints (v : Fin 16) (y : (Fin 11 → ℂ) × (Fin 5 → ℂ))
    (h0 : y.1 0 ≠ 0) (h1 : y.1 1 ≠ 0) :
    bkpTransverseConstraints v (chartInverse v y) = y.2 := by
  rw [chartInverse, constraints_reflect,
    inverseZero_constraints (y.1, pivotScale v y.2) h0 h1, pivotScale_twice]

private theorem chart_left (v : Fin 16) (x : BKPAmbient)
    (hx : ∀ w, x w ≠ 0) :
    chartInverse v (bkpStarProjection v x, bkpTransverseConstraints v x) = x := by
  have h := inverseZero_left (reflect v x) (hx _) (hx _)
  have hc := congrArg (pivotScale v) (constraints_reflect v (reflect v x))
  simp only [reflect_reflect, pivotScale_twice] at hc
  rw [projection_reflect, ← hc] at h
  exact (congrArg (reflect v) h).trans (reflect_reflect v x)

private theorem main_of_solution {x : BKPAmbient} (hx : ∀ w, x w ≠ 0)
    (hs : BKP4Solution x) : x ∈ bkpMainChart := by
  have hc : bkpTransverseConstraints 0 x = 0 := by
    funext j
    exact hs _ (Finset.mem_univ _)
  refine ⟨⟨bkpStarProjection 0 x, hx _, ?_⟩, hx⟩
  rw [← inverseZero_zero, ← hc]
  exact inverseZero_left x (hx _) (hx _)

private theorem chart_zero_solution (v : Fin 16) (z : Fin 11 → ℂ)
    (h0 : z 0 ≠ 0) : BKP4Solution (chartInverse v (z, 0)) := by
  have ht : pivotScale v 0 = 0 := by funext j; simp [pivotScale]
  rw [chartInverse, ht, inverseZero_zero]
  exact solution_reflect v (bkpStarChart_satisfies_all_faces z h0)

private theorem coordinate_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → (Fin n → ℂ)} {x : E} (hf : AnalyticAt ℂ f x) (i : Fin n) :
    AnalyticAt ℂ (fun y ↦ f y i) x :=
  ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _).comp (f := f) hf

@[local fun_prop]
private theorem eval_analytic {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fun y : Fin n → ℂ ↦ y i) x :=
  coordinate_analytic analyticAt_id i

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private theorem projection_analytic (v : Fin 16) (x : BKPAmbient) :
    AnalyticAt ℂ (bkpStarProjection v) x :=
  AnalyticAt.pi fun i ↦ coordinate_analytic analyticAt_id (starMask v i)

private theorem face_analytic (j : BKPThreeFace × Fin 8) (x : BKPAmbient) :
    AnalyticAt ℂ (bkpFaceProjection j) x :=
  AnalyticAt.pi fun i ↦ coordinate_analytic analyticAt_id (sm j.1 (j.2.succAbove i))

private theorem constraints_analytic (v : Fin 16) (x : BKPAmbient) :
    AnalyticAt ℂ (bkpTransverseConstraints v) x := by
  apply AnalyticAt.pi
  intro j
  dsimp [bkpTransverseConstraints, Q_BKP]
  fun_prop

private theorem inverseZero_analytic (y : (Fin 11 → ℂ) × (Fin 5 → ℂ))
    (h0 : y.1 0 ≠ 0) (h1 : y.1 1 ≠ 0) : AnalyticAt ℂ inverseZero y := by
  have h01 := mul_ne_zero h0 h1
  unfold inverseZero
  apply AnalyticAt.pi
  intro w
  fin_cases w <;> dsimp <;> fun_prop (disch := assumption)

private theorem chart_analytic (v : Fin 16) (y : (Fin 11 → ℂ) × (Fin 5 → ℂ))
    (h0 : y.1 0 ≠ 0) (h1 : y.1 1 ≠ 0) : AnalyticAt ℂ (chartInverse v) y := by
  have ht : AnalyticAt ℂ (fun p : (Fin 11 → ℂ) × (Fin 5 → ℂ) ↦
      (p.1, pivotScale v p.2)) y := by
    apply AnalyticAt.prod analyticAt_fst
    apply AnalyticAt.pi
    intro j
    exact analyticAt_const.mul (coordinate_analytic analyticAt_snd j)
  exact AnalyticAt.pi fun w ↦ coordinate_analytic
    ((inverseZero_analytic (y.1, pivotScale v y.2) h0 h1).comp
      (f := fun p : (Fin 11 → ℂ) × (Fin 5 → ℂ) ↦ (p.1, pivotScale v p.2)) ht)
      (shift v w)

private theorem param_analytic (v : Fin 16) (z : Fin 11 → ℂ)
    (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) :
    AnalyticAt ℂ (fun w ↦ chartInverse v (w, 0)) z :=
  (chart_analytic v (z, 0) h0 h1).comp (f := fun w ↦ (w, 0))
    (analyticAt_id.prod analyticAt_const)

private def torus : Set BKPAmbient := {x | ∀ w, x w ≠ 0}

private theorem torus_open : IsOpen torus := by
  have h := isOpen_iInter_of_finite fun w : Fin 16 ↦
    (isOpen_ne.preimage (continuous_apply w) : IsOpen {x : BKPAmbient | x w ≠ 0})
  convert h using 1
  ext x
  simp [torus]

private def chartTarget (v : Fin 16) : Set ((Fin 11 → ℂ) × (Fin 5 → ℂ)) :=
  {y | y.1 0 ≠ 0 ∧ y.1 1 ≠ 0 ∧ chartInverse v y ∈ torus}

private theorem chartTarget_open (v : Fin 16) : IsOpen (chartTarget v) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have h0 := (coordinate_analytic analyticAt_fst 0).continuousAt.eventually_ne hy.1
  have h1 := (coordinate_analytic analyticAt_fst 1).continuousAt.eventually_ne hy.2.1
  have hi := (chart_analytic v y hy.1 hy.2.1).continuousAt.preimage_mem_nhds
    (torus_open.mem_nhds hy.2.2)
  exact h0.and (h1.and hi)

private theorem chart_forward (v : Fin 16) (x : BKPAmbient) (hx : x ∈ torus) :
    (bkpStarProjection v x, bkpTransverseConstraints v x) ∈ chartTarget v := by
  refine ⟨hx _, hx _, ?_⟩
  rwa [chart_left v x hx]

private theorem chart_solution_iff (v : Fin 16) (x : BKPAmbient) (hx : x ∈ torus) :
    x ∈ bkpMainChart ↔ bkpTransverseConstraints v x = 0 := by
  constructor
  · intro hm
    funext j
    exact bkpMainChart_solution hm _ (Finset.mem_univ _)
  · intro hc
    apply main_of_solution hx
    have he := chart_left v x hx
    rw [hc] at he
    rw [← he]
    exact chart_zero_solution v _ (hx _)

private theorem chart_zero_left (v : Fin 16) {x : BKPAmbient}
    (hx : x ∈ bkpMainChart) : chartInverse v (bkpStarProjection v x, 0) = x := by
  have hc := (chart_solution_iff v x hx.2).mp hx
  simpa only [hc] using chart_left v x hx.2

/-! A face minus one vertex lies in the star at its face antipode. -/

private def faceCenter (j : BKPThreeFace × Fin 8) : Fin 16 :=
  sm j.1 ⟨7 - j.2.val, by have h := j.2.isLt; omega⟩

private theorem faceSlot_exists : ∀ (j : BKPThreeFace × Fin 8) (i : Fin 7),
    ∃ k : Fin 11, starMask (faceCenter j) k = sm j.1 (j.2.succAbove i) := by
  decide +kernel

private def faceSlot (j : BKPThreeFace × Fin 8) (i : Fin 7) : Fin 11 :=
  Classical.choose (faceSlot_exists j i)

private theorem faceSlot_spec (j : BKPThreeFace × Fin 8) (i : Fin 7) :
    starMask (faceCenter j) (faceSlot j i) = sm j.1 (j.2.succAbove i) :=
  Classical.choose_spec (faceSlot_exists j i)

private theorem faceSlot_injective (j : BKPThreeFace × Fin 8) :
    Function.Injective (faceSlot j) := by
  intro i k h
  have he := congrArg (starMask (faceCenter j)) h
  rw [faceSlot_spec, faceSlot_spec] at he
  exact Fin.succAbove_right_injective ((sm_face_vertices j.1).1 he)

/-- Fill the other four star coordinates with their base values. -/
private def fillFace (j : BKPThreeFace × Fin 8) (x : BKPAmbient)
    (y : Fin 7 → ℂ) : Fin 11 → ℂ :=
  Function.extend (faceSlot j) y (bkpStarProjection (faceCenter j) x)

private theorem fillFace_base (j : BKPThreeFace × Fin 8) (x : BKPAmbient) :
    fillFace j x (bkpFaceProjection j x) = bkpStarProjection (faceCenter j) x := by
  classical
  funext k
  unfold fillFace Function.extend
  split
  · rename_i h
    change x (sm j.1 (j.2.succAbove (Classical.choose h))) =
      x (starMask (faceCenter j) k)
    rw [← faceSlot_spec, Classical.choose_spec h]
  · rfl

private theorem fillFace_analytic (j : BKPThreeFace × Fin 8) (x : BKPAmbient)
    (y : Fin 7 → ℂ) : AnalyticAt ℂ (fillFace j x) y := by
  classical
  apply AnalyticAt.pi
  intro k
  unfold fillFace Function.extend
  split
  · exact eval_analytic _ _
  · exact analyticAt_const

private def ambientFaceSection (j : BKPThreeFace × Fin 8) (x : BKPAmbient)
    (y : Fin 7 → ℂ) : BKPAmbient := chartInverse (faceCenter j) (fillFace j x y, 0)

private theorem ambientFaceSection_base (j : BKPThreeFace × Fin 8)
    {x : BKPAmbient} (hx : x ∈ bkpMainChart) :
    ambientFaceSection j x (bkpFaceProjection j x) = x := by
  rw [ambientFaceSection, fillFace_base]
  exact chart_zero_left _ hx

private theorem ambientFaceSection_projection (j : BKPThreeFace × Fin 8)
    (x : BKPAmbient) (y : Fin 7 → ℂ) :
    bkpFaceProjection j (ambientFaceSection j x y) = y := by
  funext i
  change chartInverse (faceCenter j) (fillFace j x y, 0) (sm j.1 (j.2.succAbove i)) = y i
  rw [← faceSlot_spec]
  have he := congrFun (chart_projection (faceCenter j) (fillFace j x y, 0)) (faceSlot j i)
  change chartInverse (faceCenter j) (fillFace j x y, 0)
    (starMask (faceCenter j) (faceSlot j i)) = fillFace j x y (faceSlot j i) at he
  rw [he]
  exact (faceSlot_injective j).extend_apply _ _ _

private theorem ambientFaceSection_analytic (j : BKPThreeFace × Fin 8)
    {x : BKPAmbient} (hx : x ∈ bkpMainChart) :
    AnalyticAt ℂ (ambientFaceSection j x) (bkpFaceProjection j x) := by
  have hi := param_analytic (faceCenter j) (bkpStarProjection (faceCenter j) x)
    (hx.2 _) (hx.2 _)
  exact hi.comp_of_eq (f := fillFace j x) (fillFace_analytic j x _) (fillFace_base j x)

private theorem ambientFaceSection_eventually (j : BKPThreeFace × Fin 8)
    {x : BKPAmbient} (hx : x ∈ bkpMainChart) :
    ∀ᶠ y in 𝓝 (bkpFaceProjection j x), ambientFaceSection j x y ∈ bkpMainChart := by
  have hc : ContinuousAt (fun y ↦ (fillFace j x y, (0 : Fin 5 → ℂ)))
      (bkpFaceProjection j x) :=
    ((fillFace_analytic j x _).prod analyticAt_const).continuousAt
  have hb : (fillFace j x (bkpFaceProjection j x), 0) ∈ chartTarget (faceCenter j) := by
    rw [fillFace_base]
    refine ⟨hx.2 _, hx.2 _, ?_⟩
    rw [chart_zero_left _ hx]
    exact hx.2
  have he := hc.preimage_mem_nhds ((chartTarget_open _).mem_nhds hb)
  filter_upwards [he] with y hy
  exact main_of_solution hy.2.2 (chart_zero_solution _ _ hy.1)

private def parameterFaceSection (v : Fin 16) (j : BKPThreeFace × Fin 8)
    (x : BKPAmbient) (y : Fin 7 → ℂ) : Fin 11 → ℂ :=
  bkpStarProjection v (ambientFaceSection j x y)

private theorem parameterFaceSection_base (v : Fin 16) (j : BKPThreeFace × Fin 8)
    {x : BKPAmbient} (hx : x ∈ bkpMainChart) :
    parameterFaceSection v j x (bkpFaceProjection j x) = bkpStarProjection v x := by
  rw [parameterFaceSection, ambientFaceSection_base j hx]

private theorem parameterFaceSection_analytic (v : Fin 16) (j : BKPThreeFace × Fin 8)
    {x : BKPAmbient} (hx : x ∈ bkpMainChart) :
    AnalyticAt ℂ (parameterFaceSection v j x) (bkpFaceProjection j x) :=
  (projection_analytic v _).comp (f := ambientFaceSection j x)
    (ambientFaceSection_analytic j hx)

private theorem parameterFaceSection_right (v : Fin 16) (j : BKPThreeFace × Fin 8)
    {x : BKPAmbient} (hx : x ∈ bkpMainChart) :
    (fun y ↦ bkpFaceProjection j
      (chartInverse v (parameterFaceSection v j x y, 0))) =ᶠ[𝓝 (bkpFaceProjection j x)] id := by
  filter_upwards [ambientFaceSection_eventually j hx] with y hy
  change bkpFaceProjection j
    (chartInverse v (bkpStarProjection v (ambientFaceSection j x y), 0)) = y
  rw [chart_zero_left v hy, ambientFaceSection_projection]

private theorem chart_face_submersion (v : Fin 16) (j : BKPThreeFace × Fin 8)
    (z : Fin 11 → ℂ) (hz : (z, 0) ∈ chartTarget v) :
    Function.Surjective (fderiv ℂ (fun w ↦ bkpFaceProjection j (chartInverse v (w, 0))) z) := by
  let x := chartInverse v (z, 0)
  have hx : x ∈ bkpMainChart := main_of_solution hz.2.2 (chart_zero_solution v z hz.1)
  let σ := parameterFaceSection v j x
  have hs : σ (bkpFaceProjection j x) = z := by
    exact (parameterFaceSection_base v j hx).trans (chart_projection v (z, 0))
  let φ : (Fin 11 → ℂ) → (Fin 7 → ℂ) :=
    fun w ↦ bkpFaceProjection j (chartInverse v (w, 0))
  have ha : AnalyticAt ℂ φ z :=
    (face_analytic j _).comp (f := fun w ↦ chartInverse v (w, 0))
      (param_analytic v z hz.1 hz.2.1)
  have hb : AnalyticAt ℂ σ (bkpFaceProjection j x) := parameterFaceSection_analytic v j hx
  have he := parameterFaceSection_right v j hx
  change φ ∘ σ =ᶠ[𝓝 (bkpFaceProjection j x)] id at he
  have ha' : DifferentiableAt ℂ φ (σ (bkpFaceProjection j x)) := by
    rw [hs]
    exact ha.differentiableAt
  have hchain := fderiv_comp (f := σ) (g := φ) (x := bkpFaceProjection j x)
    ha' hb.differentiableAt
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [hchain, hs, fderiv_id] at hd
  intro u
  refine ⟨fderiv ℂ σ (bkpFaceProjection j x) u, ?_⟩
  exact congrArg (fun L : (Fin 7 → ℂ) →L[ℂ] (Fin 7 → ℂ) ↦ L u) hd

/-- All sixteen rational ambient charts at the BKP witness, including every face submersion.
The sources are the full coordinate torus. The targets require nonzero central and
first-edge coordinates and nonzero reconstructed coordinates. -/
@[no_expose] def bkpStarChartsAtStar : BKPStarCharts aStar where
  source _ := torus
  target := chartTarget
  inverse := chartInverse
  source_open _ := torus_open
  target_open := chartTarget_open
  base_source _ := aStar_mem_bkpMainChart.2
  base_solution := aStar_mem_bkpMainChart
  forward_analytic v x _ := (projection_analytic v x).prod (constraints_analytic v x)
  inverse_analytic v y hy := chart_analytic v y hy.1 hy.2.1
  forward_maps := chart_forward
  inverse_maps _ _ hy := hy.2.2
  left_inverse := chart_left
  right_inverse v y hy := Prod.ext (chart_projection v y) (chart_constraints v y hy.1 hy.2.1)
  solution_iff := chart_solution_iff
  face_submersion := chart_face_submersion

/-- Every seven-coordinate face projection admits a centered holomorphic local section
in the star parameters at vertex zero. The section is obtained by rational completion
at the face antipode of the omitted vertex. -/
theorem exists_holomorphic_face_section (j : BKPThreeFace × Fin 8) :
    ∃ σ : (Fin 7 → ℂ) → (Fin 11 → ℂ),
      AnalyticAt ℂ σ (bkpFaceProjection j aStar) ∧
      σ (bkpFaceProjection j aStar) = bkpStarProjection 0 aStar ∧
      (fun y ↦ bkpFaceProjection j (bkpStarChartsAtStar.param 0 (σ y)))
        =ᶠ[𝓝 (bkpFaceProjection j aStar)] id := by
  exact ⟨parameterFaceSection 0 j aStar,
    parameterFaceSection_analytic 0 j aStar_mem_bkpMainChart,
    parameterFaceSection_base 0 j aStar_mem_bkpMainChart,
    parameterFaceSection_right 0 j aStar_mem_bkpMainChart⟩

/-- Convert the weight-ordered star slots to increasing-mask slots. -/
def starSlotEquiv : Fin 11 ≃ Fin 11 where
  toFun := ![0, 1, 2, 4, 7, 3, 5, 8, 6, 9, 10]
  invFun := ![0, 1, 2, 5, 3, 6, 8, 4, 7, 9, 10]
  left_inv := by decide
  right_inv := by decide

/-- The slot equivalence preserves the actual vertex masks. -/
theorem starSlotEquiv_vertices (i : Fin 11) :
    ConjH.MaskCharts.starMask (starSlotEquiv i) = bkpStarVertex i := by
  exact (show ∀ k : Fin 11,
    ConjH.MaskCharts.starMask (starSlotEquiv k) = bkpStarVertex k by decide +kernel) i

/-- The two existing Pfaffian completions differ only in their free-slot ordering. -/
theorem bkpStarChart_eq_completion (z : Fin 11 → ℂ) :
    bkpStarChart z =
      ConjH.MaskCharts.completion (fun i ↦ z (starSlotEquiv.symm i)) (z 0)⁻¹ := by
  funext w
  fin_cases w <;> simp [bkpStarChart, ConjH.MaskCharts.completion, starSlotEquiv, div_eq_mul_inv]

/-- The solution chart at vertex zero is exactly the original Pfaffian parametrization,
as a total function, including outside the open chart domain. -/
theorem bkpStarChartsAtStar_param_zero (z : Fin 11 → ℂ) :
    bkpStarChartsAtStar.param 0 z = bkpStarChart z := by
  change reflect 0 (inverseZero (z, pivotScale 0 0)) = bkpStarChart z
  have ht : pivotScale 0 0 = 0 := by funext j; simp [pivotScale]
  rw [ht, inverseZero_zero]
  funext w
  simp only [reflect, shift_zero]

/-- Exact, unconditional reindexing of the analytic zero-star chart into the
mask-ordered completion, with the supplied inverse equal to the central inverse. -/
theorem bkpStarChartsAtStar_param_zero_eq_completion (z : Fin 11 → ℂ) :
    bkpStarChartsAtStar.param 0 z =
      ConjH.MaskCharts.completion (fun i ↦ z (starSlotEquiv.symm i)) (z 0)⁻¹ :=
  (bkpStarChartsAtStar_param_zero z).trans (bkpStarChart_eq_completion z)

end

end IntegrableSystems.Variational.VBKP.Analytic
