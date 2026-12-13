module

public import IntegrableSystems.Variational.VBKP.FormalEdgeQuadricCharts

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Diagonal gauge for the homogeneous edge family

The gauge multiplies vertex values by `r^(bit₁ + bit₂)`, where directions are
zero based. It identifies `E(1,r,0)` with `E(1,1,0)`, with an invertible face
factor. The original common torus point is the inverse gauge, not the constant
point one. Formal star coordinates are the scaled free deviations. All claims
in this module concern this explicit point, over a characteristic-zero field.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace FormalEdgeQuadricGauge

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (slot slotEmbedding vertex free)

noncomputable section

variable {K : Type*} [Field K]

/-- The two middle global directions, numbered from zero. -/
def weight (v : CubeVertex) : ℕ :=
  (if v 1 then 1 else 0) + (if v 2 then 1 else 0)

/-- Multiplicative vertex gauge. -/
def scale (r : K) (v : CubeVertex) : K := r ^ weight v

/-- The shared original-coordinate point whose gauged values are all one. -/
def point (r : K) (n : Fin 16) : K := (scale r (vertex n))⁻¹

/-- The outer-direction factors left in `AD-BC` on the eight faces. -/
def factor (r : K) : Fin 8 → K := ![r, r, 1, r ^ 2, 1, r ^ 2, r, r]

/-- Every diagonal entry is invertible when the parameter is nonzero. -/
theorem scale_ne (r : K) (hr : r ≠ 0) (v : CubeVertex) : scale r v ≠ 0 :=
  pow_ne_zero _ hr

/-- This is a sixteen-vertex torus point for every allowed parameter. -/
theorem point_torus (r : K) (hr : r ≠ 0) (n : Fin 16) : point r n ≠ 0 :=
  inv_ne_zero (scale_ne r hr _)

/-- The equation multiplier is invertible on every face. -/
theorem factor_ne (r : K) (hr : r ≠ 0) (f : Fin 8) : factor r f ≠ 0 := by
  fin_cases f <;> simp [factor, hr]

/-- Exact gauge identity for arbitrary tau values, before any formal completion.
The local middle direction is always global direction one or two. -/
theorem gauge_polynomial (r : K) (x : Fin 16 → K) (f : Fin 8) :
    FormalEdgeQuadric.polynomial 1 0
      (fun i ↦ scale r (vertex (faceVerts f i)) * x (faceVerts f i)) =
    factor r f * FormalEdgeQuadric.polynomial r 0 (fun i ↦ x (faceVerts f i)) := by
  fin_cases f <;>
    norm_num [FormalEdgeQuadric.polynomial, scale, weight, factor, faceVerts,
      FormalBKPCharts.vertex, Nat.testBit_eq_decide_div_mod_eq] <;> ring

/-- The same finite identity in an arbitrary commutative coefficient ring. -/
private theorem gauge_polynomial_ring {R : Type*} [CommRing R]
    (r : R) (x : Fin 8 → R) (f : Fin 8) :
    FormalEdgeQuadric.polynomial 1 0
      (fun i ↦ r ^ weight (vertex (faceVerts f i)) * x i) =
    (![r, r, 1, r ^ 2, 1, r ^ 2, r, r] f) *
      FormalEdgeQuadric.polynomial r 0 x := by
  fin_cases f <;>
    norm_num [FormalEdgeQuadric.polynomial, weight, faceVerts,
      FormalBKPCharts.vertex, Nat.testBit_eq_decide_div_mod_eq] <;> ring

/-- Substitution from gauged deviations to original deviations. -/
def gauge (r : K) : Ambient K →ₐ[K] Ambient K := rescaleAlgHom (scale r)

/-- Inverse substitution; chart coordinates remain the scaled free deviations. -/
def ungauge (r : K) : Ambient K →ₐ[K] Ambient K :=
  rescaleAlgHom (fun v ↦ (scale r v)⁻¹)

/-- The inverse substitution undoes the gauge on arbitrary formal series. -/
theorem ungauge_gauge (r : K) (hr : r ≠ 0) (R : Ambient K) :
    ungauge r (gauge r R) = R := by
  simp only [gauge, ungauge, rescaleAlgHom_apply, rescale_rescale]
  have h : scale r * (fun v ↦ (scale r v)⁻¹) = 1 := by
    funext v
    exact mul_inv_cancel₀ (scale_ne r hr v)
  rw [h, rescale_one, RingHom.id_apply]

/-- The gauge also undoes its inverse. -/
theorem gauge_ungauge (r : K) (hr : r ≠ 0) (R : Ambient K) :
    gauge r (ungauge r R) = R := by
  simp only [gauge, ungauge, rescaleAlgHom_apply, rescale_rescale]
  have h : (fun v ↦ (scale r v)⁻¹) * scale r = 1 := by
    funext v
    exact inv_mul_cancel₀ (scale_ne r hr v)
  rw [h, rescale_one, RingHom.id_apply]

/-- Scaling changes coefficients, and never enlarges their vertex support. -/
theorem gauge_supported (r : K) (s : Set CubeVertex) (R : Ambient K)
    (hR : StencilExactnessSeries.Supported s R) :
    StencilExactnessSeries.Supported s (gauge r R) := by
  intro d hd
  apply hR d
  intro hz
  exact hd (by simp [gauge, rescaleAlgHom_apply, coeff_rescale, hz])

/-- The diagonal formal chain rule, for arbitrary ambient densities. -/
theorem gauge_derivative (r : K) (R : Ambient K) (v : CubeVertex) :
    pderiv v (gauge r R) = scale r v • gauge r (pderiv v R) := by
  simp only [gauge, rescaleAlgHom_apply]
  rw [rescale_eq_subst, FormalBKPCharts.substitution_chain_rule _ (by intro j; simp)]
  rw [Finset.sum_eq_single v]
  · simp only [Pi.smul_apply', Derivation.map_smul, pderiv_X_self]
    rw [← rescale_eq_subst]
    simp [smul_eq_C_mul, mul_comm]
  · intro j _ hj
    simp [Pi.smul_apply', pderiv_X_of_ne hj]
  · simp

/-- The faithful face embedding, expressed in original ambient deviations. -/
def embed (r : K) (f : Fin 8) : FormalCell.Series K →ₐ[K] Ambient K :=
  (gauge r).comp (FormalEdgeQuadricCharts.embed false f)

/-- The normalized-variable slopes after diagonal gauge. -/
def slope (r : K) (f i : Fin 8) : K :=
  FormalEdgeQuadricCharts.slope false i * scale r (slot f i)

variable [CharZero K]

/-- All normalization slopes are nonzero. -/
theorem slope_ne (r : K) (hr : r ≠ 0) (f i : Fin 8) : slope r f i ≠ 0 :=
  mul_ne_zero (FormalEdgeQuadricCharts.slope_ne false i) (scale_ne r hr _)

/-- An embedded variable is its explicit scaled original deviation. -/
theorem embed_X (r : K) (f i : Fin 8) :
    embed r f (X i) = C (slope r f i) * X (slot f i) := by
  simp only [embed, AlgHom.comp_apply, FormalEdgeQuadricCharts.embed_X, map_mul]
  have hC (a : K) : gauge r (C a) = C a := (gauge r).commutes a
  rw [hC]
  simp [gauge, rescaleAlgHom_apply, rescale_eq_subst, subst_X
    (HasSubst.smul_X (scale r)), smul_eq_C_mul, slope, map_mul, mul_assoc]

/-- The transported embedding loses no formal information. -/
theorem embed_injective (r : K) (hr : r ≠ 0) (f : Fin 8) :
    Function.Injective (embed (K := K) r f) := by
  intro R S h
  apply (FormalEdgeQuadricCharts.coordinates (K := K) false).injective f
  have hh := congrArg (ungauge r) h
  simpa only [embed, AlgHom.comp_apply, ungauge_gauge r hr,
    FormalEdgeQuadricCharts.coordinates] using hh

/-- The actual original-coordinate face polynomial, centred at `point r`. -/
def originalEquation (r : K) (f : Fin 8) : FormalCell.Series K :=
  FormalEdgeQuadric.polynomial (C r) 0
    (fun i ↦ C (point r (faceVerts f i)) + X i)

/-- Its ambient realization in the sixteen original deviations. -/
def ambientEquation (r : K) (f : Fin 8) : Ambient K :=
  FormalEdgeQuadric.polynomial (C r) 0
    (fun i ↦ C (point r (faceVerts f i)) + X (slot f i))

/-- Embedding the fixed normalized quadric gives the original equation times a unit. -/
theorem embed_equation (r : K) (hr : r ≠ 0) (f : Fin 8) :
    embed r f (FormalEdgeQuadricCharts.equation false) =
      C (factor r f) * ambientEquation r f := by
  change gauge r (FormalEdgeQuadricCharts.embed false f
    (FormalEdgeQuadricCharts.equation false)) = _
  rw [FormalEdgeQuadricCharts.embed_equation]
  have hX (v : CubeVertex) : gauge r (X v) = C (scale r v) * X v := by
    simp [gauge, rescaleAlgHom_apply, rescale_eq_subst,
      subst_X (HasSubst.smul_X (scale r)), smul_eq_C_mul]
  simp only [FormalEdgeQuadric.polynomial, map_sub, map_mul, map_add, map_one,
    map_zero, hX, FormalEdgeQuadricCharts.parameter, FormalEdgeQuadricCharts.offset,
    Bool.false_eq_true, ite_false, map_one, map_zero, one_mul, add_zero]
  have he (i : Fin 8) : 1 + C (scale r (slot f i)) * X (slot f i) =
      C (scale r (slot f i)) *
        (C (point r (faceVerts f i)) + X (slot f i)) := by
    rw [mul_add, ← map_mul]
    have hs : slot f i = vertex (faceVerts f i) := FormalEdgeQuadricCharts.slots_eq f i
    rw [point, ← hs, mul_inv_cancel₀ (scale_ne r hr _), map_one]
  simp_rw [he]
  have hh := gauge_polynomial_ring (R := Ambient K) (C r)
    (fun i ↦ C (point r (faceVerts f i)) + X (slot f i)) f
  have hf : C (factor r f) =
      (![C r, C r, 1, C r ^ 2, 1, C r ^ 2, C r, C r] f : Ambient K) := by
    fin_cases f <;> simp [factor]
  have hs (i : Fin 8) : vertex (faceVerts f i) = slot f i :=
    (FormalEdgeQuadricCharts.slots_eq f i).symm
  simp only [hs] at hh
  simpa only [FormalEdgeQuadric.polynomial, scale, map_pow,
    ambientEquation, hf, one_mul, add_zero] using hh

/-- Explicit original-coordinate star pullbacks, parametrized by scaled deviations. -/
def pull (r : K) (v : CubeVertex) : Ambient K →ₐ[K] FormalCorner.Star K :=
  (FormalEdgeQuadricCharts.pull false v).comp (ungauge r)

/-- Pullback transport holds for every ambient series. -/
theorem pull_gauge (r : K) (hr : r ≠ 0) (v : CubeVertex) (R : Ambient K) :
    pull r v (gauge r R) = FormalEdgeQuadricCharts.pull false v R := by
  simp only [pull, AlgHom.comp_apply, ungauge_gauge r hr]

/-- Charts fix arbitrary series in the scaled eleven free deviations. -/
theorem free_identity (r : K) (hr : r ≠ 0) (v : CubeVertex)
    (R : FormalCorner.Star K) :
    pull r v (gauge r (rename (free v) R)) = R := by
  rw [pull_gauge r hr, FormalEdgeQuadricCharts.free_identity]

/-- Every transported star chart solves every actual original face equation. -/
theorem pull_solution (r : K) (hr : r ≠ 0) (v : CubeVertex) (f : Fin 8) :
    pull r v (ambientEquation r f) = 0 := by
  have h := FormalEdgeQuadricCharts.pull_solution (K := K) false v f
  rw [← pull_gauge r hr v, ← AlgHom.comp_apply (gauge r)
    (FormalEdgeQuadricCharts.embed false f), ← embed, embed_equation r hr] at h
  have hC : pull r v (C (factor r f)) = C (factor r f) := (pull r v).commutes _
  rw [map_mul, hC] at h
  exact (mul_eq_zero.mp h).resolve_left (by
    intro hz
    exact factor_ne r hr f (by simpa using congrArg constantCoeff hz))

/-- The actual action in original ambient deviations. -/
def action (r : K) (L : Fin 8 → FormalCell.Series K) : Ambient K :=
  gauge r (FormalEdgeQuadric.action (FormalEdgeQuadricCharts.coordinates false) L)

/-- The sixteen corner equations, using original-coordinate derivatives. -/
def CornerEquations (r : K) (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v, pull r v (pderiv v (action r L)) = 0

/-- Corner derivatives acquire exactly the nonzero vertex gauge factor. -/
theorem corner_transport (r : K) (hr : r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) :
    pull r v (pderiv v (action r L)) = scale r v •
      FormalEdgeQuadricCharts.pull false v
        (pderiv v (FormalEdgeQuadric.action (FormalEdgeQuadricCharts.coordinates false) L)) := by
  rw [action, gauge_derivative, map_smul, pull_gauge r hr]

/-- Original-coordinate corner equations are equivalent to the concrete unit case. -/
theorem corners_iff (r : K) (hr : r ≠ 0) (L : Fin 8 → FormalCell.Series K) :
    CornerEquations r L ↔ FormalEdgeQuadric.CornerEquations
      (FormalEdgeQuadricCharts.coordinates false) (FormalEdgeQuadricCharts.data false)
      (FormalEdgeQuadricCharts.charts false) L := by
  simp only [CornerEquations, corner_transport r hr, FormalEdgeQuadric.CornerEquations]
  constructor
  · intro h v
    exact (smul_eq_zero.mp (h v)).resolve_left (scale_ne r hr v)
  · intro h v
    have hv := h v
    change FormalEdgeQuadricCharts.pull false v _ = 0 at hv
    rw [hv, smul_zero]

omit [CharZero K] in
/-- The gauge commutes with the horizontal differential on supported primitives. -/
theorem gauge_boundaryTwo (r : K) (m : TwoFace → Ambient K) (f : ThreeFace) :
    gauge r (StencilExactnessSeries.boundaryTwo (K := K) m f) =
      StencilExactnessSeries.boundaryTwo (K := K) (fun q ↦ gauge r (m q)) f :=
  StencilExactnessSeries.map_boundaryTwo (gauge r).toLinearMap m f

/-- Formal density decomposition at the explicit torus point for every nonzero `r`.
Only the actual sixteen corner equations are assumed. The primitive is one
common square-supported two-cochain; the remainder uses the original equation.
The local series `L` use normalized variables with slopes `slope r f i`. -/
theorem corner_no_go (r : K) (hr : r ≠ 0) (L : Fin 8 → FormalCell.Series K)
    (hc : CornerEquations r L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, embed r f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          ambientEquation r f ^ 2 * embed r f (g f) := by
  obtain ⟨m, c, g, hm, hg⟩ := formal_edge_quadric_corner_no_go_concrete false L
    ((corners_iff r hr L).mp hc)
  refine ⟨fun q ↦ gauge r (m q), c, fun f ↦ (factor r f ^ 2) • g f,
    fun q ↦ gauge_supported r _ _ (hm q), ?_⟩
  intro f
  have he := congrArg (gauge r) (hg f)
  have hC (a : K) : gauge r (C a) = C a := (gauge r).commutes a
  simp only [map_add, map_mul, map_pow, hC, gauge_boundaryTwo] at he
  change embed r f (L f) = _ at he
  rw [show gauge r (FormalEdgeQuadricCharts.embed false f
      (FormalEdgeQuadricCharts.equation false)) =
      embed r f (FormalEdgeQuadricCharts.equation false) from rfl,
    embed_equation r hr] at he
  rw [he, map_smul, smul_eq_C_mul]
  simp only [embed, AlgHom.comp_apply, map_pow]
  ring

omit [CharZero K] in
/-- Rescaling before and after a face inclusion gives the same substitution. -/
private theorem rescale_rename (a : CubeVertex → K) (f : Fin 8)
    (R : FormalCell.Series K) :
    rescale a (rename (slotEmbedding f) R) =
      rename (slotEmbedding f) (rescale (fun i ↦ a (slot f i)) R) := by
  rw [rescale_eq_subst, rename_eq_subst, subst_comp_subst_apply
    (HasSubst.X_comp (slotEmbedding f)) (HasSubst.smul_X a)]
  rw [rescale_eq_subst, rename_eq_subst, subst_comp_subst_apply
    (HasSubst.smul_X (fun i ↦ a (slot f i))) (HasSubst.X_comp (slotEmbedding f))]
  congr 1
  funext i
  change subst (a • (X : CubeVertex → Ambient K)) (X (slot f i) : Ambient K) =
    subst (X (R := K) ∘ slotEmbedding f) (a (slot f i) • (X i : FormalCell.Series K))
  rw [subst_X (HasSubst.smul_X a),
    subst_smul (HasSubst.X_comp (slotEmbedding f)),
    subst_X (HasSubst.X_comp (slotEmbedding f))]
  rfl

omit [CharZero K] in
/-- Exact original-coordinate interpretation of arbitrary normalized densities. -/
theorem embed_eq_rename (r : K) (f : Fin 8) (R : FormalCell.Series K) :
    embed r f R = rename (slotEmbedding f) (rescale (slope r f) R) := by
  simp only [embed, gauge, FormalEdgeQuadricCharts.embed, AlgHom.comp_apply,
    rescaleAlgHom_apply, rescale_rename, rescale_rescale]
  rfl

/-- An arbitrary original-coordinate density written in normalized variables. -/
def normalize (r : K) (f : Fin 8) (R : FormalCell.Series K) : FormalCell.Series K :=
  rescale (fun i ↦ (slope r f i)⁻¹) R

/-- Normalization represents every original-coordinate formal density. -/
theorem embed_normalize (r : K) (hr : r ≠ 0) (f : Fin 8)
    (R : FormalCell.Series K) :
    embed r f (normalize r f R) = rename (slotEmbedding f) R := by
  rw [embed_eq_rename, normalize, rescale_rescale]
  have h : (fun i ↦ (slope r f i)⁻¹) * slope r f = 1 := by
    funext i
    exact inv_mul_cancel₀ (slope_ne r hr f i)
  rw [h, rescale_one, RingHom.id_apply]

omit [CharZero K] in
/-- The named ambient polynomial is precisely the local original equation. -/
theorem rename_originalEquation (r : K) (f : Fin 8) :
    rename (slotEmbedding f) (originalEquation r f) = ambientEquation r f := by
  simp [originalEquation, ambientEquation, FormalEdgeQuadric.polynomial,
    FormalBKPCharts.slotEmbedding_coe]

/-- The actual action of densities written directly in original deviations. -/
def originalAction (L : Fin 8 → FormalCell.Series K) : Ambient K :=
  ∑ f, (faceEps f : K) • rename (slotEmbedding f) (L f)

/-- Original action and normalized action agree exactly, including orientations. -/
theorem action_normalize (r : K) (hr : r ≠ 0) (L : Fin 8 → FormalCell.Series K) :
    action r (fun f ↦ normalize r f (L f)) = originalAction L := by
  rw [action, FormalEdgeQuadric.action_eq_sum]
  simp only [map_sum, map_smul, originalAction]
  apply sum_congr rfl
  intro f _
  rw [show gauge r (FormalEdgeQuadricCharts.coordinates false |>.embed f
      (normalize r f (L f))) = embed r f (normalize r f (L f)) from rfl,
    embed_normalize r hr]

/-- Corner stationarity stated without any normalized density coordinates. -/
def OriginalCornerEquations (r : K) (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v, pull r v (pderiv v (originalAction L)) = 0

/-- Density-level no-go in the original sixteen deviations at the explicit point.
The only density hypothesis is original corner stationarity. Both the primitive
and all eight equation-square multipliers are actual formal series. -/
theorem corner_no_go_original (r : K) (hr : r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) (hc : OriginalCornerEquations r L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, rename (slotEmbedding f) (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          ambientEquation r f ^ 2 * rename (slotEmbedding f) (g f) := by
  have hc' : CornerEquations r (fun f ↦ normalize r f (L f)) := by
    intro v
    rw [action_normalize r hr]
    exact hc v
  obtain ⟨m, c, g, hm, hg⟩ := corner_no_go r hr _ hc'
  refine ⟨m, c, fun f ↦ rescale (slope r f) (g f), hm, ?_⟩
  intro f
  simpa only [embed_normalize r hr, embed_eq_rename] using hg f

omit [CharZero K] in
/-- Rescaling fixes the formal origin. -/
private theorem rescale_constant {σ : Type*} (a : σ → K) (R : MvPowerSeries σ K) :
    constantCoeff (rescale a R) = constantCoeff R := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp only [Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply]

omit [CharZero K] in
/-- The diagonal chain rule on one eight-variable cell. -/
private theorem rescale_cell_derivative (a : Fin 8 → K)
    (R : FormalCell.Series K) (i : Fin 8) :
    pderiv i (rescale a R) = a i • rescale a (pderiv i R) := by
  rw [rescale_eq_subst, FormalBKPCharts.substitution_chain_rule _ (by intro j; simp)]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.smul_apply', Derivation.map_smul, pderiv_X_self]
    rw [← rescale_eq_subst]
    simp [smul_eq_C_mul, mul_comm]
  · intro j _ hj
    simp [Pi.smul_apply', pderiv_X_of_ne hj]
  · simp

/-- The complete local Taylor equation, including its invertible face factor. -/
theorem local_equation (r : K) (hr : r ≠ 0) (f : Fin 8) :
    rescale (slope r f) (FormalEdgeQuadricCharts.equation false) =
      C (factor r f) * originalEquation r f := by
  have h := embed_equation r hr f
  rw [embed_eq_rename, ← rename_originalEquation] at h
  have he : rename (slotEmbedding f) (C (factor r f) * originalEquation r f) =
      C (factor r f) * rename (slotEmbedding f) (originalEquation r f) := by simp
  rw [← he] at h
  have hh := congrArg (killCompl (slotEmbedding f)) h
  simpa only [killCompl_rename_app] using hh

/-- The explicit torus point solves all eight homogeneous edge equations. -/
theorem point_solution (r : K) (hr : r ≠ 0) (f : Fin 8) :
    FormalEdgeQuadric.polynomial r 0 (fun i ↦ point r (faceVerts f i)) = 0 := by
  have h := congrArg constantCoeff (local_equation r hr f)
  rw [rescale_constant, (FormalEdgeQuadricCharts.equation_normalized
    (K := K) false).constant] at h
  have he : constantCoeff (originalEquation r f) =
      FormalEdgeQuadric.polynomial r 0 (fun i ↦ point r (faceVerts f i)) := by
    simp [originalEquation, FormalEdgeQuadric.polynomial]
  rw [map_mul, constantCoeff_C, he] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (factor_ne r hr f)

/-- Actual partial derivatives of the original unnormalized equations. -/
def originalSlope (r : K) (f i : Fin 8) : K := slope r f i / factor r f

/-- Slopes are computed from the original-coordinate polynomial, not stipulated. -/
theorem original_slopes (r : K) (hr : r ≠ 0) (f i : Fin 8) :
    constantCoeff (pderiv i (originalEquation r f)) = originalSlope r f i := by
  have h := congrArg (fun R : FormalCell.Series K ↦ constantCoeff (pderiv i R))
    (local_equation r hr f)
  rw [rescale_cell_derivative, constantCoeff_smul, rescale_constant,
    (FormalEdgeQuadricCharts.equation_normalized (K := K) false).slope i,
    smul_eq_mul, mul_one] at h
  have he : constantCoeff (pderiv i (C (factor r f) * originalEquation r f)) =
      factor r f * constantCoeff (pderiv i (originalEquation r f)) := by
    simp [Derivation.leibniz, smul_eq_mul]
  rw [he] at h
  exact (eq_div_iff (factor_ne r hr f)).mpr (by simpa [mul_comm] using h.symm)

/-- Every one of the sixty-four original face partial derivatives is nonzero. -/
theorem original_slopes_ne (r : K) (hr : r ≠ 0) (f i : Fin 8) :
    constantCoeff (pderiv i (originalEquation r f)) ≠ 0 := by
  rw [original_slopes r hr]
  exact div_ne_zero (slope_ne r hr f i) (factor_ne r hr f)

/-- Pullback of an original deviation is the inverse-scaled concrete completion. -/
theorem pull_X (r : K) (v w : CubeVertex) :
    pull r v (X w) = C ((scale r w)⁻¹) *
      FormalEdgeQuadricCharts.chartVariables false v w := by
  have hX : ungauge r (X w) = C ((scale r w)⁻¹) * X w := by
    simp [ungauge, rescaleAlgHom_apply, rescale_eq_subst,
      subst_X (HasSubst.smul_X (fun v ↦ (scale r v)⁻¹)), smul_eq_C_mul]
  rw [pull, AlgHom.comp_apply, hX, map_mul, FormalEdgeQuadricCharts.pull_X]
  have hC : FormalEdgeQuadricCharts.pull false v (C ((scale r w)⁻¹)) =
      C ((scale r w)⁻¹) := (FormalEdgeQuadricCharts.pull false v).commutes _
  rw [hC]

/-- The charts are centred at the stated original torus point. -/
theorem chart_origin (r : K) (v : CubeVertex) (n : Fin 16) :
    constantCoeff (pull r v (C (point r n) + X (vertex n))) = point r n := by
  have hC : pull r v (C (point r n)) = C (point r n) := (pull r v).commutes _
  rw [map_add, hC, pull_X, map_add, map_mul, constantCoeff_C,
    FormalEdgeQuadricCharts.chartVariables_constant, mul_zero, add_zero]

end
end FormalEdgeQuadricGauge
end IntegrableSystems.Variational.VBKP
