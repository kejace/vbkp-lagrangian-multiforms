module

public import IntegrableSystems.Variational.VBKP.FormalSeparation
public import IntegrableSystems.Variational.VBKP.StencilExactness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The conditional holomorphic boundary of the V-BKP formal theory

This module specifies two inputs; it does not construct them on the BKP main chart.

* `HolomorphicStarCharts` asks for biholomorphic ambient coordinates `(star, constraints)`,
  with the solution set precisely `constraints = 0`, and surjective derivatives of every
  seven-coordinate face projection. `BKPStarCharts` specializes this to the actual torus
  graph in `ℂ^16`, all sixteen stars, and five actual BKP constraints per star. This is the
  holomorphic IFT input of §2 and the chart input of the separation arguments in §4 and §6.
* `FormalToHolomorphicExactness.realize` asks for a holomorphic two-face primitive with
  prescribed *boundary* Taylor tensors, provided those tensors are analytic on-shell data.
  It does not assert convergence of an arbitrarily chosen formal primitive. This is the
  remaining analytic input of §7 Step 5: the coupled third-ambient-derivative left inverse,
  complete first-order holomorphic system, radial ODE convergence, descent through face
  submersions, and convergent ambient stencil contraction must establish this field.

`analytic_germ_eq_of_taylor_eq` proves Taylor determination using Mathlib power series;
it is not an additional unproved input. `local_holomorphic_exactness` combines realization,
Taylor determination and the existing `d_top_d_h` identity. Its BKP specialization also
uses the chart interface. Thus the analytic conclusion of `thm:conjh` is conditional on
these inputs AND an explicit all-order formal boundary identity. No rank computation,
Zariski-open uniformity, or formal Conjecture H theorem is claimed here.

The formal boundary map is an explicit parameter: its intended implementation substitutes
the centered formal star chart into the formal cubical boundary and converts coefficients
to the unnormalized derivative tensors `ftaylorSeries`. Proving that implementation and
the all-order identity belongs to Tier 1. `FormalTaylorDivision`, `UniversalSymbolLemma`
and `StencilExactnessSeries` are parallel developments, mentioned here but not imported.

For `prop:exact-seq` and `prop:squares`, the ambient chart fields identify the local
transverse coordinates needed to interpret `CohomologicalExactSequence` and
`ConstraintSquareHessian`; holomorphic division and the geometric interpretation still
need proofs. `FormalSeparation` supplies formal support separation, while
`ConjectureHLinearity`, `TripleTestObstruction`, `PlanarEL3DSeparation`,
`PlanarEL3DDivergence`, `KP4CubeSeparation`, `KPCurlGluing` and `EdgeQuadricGluingCert`
supply their stated algebraic inputs. This module does not upgrade their conditional
inputs to analytic corner equations, analytic planar divergence, KP uniqueness, or the
O2 census. In particular the KP chart has fourteen active vertices and is not `BKPStarCharts`.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace AnalyticBridge

open Filter Set
open scoped Topology

noncomputable section

section Charts

variable {E S N F ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup N] [NormedSpace ℂ N]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Local ambient holomorphic coordinates for every specified star, together with face
submersions. Sources and targets are open neighborhoods of the actual base point; inverse
identities and the zero-fiber equality prevent empty or merely formal charts. -/
structure HolomorphicStarCharts (V : Set E) (a : E) (star : ι → E → S)
    (constraints : ι → E → N) (face : κ → E → F) where
  source : ι → Set E
  target : ι → Set (S × N)
  inverse : ι → S × N → E
  source_open : ∀ i, IsOpen (source i)
  target_open : ∀ i, IsOpen (target i)
  base_source : ∀ i, a ∈ source i
  base_solution : a ∈ V
  forward_analytic : ∀ i,
    AnalyticOnNhd ℂ (fun x ↦ (star i x, constraints i x)) (source i)
  inverse_analytic : ∀ i, AnalyticOnNhd ℂ (inverse i) (target i)
  forward_maps : ∀ i x, x ∈ source i → (star i x, constraints i x) ∈ target i
  inverse_maps : ∀ i y, y ∈ target i → inverse i y ∈ source i
  left_inverse : ∀ i x, x ∈ source i → inverse i (star i x, constraints i x) = x
  right_inverse : ∀ i y, y ∈ target i →
    (star i (inverse i y), constraints i (inverse i y)) = y
  solution_iff : ∀ i x, x ∈ source i → (x ∈ V ↔ constraints i x = 0)
  face_submersion : ∀ i j z, (z, 0) ∈ target i →
    Function.Surjective (fderiv ℂ (fun w ↦ face j (inverse i (w, 0))) z)

variable {V : Set E} {a : E} {star : ι → E → S}
  {constraints : ι → E → N} {face : κ → E → F}

namespace HolomorphicStarCharts

/-- The solution parametrization is the inverse ambient chart restricted to its zero fiber. -/
def param (h : HolomorphicStarCharts V a star constraints face)
    (i : ι) (z : S) : E := h.inverse i (z, 0)

/-- At the base point the selected constraints vanish, by the zero-fiber identification. -/
theorem constraints_base
    (h : HolomorphicStarCharts V a star constraints face) (i : ι) :
    constraints i a = 0 := (h.solution_iff i a (h.base_source i)).mp h.base_solution

/-- Each solution parametrization is centered at the original ambient base point. -/
theorem param_base
    (h : HolomorphicStarCharts V a star constraints face) (i : ι) :
    h.param i (star i a) = a := by
  simpa only [param, h.constraints_base i] using h.left_inverse i a (h.base_source i)

/-- The zero fiber of the open target contains the star coordinates of the base point. -/
theorem base_target
    (h : HolomorphicStarCharts V a star constraints face) (i : ι) :
    (star i a, 0) ∈ h.target i := by
  simpa only [h.constraints_base i] using h.forward_maps i a (h.base_source i)

/-- A chart inverse on its zero fiber is analytic at every point of that fiber. -/
theorem param_analyticAt
    (h : HolomorphicStarCharts V a star constraints face) (i : ι) {z : S}
    (hz : (z, 0) ∈ h.target i) : AnalyticAt ℂ (h.param i) z :=
  (h.inverse_analytic i _ hz).comp (f := fun w : S ↦ (w, (0 : N)))
    (analyticAt_id.prod analyticAt_const)

/-- Every point parametrized inside the target zero fiber lies in the specified solution set. -/
theorem param_mem
    (h : HolomorphicStarCharts V a star constraints face) (i : ι) {z : S}
    (hz : (z, 0) ∈ h.target i) : h.param i z ∈ V := by
  apply (h.solution_iff i _ (h.inverse_maps i _ hz)).mpr
  exact congrArg Prod.snd (h.right_inverse i _ hz)

/-- The chart hypothesis gives an actual nonempty open parameter neighborhood: the
parametrization is analytic, takes values in `V`, and every specified face map is a
submersion there. This conclusion includes the neighborhood and all its base-point data. -/
theorem local_chart
    (h : HolomorphicStarCharts V a star constraints face) (i : ι) :
    ∃ U : Set S, IsOpen U ∧ star i a ∈ U ∧ AnalyticOnNhd ℂ (h.param i) U ∧
      MapsTo (h.param i) U V ∧ ∀ j z, z ∈ U →
        Function.Surjective (fderiv ℂ (fun w ↦ face j (h.param i w)) z) := by
  refine ⟨{z | (z, 0) ∈ h.target i}, ?_, h.base_target i,
    fun _ hz ↦ h.param_analyticAt i hz, fun _ hz ↦ h.param_mem i hz,
    fun j z hz ↦ h.face_submersion i j z hz⟩
  exact (h.target_open i).preimage (continuous_id.prodMk continuous_const)

end HolomorphicStarCharts

/-- The chart interface has a nonempty flat-model instance: `V = {t = 0}` in `S × N`,
with every star equal to the first projection and every face projection the identity on `S`.
This is a consistency check, not a BKP instance. -/
def flatStarCharts (s : S) :
    HolomorphicStarCharts {x : S × N | x.2 = 0} (s, 0)
      (fun _ : ι ↦ Prod.fst) (fun _ ↦ Prod.snd) (fun _ : κ ↦ Prod.fst) where
  source _ := univ
  target _ := univ
  inverse _ := id
  source_open _ := isOpen_univ
  target_open _ := isOpen_univ
  base_source _ := mem_univ _
  base_solution := rfl
  forward_analytic _ := analyticOnNhd_id
  inverse_analytic _ := analyticOnNhd_id
  forward_maps _ _ _ := mem_univ _
  inverse_maps _ _ _ := mem_univ _
  left_inverse _ _ _ := rfl
  right_inverse _ _ _ := rfl
  solution_iff _ _ _ := Iff.rfl
  face_submersion _ _ _ _ := by simpa using (Function.surjective_id : Function.Surjective
    (ContinuousLinearMap.id ℂ S))

end Charts

/-- A nonempty complex flat model satisfies the interface with sixteen stars and sixty-four
face labels. The labels repeat projections in this toy example; no BKP geometry is asserted. -/
theorem holomorphicStarCharts_sanity :
    Nonempty (HolomorphicStarCharts {x : ℂ × ℂ | x.2 = 0} (0, 0)
      (fun _ : Fin 16 ↦ Prod.fst) (fun _ ↦ Prod.snd)
      (fun _ : Fin 64 ↦ Prod.fst)) :=
  ⟨flatStarCharts 0⟩

/-- The sixteen complex vertex variables, in the bitmask convention of the BKP spine. -/
abbrev BKPAmbient := Fin 16 → ℂ

/-- The actual torus part of the Pfaffian main graph, without imposing smoothness by definition. -/
def bkpMainChart : Set BKPAmbient :=
  {x | (∃ z : Fin 11 → ℂ, z 0 ≠ 0 ∧ bkpStarChart z = x) ∧ ∀ v, x v ≠ 0}

/-- The main graph satisfies every BKP face equation by the existing algebraic chart theorem. -/
theorem bkpMainChart_solution {a : BKPAmbient} (ha : a ∈ bkpMainChart) : BKP4Solution a := by
  obtain ⟨⟨z, hz, rfl⟩, _⟩ := ha
  exact bkpStarChart_satisfies_all_faces z hz

/-- Translate the eleven radius-two star masks by bitwise exclusive-or with the center.
The remainder only supplies the `Fin 16` bound; both operands already have four bits. -/
def starMask (v : Fin 16) (i : Fin 11) : Fin 16 :=
  ⟨(v.val ^^^ (bkpStarVertex i).val) % 16, Nat.mod_lt _ (by decide)⟩

/-- All sixteen radius-two coordinate projections, in the existing eleven-slot order. -/
def bkpStarProjection (v : Fin 16) (x : BKPAmbient) : Fin 11 → ℂ :=
  fun i ↦ x (starMask v i)

/-- Four incident faces and one opposite face supply the five transverse constraints. -/
def bkpPivotFace (v : Fin 16) (j : Fin 5) : BKPThreeFace :=
  if h : j.val < 4 then (⟨j.val, h⟩, v.val.testBit j.val)
  else (0, !(v.val.testBit 0))

/-- The five selected constraints are actual BKP residuals, rather than abstract coordinates. -/
def bkpTransverseConstraints (v : Fin 16) (x : BKPAmbient) : Fin 5 → ℂ :=
  fun j ↦ Q_BKP (x ∘ sm (bkpPivotFace v j))

/-- Every face and every omitted local vertex gives its seven remaining ambient coordinates. -/
def bkpFaceProjection (j : BKPThreeFace × Fin 8) (x : BKPAmbient) : Fin 7 → ℂ :=
  fun i ↦ x (sm j.1 (j.2.succAbove i))

/-- The precise BKP holomorphic IFT obligation: all sixteen ambient charts on the main graph
and submersions for all sixty-four seven-coordinate face projections. -/
abbrev BKPStarCharts (a : BKPAmbient) :=
  HolomorphicStarCharts bkpMainChart a bkpStarProjection bkpTransverseConstraints
    bkpFaceProjection

section Taylor

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Analytic scalar germs with equal unnormalized Taylor tensors agree on a neighborhood.
Both analyticity assumptions are essential: no assertion about smooth flat functions is made. -/
theorem analytic_germ_eq_of_taylor_eq {f g : Z → ℂ} {z : Z}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (ht : ftaylorSeries ℂ f z = ftaylorSeries ℂ g z) : f =ᶠ[𝓝 z] g := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨q, s, hq⟩ := hg
  filter_upwards [hp.eventually_hasSum_sub, hq.eventually_hasSum_sub] with w hwf hwg
  apply hwf.unique
  convert hwg using 1
  funext n
  apply nsmul_right_injective (Nat.factorial_ne_zero n)
  change n.factorial • p n (fun _ ↦ w - z) = n.factorial • q n (fun _ ↦ w - z)
  rw [hp.factorial_smul, hq.factorial_smul]
  exact congrArg (fun t : FormalMultilinearSeries ℂ Z ℂ ↦ t n (fun _ ↦ w - z)) ht

/-- Equality of Taylor tensors of analytic germs is equivalent to equality of germs.
The reverse implication uses Mathlib locality of iterated Fréchet derivatives. -/
theorem analytic_germ_eq_iff_taylor_eq {f g : Z → ℂ} {z : Z}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    f =ᶠ[𝓝 z] g ↔ ftaylorSeries ℂ f z = ftaylorSeries ℂ g z :=
  ⟨fun h ↦ (h.ftaylorSeries ℂ).eq_of_nhds, analytic_germ_eq_of_taylor_eq hf hg⟩

end Taylor

open scoped Classical in
/-- Formal two-face cochains use the genuine four-vertex coefficient support from Tier 1.
All components live in the common sixteen-variable formal ring. -/
def FormalTwoCochain :=
  {p : TwoFace → MvPowerSeries CubeVertex ℂ //
    ∀ q, FormalSupported (Finset.univ.filter fun v ↦ v ∈ twoFaceVertices q) (p q)}

/-- Every tuple of constants is a supported formal two-cochain, giving explicit inhabitants
of the formal input type without any convergence assumption. -/
def constantFormalTwoCochain (c : TwoFace → ℂ) : FormalTwoCochain := by
  classical
  refine ⟨fun q ↦ MvPowerSeries.C (c q), fun q d hd ↦ ?_⟩
  by_cases hd0 : d = 0
  · simp [hd0]
  · exact (hd (MvPowerSeries.coeff_C_of_ne_zero hd0 (c q))).elim

/-- The constant-coefficient toy model retains arbitrary complex two-face constants. -/
theorem constantFormalTwoCochain_coeff (c : TwoFace → ℂ) (q : TwoFace) :
    MvPowerSeries.constantCoeff ((constantFormalTwoCochain c).val q) = c q := by
  simp [constantFormalTwoCochain]

/-- Ambient functions in the Boolean-vertex convention of the existing stencil differential. -/
abbrev CubeField := CubeVertex → ℂ

section Exactness

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The sole convergence obligation for a specified formal boundary map.
For a supported formal primitive with analytic on-shell boundary data, produce an analytic
two-face cochain with the same boundary Taylor tensors. The output may have different
primitive Taylor coefficients: only the boundary is prescribed. No closure classification
or identification of the supplied formal boundary map is included in this hypothesis. -/
structure FormalToHolomorphicExactness (a : CubeField) (X : Z → CubeField) (z : Z)
    (boundary : FormalTwoCochain → ThreeFace → FormalMultilinearSeries ℂ Z ℂ) : Prop where
  realize : ∀ (p : FormalTwoCochain) (g : ThreeFace → Z → ℂ),
    (∀ f, AnalyticAt ℂ (g f) z) →
    (∀ f, ftaylorSeries ℂ (g f) z = boundary p f) →
    ∃ m : TwoFace → CubeField → ℂ, IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) a) ∧
      (∀ f, ftaylorSeries ℂ (fun w ↦ d_h m f (X w)) z = boundary p f)

/-- Finite cubical differentiation preserves analyticity of a two-cochain at one point.
The formula is exactly `StencilExactness.d_h`; locality is handled separately by `d_h_local`. -/
theorem analyticAt_d_h (m : TwoFace → CubeField → ℂ) (a : CubeField)
    (hm : ∀ q, AnalyticAt ℂ (m q) a) (f : ThreeFace) : AnalyticAt ℂ (d_h m f) a := by
  apply AnalyticAt.const_smul
  apply Finset.analyticAt_sum
  intro g _
  unfold pairExtension
  split_ifs
  · exact hm _
  · exact (hm _).neg
  · exact analyticAt_const

/-- Given a centered analytic parametrization, the convergence interface and an explicit
all-order formal identity for `ell - b`, obtain a holomorphic two-face primitive modulo
those face constants. The boundary is face-local and its ambient alternating sum is zero.
This conditional theorem does not infer the formal identity from on-shell closure. -/
theorem local_holomorphic_exactness (a : CubeField) (X : Z → CubeField) (z : Z)
    (hX : AnalyticAt ℂ X z) (hcenter : X z = a)
    (boundary : FormalTwoCochain → ThreeFace → FormalMultilinearSeries ℂ Z ℂ)
    (h : FormalToHolomorphicExactness a X z boundary)
    (ell : ThreeFace → Z → ℂ) (b : ThreeFace → ℂ) (p : FormalTwoCochain)
    (hell : ∀ f, AnalyticAt ℂ (ell f) z)
    (hformal : ∀ f, ftaylorSeries ℂ (fun w ↦ ell f w - b f) z = boundary p f) :
    ∃ m : TwoFace → CubeField → ℂ, IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) a) ∧ IsThreeCochain (d_h m) ∧ d_top (d_h m) = 0 ∧
      ∀ f, ell f =ᶠ[𝓝 z] (fun w ↦ b f + d_h m f (X w)) := by
  obtain ⟨m, hm, hma, hmt⟩ := h.realize p (fun f w ↦ ell f w - b f)
    (fun f ↦ (hell f).sub analyticAt_const) hformal
  refine ⟨m, hm, hma, d_h_local m hm, d_top_d_h m, fun f ↦ ?_⟩
  have han : AnalyticAt ℂ (fun w ↦ d_h m f (X w)) z :=
    (hcenter.symm ▸ analyticAt_d_h m a hma f).comp hX
  have he := analytic_germ_eq_of_taylor_eq ((hell f).sub analyticAt_const) han
    ((hformal f).trans (hmt f).symm)
  filter_upwards [he] with w hw
  exact (sub_eq_iff_eq_add.mp hw).trans (add_comm _ _)

omit [NormedSpace ℂ Z] in
/-- For a germ decomposition by the existing cubical boundary, closure at the base point
forces the signed sum of face constants to equal the closure constant. This uses only
`d_top_d_h`; the all-order closure identity is not needed for this normalization step. -/
theorem face_constants_sum (X : Z → CubeField) (z : Z)
    (ell : ThreeFace → Z → ℂ) (b : ThreeFace → ℂ) (m : TwoFace → CubeField → ℂ)
    (he : ∀ f, ell f =ᶠ[𝓝 z] (fun w ↦ b f + d_h m f (X w))) (C : ℂ)
    (hC : ∑ f, faceSign (K := ℂ) f * ell f z = C) :
    ∑ f, faceSign (K := ℂ) f * b f = C := by
  have hz := congrFun (d_top_d_h m) (X z)
  simp only [d_top, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz
  have hez (f : ThreeFace) := (he f).eq_of_nhds
  have hc : C = ∑ f, faceSign (K := ℂ) f * b f := by
    rw [← hC]
    simp_rw [hez, mul_add]
    rw [Finset.sum_add_distrib, hz, add_zero]
  exact hc.symm

/-- A convergence-interface sanity instance retaining all constant-coefficient primitive
data. It is satisfiable for every formal cochain, including cochains with nonzero constant
terms, by taking constant analytic two-face functions. It is not the BKP boundary map. -/
def constantBoundary (X : Z → CubeField) (z : Z) (p : FormalTwoCochain) (f : ThreeFace) :
    FormalMultilinearSeries ℂ Z ℂ :=
  ftaylorSeries ℂ (fun w ↦ d_h (fun q _ ↦ MvPowerSeries.constantCoeff (p.val q)) f (X w)) z

/-- The convergence hypothesis has an explicit constant-data model; its assumptions do
not force a contradiction or require an empty set of formal primitives. -/
theorem constantBoundary_exactness (a : CubeField) (X : Z → CubeField) (z : Z) :
    FormalToHolomorphicExactness a X z (constantBoundary X z) := by
  constructor
  intro p g _ _
  exact ⟨fun q _ ↦ MvPowerSeries.constantCoeff (p.val q),
    fun _ _ _ _ ↦ rfl, fun _ ↦ analyticAt_const, fun _ ↦ rfl⟩

end Exactness

/-- Reindex bitmask fields as Boolean-vertex fields; the finite equivalence is bijective. -/
def vertexEquiv : Fin 16 ≃ CubeVertex :=
  Equiv.ofBijective (fun v i ↦ v.val.testBit i.val) (by decide)

/-- Change only the vertex indexing, so the existing cubical differential applies. -/
def cubeField (x : BKPAmbient) : CubeField := fun v ↦ x (vertexEquiv.symm v)

namespace BKPStarCharts

/-- Reindexing a BKP solution parametrization preserves Mathlib analyticity. -/
theorem cube_param_analyticAt {a : BKPAmbient} (h : BKPStarCharts a)
    (v : Fin 16) :
    AnalyticAt ℂ (fun z ↦ cubeField (h.param v z)) (bkpStarProjection v a) := by
  have hp := h.param_analyticAt v (h.base_target v)
  exact AnalyticAt.pi fun w ↦ (analyticAt_pi_iff.mp hp) (vertexEquiv.symm w)

end BKPStarCharts

/-- On the actual BKP main chart, the chart and convergence hypotheses turn a supplied
all-order formal identity into local holomorphic exactness modulo the specified constants.
The conclusion is an equality of analytic germs in eleven star coordinates, with an ambient
holomorphic, two-face-local primitive. Closure at the base point fixes the signed sum of
constants; the formal identity and convergence are additional explicit hypotheses. -/
theorem bkp_local_holomorphic_exactness {a : BKPAmbient} (charts : BKPStarCharts a)
    (v : Fin 16)
    (boundary : FormalTwoCochain → ThreeFace →
      FormalMultilinearSeries ℂ (Fin 11 → ℂ) ℂ)
    (h : FormalToHolomorphicExactness (cubeField a)
      (fun z ↦ cubeField (charts.param v z)) (bkpStarProjection v a) boundary)
    (ell : ThreeFace → (Fin 11 → ℂ) → ℂ) (b : ThreeFace → ℂ) (p : FormalTwoCochain)
    (hell : ∀ f, AnalyticAt ℂ (ell f) (bkpStarProjection v a))
    (hformal : ∀ f, ftaylorSeries ℂ (fun z ↦ ell f z - b f)
      (bkpStarProjection v a) = boundary p f) (C : ℂ)
    (hC : ∑ f, faceSign (K := ℂ) f * ell f (bkpStarProjection v a) = C) :
    (∑ f, faceSign (K := ℂ) f * b f = C) ∧
      ∃ m : TwoFace → CubeField → ℂ, IsTwoCochain m ∧
      (∀ q, AnalyticAt ℂ (m q) (cubeField a)) ∧ IsThreeCochain (d_h m) ∧
      d_top (d_h m) = 0 ∧ ∀ f, ell f =ᶠ[𝓝 (bkpStarProjection v a)]
        (fun z ↦ b f + d_h m f (cubeField (charts.param v z))) := by
  obtain ⟨m, hm, hma, hml, hmc, he⟩ :=
    local_holomorphic_exactness (cubeField a) _ _ (charts.cube_param_analyticAt v)
    (congrArg cubeField (charts.param_base v)) boundary h ell b p hell hformal
  exact ⟨face_constants_sum _ _ ell b m he C hC, m, hm, hma, hml, hmc, he⟩

end

end AnalyticBridge
end IntegrableSystems.Variational.VBKP
