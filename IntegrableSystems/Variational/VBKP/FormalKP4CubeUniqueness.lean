module

public import IntegrableSystems.Variational.VBKP.FormalOctahedronRigidity
public import IntegrableSystems.Variational.VBKP.StencilExactnessSeries
public import IntegrableSystems.Variational.VBKP.KP4CubeSeparation
public import IntegrableSystems.Variational.VBKP.KPCurlGluing
import all IntegrableSystems.Variational.VBKP.KPCurlGluing

/-!
# Four-cube gluing for supported formal KP log-gradient extensions

Headline: `formalKP_four_cube_uniqueness`.

The headline constructs triangle-supported derivative extensions from arbitrary
corner densities under the explicit, density-independent geometric interface
`SeparationCharts`. The formal exponential equation and LNQ closedness are
constructed internally. Analytic convergence is not asserted. Density-level
square recovery is relative to a specified formal LNQ primitive. The cell
obstruction, all higher degrees, intrinsic common scalar, and jointly-active
formal primitive are proved here or in the companion module.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace FormalKP

open Finset MvPowerSeries
open FormalOctahedron

variable {K : Type*} [Field K]

/-- The ambient cube ring, in centred log variables. -/
abbrev Ambient (K : Type*) := MvPowerSeries CubeVertex K

/-- The nine independent coordinates in a KP star chart. -/
abbrev Star (K : Type*) := MvPowerSeries (Fin 9) K

/-- Decode a vertex mask as its four Boolean cube coordinates. -/
def vertex (v : Fin 16) : CubeVertex :=
  fun i ↦ decide (v.val / 2 ^ i.val % 2 = 1)

/-- All sixteen masks enumerate the cube vertices without repetitions. -/
theorem vertex_bijective : Function.Bijective vertex := by
  decide +kernel

/-- The fixed equivalence between matrix and cubical vertex conventions. -/
def vertexEquiv : Fin 16 ≃ CubeVertex := Equiv.ofBijective vertex vertex_bijective

/-- Facet label `2l+s`, with exactly the orientation of the curl calculation. -/
def facet (f : Fin 8) : ThreeFace := FormalCorner.facet f

/-- Facet indexing equivalence, reused by the series stencil theorem. -/
def faceEquiv : Fin 8 ≃ ThreeFace := FormalCorner.faceEquiv

/-- Binary local slots embedded as the six active vertices of a facet. -/
def slot (f : Fin 8) (i : Fin 6) : Fin 16 :=
  kpFaceSlot f (orderedSlot i)

/-- Each face has six distinct active vertices. -/
theorem slot_geometry :
    (∀ f, Function.Injective (slot f)) ∧
    (∀ f i, slot f i ≠ 0 ∧ slot f i ≠ 15) ∧
    (∀ f i, vertex (slot f i) ∈ threeFaceVertices (facet f)) := by
  unfold slot orderedSlot kpFaceSlot vertex facet FormalCorner.facet threeFaceVertices
  decide +kernel

/-- The six active variables of a geometric facet. -/
def activeStencil (f : ThreeFace) : Set CubeVertex :=
  Set.range (fun i ↦ vertex (slot (faceEquiv.symm f) i))

/-- Only variables active on both incident six-point faces. -/
def jointlyActive (t : TwoFace) : Set CubeVertex :=
  activeStencil t.val.1 ∩ activeStencil t.val.2

/-- Active face variables lie on their geometric facet. -/
theorem activeStencil_subset (f : ThreeFace) : activeStencil f ⊆ threeFaceVertices f := by
  rintro _ ⟨i, rfl⟩
  have h := slot_geometry.2.2 (faceEquiv.symm f) i
  simpa only [show facet (faceEquiv.symm f) = f from faceEquiv.apply_symm_apply f] using h

/-- The explicit ambient linear LNQ block, padded at inactive vertices. -/
def referenceGlobal (f : Fin 8) (v : Fin 16) : Ambient K :=
  ∑ w, C (embeddedLnqGradMat f v w : K) * X (vertex w)

/-- Differentiating a linear reference block recovers its integer coefficient matrix. -/
theorem referenceGlobal_derivative (f : Fin 8) (v w : Fin 16) :
    pderiv (vertex w) (referenceGlobal (K := K) f v) =
      C (embeddedLnqGradMat f v w : K) := by
  classical
  simp [referenceGlobal, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
    vertex_bijective.injective.eq_iff]

/-- The signed reference corner vanishes as an entire formal series, including
its constant and higher coefficients. This uses the exact integer cancellation. -/
theorem referenceGlobal_corner (v : Fin 16) :
    ∑ f, (kpFaceEps f : K) • referenceGlobal (K := K) f v = 0 := by
  simp only [referenceGlobal, smul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro w _
  simp only [Algebra.smul_def, ← c_eq_algebraMap, ← mul_assoc, ← map_mul, ← sum_mul, ← map_sum,
    lnq_global_corner_sum_eq_zero_ring, map_zero, zero_mul]

/-- Nonzero homogeneous torus pair parameters on all eight faces. The formal
log equations, their normalization and Hessians, and LNQ reference closedness
are constructed from these parameters, rather than assumed as separate fields. -/
structure CellData (K : Type*) [Field K] where
  kappa : Fin 8 → Fin 3 → K
  nonzero : ∀ f i, kappa f i ≠ 0
  homogeneous : ∀ f, (kappa f 0)⁻¹ + (kappa f 1)⁻¹ + (kappa f 2)⁻¹ = 0

namespace CellData

/-- The actual normalized formal exponential KP equation on a face. -/
def equation (D : CellData K) (f : Fin 8) : Series K := logEquation (D.kappa f)

/-- The constructed equation has zero constant term and unit slopes. -/
theorem normalized [CharZero K] (D : CellData K) (f : Fin 8) :
    Normalized (D.equation f) := logEquation_normalized _ (D.nonzero f) (D.homogeneous f)

/-- Its actual log-coordinate Hessian has the specified pair blocks. -/
theorem hessian [CharZero K] (D : CellData K) (f : Fin 8) (i j : Fin 6) :
    constantCoeff (pderiv i (pderiv j (D.equation f))) = logHessian (D.kappa f) i j :=
  logEquation_hessian _ (D.nonzero f) i j

/-- The reference block is closed on the constructed formal equation. -/
theorem reference_closed [CharZero K] (D : CellData K) (f : Fin 8) :
    Closed (D.equation f) (reference (D.kappa f)) :=
  logEquation_reference_closed _ (D.nonzero f) (D.homogeneous f)

end CellData

/-- Formal coordinate embeddings. Local variables are `t_i=u_i/κ_pair(i)`.
The derivative and reference identities specify the normalization exactly.
The support requirement uses precisely the six active face variables. -/
structure Coordinates (D : CellData K) where
  embed : Fin 8 → Series K →ₐ[K] Ambient K
  six_series : ∀ f P, StencilExactnessSeries.Supported
    (activeStencil (facet f)) (embed f P)
  derivative : ∀ f P v, pderiv (vertex v) (embed f P) =
    ∑ i, if slot f i = v then
      (D.kappa f (pair i))⁻¹ • embed f (pderiv i P) else 0
  reference_identity : ∀ f v,
    (∑ i, if slot f i = v then
      (D.kappa f (pair i))⁻¹ • embed f (reference (D.kappa f) i) else 0) =
      referenceGlobal f v

variable (D : CellData K) (A : Coordinates D)

/-- Embed a local one-form, including the inverse diagonal factor on its
covector index. The inactive ambient components are zero. -/
def globalForm (q : Fin 8 → Fin 6 → Series K) (f : Fin 8) (v : Fin 16) : Ambient K :=
  ∑ i, if slot f i = v then
    (D.kappa f (pair i))⁻¹ • A.embed f (q f i) else 0

/-- Signed extended log-corner before restriction to the KP solution germ. -/
def corner (q : Fin 8 → Fin 6 → Series K) (v : Fin 16) : Ambient K :=
  ∑ f, (kpFaceEps f : K) • globalForm D A q f v

/-- The two inactive corner components vanish without any equation or chart. -/
theorem inactive_corners (q : Fin 8 → Fin 6 → Series K) :
    corner D A q 0 = 0 ∧ corner D A q 15 = 0 := by
  constructor <;> simp [corner, globalForm, slot_geometry.2.1]

/-- Formal star charts with nine genuinely free global log coordinates.
The left-inverse identity holds for every series in those coordinates.
Constructing these charts is outside this module. -/
structure StarCharts where
  pull : Fin 16 → Ambient K →ₐ[K] Star K
  free : Fin 16 → Fin 9 ↪ CubeVertex
  free_identity : ∀ v R, pull v (rename (free v) R) = R

namespace StarCharts

/-- The nine free variables of a star chart, as an ambient stencil. -/
def stencil (T : StarCharts (K := K)) (v : Fin 16) : Set CubeVertex :=
  Set.range (T.free v)

/-- Free-coordinate faithfulness follows from the chart's left inverse and
coefficient support; it is not an additional injectivity hypothesis. -/
theorem faithful (T : StarCharts (K := K)) (v : Fin 16) (P : Ambient K)
    (hp : StencilExactnessSeries.Supported (T.stencil v) P) (hz : T.pull v P = 0) :
    P = 0 := by
  have he := FormalCorner.rename_killCompl_of_support (T.free v) P hp
  have h := congrArg (T.pull v) he
  rw [T.free_identity, hz] at h
  rw [← he, h]
  simp

end StarCharts

/-- Fourteen active extended corner equations in the specified charts. -/
def CornerEquations (T : StarCharts (K := K))
    (q : Fin 8 → Fin 6 → Series K) : Prop :=
  ∀ v, v ≠ 0 → v ≠ 15 → T.pull v (corner D A q v) = 0

/-- A free-star locality requirement on the extended corner. This is a support
hypothesis, not a conclusion about arbitrary density derivatives. -/
def CornerLocality (T : StarCharts (K := K))
    (q : Fin 8 → Fin 6 → Series K) : Prop :=
  ∀ v, StencilExactnessSeries.Supported (T.stencil v) (corner D A q v)

/-- Faithfulness on the free star upgrades all fourteen restricted extended
corner equations to ambient formal identities. -/
theorem corners_ambient (T : StarCharts (K := K)) (q : Fin 8 → Fin 6 → Series K)
    (hl : CornerLocality D A T q) (hc : CornerEquations D A T q) :
    ∀ v, corner D A q v = 0 := by
  intro v
  by_cases h0 : v = 0
  · subst v; exact (inactive_corners D A q).1
  by_cases h15 : v = 15
  · subst v; exact (inactive_corners D A q).2
  exact T.faithful v _ (hl v) (hc v h0 h15)

/-- Cell decomposition transports to ambient log variables with the specified
covector scaling. This is the exact identity used in the curl calculation. -/
theorem globalForm_decomposition (q : Fin 8 → Fin 6 → Series K)
    (c : Fin 8 → K) (M : Fin 8 → Series K)
    (he : ∀ f i, q f i = c f • reference (D.kappa f) i + pderiv i (M f))
    (f : Fin 8) (v : Fin 16) :
    globalForm D A q f v = c f • referenceGlobal f v + pderiv (vertex v) (A.embed f (M f)) := by
  classical
  rw [A.derivative, ← A.reference_identity]
  simp only [globalForm, he, map_add, map_smul, smul_add, smul_smul,
    smul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [smul_smul, mul_comm]

/-- Ambient corner identities for LNQ blocks plus arbitrary potential gradients
force one scalar on all eight faces. The Hessians used in the gluing theorem are
actual formal Hessians, whose symmetry is proved by commuting derivatives. -/
theorem common_scalar (q : Fin 8 → Fin 6 → Series K)
    (c : Fin 8 → K) (M : Fin 8 → Series K)
    (he : ∀ f i, q f i = c f • reference (D.kappa f) i + pderiv i (M f))
    (hc : ∀ v, corner D A q v = 0) : ∀ f g, c f = c g := by
  let H : Fin 8 → Matrix (Fin 16) (Fin 16) (Ambient K) :=
    fun f v w ↦ pderiv (vertex w) (pderiv (vertex v) (A.embed f (M f)))
  have hH : ∀ f v w, H f v w = H f w v :=
    fun f v w ↦ formalPderiv_comm _ _ _
  have hj : ∀ v w, kpCornerJacobian (fun f ↦ C (c f) : Fin 8 → Ambient K) H v w = 0 := by
    intro v w
    have h := congrArg (pderiv (vertex w)) (hc v)
    simp only [corner, globalForm_decomposition D A q c M he, map_sum, Derivation.map_smul,
      map_add, referenceGlobal_derivative, map_zero] at h
    simpa only [kpCornerJacobian, H, Algebra.smul_def, ← c_eq_algebraMap, map_intCast] using h
  have heq := kp_cornerJacobian_forces_equal_constants
    (fun f ↦ C (c f) : Fin 8 → Ambient K) H hH hj
  intro f g
  exact C_injective (heq f g)

/-- The signed potential cochain after removing the common reference block. -/
def potentialFaces (M : Fin 8 → Series K) (f : ThreeFace) : Ambient K :=
  A.embed (faceEquiv.symm f) (M (faceEquiv.symm f))

/-- Matrix and cubical orientations agree at all eight facets. -/
theorem orientation (f : Fin 8) : faceSign (K := K) (facet f) = (kpFaceEps f : K) := by
  fin_cases f <;> simp [facet, FormalCorner.facet, faceSign, kpFaceEps, pow_succ]

/-- Reindexing the signed potential sum uses the same eight signs as curl gluing. -/
theorem potential_boundaryTop (M : Fin 8 → Series K) :
    StencilExactnessSeries.boundaryTop (K := K) (potentialFaces D A M) =
      ∑ f, (kpFaceEps f : K) • A.embed f (M f) := by
  rw [StencilExactnessSeries.boundaryTop, ← faceEquiv.sum_comp]
  simp only [potentialFaces, Equiv.symm_apply_apply]
  apply sum_congr rfl
  intro f _
  rw [show faceEquiv f = facet f from rfl, orientation]

/-- Removing the common reference scalar leaves an off-shell closed potential
cochain at the level of its fourteen active log derivatives. -/
theorem potential_corner_zero (q : Fin 8 → Fin 6 → Series K) (c : K)
    (M : Fin 8 → Series K)
    (he : ∀ f i, q f i = c • reference (D.kappa f) i + pderiv i (M f))
    (hc : ∀ v, corner D A q v = 0) (v : Fin 16) :
    pderiv (vertex v)
      (StencilExactnessSeries.boundaryTop (K := K) (potentialFaces D A M)) = 0 := by
  have h := hc v
  simp only [corner, globalForm_decomposition D A q (fun _ ↦ c) M he,
    smul_add, sum_add_distrib] at h
  have hr : (∑ f, (kpFaceEps f : K) • c • referenceGlobal (K := K) f v) = 0 := by
    simp only [smul_comm (kpFaceEps _ : K) c, ← smul_sum, referenceGlobal_corner, smul_zero]
  rw [hr, zero_add] at h
  rw [potential_boundaryTop, map_sum]
  simpa only [Derivation.map_smul] using h

/-- In characteristic zero, zero formal derivatives in every variable mean one
constant series. The assertion is coefficientwise, with no convergence premise. -/
theorem constant_of_pderiv_zero [CharZero K] (P : Ambient K)
    (hP : ∀ v : CubeVertex, pderiv v P = 0) : P = C (constantCoeff P) := by
  classical
  have hs : FormalSupported (∅ : Finset CubeVertex) P :=
    (formalSupported_iff_pderiv _ _).mpr (fun v _ ↦ hP v)
  ext d
  by_cases hd : d = 0
  · subst d; simp [coeff_zero_eq_constantCoeff_apply]
  · rw [coeff_C_of_ne_zero hd]
    by_contra hz
    have h := hs d hz
    have he : d.support = ∅ := subset_empty.mp h
    exact hd (Finsupp.support_eq_empty.mp he)

/-- The common-scalar subtraction has constant total potential, as an actual
ambient formal series. No constant-action conclusion is a chart assumption. -/
theorem potential_total_constant [CharZero K] (q : Fin 8 → Fin 6 → Series K) (c : K)
    (M : Fin 8 → Series K)
    (he : ∀ f i, q f i = c • reference (D.kappa f) i + pderiv i (M f))
    (hc : ∀ v, corner D A q v = 0) :
    ∃ b : K, StencilExactnessSeries.boundaryTop (K := K) (potentialFaces D A M) = C b := by
  refine ⟨_, constant_of_pderiv_zero _ ?_⟩
  intro v
  obtain ⟨w, rfl⟩ := vertex_bijective.surjective v
  exact potential_corner_zero D A q c M he hc w

private def pairFlow (n : ThreeFace → K) (r f g : ThreeFace) : K :=
  if f = g then 0 else if r = f then -n g else if r = g then n f else 0

private theorem pairFlow_antisymm (n : ThreeFace → K) (r f g : ThreeFace) :
    pairFlow n r g f = -pairFlow n r f g := by
  by_cases h : f = g
  · subst g; simp [pairFlow]
  · by_cases hf : r = f <;> by_cases hg : r = g <;>
      simp_all [pairFlow, Ne.symm h]

private theorem pairFlow_sum (n : ThreeFace → K) (r f : ThreeFace)
    (hn : ∑ g, n g = 0) : ∑ g, pairFlow n r f g = n f := by
  classical
  by_cases hf : r = f
  · subst r
    have he : (∑ g, pairFlow n f f g) + ∑ g, n g = n f := by
      rw [← sum_add_distrib, sum_eq_single f]
      · simp [pairFlow]
      · intro g _ hg; simp [pairFlow, Ne.symm hg]
      · simp
    simpa only [hn, add_zero] using he
  · rw [sum_eq_single r]
    · simp [pairFlow, Ne.symm hf, hf]
    · intro g _ hg
      by_cases hfg : f = g <;> simp [pairFlow, hfg, hf, Ne.symm hg]
    · simp

/-- Coefficient pairing gives a primitive on precisely the jointly active
variables. Every nonconstant coefficient is paired with one eligible facet;
no extra square variables are introduced by the contraction. -/
theorem jointly_active_exactness (M : ThreeFace → Ambient K)
    (hM : ∀ f, StencilExactnessSeries.Supported (activeStencil f) (M f))
    (a : K) (hC : StencilExactnessSeries.boundaryTop (K := K) M = C a) :
    ∃ (m : TwoFace → Ambient K) (b : ThreeFace → K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, M f = StencilExactnessSeries.boundaryTwo (K := K) m f + C (b f) := by
  classical
  let b := fun f ↦ constantCoeff (M f)
  let N := fun f ↦ faceSign (K := K) f • (M f - C (b f))
  have hb : ∑ f, faceSign (K := K) f * b f = a := by
    have h := congrArg constantCoeff hC
    simpa only [StencilExactnessSeries.boundaryTop, map_sum, constantCoeff_smul,
      constantCoeff_C, smul_eq_mul] using h
  have hN : ∑ f, N f = 0 := by
    simp only [N, smul_sub, sum_sub_distrib]
    rw [show (∑ f, faceSign (K := K) f • M f) = C a from hC]
    have h : (∑ f, faceSign (K := K) f • C (b f) : Ambient K) = C a := by
      simp only [Algebra.smul_def, ← c_eq_algebraMap, ← map_mul, ← map_sum, hb]
    rw [h, sub_self]
  have hNl (f : ThreeFace) : StencilExactnessSeries.Supported (activeStencil f) (N f) := by
    intro d hd
    apply StencilExactnessSeries.supported_sub (hM f) (StencilExactnessSeries.supported_C _ (b f)) d
    intro hz
    exact hd (by simp only [N, coeff_smul, hz, mul_zero])
  have hN0 (f : ThreeFace) : coeff 0 (N f) = 0 := by
    simp [N, b, coeff_zero_eq_constantCoeff_apply]
  let root (d : CubeVertex →₀ ℕ) : ThreeFace :=
    if h : ∃ f, (↑d.support : Set CubeVertex) ⊆ activeStencil f then Classical.choose h else (0, false)
  have hroot (d : CubeVertex →₀ ℕ) (g : ThreeFace) (hg : coeff d (N g) ≠ 0) :
      (↑d.support : Set CubeVertex) ⊆ activeStencil (root d) := by
    have h : ∃ f, (↑d.support : Set CubeVertex) ⊆ activeStencil f := ⟨g, hNl g d hg⟩
    simpa only [root, dite_eq_left h] using Classical.choose_spec h
  let P (f g : ThreeFace) : Ambient K :=
    fun d ↦ pairFlow (fun t ↦ coeff d (N t)) (root d) f g
  have hPl (f g : ThreeFace) : StencilExactnessSeries.Supported
      (activeStencil f ∩ activeStencil g) (P f g) := by
    intro d hd
    change pairFlow (fun t ↦ coeff d (N t)) (root d) f g ≠ 0 at hd
    by_cases hfg : f = g
    · simp [pairFlow, hfg] at hd
    by_cases hf : root d = f
    · have hg : coeff d (N g) ≠ 0 := by simpa [pairFlow, hfg, hf] using hd
      exact fun v hv ↦ ⟨hf ▸ hroot d g hg hv, hNl g d hg hv⟩
    by_cases hg : root d = g
    · have hnf : coeff d (N f) ≠ 0 := by simpa [pairFlow, hfg, Ne.symm hfg, hf, hg] using hd
      exact fun v hv ↦ ⟨hNl f d hnf hv, hg ▸ hroot d f hnf hv⟩
    · simp [pairFlow, hfg, hf, hg] at hd
  have hPa (f g : ThreeFace) : P g f = -P f g := by
    ext d
    rw [map_neg]
    change pairFlow (fun t ↦ coeff d (N t)) (root d) g f =
      -pairFlow (fun t ↦ coeff d (N t)) (root d) f g
    exact pairFlow_antisymm _ _ _ _
  have hPr (f : ThreeFace) : ∑ g, P f g = N f := by
    ext d
    simp only [map_sum]
    exact pairFlow_sum _ _ _ (by simpa only [map_sum, map_zero] using congrArg (coeff d) hN)
  have hPaxis (f g : ThreeFace) (hfg : f.1 = g.1) : P f g = 0 := by
    ext d
    by_cases hd : d = 0
    · subst d
      change pairFlow (fun t ↦ coeff 0 (N t)) (root 0) f g = 0
      simp [pairFlow, hN0]
    by_contra hz
    have hlocal := hPl f g d hz
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd
    have h₁ := activeStencil_subset f (hlocal hv).1
    have h₂ := activeStencil_subset g (hlocal hv).2
    have he : f = g := Prod.ext hfg (by
      change v f.1 = f.2 at h₁
      change v g.1 = g.2 at h₂
      rw [← h₁, ← h₂, hfg])
    subst g
    exact hz (by
      change pairFlow (fun t ↦ coeff d (N t)) (root d) f f = 0
      simp [pairFlow])
  let m : TwoFace → Ambient K := fun t ↦ P t.val.1 t.val.2
  have hp (f g : ThreeFace) : StencilExactnessSeries.pairValue m f g = P f g := by
    unfold StencilExactnessSeries.pairValue
    split_ifs with hfg hgf
    · rfl
    · change -P g f = P f g
      rw [hPa f g, neg_neg]
    · exact (hPaxis f g (le_antisymm (le_of_not_gt hgf) (le_of_not_gt hfg))).symm
  refine ⟨m, b, fun t ↦ hPl _ _, fun f ↦ ?_⟩
  have h : StencilExactnessSeries.boundaryTwo (K := K) m f = M f - C (b f) := by
    simp only [StencilExactnessSeries.boundaryTwo, hp, hPr, N, smul_smul,
      faceSign_sq, one_smul]
  exact (sub_eq_iff_eq_add.mp h.symm)

/-- Stencil exactness gives one formal two-cochain for all eight potentials,
with each primitive supported only on jointly active variables. -/
theorem potential_stencil_exact [CharZero K] (q : Fin 8 → Fin 6 → Series K) (c : K)
    (M : Fin 8 → Series K)
    (he : ∀ f i, q f i = c • reference (D.kappa f) i + pderiv i (M f))
    (hc : ∀ v, corner D A q v = 0) :
    ∃ (m : TwoFace → Ambient K) (b : Fin 8 → K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, A.embed f (M f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) := by
  obtain ⟨b, hb⟩ := potential_total_constant D A q c M he hc
  have hlocal : ∀ f, StencilExactnessSeries.Supported (activeStencil f)
      (potentialFaces D A M f) := by
    intro f
    have hf : facet (faceEquiv.symm f) = f := faceEquiv.apply_symm_apply f
    simpa only [potentialFaces, hf] using
      A.six_series (faceEquiv.symm f) (M (faceEquiv.symm f))
  obtain ⟨m, b', hm, he'⟩ := jointly_active_exactness _ hlocal b hb
  exact ⟨m, fun f ↦ b' (facet f), hm, fun f ↦ by
    simpa only [potentialFaces, show facet f = faceEquiv f from rfl,
      Equiv.symm_apply_apply] using he' (facet f)⟩

end FormalKP

open FormalOctahedron FormalKP in
/-- **Four-cube KP uniqueness for supported formal log-gradient extensions.**
Over a characteristic-zero field assume explicit homogeneous log-KP cell data,
coordinate embeddings, nine-variable star charts, triangle-supported closed
extensions `q`, free-star locality, and the fourteen active restricted extended
corner equations. Then all eight extensions have ONE common LNQ scalar and
triangle potentials; the embedded potentials are a SINGLE jointly-active formal
coboundary plus face constants. Extension construction and density recovery are
separate theorems below; no convergence assertion is made. -/
theorem formalKP_four_cube_decomposition_of_supported_extensions
    {K : Type*} [Field K] [CharZero K]
    (D : CellData K) (A : Coordinates D) (T : StarCharts (K := K))
    (q : Fin 8 → Fin 6 → Series K)
    (hs : ∀ f, Supported (q f)) (hclosed : ∀ f, Closed (D.equation f) (q f))
    (hl : CornerLocality D A T q) (hc : CornerEquations D A T q) :
    ∃ (c : K) (M : Fin 8 → Series K) (m : TwoFace → Ambient K) (b : Fin 8 → K),
      (∀ f, Potential (M f)) ∧
      (∀ f i, q f i = c • reference (D.kappa f) i + MvPowerSeries.pderiv i (M f)) ∧
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      (∀ f, A.embed f (M f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + MvPowerSeries.C (b f)) := by
  classical
  have hcell (f : Fin 8) := formal_cell_rigidity_mod_lnq
    (D.kappa f) (D.nonzero f) (D.homogeneous f) (D.normalized f)
    (hs f) (hclosed f) (D.hessian f) (reference_supported (D.kappa f)) (D.reference_closed f)
  choose c M hM he using hcell
  have hamb := corners_ambient D A T q hl hc
  have heq := common_scalar D A q c M he hamb
  have hcommon : ∀ f i, q f i = c 0 • reference (D.kappa f) i + MvPowerSeries.pderiv i (M f) :=
    fun f i ↦ (he f i).trans (by rw [heq f 0])
  obtain ⟨m, b, hm, hb⟩ := potential_stencil_exact D A q (c 0) M hcommon hamb
  exact ⟨c 0, M, m, b, hM, hcommon, hm, hb⟩

namespace FormalKP

open Finset MvPowerSeries FormalOctahedron

variable {K : Type*} [Field K]

/-- The exact conclusion of the conditional extension theorem. The triangle
support belongs to the local potentials; the global primitive uses only jointly
active square variables. No density-level or analytic assertion is part of this predicate. -/
def Decomposition (D : CellData K) (A : Coordinates D)
    (q : Fin 8 → Fin 6 → Series K) (c : K) : Prop :=
  ∃ (M : Fin 8 → Series K) (m : TwoFace → Ambient K) (b : Fin 8 → K),
    (∀ f, Potential (M f)) ∧
    (∀ f i, q f i = c • reference (D.kappa f) i + pderiv i (M f)) ∧
    (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
    (∀ f, A.embed f (M f) =
      StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f))

/-- Uniqueness of the LNQ scalar is independent of the choice of local
potentials, their constants, and the global square primitive. -/
theorem decomposition_scalar_unique [CharZero K] (D : CellData K) (A : Coordinates D)
    (q : Fin 8 → Fin 6 → Series K) {c d : K}
    (hc : Decomposition D A q c) (hd : Decomposition D A q d) : c = d := by
  obtain ⟨M, _, _, _, hM, _⟩ := hc
  obtain ⟨N, _, _, _, hN, _⟩ := hd
  exact lnq_scalar_unique (D.kappa 0) (D.nonzero 0) (D.homogeneous 0) (hM 0) (hN 0)

/-- A decomposition of the potentials gives the requested equality of ambient
extended log-gradients with the derivative of one horizontal coboundary. -/
theorem decomposition_global_gradient (D : CellData K) (A : Coordinates D)
    (q : Fin 8 → Fin 6 → Series K) (c : K) (hc : Decomposition D A q c) :
    ∃ m : TwoFace → Ambient K,
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f v, globalForm D A q f v = c • referenceGlobal f v +
        pderiv (vertex v) (StencilExactnessSeries.boundaryTwo (K := K) m (facet f)) := by
  obtain ⟨M, m, b, _, he, hm, hb⟩ := hc
  refine ⟨m, hm, fun f v ↦ ?_⟩
  rw [globalForm_decomposition D A q (fun _ ↦ c) M he, hb]
  simp only [map_add, pderiv_C, add_zero]

/-- Two decompositions give the same scalar even if neither comes from a
corner solution. This is the nonzero cell-curl test, with all formal potential
choices quantified independently. -/
theorem decomposition_scalar_eq_iff [CharZero K] (D : CellData K) (A : Coordinates D)
    (q : Fin 8 → Fin 6 → Series K) {c d : K} (hc : Decomposition D A q c) :
    Decomposition D A q d ↔ d = c := by
  constructor
  · intro hd
    exact decomposition_scalar_unique D A q hd hc
  · rintro rfl
    exact hc

/-- A derivative representative modulo a face equation restricts to the same
ambient log derivative in any solution chart. -/
theorem representative_in_chart (D : CellData K) (A : Coordinates D)
    (T : StarCharts (K := K)) (L : Fin 8 → Series K)
    (q : Fin 8 → Fin 6 → Series K)
    (hsol : ∀ v f, T.pull v (A.embed f (D.equation f)) = 0)
    (hq : ∀ f i, D.equation f ∣ pderiv i (L f) - q f i) (f : Fin 8) (v : Fin 16) :
    T.pull v (pderiv (vertex v) (A.embed f (L f))) =
      T.pull v (globalForm D A q f v) := by
  classical
  apply sub_eq_zero.mp
  rw [← map_sub, A.derivative]
  simp only [globalForm, ← sum_sub_distrib, map_sum]
  apply sum_eq_zero
  intro i _
  split_ifs
  · obtain ⟨r, hr⟩ := hq f i
    rw [← smul_sub, ← map_sub, hr, map_smul, map_mul, map_mul, hsol, zero_mul,
      smul_zero]
  · simp

/-- Constraint-square recovery relative to any specified formal LNQ primitive.
Its derivative agreement modulo the equation is explicit and contains no
transcendental function. All transverse division is proved internally. -/
theorem density_recovery [CharZero K] (D : CellData K) (A : Coordinates D)
    (q : Fin 8 → Fin 6 → Series K) (c : K) (L Lzero : Fin 8 → Series K)
    (hd : Decomposition D A q c)
    (hL : ∀ f i, D.equation f ∣ pderiv i (L f) - q f i)
    (hzero : ∀ f i, D.equation f ∣ pderiv i (Lzero f) - reference (D.kappa f) i) :
    ∃ (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, A.embed f (L f) = c • A.embed f (Lzero f) +
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        (A.embed f (D.equation f)) ^ 2 * A.embed f (g f) := by
  classical
  obtain ⟨M, m, b, _, he, hm, hb⟩ := hd
  have hdiv (f : Fin 8) (i : Fin 6) : D.equation f ∣
      pderiv i (L f - c • Lzero f - M f) := by
    obtain ⟨r, hr⟩ := hL f i
    obtain ⟨s, hs⟩ := hzero f i
    refine ⟨r - c • s, ?_⟩
    simp only [map_sub, Derivation.map_smul]
    simp only [Algebra.smul_def]
    have hx := he f i
    simp only [Algebra.smul_def] at hx
    linear_combination hr - (algebraMap K (Series K)) c * hs + hx
  have hface (f : Fin 8) := constraint_square_division (D.normalized f)
    (L f - c • Lzero f - M f) (hdiv f)
  choose a g hg using hface
  refine ⟨m, fun f ↦ b f + a f, g, hm, fun f ↦ ?_⟩
  have h := congrArg (A.embed f) (hg f)
  simp only [map_sub, map_smul, map_add, map_mul, map_pow] at h
  have hC : A.embed f (C (a f)) = C (a f) := (A.embed f).commutes (a f)
  rw [hC] at h
  rw [hb f] at h
  rw [map_add]
  linear_combination h

end FormalKP

open FormalOctahedron FormalKP in
/-- **Single common and unique LNQ scalar, for supported formal extensions.**
The hypotheses are exactly those of
`formalKP_four_cube_decomposition_of_supported_extensions`: homogeneous formal
log-KP data, specified coordinate embeddings, free star charts, supported closed
extensions, their star locality, and fourteen restricted extended corners.
`Decomposition` uses one jointly-active cochain for every face. The headline
below constructs the extensions from raw density corners under geometric chart
conditions; convergence is not asserted. -/
theorem formalKP_four_cube_uniqueness_of_supported_extensions
    {K : Type*} [Field K] [CharZero K]
    (D : CellData K) (A : Coordinates D) (T : StarCharts (K := K))
    (q : Fin 8 → Fin 6 → Series K)
    (hs : ∀ f, Supported (q f)) (hclosed : ∀ f, Closed (D.equation f) (q f))
    (hl : CornerLocality D A T q) (hc : CornerEquations D A T q) :
    ∃! c : K, Decomposition D A q c := by
  obtain ⟨c, M, m, b, hM, he, hm, hb⟩ :=
    formalKP_four_cube_decomposition_of_supported_extensions D A T q hs hclosed hl hc
  have hd : Decomposition D A q c := ⟨M, m, b, hM, he, hm, hb⟩
  exact ⟨c, hd, fun d h ↦ decomposition_scalar_unique D A q h hd⟩

open FormalOctahedron FormalKP MvPowerSeries in
/-- **Density recovery with explicitly supplied supported extensions.**
Assume the fourteen corner equations for the actual density derivatives in
solution charts, supported derivative representatives `q` modulo each equation,
free-star locality for their extended corners, and a formal reference density
`Lzero` with the displayed LNQ derivative representatives. Then one scalar,
one square-supported primitive, face constants, and equation-square remainders
give the displayed density decomposition. Extension construction and the formal
reference primitive are hypotheses, so this does not discharge those geometric
and reference-realization obligations of the paper theorem. -/
theorem formalKP_four_cube_density_decomposition_of_extensions
    {K : Type*} [Field K] [CharZero K]
    (D : CellData K) (A : Coordinates D) (T : StarCharts (K := K))
    (L Lzero : Fin 8 → Series K) (q : Fin 8 → Fin 6 → Series K)
    (hsol : ∀ v f, T.pull v (A.embed f (D.equation f)) = 0)
    (hs : ∀ f, Supported (q f))
    (hq : ∀ f i, D.equation f ∣ pderiv i (L f) - q f i)
    (hzero : ∀ f i, D.equation f ∣ pderiv i (Lzero f) - reference (D.kappa f) i)
    (hl : CornerLocality D A T q)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → T.pull v
      (∑ f, (kpFaceEps f : K) • pderiv (vertex v) (A.embed f (L f))) = 0) :
    ∃ c : K, Decomposition D A q c ∧
      ∃ (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
        (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
        ∀ f, A.embed f (L f) = c • A.embed f (Lzero f) +
          StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
          (A.embed f (D.equation f)) ^ 2 * A.embed f (g f) := by
  have hclosed (f : Fin 8) := representatives_closed (D.equation f) (L f) (q f) (hq f)
  have hcorner : CornerEquations D A T q := by
    intro v h0 h15
    have h := hc v h0 h15
    simp only [map_sum, map_smul, representative_in_chart D A T L q hsol hq] at h
    simpa only [corner, map_sum, map_smul] using h
  obtain ⟨c, hd, _⟩ := formalKP_four_cube_uniqueness_of_supported_extensions
    D A T q hs hclosed hl hcorner
  exact ⟨c, hd, density_recovery D A q c L Lzero hd hq hzero⟩

namespace FormalKP

open Finset MvPowerSeries FormalOctahedron

variable {K : Type*} [Field K]

/-- Geometric separation interface, independent of every density. Pairwise star
stencil intersections lift to actual local triangles containing the differential
slot. `kernel` identifies the local restriction kernel with the equation ideal;
`extension_local` places triangle extensions in the nine free star variables.
These are coordinate/support assertions, not cell rigidity or gluing conclusions. -/
structure SeparationCharts (D : CellData K) (A : Coordinates D) (T : StarCharts (K := K)) where
  localStencil : Fin 16 → Fin 8 → Finset (Fin 9)
  density_local : ∀ L : Fin 8 → Series K, ∀ v f,
    FormalSupported (localStencil v f) (T.pull v (pderiv (vertex v) (A.embed f (L f))))
  kernel : ∀ f i R, T.pull (slot f i) (A.embed f R) = 0 → D.equation f ∣ R
  triangles : ∀ f i g, g ≠ f → ∃ t : Face, i ∈ faceSet t ∧
    ∀ P : Star K, FormalSupported
      (localStencil (slot f i) f ∩ localStencil (slot f i) g) P →
      ∃ R : Series K, OnFace t R ∧ T.pull (slot f i) (A.embed f R) = P
  extension_local : ∀ f (p : Fin 6 → Series K), Supported p → ∀ v,
    StencilExactnessSeries.Supported (T.stencil v)
      (globalForm D A (fun _ ↦ p) f v)

private theorem relation_partition (s : Fin 8 → Finset (Fin 9)) (p : Fin 8 → Star K)
    (hl : ∀ f, FormalSupported (s f) (p f)) (hc : ∑ f, p f = 0) (f : Fin 8) :
    ∃ r : Fin 8 → Star K, p f = ∑ g, r g ∧ r f = 0 ∧
      ∀ g, FormalSupported (s f ∩ s g) (r g) := by
  classical
  let pick (d : Fin 9 →₀ ℕ) : Fin 8 := if h : coeff d (p f) ≠ 0 then
    Classical.choose (formalRelation_support s p hl hc f d h) else f
  have hpick (d : Fin 9 →₀ ℕ) (hd : coeff d (p f) ≠ 0) :
      pick d ≠ f ∧ d.support ⊆ s f ∩ s (pick d) := by
    have h := Classical.choose_spec (formalRelation_support s p hl hc f d hd)
    simp only [pick, dite_eq_left hd]
    exact ⟨h.1, subset_inter (hl f d hd) h.2⟩
  let r : Fin 8 → Star K := fun g ↦ formalCoefficientPart (fun d ↦ pick d = g) (p f)
  refine ⟨r, ?_, ?_, ?_⟩
  · ext d
    simp only [r, map_sum, coeff_formalCoefficientPart]
    rw [sum_eq_single (pick d)]
    · simp
    · intro g _ hg
      simp [Ne.symm hg]
    · simp
  · ext d
    by_cases hd : coeff d (p f) = 0
    · simp [r, hd]
    · simp [r, (hpick d hd).1]
  · intro g d hd
    by_cases hg : pick d = g
    · have hdf : coeff d (p f) ≠ 0 := by simpa [r, hg] using hd
      simpa only [hg] using (hpick d hdf).2
    · simp [r, hg] at hd

/-- The chart derivative at a local differential slot has one nonzero summand,
with the specified inverse diagonal normalization factor. -/
theorem slot_derivative (D : CellData K) (A : Coordinates D) (L : Series K)
    (f : Fin 8) (i : Fin 6) :
    pderiv (vertex (slot f i)) (A.embed f L) =
      (D.kappa f (pair i))⁻¹ • A.embed f (pderiv i L) := by
  classical
  rw [A.derivative, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [(slot_geometry.1 f).ne hj]
  · simp

/-- A finite sum of triangle pieces in each differential slot is a supported
one-form whenever each triangle contains that slot. -/
theorem supported_slot_sums (F : Fin 6 → Fin 8 → Face)
    (r : Fin 6 → Fin 8 → Series K)
    (hF : ∀ i g, i ∈ faceSet (F i g)) (hr : ∀ i g, OnFace (F i g) (r i g)) :
    Supported (fun i ↦ ∑ g, r i g) := by
  classical
  refine ⟨fun t i ↦ ∑ g, if F i g = t then r i g else 0, ?_, ?_⟩
  · intro i
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    simp
  · intro t i
    refine ⟨?_, ?_⟩
    · intro d hd
      by_contra hn
      apply hd
      rw [map_sum]
      apply sum_eq_zero
      intro g _
      split_ifs with he
      · by_contra hz
        exact hn (he ▸ hr i g d hz)
      · exact map_zero _
    · intro hi
      apply sum_eq_zero
      intro g _
      have hne : F i g ≠ t := fun he ↦ hi (he ▸ hF i g)
      simp [hne]

/-- Raw fourteen-corner stationarity produces triangle-supported derivative
representatives under the density-independent geometric separation interface.
The proof partitions coefficients by intersecting star stencils; it does not
assume a supported representative or a polynomial-jet conclusion. -/
theorem corners_give_supported_extensions (D : CellData K) (A : Coordinates D)
    (T : StarCharts (K := K)) (G : SeparationCharts D A T) (L : Fin 8 → Series K)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → T.pull v
      (∑ f, (kpFaceEps f : K) • pderiv (vertex v) (A.embed f (L f))) = 0) :
    ∃ q : Fin 8 → Fin 6 → Series K, (∀ f, Supported (q f)) ∧
      ∀ f i, D.equation f ∣ pderiv i (L f) - q f i := by
  classical
  have hslot (f : Fin 8) (i : Fin 6) :
      ∃ (F : Fin 8 → Face) (r : Fin 8 → Series K),
        (∀ g, i ∈ faceSet (F g) ∧ OnFace (F g) (r g)) ∧
        D.equation f ∣ pderiv i (L f) - ∑ g, r g := by
    let v := slot f i
    let p : Fin 8 → Star K := fun g ↦ (kpFaceEps g : K) •
      T.pull v (pderiv (vertex v) (A.embed g (L g)))
    have hl : ∀ g, FormalSupported (G.localStencil v g) (p g) :=
      fun g ↦ formalSupported_smul (G.density_local L v g) _
    have hsum : ∑ g, p g = 0 := by
      simpa only [p, map_sum, map_smul] using
        hc v (slot_geometry.2.1 f i).1 (slot_geometry.2.1 f i).2
    obtain ⟨P, hp, hPf, hP⟩ := relation_partition (G.localStencil v) p hl hsum f
    have hpieces (g : Fin 8) : ∃ (t : Face) (R : Series K),
        i ∈ faceSet t ∧ OnFace t R ∧ T.pull v (A.embed f R) = P g := by
      by_cases hg : g = f
      · subst g
        have ht : ∀ i : Fin 6, ∃ t : Face, i ∈ faceSet t := by
          unfold faceSet UniversalSymbol.octFaces
          decide +kernel
        obtain ⟨t, ht⟩ := ht i
        exact ⟨t, 0, ht, fun _ h ↦ (h (map_zero _)).elim, by simp [hPf]⟩
      · obtain ⟨t, hi, h⟩ := G.triangles f i g hg
        obtain ⟨R, hR, he⟩ := h (P g) (hP g)
        exact ⟨t, R, hi, hR, he⟩
    choose F r hi hr he using hpieces
    let a : K := (kpFaceEps f : K) * (D.kappa f (pair i))⁻¹
    have ha : a ≠ 0 := by
      apply mul_ne_zero _ (inv_ne_zero (D.nonzero f (pair i)))
      rw [← orientation]
      intro hz
      have h := faceSign_sq (K := K) (facet f)
      simp [hz] at h
    refine ⟨F, fun g ↦ a⁻¹ • r g, fun g ↦ ⟨hi g, ?_⟩, ?_⟩
    · intro d hd
      exact hr g d (fun hz ↦ hd (by simp [hz]))
    · apply G.kernel f i
      rw [map_sub, map_sub, map_sum, map_sum]
      have he' (g : Fin 8) : T.pull (slot f i) (A.embed f (r g)) = P g := he g
      simp only [map_smul, he', ← smul_sum]
      apply sub_eq_zero.mpr
      have h : a • T.pull v (A.embed f (pderiv i (L f))) = ∑ g, P g := by
        simpa only [p, v, slot_derivative D A, map_smul, smul_smul, a] using hp
      have h' := congrArg (fun R : Star K ↦ a⁻¹ • R) h
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h'
  choose F r hr hd using hslot
  exact ⟨fun f i ↦ ∑ g, r f i g,
    fun f ↦ supported_slot_sums (F f) (r f) (fun i g ↦ (hr f i g).1)
      (fun i g ↦ (hr f i g).2), hd⟩

/-- Triangle support implies ambient free-star locality of the whole signed
corner, using only the geometric extension-locality part of the chart interface. -/
theorem extensions_corner_local (D : CellData K) (A : Coordinates D)
    (T : StarCharts (K := K)) (G : SeparationCharts D A T)
    (q : Fin 8 → Fin 6 → Series K) (hq : ∀ f, Supported (q f)) :
    CornerLocality D A T q := by
  intro v d hd w hw
  by_contra hn
  apply hd
  simp only [corner, map_sum, coeff_smul]
  apply sum_eq_zero
  intro f _
  have hz : coeff d (globalForm D A q f v) = 0 := by
    by_contra he
    exact hn (G.extension_local f (q f) (hq f) v d he hw)
  simp [hz]

/-- The scalar is intrinsic to the density, even when two different supported
extensions modulo the equation are chosen. Antipode independence fixes the
constant normal correction, hence fixes the first curl. -/
theorem intrinsic_scalar_unique [CharZero K] (D : CellData K) (A : Coordinates D)
    (L : Fin 8 → Series K) (q r : Fin 8 → Fin 6 → Series K) {c d : K}
    (hq : ∀ f, Supported (q f)) (hr : ∀ f, Supported (r f))
    (hLq : ∀ f i, D.equation f ∣ pderiv i (L f) - q f i)
    (hLr : ∀ f i, D.equation f ∣ pderiv i (L f) - r f i)
    (hc : Decomposition D A q c) (hd : Decomposition D A r d) : c = d := by
  obtain ⟨M, _, _, _, hM, _⟩ := hc
  obtain ⟨N, _, _, _, hN, _⟩ := hd
  have hanti (p : Fin 6 → Series K) (hp : Supported p) (i : Fin 6) :
      constantCoeff (pderiv (UniversalSymbol.octBar i) (p i)) = 0 := by
    have hi : ∀ f v, v ∈ faceSet f → UniversalSymbol.octBar v ∉ faceSet f := by
      unfold faceSet UniversalSymbol.octFaces UniversalSymbol.octBar
      decide +kernel
    have hz : jet 0 (pderiv (UniversalSymbol.octBar i) (p i)) = 0 := by
      rw [← jet_pderiv]
      exact UniversalSymbol.supported_antipode UniversalSymbol.octBar hi (supported_jet hp 1) i
    simpa only [jet_zero, MvPolynomial.C_eq_zero] using hz
  have hab (i : Fin 6) : ∃ b : Series K, q 0 i - r 0 i = D.equation 0 * b := by
    obtain ⟨a, ha⟩ := hLq 0 i
    obtain ⟨b, hb⟩ := hLr 0 i
    exact ⟨b - a, by linear_combination hb - ha⟩
  choose b hb using hab
  have he (i j : Fin 6) : constantCoeff (pderiv j (q 0 i)) -
      constantCoeff (pderiv j (r 0 i)) = constantCoeff (b i) := by
    have h := congrArg (fun P : Series K ↦ constantCoeff (pderiv j P)) (hb i)
    simpa only [map_sub, Derivation.leibniz, smul_eq_mul, map_mul, map_add,
      (D.normalized 0).slope, (D.normalized 0).constant, one_mul, zero_mul, add_zero, zero_add, mul_one] using h
  have hb0 (i : Fin 6) : constantCoeff (b i) = 0 := by
    have h := he i (UniversalSymbol.octBar i)
    rw [hanti _ (hq 0), hanti _ (hr 0), sub_self] at h
    exact h.symm
  have hder (i j : Fin 6) : constantCoeff (pderiv j (q 0 i)) =
      constantCoeff (pderiv j (r 0 i)) := sub_eq_zero.mp ((he i j).trans (hb0 i))
  have hcurl (p : Fin 6 → Series K) (a : K) (P : Series K)
      (hP : ∀ i, p i = a • reference (D.kappa 0) i + pderiv i P) :
      constantCoeff (curl p 0 3) = a * (D.kappa 0 0 * D.kappa 0 2) := by
    have h : curl p 0 3 = a • curl (reference (D.kappa 0)) 0 3 := by
      simp only [curl, hP, map_add, Derivation.map_smul]
      rw [formalPderiv_comm 0 3 P]
      module
    rw [h, reference_curl _ (homogeneous_relation _ (D.nonzero 0) (D.homogeneous 0))]
    simp [constantCoeff_smul, lnqPair, pair, UniversalSymbol.octPair, smul_eq_mul]
  have h : constantCoeff (curl (q 0) 0 3) = constantCoeff (curl (r 0) 0 3) := by
    simp only [curl, map_sub, hder]
  rw [hcurl _ c (M 0) (hM 0), hcurl _ d (N 0) (hN 0)] at h
  exact mul_right_cancel₀ (mul_ne_zero (D.nonzero 0 0) (D.nonzero 0 2)) h

end FormalKP

open FormalOctahedron FormalKP MvPowerSeries in
/-- **Formal four-cube KP uniqueness with geometric chart hypotheses.**
For the constructed homogeneous exponential KP equations in normalized centred
log coordinates, assume coordinate embeddings and nine-variable solution charts
satisfying the density-independent stencil/kernel/triangle-lift conditions `G`.
The fourteen active corner equations of ANY eight-face formal six-point density
then give a UNIQUE scalar, independent of the supported extension chosen, such
that its log derivatives modulo each face equation are that scalar times the
explicit linear LNQ block plus triangle gradients. `Decomposition` supplies ONE
formal two-cochain supported only on jointly active square variables, plus face
constants. All cell jets, the explicit reference's closedness, curl gluing, and
stencil pairing are proved internally. Construction of the geometric charts and
analytic convergence are not claimed. No formal reference density is needed for
this log-gradient statement; the density recovery lemma states its exact input. -/
theorem formalKP_four_cube_uniqueness
    {K : Type*} [Field K] [CharZero K]
    (D : CellData K) (A : Coordinates D) (T : StarCharts (K := K))
    (G : SeparationCharts D A T) (L : Fin 8 → Series K)
    (hsol : ∀ v f, T.pull v (A.embed f (D.equation f)) = 0)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → T.pull v
      (∑ f, (kpFaceEps f : K) • pderiv (vertex v) (A.embed f (L f))) = 0) :
    ∃! c : K, ∃ q : Fin 8 → Fin 6 → Series K,
      (∀ f, Supported (q f)) ∧
      (∀ f i, D.equation f ∣ pderiv i (L f) - q f i) ∧ Decomposition D A q c := by
  obtain ⟨q, hs, hq⟩ := corners_give_supported_extensions D A T G L hc
  have hclosed (f : Fin 8) := representatives_closed (D.equation f) (L f) (q f) (hq f)
  have hl := extensions_corner_local D A T G q hs
  have hcorner : CornerEquations D A T q := by
    intro v h0 h15
    have h := hc v h0 h15
    simp only [map_sum, map_smul, representative_in_chart D A T L q hsol hq] at h
    simpa only [corner, map_sum, map_smul] using h
  obtain ⟨c, hd, _⟩ := formalKP_four_cube_uniqueness_of_supported_extensions
    D A T q hs hclosed hl hcorner
  refine ⟨c, ⟨q, hs, hq, hd⟩, ?_⟩
  rintro d ⟨r, hr, hLr, hrd⟩
  exact intrinsic_scalar_unique D A L r q hr hs hLr hq hrd hd

open FormalOctahedron FormalKP MvPowerSeries in
/-- Density-level corollary of `formalKP_four_cube_uniqueness`. With the same
geometric charts and fourteen raw density corners, supply any formal reference
primitive `Lzero` whose derivative classes are the explicit LNQ log-gradient.
Then the densities themselves are a common scalar reference block, one
jointly-active horizontal coboundary, constants, and face-equation squares.
The primitive compatibility is the sole extra input; the scalar in the headline
is already intrinsic and unique without choosing such a primitive. -/
theorem formalKP_four_cube_density_decomposition
    {K : Type*} [Field K] [CharZero K]
    (D : CellData K) (A : Coordinates D) (T : StarCharts (K := K))
    (G : SeparationCharts D A T) (L Lzero : Fin 8 → Series K)
    (hsol : ∀ v f, T.pull v (A.embed f (D.equation f)) = 0)
    (hzero : ∀ f i, D.equation f ∣ pderiv i (Lzero f) - reference (D.kappa f) i)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → T.pull v
      (∑ f, (kpFaceEps f : K) • pderiv (vertex v) (A.embed f (L f))) = 0) :
    ∃ (c : K) (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, A.embed f (L f) = c • A.embed f (Lzero f) +
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        (A.embed f (D.equation f)) ^ 2 * A.embed f (g f) := by
  obtain ⟨c, ⟨q, _, hq, hd⟩, _⟩ := formalKP_four_cube_uniqueness D A T G L hsol hc
  obtain ⟨m, b, g, hm, he⟩ := density_recovery D A q c L Lzero hd hq hzero
  exact ⟨c, m, b, g, hm, he⟩

end IntegrableSystems.Variational.VBKP

end
