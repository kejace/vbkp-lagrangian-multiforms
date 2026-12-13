module

public import IntegrableSystems.Variational.VBKP.FormalLinearSpanningCore
public import IntegrableSystems.Variational.VBKP.FormalLinearQuotient

/-!
# Actual spanning by the linear census kernel

For nonzero tensor parameters the sixteen concrete chart corner equations force
an arbitrary eight-tuple of formal densities to be a census multiplier modulo
one square-supported horizontal boundary, constants, and residual squares.

The local cell classification supplies twenty-four character coefficients.
The sum of its skew representatives and the potential action gradient is
radius-two local at every vertex. The chart equations therefore give an ambient
identity. Symmetry of mixed derivatives and antisymmetry of the skew coefficient
matrix force both summands to vanish. This proves the census gluing equations
and allows off-shell stencil exactness to construct the common boundary.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalLinearSpanning

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (slot free vertex vertexEquiv)
open FormalCensusLinear (Col)

variable {K : Type*} [Field K]

/-- The global skew form in the geometric coordinates and boundary orientation. -/
def geometricSkew (p q r : K) (h : Col → K) (v : CubeVertex) : Ambient K :=
  -rename vertex (FormalLinearGluing.globalSkew p q r h (vertexEquiv.symm v))

/-- Each derivative of the global skew form is the indicated constant entry. -/
theorem geometricSkew_derivative (p q r : K) (h : Col → K) (n m : Fin 16) :
    pderiv (vertex m) (geometricSkew p q r h (vertex n)) =
      C (-(2 : K)⁻¹ * FormalLinearGluing.coefficient p q r h n m) := by
  simp only [geometricSkew, show vertexEquiv.symm (vertex n) = n from
    vertexEquiv.symm_apply_apply n, map_neg]
  rw [FormalLinearGluing.derivative_vertex_rename]
  simp [FormalLinearGluing.globalSkew, FormalLinearMultiplier.pderiv_linear,
    neg_mul]

/-- The coefficient derivatives of the extended skew form are antisymmetric. -/
theorem geometricSkew_antisymmetric (p q r : K) (h : Col → K) (v w : CubeVertex) :
    pderiv w (geometricSkew p q r h v) = -pderiv v (geometricSkew p q r h w) := by
  obtain ⟨n, rfl⟩ := FormalBKPCharts.vertex_bijective.2 v
  obtain ⟨m, rfl⟩ := FormalBKPCharts.vertex_bijective.2 w
  rw [geometricSkew_derivative, geometricSkew_derivative,
    FormalLinearGluing.coefficient_swap]
  simp

/-- The extended skew form has no constant terms. -/
theorem geometricSkew_constant (p q r : K) (h : Col → K) (v : CubeVertex) :
    constantCoeff (geometricSkew p q r h v) = 0 := by
  simp [geometricSkew, FormalLinearGluing.globalSkew]

private theorem eligible_in_star : ∀ n m : Fin 16,
    FormalCensusLinear.Eligible n m ∨ FormalCensusLinear.Eligible m n →
      vertex m ∈ starVertices (vertex n) := by
  unfold FormalCensusLinear.Eligible FormalCensusLinear.bit vertex starVertices
  decide +kernel

/-- A skew coefficient vanishes outside its vertex's radius-two star. -/
theorem coefficient_off_star [CharZero K] (p q r : K) (h : Col → K) (n m : Fin 16)
    (hm : vertex m ∉ starVertices (vertex n)) :
    FormalLinearGluing.coefficient p q r h n m = 0 := by
  have he : ¬FormalCensusLinear.Eligible n m := fun he ↦
    hm (eligible_in_star n m (Or.inl he))
  have hr : ¬FormalCensusLinear.Eligible m n := fun hr ↦
    hm (eligible_in_star n m (Or.inr hr))
  rw [FormalLinearGluing.coefficient_eq_columns]
  apply sum_eq_zero
  intro c _
  rw [FormalLinearGluing.entry_off_pairs p q r n m c he hr, zero_mul]

/-- The entire skew component, not merely its first jet, is in the free star. -/
theorem geometricSkew_local [CharZero K] (p q r : K) (h : Col → K) (v : CubeVertex) :
    ∃ S : FormalCorner.Star K, geometricSkew p q r h v = rename (free v) S := by
  classical
  let s : Finset CubeVertex := univ.filter (fun w ↦ w ∈ starVertices v)
  have hs : FormalSupported s (geometricSkew p q r h v) := by
    apply (formalSupported_iff_pderiv s _).mpr
    intro w hw
    have hout : w ∉ starVertices v := by simpa [s] using hw
    obtain ⟨n, rfl⟩ := FormalBKPCharts.vertex_bijective.2 v
    obtain ⟨m, rfl⟩ := FormalBKPCharts.vertex_bijective.2 w
    rw [geometricSkew_derivative, coefficient_off_star p q r h n m hout,
      mul_zero, map_zero]
  refine ⟨killCompl (free v) (geometricSkew p q r h v), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact (mem_filter.mp (hs d hd hw)).2

/-- The actual canonical multiplier's corner is the skew component on shell. -/
theorem multiplier_corner [CharZero K] (p q r : K) (hn : p*q*r ≠ 0) (h : Col → K)
    (v : CubeVertex) :
    FormalLinearCharts.pull p q r v
      (pderiv v (FormalLinearGluing.geometricAction p q r h)) =
      FormalLinearCharts.pull p q r v (geometricSkew p q r h v) := by
  obtain ⟨n, rfl⟩ := FormalBKPCharts.vertex_bijective.2 v
  rw [FormalLinearGluing.geometricAction, map_neg,
    FormalLinearGluing.derivative_vertex_rename, FormalLinearGluing.action_derivative]
  have hz (f : Fin 8) : FormalLinearCharts.pull p q r (vertex n)
      (rename vertex (FormalLinearGluing.ambientResidual p q r f)) = 0 := by
    have he : rename vertex (FormalLinearGluing.ambientResidual p q r f) =
        FormalLinearCharts.embed p q r f FormalLinearCharts.equation := by
      rw [← FormalLinearGluing.rename_residual, rename_rename]
      have hs : vertex ∘ FormalLinearMultiplier.maskSlot f = slot f :=
        funext (FormalLinearMultiplier.maskSlot_compatible f)
      simp only [hs]
      change rename (slot f) (FormalLinearMultiplier.residual p q r f) = _
      rw [← rescale_equation p q r f]
      simp only [FormalLinearCharts.embed, AlgHom.comp_apply, rescaleAlgHom_apply]
      rfl
    rw [he]
    exact FormalLinearCharts.pull_solution p q r hn (vertex n) f
  simp only [map_sub, map_sum, map_mul, hz, mul_zero, sum_const_zero,
    sub_zero, map_neg, geometricSkew, show vertexEquiv.symm (vertex n) = n from
      vertexEquiv.symm_apply_apply n]

/-- The derivative of a potential action is free-star local by square support. -/
theorem potentialAction_local (p q r : K) (M : Fin 8 → FormalCell.Series K)
    (hM : ∀ f, FormalCell.Potential (M f)) (v : CubeVertex) :
    ∃ S : FormalCorner.Star K,
      pderiv v (potentialAction p q r M) = rename (free v) S := by
  choose S hS using fun f ↦ FormalLinearCharts.potential_local p q r v f (M f) (hM f)
  refine ⟨∑ f, faceSign (K := K) (facet f) • S f, ?_⟩
  simp only [potentialAction, map_sum, Derivation.map_smul, map_smul, hS]

/-- Local density decompositions turn actual stationarity into the sum of a
skew component and an ambient potential derivative, before proving gluing. -/
theorem restricted_skew_gradient [CharZero K] (p q r : K) (hn : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K)
    (hc : ∀ v, FormalLinearCharts.pull p q r v (pderiv v (originalAction L)) = 0)
    (H : Fin 8 → Fin 3 → K) (M : Fin 8 → FormalCell.Series K)
    (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K)
    (he : ∀ f, normalize p q r (L f) = FormalLinearCell.multiplier (H f) + M f +
      C (c f) + FormalLinearCell.equation ^ 2 * g f) (v : CubeVertex) :
    FormalLinearCharts.pull p q r v
      (geometricSkew p q r (assemble H) v + pderiv v (potentialAction p q r M)) = 0 := by
  have hf (f : Fin 8) : FormalLinearCharts.pull p q r v
      (pderiv v (FormalLinearCharts.embed p q r f (normalize p q r (L f)))) =
        FormalLinearCharts.pull p q r v (pderiv v
          (FormalLinearCharts.embed p q r f (FormalLinearCell.multiplier (H f) + M f))) := by
    apply sub_eq_zero.mp
    simpa only [map_sub] using chart_derivative_zero p q r hn f _
      (decomposition_derivatives _ _ _ _ _ (he f)) v
  have ha : FormalLinearCharts.pull p q r v (pderiv v (originalAction L)) =
      FormalLinearCharts.pull p q r v (pderiv v
        (potentialAction p q r (fun f ↦ FormalLinearCell.multiplier (H f) + M f))) := by
    rw [← action_normalize p q r hn]
    simp only [potentialAction, map_sum, Derivation.map_smul, map_smul, hf]
  have hact : potentialAction p q r (fun f ↦ FormalLinearCell.multiplier (H f) + M f) =
      FormalLinearGluing.geometricAction p q r (assemble H) + potentialAction p q r M := by
    rw [FormalLinearGluing.geometricAction_eq]
    simp only [potentialAction, map_add, smul_add, sum_add_distrib, embed_multiplier,
      smul_eq_C_mul]
  rw [hact, map_add, map_add, multiplier_corner p q r hn, ← map_add] at ha
  exact ha.symm.trans (hc v)

/-- Concrete free-star identity upgrades the on-chart relation to an ambient one. -/
theorem ambient_skew_gradient [CharZero K] (p q r : K) (h : Col → K)
    (M : Fin 8 → FormalCell.Series K) (hM : ∀ f, FormalCell.Potential (M f))
    (hc : ∀ v, FormalLinearCharts.pull p q r v
      (geometricSkew p q r h v + pderiv v (potentialAction p q r M)) = 0) (v : CubeVertex) :
    geometricSkew p q r h v + pderiv v (potentialAction p q r M) = 0 := by
  obtain ⟨S, hS⟩ := geometricSkew_local p q r h v
  obtain ⟨T, hT⟩ := potentialAction_local p q r M hM v
  have he : geometricSkew p q r h v + pderiv v (potentialAction p q r M) =
      rename (free v) (S + T) := by rw [map_add, hS, hT]
  have hz : S + T = 0 := by
    have hh := hc v
    rw [he, FormalLinearCharts.free_identity] at hh
    exact hh
  rw [he, hz, map_zero]

/-- A skew form which is an ambient gradient vanishes; mixed partials are
symmetric while its derivative matrix is antisymmetric and its constant is zero. -/
theorem skew_gradient_zero [CharZero K] (p q r : K) (h : Col → K) (P : Ambient K)
    (he : ∀ v, geometricSkew p q r h v + pderiv v P = 0) :
    (∀ v, geometricSkew p q r h v = 0) ∧ (∀ v, pderiv v P = 0) := by
  have hd (v w : CubeVertex) : pderiv w (geometricSkew p q r h v) = 0 := by
    have e1 := congrArg (pderiv w) (he v)
    have e2 := congrArg (pderiv v) (he w)
    simp only [map_add, map_zero] at e1 e2
    rw [geometricSkew_antisymmetric p q r h w v,
      formalPderiv_comm v w] at e2
    have htwo : (2 : Ambient K) ≠ 0 := by
      intro hz
      have hc : (C (2 : K) : Ambient K) = C 0 := by
        simpa only [map_ofNat, map_zero] using hz
      have hz' := C_injective hc
      norm_num at hz'
    apply (mul_eq_zero.mp ?_).resolve_left htwo
    linear_combination e1 - e2
  have hz (v : CubeVertex) : geometricSkew p q r h v = 0 := by
    apply MvPowerSeries.pderiv.ext
    · intro w
      rw [hd, map_zero]
    · simp [geometricSkew_constant]
  exact ⟨hz, fun v ↦ by simpa only [hz v, zero_add] using he v⟩

/-- Vanishing of the geometric skew is exactly membership in the original census
kernel; the coordinate equivalence loses no coefficient. -/
theorem kernel_of_geometricSkew_zero [CharZero K] (p q r : K) (h : Col → K)
    (hh : ∀ v, geometricSkew p q r h v = 0) :
    h ∈ FormalCensusLinear.censusKernel p q r := by
  apply (FormalLinearGluing.kernel_iff_globalSkew p q r h).mpr
  intro n
  have he := hh (vertex n)
  simp only [geometricSkew, show vertexEquiv.symm (vertex n) = n from
    vertexEquiv.symm_apply_apply n, neg_eq_zero] at he
  apply rename_injective
    (⟨vertex, FormalBKPCharts.vertex_bijective.1⟩ : Fin 16 ↪ CubeVertex)
  simpa only [Function.Embedding.coeFn_mk, map_zero] using he

/-- Every original stationary density tuple has a genuine census-kernel
multiplier representative and one common supported horizontal boundary. -/
theorem linear_spanning [CharZero K] (p q r : K) (hn : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K)
    (hc : ∀ v, FormalLinearCharts.pull p q r v
      (pderiv v (∑ f, faceSign (K := K) (facet f) • rename (slot f) (L f))) = 0) :
    ∃ h : FormalCensusLinear.censusKernel p q r,
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, rename (slot f) (L f - FormalLinearMultiplier.faceDensity p q r h.val f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          rename (slot f) (FormalLinearMultiplier.residual p q r f ^ 2 * g f) := by
  obtain ⟨H, M, c, g, hM, he⟩ := local_decompositions p q r hn L hc
  have hr := restricted_skew_gradient p q r hn L hc H M c g he
  have ha := ambient_skew_gradient p q r (assemble H) M hM hr
  obtain ⟨hsk, hgrad⟩ := skew_gradient_zero p q r (assemble H) (potentialAction p q r M) ha
  have hk := kernel_of_geometricSkew_zero p q r (assemble H) hsk
  have hconst : potentialAction p q r M = C (constantCoeff (potentialAction p q r M)) := by
    apply MvPowerSeries.pderiv.ext
    · intro v
      rw [hgrad, pderiv_C]
    · simp
  let A := FormalLinearCharts.coordinates p q r hn
  have hloc (f : ThreeFace) : StencilExactnessSeries.Supported (threeFaceVertices f)
      (ambientFaces A M f) := by
    simpa only [ambientFaces, facet_inverse] using
      A.local_series (faceEquiv.symm f) (M (faceEquiv.symm f))
  rw [potentialAction_eq_top p q r hn] at hconst
  obtain ⟨m, b, hm, hb, _⟩ := StencilExactnessSeries.stencil_exactness_series
    (ambientFaces A M) hloc _ hconst
  refine ⟨⟨assemble H, hk⟩, m, fun f ↦ b (facet f) + c f,
    fun f ↦ rescale (FormalLinearCharts.slope p q r) (g f), hm, ?_⟩
  intro f
  have hMf := hb (facet f)
  simp only [ambientFaces, inverse_facet, A, FormalLinearCharts.coordinates] at hMf
  have hLf := congrArg (FormalLinearCharts.embed p q r f) (he f)
  rw [embed_normalize p q r hn] at hLf
  simp only [map_add, map_mul, map_pow, embed_multiplier] at hLf
  have hC : FormalLinearCharts.embed p q r f (C (c f)) = C (c f) :=
    (FormalLinearCharts.embed p q r f).commutes (c f)
  have hQ : FormalLinearCharts.embed p q r f FormalLinearCell.equation =
      rename (slot f) (FormalLinearMultiplier.residual p q r f) := by
    simp only [FormalLinearCharts.embed, AlgHom.comp_apply, rescaleAlgHom_apply,
      rescale_equation p q r f, FormalBKPCharts.slotEmbedding_coe]
  rw [hC, hQ, hMf] at hLf
  simp only [map_sub, map_mul, map_pow, map_add]
  change rename (slot f) (L f) -
    rename (slot f) (FormalLinearMultiplier.faceDensity p q r (assemble H) f) = _
  rw [hLf]
  simp only [FormalLinearCharts.embed, AlgHom.comp_apply, rescaleAlgHom_apply,
    FormalBKPCharts.slotEmbedding_coe]
  ring

open FormalLinearQuotient

variable [CharZero K]

/-- The chart equations defining the quotient give exactly the input to `linear_spanning`. -/
theorem spanning (p q r : K) (hn : p * q * r ≠ 0) : Spanning p q r := by
  intro L hL
  exact linear_spanning p q r hn L ((mem_solution p q r L).mp hL)

/-- The canonical multiplier realization identifies the census kernel with the
actual quotient of stationary formal densities in original coordinates. -/
def censusEquiv (p q r : K) (hn : p * q * r ≠ 0) :
    FormalCensusLinear.censusKernel p q r ≃ₗ[K] SolutionQuotient p q r :=
  kernelEquiv p q r hn (spanning p q r hn)

/-- **Formal linear census.** The quotient is finite dimensional of the stated
indicator dimension. Each stationary density has a unique kernel coefficient
vector modulo one supported boundary, constants and local residual squares. -/
theorem linear_density_census [DecidableEq K] (p q r : K) (hn : p * q * r ≠ 0) :
    FiniteDimensional K (SolutionQuotient p q r) ∧
    Module.finrank K (SolutionQuotient p q r) = LinearCensusFormula.linearCensusCount p q r ∧
    ∀ L : solution p q r, ∃! h : FormalCensusLinear.censusKernel p q r,
      Trivial p q r (L.val - densityMap p q r h.val) := by
  have hs := spanning p q r hn
  exact ⟨quotient_finiteDimensional p q r hn hs, quotient_finrank p q r hn hs,
    existsUnique_representative p q r hn hs⟩

end IntegrableSystems.Variational.VBKP.FormalLinearSpanning
