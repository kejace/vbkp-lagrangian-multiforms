module

public import IntegrableSystems.Variational.VBKP.FormalLinearQuotient
public import IntegrableSystems.Variational.VBKP.FormalBinomialCoordinates

/-!
# Supported exponential transport of the actual binomial corner equations

All coordinates are centered at an arbitrary torus solution of the eight actual
binomials. The corner operator differentiates the original signed action before
pulling back by the exponential map and the concrete linear star charts. Face
embeddings and the common horizontal boundary commute with this coordinate map.
No spanning or analytic assumption is used in this module.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalBinomialTransport

open Finset MvPowerSeries FormalCorner FormalBinomialCensus
open FormalBinomialCoordinates
open FormalLinearQuotient (Densities SupportedTwo)

variable {K : Type*} [Field K] [CharZero K]

/-- Exponential coordinates commute with arbitrary finite variable embeddings. -/
theorem coordinates_rename {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : σ → τ) (a : τ → K) (ha : ∀ i, a i ≠ 0) (R : MvPowerSeries σ K) :
    coordinates a ha (rename e R) =
      rename e (coordinates (a ∘ e) (fun i ↦ ha (e i)) R) := by
  rw [coordinates_apply, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp e) (hasSubst_expVars a)]
  rw [coordinates_apply, rename_eq_subst,
    subst_comp_subst_apply (hasSubst_expVars (a ∘ e)) (HasSubst.X_comp e)]
  congr 1
  funext i
  simp only [Function.comp_apply, subst_X (hasSubst_expVars a)]
  simp only [expVars]
  rw [subst_mul (HasSubst.X_comp e), subst_C,
    subst_sub (HasSubst.X_comp e), subst_expAt _ (by simp) _ (HasSubst.X_comp e)]
  rw [subst_X (HasSubst.X_comp e)]
  have hone : subst (X ∘ e) (1 : MvPowerSeries σ K) =
      (1 : MvPowerSeries τ K) :=
    by rw [← coe_substAlgHom (HasSubst.X_comp e), map_one]
  rw [hone]
  rfl

/-- The inverse logarithmic coordinates commute with the same embeddings. -/
theorem inverse_rename {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : σ → τ) (a : τ → K) (ha : ∀ i, a i ≠ 0) (R : MvPowerSeries σ K) :
    (coordinates a ha).symm (rename e R) =
      rename e ((coordinates (a ∘ e) (fun i ↦ ha (e i))).symm R) := by
  apply (coordinates a ha).injective
  rw [AlgEquiv.apply_symm_apply, coordinates_rename, AlgEquiv.apply_symm_apply]

/-- Exponential coordinates preserve each geometric vertex support. -/
theorem coordinates_supported {σ : Type*} [Fintype σ]
    (a : σ → K) (ha : ∀ i, a i ≠ 0) (s : Set σ) (R : MvPowerSeries σ K)
    (hR : StencilExactnessSeries.Supported s R) :
    StencilExactnessSeries.Supported s (coordinates a ha R) := by
  classical
  let e : s ↪ σ := Function.Embedding.subtype _
  have he : rename e (killCompl e R) = R :=
    FormalCorner.rename_killCompl_of_support e R (by simpa [e, StencilExactnessSeries.Supported] using hR)
  rw [← he, coordinates_rename]
  intro d hd i hi
  by_contra hn
  have hr : d ∉ Set.range (Finsupp.mapDomain e) := by
    rintro ⟨b, rfl⟩
    exact (Finsupp.mem_support_iff.mp hi)
      (Finsupp.mapDomain_of_notMem_range b i (by simpa [e] using hn))
  exact hd (coeff_rename_eq_zero e _ hr)

/-- Support also survives the inverse logarithmic substitution. -/
theorem inverse_supported {σ : Type*} [Fintype σ]
    (a : σ → K) (ha : ∀ i, a i ≠ 0) (s : Set σ) (R : MvPowerSeries σ K)
    (hR : StencilExactnessSeries.Supported s R) :
    StencilExactnessSeries.Supported s ((coordinates a ha).symm R) := by
  classical
  let e : s ↪ σ := Function.Embedding.subtype _
  have he : rename e (killCompl e R) = R :=
    FormalCorner.rename_killCompl_of_support e R (by simpa [e, StencilExactnessSeries.Supported] using hR)
  rw [← he, inverse_rename]
  intro d hd i hi
  by_contra hn
  have hr : d ∉ Set.range (Finsupp.mapDomain e) := by
    rintro ⟨b, rfl⟩
    exact (Finsupp.mem_support_iff.mp hi)
      (Finsupp.mapDomain_of_notMem_range b i (by simpa [e] using hn))
  exact hd (coeff_rename_eq_zero e _ hr)

/-- A base point on all eight binomial faces, with the geometric slot ordering. -/
def BaseSolution (c : Fin 7) (κ : K) (a : CubeVertex → K) : Prop :=
  ∀ f, binomial c κ (a ∘ FormalBKPCharts.slot f) = 0

variable (c : Fin 7) (κ : K) (a : CubeVertex → K) (ha : ∀ i, a i ≠ 0)

/-- The original centered local quartic constraint. -/
def constraint (f : Fin 8) : FormalCell.Series K :=
  binomial c (C κ) (fun i ↦ C (a (FormalBKPCharts.slot f i)) + X i)

/-- Ambient exponential coordinate equivalence. -/
def ambient : Ambient K ≃ₐ[K] Ambient K := coordinates a ha

/-- Local coordinate equivalences, using the restriction of the same base point. -/
def faceCoordinates (f : Fin 8) : FormalCell.Series K ≃ₐ[K] FormalCell.Series K :=
  coordinates (a ∘ FormalBKPCharts.slot f) (fun _ ↦ ha _)

/-- Coordinate change of all eight local densities. -/
def densities : Densities K ≃ₗ[K] Densities K :=
  LinearEquiv.piCongrRight fun f ↦ (faceCoordinates a ha f).toLinearEquiv

/-- The geometric face embedding commutes with exponential coordinate change. -/
theorem face_commutes (f : Fin 8) (R : FormalCell.Series K) :
    ambient a ha (rename (FormalBKPCharts.slot f) R) =
      rename (FormalBKPCharts.slot f) (faceCoordinates a ha f R) :=
  coordinates_rename _ a ha R

/-- The signed original action commutes with the ambient coordinate change. -/
theorem action_commutes (L : Densities K) :
    FormalLinearQuotient.action (densities a ha L) =
      ambient a ha (FormalLinearQuotient.action L) := by
  simp only [FormalLinearQuotient.action, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_smul, FormalLinearQuotient.embed]
  exact sum_congr rfl (fun f _ ↦ congrArg (fun R ↦ faceSign (K := K) (facet f) • R)
    (face_commutes a ha f (L f)).symm)

/-- Original-coordinate star pullback: first exponentiate, then use the actual
linear star chart at the corresponding parameters. -/
def pull (v : CubeVertex) : Ambient K →ₐ[K] FormalCorner.Star K :=
  (FormalLinearCharts.pull (parameters c 0) (parameters c 1) (parameters c 2) v).comp
    (ambient a ha).toAlgHom

/-- Original-coordinate corner operator; the derivative is taken before pullback. -/
def cornerMap : Densities K →ₗ[K] (CubeVertex → FormalCorner.Star K) where
  toFun L v := pull c a ha v (pderiv v (FormalLinearQuotient.action L))
  map_add' L M := by ext v; simp
  map_smul' k L := by ext v; simp

/-- Actual binomial stationary densities. -/
def solution : Submodule K (Densities K) := (cornerMap c a ha).ker

/-- The original-coordinate stationarity equations. -/
theorem mem_solution (L : Densities K) :
    L ∈ solution c a ha ↔
      ∀ v, pull c a ha v (pderiv v (FormalLinearQuotient.action L)) = 0 :=
  funext_iff

include ha in
/-- Diagonal Jacobian factors remain units on every concrete star chart. -/
theorem chart_jacobian_unit (v : CubeVertex) :
    IsUnit (FormalLinearCharts.pull (parameters c 0) (parameters c 1) (parameters c 2) v
      (C (a v) * expAt (X v))) :=
  (isUnit_jacobian a ha v).map _

/-- Chain rule relating the two actual corner operators. -/
theorem corner_transport (L : Densities K) (v : CubeVertex) :
    FormalLinearQuotient.cornerMap (parameters c 0) (parameters c 1) (parameters c 2)
      (densities a ha L) v =
      FormalLinearCharts.pull (parameters c 0) (parameters c 1) (parameters c 2) v
        (C (a v) * expAt (X v)) * cornerMap c a ha L v := by
  change FormalLinearCharts.pull _ _ _ v (pderiv v
    (FormalLinearQuotient.action (densities a ha L))) = _
  rw [action_commutes]
  change FormalLinearCharts.pull _ _ _ v (pderiv v
    (coordinates a ha (FormalLinearQuotient.action L))) = _
  rw [coordinates_chain_rule, map_mul]
  rfl

/-- Stationarity is transported in both directions, for every original density. -/
theorem solution_transport (L : Densities K) :
    densities a ha L ∈ FormalLinearQuotient.solution
      (parameters c 0) (parameters c 1) (parameters c 2) ↔ L ∈ solution c a ha := by
  change FormalLinearQuotient.cornerMap _ _ _ (densities a ha L) = 0 ↔ _
  rw [funext_iff]
  simp only [Pi.zero_apply, corner_transport]
  rw [zero_unit_diagonal _ _ (chart_jacobian_unit c a ha)]
  exact (mem_solution c a ha L).symm

/-- The unit in the exact factorization of each original binomial constraint. -/
def factor (f : Fin 8) : FormalCell.Series K :=
  residualUnit c (a ∘ FormalBKPCharts.slot f) X * C (residualSign c)

include ha in
/-- Every local factor is a unit at the arbitrary torus base point. -/
theorem factor_unit (f : Fin 8) : IsUnit (factor c a f) :=
  (isUnit_residualUnit c _ (fun _ ↦ ha _) X (by simp)).mul (isUnit_residualSign c)

/-- The local quartic pulls back to a unit times the actual linear residual. -/
theorem constraint_factor (hbase : BaseSolution c κ a) (f : Fin 8) :
    faceCoordinates a ha f (constraint c κ a f) = factor c a f *
      FormalLinearMultiplier.residual (parameters c 0) (parameters c 1) (parameters c 2) f := by
  calc
    _ = binomial c (C κ) (torusCoords (a ∘ FormalBKPCharts.slot f) X) :=
      coordinates_binomial _ (fun _ ↦ ha _) c κ
    _ = _ := by
      rw [binomial_linear_factor c κ _ (hbase f) X (by simp),
        FormalLinearMultiplier.residual_eq_ell]
      rfl

/-- These charts solve all eight actual centered quartic constraints. -/
theorem pull_constraint (hbase : BaseSolution c κ a) (v : CubeVertex) (f : Fin 8) :
    pull c a ha v (rename (FormalBKPCharts.slot f) (constraint c κ a f)) = 0 := by
  change FormalLinearCharts.pull _ _ _ v (ambient a ha _) = 0
  rw [face_commutes, constraint_factor c κ a ha hbase, map_mul, map_mul,
    FormalLinearQuotient.pull_residual _ _ _ (parameters_nonzero c), mul_zero]

/-- The same common horizontal boundary transports, with all square supports. -/
theorem boundary_commutes (m : TwoFace → Ambient K) (f : ThreeFace) :
    ambient a ha (StencilExactnessSeries.boundaryTwo (K := K) m f) =
      StencilExactnessSeries.boundaryTwo (K := K) (fun t ↦ ambient a ha (m t)) f :=
  StencilExactnessSeries.map_boundaryTwo (ambient a ha).toLinearMap m f

/-- Common square support is preserved in both directions. -/
theorem supportedTwo_transport (m : TwoFace → Ambient K) :
    SupportedTwo (fun t ↦ ambient a ha (m t)) ↔ SupportedTwo m := by
  constructor
  · intro hm t
    simpa [ambient] using inverse_supported a ha _ _ (hm t)
  · intro hm t
    exact coordinates_supported a ha _ _ (hm t)

end IntegrableSystems.Variational.VBKP.FormalBinomialTransport
