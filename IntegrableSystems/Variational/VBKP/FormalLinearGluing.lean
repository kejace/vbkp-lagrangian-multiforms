module

public import IntegrableSystems.Variational.VBKP.FormalLinearMultiplier

/-!
# The linear census kernel gives formal multiplier corner solutions

This module compares the actual matrix `FormalCensusLinear.Z` with the global
skew supported derivative of the canonical linear multipliers. All sixteen
corners vanish modulo the eight linear residuals. Restrictions may take values
in any commutative `K`-algebra: no chart construction is needed.

The sign in `Z` is the negative of `FormalCorner.faceSign`. Both conventions
therefore give identical cancellation and corner stationarity statements.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalLinearGluing

open Finset MvPowerSeries FormalLinearMultiplier
open FormalCensusLinear (Col bit character normal other Eligible rowPair)

variable {K : Type*} [Field K]

/-- Membership in a labelled facet, in the existing binary-mask convention. -/
def OnFacet (f : Fin 8) (v : Fin 16) : Prop := bit v (direction f) = (side f).val

instance (f : Fin 8) (v : Fin 16) : Decidable (OnFacet f v) := inferInstanceAs
  (Decidable (bit v (direction f) = (side f).val))

/-- The boundary sign used in the census matrix. -/
def epsilon (f : Fin 8) : K := (-1) ^ (direction f).val * (-1) ^ (side f).val

/-- The normal covector extended by zero away from its own facet. -/
def ambientNormal (p q r : K) (f : Fin 8) (v : Fin 16) : K :=
  if OnFacet f v then normal p q r (direction f) v else 0

/-- The ambient face residual. -/
def ambientResidual (p q r : K) (f : Fin 8) : MvPowerSeries (Fin 16) K :=
  linear (ambientNormal p q r f)

/-- The ambient canonical multiplier density, still supported on its facet. -/
def ambientDensity (p q r : K) (h : Col → K) (f : Fin 8) : MvPowerSeries (Fin 16) K :=
  density (ambientNormal p q r f) (rho h f)

/-- The alternating action of the eight explicit multiplier densities. -/
def action (p q r : K) (h : Col → K) : MvPowerSeries (Fin 16) K :=
  ∑ f, C (epsilon f) * ambientDensity p q r h f

/-- The full signed skew coefficient at an ordered pair of vertices. -/
def coefficient (p q r : K) (h : Col → K) (v w : Fin 16) : K :=
  ∑ f, epsilon f * ambientNormal p q r f v * ambientNormal p q r f w *
    (rho h f v - rho h f w)

/-- The actual global extended skew derivative, a sixteen-component formal form. -/
def globalSkew (p q r : K) (h : Col → K) (v : Fin 16) : MvPowerSeries (Fin 16) K :=
  linear (fun w ↦ (2 : K)⁻¹ * coefficient p q r h v w)

/-- The direction and side of a column agree with its unique supporting facet. -/
theorem columnFace_coordinates (c : Col) :
    direction (columnFace c) = other c.1 c.2.1 ∧ side (columnFace c) = c.2.2 := by
  obtain ⟨k, j, s⟩ := c
  fin_cases k <;> fin_cases j <;> fin_cases s <;> decide

/-- Entry formula (G), extended to arbitrary ordered pairs. -/
def entry (p q r : K) (v w : Fin 16) (c : Col) : K :=
  let l := other c.1 c.2.1
  if bit v l = bit w l ∧ bit v l = c.2.2.val then
    (-1) ^ l.val * FormalCensusLinear.z v l * normal p q r l v * normal p q r l w *
      (character l c.1 v - character l c.1 w)
  else 0

/-- A column's facewise contribution is exactly its matrix coefficient. -/
theorem entry_eq_face (p q r : K) (v w : Fin 16) (c : Col) :
    entry p q r v w c = epsilon (columnFace c) *
      ambientNormal p q r (columnFace c) v * ambientNormal p q r (columnFace c) w *
      (character (other c.1 c.2.1) c.1 v - character (other c.1 c.2.1) c.1 w) := by
  obtain ⟨hl, hs⟩ := columnFace_coordinates c
  dsimp [entry]
  simp only [ambientNormal, OnFacet, epsilon, hl, hs, FormalCensusLinear.z]
  by_cases hv : bit v (other c.1 c.2.1) = c.2.2.val
  · by_cases hw : bit w (other c.1 c.2.1) = c.2.2.val
    · simp [hv, hw]
    · simp [hv, hw, Ne.symm hw]
  · simp [hv]

/-- Expanding the pair characters gives exactly the original matrix-column sum. -/
theorem coefficient_eq_columns (p q r : K) (h : Col → K) (v w : Fin 16) :
    coefficient p q r h v w = ∑ c, entry p q r v w c * h c := by
  simp only [coefficient, rho, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single (columnFace c)]
  · simp only [ite_true, entry_eq_face]
    ring
  · intro f _ hf
    have hc : columnFace c ≠ f := Ne.symm hf
    simp [hc]
  · simp

/-- On the eighty enumerated pairs the global coefficient is precisely `Z*h`. -/
theorem coefficient_row (p q r : K) (h : Col → K) (e : Fin 80) :
    coefficient p q r h (rowPair e).1 (rowPair e).2 = FormalCensusLinear.glue p q r h e := by
  rw [coefficient_eq_columns]
  rfl

/-- Ordered coefficients are antisymmetric, including all noneligible pairs. -/
theorem coefficient_swap (p q r : K) (h : Col → K) (v w : Fin 16) :
    coefficient p q r h w v = -coefficient p q r h v w := by
  simp only [coefficient, ← sum_neg_distrib]
  apply sum_congr rfl
  intro f _
  ring

/-- No column contributes outside the eighty pairs and their reversals.
For distance three the even pair characters agree; distance four shares no facet. -/
theorem entry_off_pairs [CharZero K] (p q r : K) (v w : Fin 16) (c : Col)
    (he : ¬Eligible v w) (hr : ¬Eligible w v) : entry p q r v w c = 0 := by
  have hc : ∀ v w : Fin 16, ∀ c : Col,
      ¬Eligible v w → ¬Eligible w v →
      bit v (other c.1 c.2.1) = bit w (other c.1 c.2.1) →
      character (K := ℚ) (other c.1 c.2.1) c.1 v =
        character (other c.1 c.2.1) c.1 w := by
    unfold Eligible
    decide +kernel
  dsimp [entry]
  split_ifs with hp
  · have hh := congrArg (fun x : ℚ ↦ (x : K)) (hc v w c he hr hp.1)
    have hchar : character (other c.1 c.2.1) c.1 v =
        character (K := K) (other c.1 c.2.1) c.1 w := by
      simpa only [character_cast] using hh
    rw [hchar, sub_self, mul_zero]
  · rfl

/-- The enumerated equations are equivalent to cancellation at every ordered
pair. This proves both directions without a residual or chart hypothesis. -/
theorem kernel_iff_coefficients [CharZero K] (p q r : K) (h : Col → K) :
    h ∈ FormalCensusLinear.censusKernel p q r ↔ ∀ v w, coefficient p q r h v w = 0 := by
  rw [FormalCensusLinear.mem_censusKernel]
  constructor
  · intro hh v w
    by_cases hv : Eligible v w
    · obtain ⟨e, he⟩ := (FormalCensusLinear.rowPair_complete.2 v w).mp hv
      simpa only [congrArg Prod.fst he, congrArg Prod.snd he] using
        (coefficient_row p q r h e).trans (hh e)
    · by_cases hw : Eligible w v
      · obtain ⟨e, he⟩ := (FormalCensusLinear.rowPair_complete.2 w v).mp hw
        have hz : coefficient p q r h w v = 0 := by
          simpa only [congrArg Prod.fst he, congrArg Prod.snd he] using
            (coefficient_row p q r h e).trans (hh e)
        rw [coefficient_swap] at hz
        exact neg_eq_zero.mp hz
      · rw [coefficient_eq_columns]
        apply sum_eq_zero
        intro c _
        rw [entry_off_pairs p q r v w c hv hw, zero_mul]
  · intro hh e
    rw [← coefficient_row]
    exact hh _ _

/-- The original `Z` kernel is exactly cancellation of the global formal skew
representative, rather than merely a necessary list of selected coefficients. -/
theorem kernel_iff_globalSkew [CharZero K] (p q r : K) (h : Col → K) :
    h ∈ FormalCensusLinear.censusKernel p q r ↔ ∀ v, globalSkew p q r h v = 0 := by
  rw [kernel_iff_coefficients]
  simp only [globalSkew, linear_eq_zero]
  constructor
  · intro hh v w
    rw [hh, mul_zero]
  · intro hh v w
    exact (mul_eq_zero.mp (hh v w)).resolve_left (inv_ne_zero (by norm_num))

/-- Summing the actual face representatives gives the global skew series. -/
theorem globalSkew_eq_sum (p q r : K) (h : Col → K) (v : Fin 16) :
    globalSkew p q r h v = ∑ f, C (epsilon f) *
      skew (ambientNormal p q r f) (rho h f) v := by
  simp only [globalSkew, coefficient, skew, linear, mul_sum, map_sum, sum_mul,
    map_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro f _
  simp only [map_sub]
  ring

/-- An explicit residual-ideal expression for every ambient corner derivative. -/
theorem action_derivative [CharZero K] (p q r : K) (h : Col → K) (v : Fin 16) :
    pderiv v (action p q r h) = globalSkew p q r h v -
      ∑ f, C (epsilon f * ambientNormal p q r f v * rho h f v) * ambientResidual p q r f := by
  rw [globalSkew_eq_sum]
  simp only [action, map_sum, Derivation.leibniz, pderiv_C,
    ambientDensity, derivative_density, ambientResidual, ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  simp only [map_mul]
  ring

/-- All sixteen corners vanish under every formal restriction killing the eight
residuals. This is sufficiency for the constructed multiplier densities. -/
theorem kernel_corners [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    (p q r : K) (h : Col → K) (hh : h ∈ FormalCensusLinear.censusKernel p q r)
    (φ : MvPowerSeries (Fin 16) K →ₐ[K] A)
    (hQ : ∀ f, φ (ambientResidual p q r f) = 0) (v : Fin 16) :
    φ (pderiv v (action p q r h)) = 0 := by
  rw [action_derivative, (kernel_iff_globalSkew p q r h).mp hh v]
  simp [map_sum, hQ]

/-- The same action restricts to zero, so closure and normalization are literal. -/
theorem action_restricts_zero {A : Type*} [CommRing A] [Algebra K A]
    (p q r : K) (h : Col → K) (φ : MvPowerSeries (Fin 16) K →ₐ[K] A)
    (hQ : ∀ f, φ (ambientResidual p q r f) = 0) : φ (action p q r h) = 0 := by
  have hz (f : Fin 8) : φ (ambientDensity p q r h f) = 0 :=
    density_mod_residual φ _ _ (hQ f)
  simp [action, hz]

/-- Summation in the local slot order is exactly summation over facet vertices. -/
theorem sum_slots {A : Type*} [AddCommMonoid A] (f : Fin 8) (a : Fin 16 → A) :
    ∑ i : Fin 8, a (maskSlot f i) = ∑ v : Fin 16, if OnFacet f v then a v else 0 := by
  fin_cases f <;>
    simp [maskSlot, OnFacet, direction, side, O2CensusGluing.faceSlots,
      O2CensusGluing.lowerSlots, bit, Fin.sum_univ_succ] <;> abel

/-- Renaming an arbitrary local linear form gives its extension by zero away
from its facet. In particular the identity uses the actual formal slot order. -/
theorem rename_linear_slots (f : Fin 8) (a : Fin 16 → K) :
    rename (maskSlot f) (linear (fun i ↦ a (maskSlot f i))) =
      linear (fun v ↦ if OnFacet f v then a v else 0) := by
  simp only [linear, map_sum, map_mul, rename_C, rename_X]
  rw [sum_slots f (fun v ↦ C (a v) * X v)]
  apply sum_congr rfl
  intro v _
  split_ifs <;> simp

/-- The ambient residual is the embedding of the original eight-slot residual. -/
theorem rename_residual (p q r : K) (f : Fin 8) :
    rename (maskSlot f) (residual p q r f) = ambientResidual p q r f := by
  exact rename_linear_slots f (normal p q r (direction f))

/-- The ambient density is exactly the embedding of the constructed local
linear multiplier times linear residual, not an unrelated ambient solution. -/
theorem rename_faceDensity (p q r : K) (h : Col → K) (f : Fin 8) :
    rename (maskSlot f) (faceDensity p q r h f) = ambientDensity p q r h f := by
  simp only [faceDensity, density, multiplier, map_mul, rename_C]
  change C (- (2 : K)⁻¹) * rename (maskSlot f)
      (linear (fun i ↦ (normal p q r (direction f) (maskSlot f i)) *
        rho h f (maskSlot f i))) * rename (maskSlot f) (residual p q r f) = _
  rw [rename_linear_slots f (fun v ↦ normal p q r (direction f) v * rho h f v),
    rename_residual]
  simp only [ambientDensity, density, multiplier, ambientResidual, ambientNormal]
  congr 2
  apply congrArg linear
  funext v
  split_ifs <;> simp

/-- The literal action assembled from the eight local densities. -/
theorem action_eq_local (p q r : K) (h : Col → K) :
    action p q r h = ∑ f, C (epsilon f) * rename (maskSlot f) (faceDensity p q r h f) := by
  simp only [rename_faceDensity, action]

/-- Census orientation is the negative of the geometric corner convention. -/
theorem epsilon_faceSign (f : Fin 8) :
    epsilon (K := K) f = -faceSign (FormalCorner.facet f) := by
  fin_cases f <;> norm_num [epsilon, direction, side, FormalCorner.facet, faceSign]

/-- The ideal of all eight centered linear facet residuals. -/
def residualIdeal (p q r : K) : Ideal (MvPowerSeries (Fin 16) K) :=
  Ideal.span (Set.range (ambientResidual p q r))

/-- Every corner of the constructed action belongs to the residual ideal.
This gives all sixteen equations modulo the residuals without choosing charts. -/
theorem kernel_corners_mem [CharZero K] (p q r : K) (h : Col → K)
    (hh : h ∈ FormalCensusLinear.censusKernel p q r) (v : Fin 16) :
    pderiv v (action p q r h) ∈ residualIdeal p q r := by
  rw [action_derivative, (kernel_iff_globalSkew p q r h).mp hh v, zero_sub]
  apply (residualIdeal p q r).neg_mem
  apply Ideal.sum_mem
  intro f _
  apply Ideal.mul_mem_left
  exact Ideal.subset_span ⟨f, rfl⟩

/-- Every kernel vector is realized by the explicitly constructed eight formal
multiplier densities, with zero action on shell and every corner in the ideal. -/
theorem kernel_realization [CharZero K] (p q r : K) (h : Col → K)
    (hh : h ∈ FormalCensusLinear.censusKernel p q r) :
    (∀ f, faceDensity p q r h f =
      multiplier (slopes p q r f) (localRho h f) * residual p q r f) ∧
    (∀ f, FormalCell.Supported (faceSkew p q r h f)) ∧
    (∀ v, pderiv v (action p q r h) ∈ residualIdeal p q r) :=
  ⟨faceDensity_factor p q r h, faceSkew_supported p q r h, kernel_corners_mem p q r h hh⟩

/-- The geometric action in the exact `FormalCorner.Ambient` variable type. -/
def geometricAction (p q r : K) (h : Col → K) : FormalCorner.Ambient K :=
  -rename FormalBKPCharts.vertex (action p q r h)

/-- Reindexing the bitmask variables commutes with actual formal derivatives. -/
theorem derivative_vertex_rename (P : MvPowerSeries (Fin 16) K) (v : Fin 16) :
    pderiv (FormalBKPCharts.vertex v) (rename FormalBKPCharts.vertex P) =
      rename FormalBKPCharts.vertex (pderiv v P) := by
  rw [rename_eq_subst, FormalBKPCharts.substitution_chain_rule _ (by simp)]
  simp only [Function.comp_apply, pderiv_X, Pi.single_apply,
    FormalBKPCharts.vertex_bijective.1.eq_iff]
  simp [mul_ite, eq_comm, ← rename_eq_subst]

/-- The geometric action uses exactly `FormalCorner.faceSign` and its local
slot embedding, so no orientation or ordering interface remains implicit. -/
theorem geometricAction_eq (p q r : K) (h : Col → K) :
    geometricAction p q r h = ∑ f,
      C (faceSign (FormalCorner.facet f)) *
        rename (FormalBKPCharts.slot f) (faceDensity p q r h f) := by
  rw [geometricAction, action_eq_local]
  simp only [map_sum, map_mul, rename_C, rename_rename, ← sum_neg_distrib]
  apply sum_congr rfl
  intro f _
  have he : FormalBKPCharts.vertex ∘ maskSlot f = FormalBKPCharts.slot f :=
    funext (maskSlot_compatible f)
  simp only [he, epsilon_faceSign, map_neg, neg_mul, neg_neg]

/-- All sixteen geometric corner expressions vanish in any formal solution
restriction. The hypotheses impose only the eight original residuals. -/
theorem geometric_kernel_corners [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    (p q r : K) (h : Col → K) (hh : h ∈ FormalCensusLinear.censusKernel p q r)
    (φ : FormalCorner.Ambient K →ₐ[K] A)
    (hQ : ∀ f, φ (rename (FormalBKPCharts.slot f) (residual p q r f)) = 0)
    (v : CubeVertex) : φ (pderiv v (geometricAction p q r h)) = 0 := by
  obtain ⟨w, rfl⟩ := FormalBKPCharts.vertex_bijective.2 v
  rw [geometricAction, map_neg, derivative_vertex_rename, map_neg]
  have he (f : Fin 8) : rename FormalBKPCharts.vertex (ambientResidual p q r f) =
      rename (FormalBKPCharts.slot f) (residual p q r f) := by
    rw [← rename_residual, rename_rename]
    have hs : FormalBKPCharts.vertex ∘ maskSlot f = FormalBKPCharts.slot f :=
      funext (maskSlot_compatible f)
    simp only [hs]
  have hz := kernel_corners p q r h hh (φ.comp (rename FormalBKPCharts.vertex))
    (fun f ↦ by simpa only [AlgHom.comp_apply, he] using hQ f) w
  simpa only [AlgHom.comp_apply, neg_eq_zero] using hz

end IntegrableSystems.Variational.VBKP.FormalLinearGluing
