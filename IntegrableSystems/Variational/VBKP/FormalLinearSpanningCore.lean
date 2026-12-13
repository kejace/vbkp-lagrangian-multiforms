module

public import IntegrableSystems.Variational.VBKP.FormalLinearDescent
public import IntegrableSystems.Variational.VBKP.FormalLinearCell
public import IntegrableSystems.Variational.VBKP.FormalLinearGluing

/-!
# Local decomposition and character matching for linear spanning

The reciprocal slope rescaling takes densities in the original coordinates to
normalized cells. The three characters on each normalized cell are assembled
into the twenty-four columns of the census matrix. All equalities here concern
full formal series, including the original slot order and residual squares.
Global stationarity and the horizontal primitive are treated in the spanning
module.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalLinearSpanning

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (slot free)
open FormalCensusLinear (Col)

variable {K : Type*} [Field K]

/-- Diagonal normalization of a density written in the original deviations. -/
def normalize (p q r : K) (L : FormalCell.Series K) : FormalCell.Series K :=
  rescale (fun i ↦ (FormalLinearCharts.slope p q r i)⁻¹) L

/-- Rescaling back to original deviations cancels the normalization. -/
theorem rescale_normalize (p q r : K) (hn : p*q*r ≠ 0) (L : FormalCell.Series K) :
    rescale (FormalLinearCharts.slope p q r) (normalize p q r L) = L := by
  rw [normalize, rescale_rescale]
  have he : (fun i ↦ (FormalLinearCharts.slope p q r i)⁻¹) *
      FormalLinearCharts.slope p q r = 1 := by
    funext i
    exact inv_mul_cancel₀ (FormalLinearCharts.slope_ne p q r hn i)
  rw [he, rescale_one, RingHom.id_apply]

/-- Normalized embedding recovers the literal original-coordinate density. -/
theorem embed_normalize (p q r : K) (hn : p*q*r ≠ 0) (f : Fin 8)
    (L : FormalCell.Series K) :
    FormalLinearCharts.embed p q r f (normalize p q r L) = rename (slot f) L := by
  simp only [FormalLinearCharts.embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [rescale_normalize p q r hn]
  rfl

/-- The action of eight normalized face densities, with geometric orientation. -/
def potentialAction (p q r : K) (M : Fin 8 → FormalCell.Series K) : Ambient K :=
  ∑ f, faceSign (K := K) (facet f) • FormalLinearCharts.embed p q r f (M f)

/-- The action of densities in their original coordinates. -/
def originalAction (L : Fin 8 → FormalCell.Series K) : Ambient K :=
  ∑ f, faceSign (K := K) (facet f) • rename (slot f) (L f)

/-- Normalizing all faces preserves their ambient action. -/
theorem action_normalize (p q r : K) (hn : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) :
    potentialAction p q r (fun f ↦ normalize p q r (L f)) = originalAction L := by
  simp only [potentialAction, originalAction, embed_normalize p q r hn]

/-- The sum over facet labels agrees with the standard cubical top boundary. -/
theorem potentialAction_eq_top (p q r : K) (hn : p*q*r ≠ 0) (M : Fin 8 → FormalCell.Series K) :
    potentialAction p q r M = StencilExactnessSeries.boundaryTop (K := K)
      (ambientFaces (FormalLinearCharts.coordinates p q r hn) M) := by
  unfold potentialAction StencilExactnessSeries.boundaryTop ambientFaces
  exact Fintype.sum_equiv faceEquiv _ _ (fun f ↦ by simp [faceEquiv, FormalLinearCharts.coordinates])

/-- The chart corner convention is exactly the restricted derivative of the action. -/
theorem corner_action (p q r : K) (hn : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) :
    FormalLinearCharts.pull p q r v (pderiv v (potentialAction p q r L)) =
      ∑ l : Fin 4, faceSign (K := K) (l, v l) •
        FormalLinearCharts.pull p q r v (pderiv v
          (FormalLinearCharts.embed p q r (incident v l) (L (incident v l)))) := by
  have hsum : potentialAction p q r L = StencilExactnessSeries.boundaryTop (K := K)
      (ambientFaces (FormalLinearCharts.coordinates p q r hn) L) := by
    unfold potentialAction StencilExactnessSeries.boundaryTop ambientFaces
    exact Fintype.sum_equiv faceEquiv _ _ (fun f ↦ by simp [faceEquiv, FormalLinearCharts.coordinates])
  rw [hsum]
  simp only [StencilExactnessSeries.boundaryTop, map_sum, Fintype.sum_prod_type,
    ambientFaces]
  apply sum_congr rfl
  intro l _
  have hoff (b : Bool) (hb : v l ≠ b) :
      pderiv v (FormalLinearCharts.embed p q r (faceEquiv.symm (l, b))
        (L (faceEquiv.symm (l, b)))) = 0 := by
    apply derivative_off_face (FormalLinearCharts.coordinates p q r hn)
    simpa only [facet_inverse, threeFaceVertices, Set.mem_ofPred_eq] using hb
  cases hv : v l <;> simp [FormalLinearCharts.coordinates, incident, hv, hoff]

/-- Position of the omitted character direction among the three local axes.
The diagonal entries are unused, since a census column omits another direction. -/
def localIndex : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 0, 1, 2], ![0, 1, 0, 2], ![0, 1, 2, 0]]

/-- Assemble the eight local triples in the existing census column order. -/
def assemble (H : Fin 8 → Fin 3 → K) (c : Col) : K :=
  H (FormalLinearMultiplier.columnFace c)
    (localIndex (FormalCensusLinear.other c.1 c.2.1) c.1)

set_option maxHeartbeats 1600000 in
/-- Character matching includes both sides and the nonbinary O2 slot order. -/
theorem assemble_pairValue (H : Fin 8 → Fin 3 → K) (f i : Fin 8) :
    FormalLinearMultiplier.localRho (assemble H) f i =
      FormalLinearCell.pairValue (H f) i := by
  fin_cases f <;> fin_cases i <;>
    simp [FormalLinearMultiplier.localRho, FormalLinearMultiplier.rho, assemble,
      localIndex, FormalLinearMultiplier.columnFace, FormalCensusLinear.other,
      FormalLinearMultiplier.maskSlot, FormalLinearMultiplier.direction,
      FormalLinearMultiplier.side, FormalCensusLinear.character,
      FormalCensusLinear.z, FormalCensusLinear.bit, O2CensusGluing.faceSlots,
      O2CensusGluing.lowerSlots, FormalLinearCell.pairValue_table,
      Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring

/-- The actual census slopes are the diagonal normalization coefficients. -/
theorem slopes_eq (p q r : K) (f i : Fin 8) :
    FormalLinearMultiplier.slopes p q r f i = FormalLinearCharts.slope p q r i := by
  fin_cases f <;> fin_cases i <;>
    simp [FormalLinearMultiplier.slopes, FormalLinearMultiplier.direction,
      FormalLinearMultiplier.maskSlot, FormalLinearMultiplier.side,
      FormalCensusLinear.normal, FormalCensusLinear.bit,
      O2CensusGluing.faceSlots, O2CensusGluing.lowerSlots, FormalLinearCharts.slope]

private theorem diagonal_X (a : Fin 8 → K) (i : Fin 8) :
    rescale a (X i : FormalCell.Series K) = C (a i) * X i := by
  rw [rescale_eq_subst, subst_X (HasSubst.smul_X a), Pi.smul_apply', smul_eq_C_mul]

private theorem diagonal_C (a : Fin 8 → K) (c : K) :
    rescale a (C c : FormalCell.Series K) = C c := by
  rw [rescale_eq_subst, subst_C]

/-- Rescaling the normalized equation gives exactly the original residual. -/
theorem rescale_equation (p q r : K) (f : Fin 8) :
    rescale (FormalLinearCharts.slope p q r) (FormalLinearCell.equation : FormalCell.Series K) =
      FormalLinearMultiplier.residual p q r f := by
  simp only [FormalLinearCell.equation, map_sum, diagonal_X,
    FormalLinearMultiplier.residual, FormalLinearMultiplier.linear, slopes_eq]

/-- Matching multipliers as full series, not only their second jets. -/
theorem rescale_multiplier (p q r : K) (H : Fin 8 → Fin 3 → K) (f : Fin 8) :
    rescale (FormalLinearCharts.slope p q r) (FormalLinearCell.multiplier (H f)) =
      FormalLinearMultiplier.faceDensity p q r (assemble H) f := by
  simp only [FormalLinearCell.multiplier, FormalLinearCell.multiplierCoefficient,
    map_mul, map_neg, diagonal_C, FormalLinearCell.gamma, map_sum, diagonal_X,
    rescale_equation p q r f, FormalLinearMultiplier.faceDensity,
    FormalLinearMultiplier.density, FormalLinearMultiplier.multiplier,
    FormalLinearMultiplier.linear, assemble_pairValue, slopes_eq,
    FormalLinearMultiplier.residual]
  simp only [one_div, mul_assoc]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

/-- Normalized embedding and original embedding agree on the matched multiplier. -/
theorem embed_multiplier (p q r : K) (H : Fin 8 → Fin 3 → K) (f : Fin 8) :
    FormalLinearCharts.embed p q r f (FormalLinearCell.multiplier (H f)) =
      rename (slot f) (FormalLinearMultiplier.faceDensity p q r (assemble H) f) := by
  simp only [FormalLinearCharts.embed, AlgHom.comp_apply, rescaleAlgHom_apply,
    rescale_multiplier]
  rfl

/-- Arbitrary stationary original densities have eight local cell decompositions.
No gluing condition on the twenty-four assembled coefficients is assumed here. -/
theorem local_decompositions [CharZero K] (p q r : K) (hn : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K)
    (hc : ∀ v, FormalLinearCharts.pull p q r v (pderiv v (originalAction L)) = 0) :
    ∃ (H : Fin 8 → Fin 3 → K) (M : Fin 8 → FormalCell.Series K)
      (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ f, FormalCell.Potential (M f)) ∧ ∀ f,
      normalize p q r (L f) = FormalLinearCell.multiplier (H f) + M f + C (c f) +
        FormalLinearCell.equation ^ 2 * g f := by
  have hc' : FormalLinearCharts.CornerEquations p q r
      (fun f ↦ normalize p q r (L f)) := by
    intro v
    rw [← corner_action p q r hn (fun f ↦ normalize p q r (L f)) v,
      action_normalize p q r hn]
    exact hc v
  obtain ⟨a, ha⟩ := FormalLinearCharts.corner_derivative_extensions p q r hn _ hc'
  have hcell (f : Fin 8) := FormalLinearCell.density_decomposition
    (normalize p q r (L f)) (a f) (ha f).1 (ha f).2
  choose H M c g hM he using hcell
  exact ⟨H, M, c, g, hM, he⟩

/-- Divisibility of every local derivative kills the ambient chart derivative.
The equation is the exact normalized linear equation used by descent. -/
theorem chart_derivative_zero (p q r : K) (hn : p*q*r ≠ 0) (f : Fin 8)
    (R : FormalCell.Series K)
    (hR : ∀ i, FormalLinearCell.equation ∣ pderiv i R) (v : CubeVertex) :
    FormalLinearCharts.pull p q r v
      (pderiv v (FormalLinearCharts.embed p q r f R)) = 0 := by
  rw [FormalLinearCharts.embed_derivative p q r hn, map_sum]
  apply sum_eq_zero
  intro i _
  split_ifs
  · obtain ⟨b, hb⟩ := hR i
    rw [map_smul, hb, map_mul, map_mul]
    have hz := FormalLinearCharts.pull_solution p q r hn v f
    change FormalLinearCharts.pull p q r v
      (FormalLinearCharts.embed p q r f FormalLinearCell.equation) = 0 at hz
    rw [hz, zero_mul, smul_zero]
  · exact map_zero _

/-- Full local decompositions give the chart gradient congruence needed for
stationarity, with constants and residual squares removed by differentiation. -/
theorem decomposition_derivatives (U M : FormalCell.Series K) (h : Fin 3 → K)
    (c : K) (g : FormalCell.Series K)
    (he : U = FormalLinearCell.multiplier h + M + C c +
      FormalLinearCell.equation ^ 2 * g) (i : Fin 8) :
    FormalLinearCell.equation ∣ pderiv i (U - (FormalLinearCell.multiplier h + M)) := by
  rw [he]
  have hr : FormalLinearCell.multiplier h + M + C c +
      FormalLinearCell.equation ^ 2 * g - (FormalLinearCell.multiplier h + M) =
      C c + FormalLinearCell.equation ^ 2 * g := by ring
  rw [hr, map_add, pderiv_C, zero_add]
  exact FormalEdgeQuadric.square_derivatives _ _ i

end IntegrableSystems.Variational.VBKP.FormalLinearSpanning
