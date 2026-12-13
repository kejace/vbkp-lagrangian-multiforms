module

public import IntegrableSystems.Variational.VBKP.FormalBKPCharts
public import IntegrableSystems.Variational.VBKP.FormalCensusLinear

/-!
# Formal star charts for the rank-one linear rule

The O2 slot order is `000,100,010,001,110,101,011,111`.
The residual is the tensor contraction `(1,p) ⊗ (1,q) ⊗ (1,r)`.
At a reflected centre each reflected direction exchanges the two tensor entries,
so its parameter becomes its reciprocal. The eleven radius-two vertex values
are independent; the four triple values and the final value are reconstructed.
All series below are deviations from a common solution. There is no torus
hypothesis, cell classification, or assertion about analytic convergence.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.FormalLinearCharts

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (vertex vertexEquiv reflect free slot slotEmbedding)

noncomputable section

variable {K : Type*} [Field K]

/-- The three ordered tensor parameters. -/
def parameter (p q r : K) : Fin 3 → K := ![p, q, r]

/-- The actual eight coefficients of the rank-one linear residual. -/
def slope (p q r : K) : Fin 8 → K := ![1, p, q, r, p*q, p*r, q*r, p*q*r]

/-- Nonzero tensor factors give nonzero coefficients in all eight slots. -/
theorem slope_ne (p q r : K) (h : p*q*r ≠ 0) (i : Fin 8) :
    slope p q r i ≠ 0 := by
  have hp := LinearCensusFormula.left_ne_zero_of_triple h
  have hq := LinearCensusFormula.mid_ne_zero_of_triple h
  have hr := LinearCensusFormula.right_ne_zero_of_triple h
  fin_cases i <;> simp [slope, hp, hq, hr]

/-- Reflection exchanges the two entries of a tensor factor. -/
def reflectedParameter (p q r : K) (n : Fin 16) (l : Fin 4) (j : Fin 3) : K :=
  if vertex n (FormalCensusLinear.other l j) then (parameter p q r j)⁻¹
  else parameter p q r j

/-- Solve the last slot of a tensor contraction in terms of the other seven. -/
def tensorSolve (a b c : K) (x0 x1 x2 x3 x4 x5 x6 : K) : K :=
  -(x0 + a*x1 + b*x2 + c*x3 + a*b*x4 + a*c*x5 + b*c*x6) / (a*b*c)

/-- The four distance-three values, followed by the distance-four value.
This is the inverse triangular tensor transform with free coefficients in
subset sizes zero, one and two, written in vertex coordinates. -/
def completion (p q r : K) (n : Fin 16) (x : Fin 11 → K) : Fin 16 → K :=
  let t (l : Fin 4) := reflectedParameter p q r n l
  let y7 := tensorSolve (t 3 0) (t 3 1) (t 3 2) (x 0) (x 1) (x 2) (x 3)
    (x 5) (x 6) (x 8)
  let y11 := tensorSolve (t 2 0) (t 2 1) (t 2 2) (x 0) (x 1) (x 2) (x 4)
    (x 5) (x 7) (x 9)
  let y13 := tensorSolve (t 1 0) (t 1 1) (t 1 2) (x 0) (x 1) (x 3) (x 4)
    (x 6) (x 7) (x 10)
  let y14 := tensorSolve (t 0 0) (t 0 1) (t 0 2) (x 0) (x 2) (x 3) (x 4)
    (x 8) (x 9) (x 10)
  ![x 0, x 1, x 2, x 5, x 3, x 6, x 8, y7,
    x 4, x 7, x 9, y11, x 10, y13, y14,
    tensorSolve (t 3 0) (t 3 1) (t 3 2) (x 4) (x 7) (x 9) (x 10) y11 y13 y14]

/-- The reconstruction preserves every radius-two vertex coordinate. -/
theorem completion_free (p q r : K) (n : Fin 16) (x : Fin 11 → K) (i : Fin 11) :
    completion p q r n x (bkpStarVertex i) = x i := by
  fin_cases i <;> rfl

/-- Face normals agree with the finite census matrix, on both sides of each face. -/
theorem slope_census (p q r : K) (f i : Fin 8) :
    slope p q r i = FormalCensusLinear.normal p q r (facet f).1
      (sm (facet f) (FormalBKPCharts.binarySlot i)) := by
  fin_cases f <;> fin_cases i <;> simp [slope, FormalCensusLinear.normal,
    FormalCensusLinear.bit, facet, sm, FormalBKPCharts.binarySlot]

/-- The geometric slot labels agree with the O2 residual's labels. -/
theorem slots_census : ∀ f i : Fin 8,
    slot f i = vertex (O2CensusGluing.faceSlots (facet f).1 (facet f).2 i) := by
  unfold FormalBKPCharts.slot vertex O2CensusGluing.faceSlots
    O2CensusGluing.lowerSlots sm facet FormalBKPCharts.binarySlot
  decide +kernel

/-- The linear residual is exactly the dot product with the recorded normal. -/
theorem ell_eq_sum {R : Type*} [CommRing R] (p q r : R) (x : Fin 8 → R) :
    O2CensusGluing.ell p q r x =
      x 0 + p*x 1 + q*x 2 + r*x 3 + p*q*x 4 + p*r*x 5 + q*r*x 6 + p*q*r*x 7 := rfl

set_option maxHeartbeats 4000000 in
/-- The reflected tensor completion solves all eight original face equations.
Only invertibility of the three parameters is used. -/
theorem completion_solution (p q r : K) (h : p*q*r ≠ 0)
    (n : Fin 16) (x : Fin 11 → K) (f : Fin 8) :
    O2CensusGluing.ell p q r (fun i ↦ completion p q r n x
      (FormalBKPCharts.flipIndex n (sm (facet f) (FormalBKPCharts.binarySlot i)))) = 0 := by
  have hp := LinearCensusFormula.left_ne_zero_of_triple h
  have hq := LinearCensusFormula.mid_ne_zero_of_triple h
  have hr := LinearCensusFormula.right_ne_zero_of_triple h
  fin_cases n <;> fin_cases f <;>
    norm_num [O2CensusGluing.ell, completion, tensorSolve, reflectedParameter,
      parameter, FormalCensusLinear.other, vertex, FormalBKPCharts.flipIndex,
      sm, facet, FormalBKPCharts.binarySlot, Nat.testBit_eq_decide_div_mod_eq] <;>
    field_simp [hp, hq, hr] <;> ring

/-- Normalize the local deviations by the actual face normal. -/
def embed (p q r : K) (f : Fin 8) : FormalCell.Series K →ₐ[K] Ambient K :=
  (rename (slotEmbedding f)).comp (rescaleAlgHom (slope p q r))

/-- Substitution variables of the normalized face embedding. -/
def faceVariables (p q r : K) (f i : Fin 8) : Ambient K :=
  C (slope p q r i) * X (slot f i)

/-- The embedding is substitution by its explicit normalized variables. -/
theorem embed_eq_subst (p q r : K) (f : Fin 8) (R : FormalCell.Series K) :
    embed p q r f R = subst (faceVariables p q r f) R := by
  rw [embed, AlgHom.comp_apply, rescaleAlgHom_apply, rescale_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X (slope p q r))
      (HasSubst.X_comp (slotEmbedding f))]
  congr 1
  funext i
  change subst (X (R := K) ∘ slotEmbedding f)
    (slope p q r i • (X i : FormalCell.Series K)) = _
  rw [subst_smul (HasSubst.X_comp (slotEmbedding f)),
    subst_X (HasSubst.X_comp (slotEmbedding f)), smul_eq_C_mul]
  rfl

/-- Coefficient restriction followed by inverse normalization. -/
def retract (p q r : K) (f : Fin 8) : Ambient K →ₐ[K] FormalCell.Series K :=
  (rescaleAlgHom (fun i ↦ (slope p q r i)⁻¹)).comp (killCompl (slotEmbedding f))

/-- Retraction recovers arbitrary normalized local series. -/
theorem retract_embed (p q r : K) (h : p*q*r ≠ 0) (f : Fin 8)
    (R : FormalCell.Series K) : retract p q r f (embed p q r f R) = R := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [killCompl_rename_app, rescale_rescale]
  have hs : slope p q r * (fun i ↦ (slope p q r i)⁻¹) = 1 := by
    funext i
    exact mul_inv_cancel₀ (slope_ne p q r h i)
  rw [hs, rescale_one, RingHom.id_apply]

/-- Faithful normalized face coordinates, in the common O2/cell slot order. -/
def coordinates (p q r : K) (h : p*q*r ≠ 0) : FaceCoordinates K where
  embed := embed p q r
  injective f := Function.LeftInverse.injective (retract_embed p q r h f)
  slot := slot
  slots := FormalBKPCharts.slots
  slope _ := slope p q r
  slope_ne _ := slope_ne p q r h
  variable_eq f i := by
    rw [embed_eq_subst, subst_X (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))]
    rfl
  local_series f R := by
    intro d hd
    rw [← (FormalBKPCharts.slots f).2]
    exact FormalBKPCharts.rename_support (slotEmbedding f) _ d hd
  derivative f R v := by
    classical
    simp_rw [embed_eq_subst]
    rw [FormalBKPCharts.substitution_chain_rule _ (by simp [faceVariables])]
    apply sum_congr rfl
    intro i _
    by_cases hi : slot f i = v
    · simp [faceVariables, Derivation.leibniz, hi, smul_eq_mul, smul_eq_C_mul, mul_comm]
    · simp [faceVariables, Derivation.leibniz, pderiv_X_of_ne hi, hi]

/-- The normalized equation has all eight coefficients equal to one. -/
def equation : FormalCell.Series K := ∑ i : Fin 8, X i

/-- Its image is the actual rank-one residual in the ambient deviations. -/
theorem embed_equation (p q r : K) (f : Fin 8) :
    embed p q r f equation = O2CensusGluing.ell (C p) (C q) (C r)
      (fun i ↦ X (slot f i)) := by
  simp only [equation, map_sum]
  have hx (i : Fin 8) : embed p q r f (X i) = C (slope p q r i) * X (slot f i) := by
    rw [embed_eq_subst, subst_X (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))]
    rfl
  simp only [hx, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp [slope, O2CensusGluing.ell, map_mul]
  ring

/-- A centered solution is any common zero of the eight original linear residuals. -/
def CenteredSolution (p q r : K) (a : CubeVertex → K) : Prop :=
  ∀ f : Fin 8, O2CensusGluing.ell p q r (fun i ↦ a (slot f i)) = 0

/-- The origin is a centered solution for every parameter triple. -/
theorem zero_centered (p q r : K) : CenteredSolution p q r (fun _ ↦ 0) := by
  intro f
  simp [O2CensusGluing.ell]

/-- Translating a centered solution leaves precisely the homogeneous deviation residual. -/
theorem centered_expansion (p q r : K) (a : CubeVertex → K)
    (ha : CenteredSolution p q r a) (f : Fin 8) :
    O2CensusGluing.ell (C p) (C q) (C r)
      (fun i ↦ C (a (slot f i)) + (X (slot f i) : Ambient K)) =
        embed p q r f equation := by
  rw [embed_equation]
  have hz := congrArg (C : K →+* Ambient K) (ha f)
  simp only [O2CensusGluing.ell, map_add, map_mul, map_zero] at hz ⊢
  linear_combination hz

end
end IntegrableSystems.Variational.VBKP.FormalLinearCharts
