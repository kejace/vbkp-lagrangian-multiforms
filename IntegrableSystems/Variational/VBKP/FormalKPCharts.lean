module

public import IntegrableSystems.Variational.VBKP.FormalKP4CubeUniqueness
public import IntegrableSystems.Variational.VBKP.FormalBKPCharts
public import Mathlib.RingTheory.PowerSeries.Log
import all IntegrableSystems.Variational.VBKP.KPCurlGluing

/-!
# Concrete formal KP charts at a rational torus point

All ambient coordinates are centred logarithms, as in `FormalKP`. The base
values are indexed by decimal masks. Negative values are formal units; no
choice of an analytic logarithm is used.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace FormalKPCharts

open Finset MvPowerSeries FormalOctahedron FormalKP
open scoped MvPowerSeries.WithPiTopology

variable {K : Type*} [Field K] [CharZero K]

/-- The specified rational torus point, padded by one at the inactive masks. -/
def point : Fin 16 → K := ![1, 1, 1, 1, -1, 1, 2, 1, -2, 1, 3, 2, 1, 1, 1, 1]

/-- Every coordinate of the chosen point is nonzero in characteristic zero. -/
theorem point_ne (v : Fin 16) : point (K := K) v ≠ 0 := by
  fin_cases v <;> norm_num [point]

/-- The homogeneous octahedron polynomial in the curl module's slot order. -/
def quadric {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  x 0 * x 5 - x 1 * x 4 + x 2 * x 3

omit [CharZero K] in
/-- The point solves all eight equations in precisely `kpFaceSlot` order. -/
theorem point_solution (f : Fin 8) :
    quadric (fun i ↦ point (K := K) (kpFaceSlot f i)) = 0 := by
  fin_cases f <;> norm_num [quadric, kpFaceSlot, point]

/-- Inverse signed antipodal products, in the normalized binary slot order.
Their inverses are the three coefficients of the physical exponential equation. -/
def kappa (f : Fin 8) : Fin 3 → K :=
  ![(point (kpFaceSlot f 0) * point (kpFaceSlot f 5))⁻¹,
    (-point (kpFaceSlot f 1) * point (kpFaceSlot f 4))⁻¹,
    (point (kpFaceSlot f 2) * point (kpFaceSlot f 3))⁻¹]

/-- None of the pair normalizations vanishes. -/
theorem kappa_ne (f : Fin 8) (i : Fin 3) : kappa (K := K) f i ≠ 0 := by
  fin_cases i <;> simp [kappa, point_ne]

omit [CharZero K] in
/-- Homogeneity follows from the eight actual base-point equations. -/
theorem kappa_homogeneous (f : Fin 8) :
    (kappa (K := K) f 0)⁻¹ + (kappa f 1)⁻¹ + (kappa f 2)⁻¹ = 0 := by
  simpa [kappa, neg_mul, sub_eq_add_neg, quadric] using point_solution (K := K) f

/-- Fully specified homogeneous log-KP cell data at the rational point. -/
def data : CellData K where
  kappa := kappa
  nonzero := kappa_ne
  homogeneous := kappa_homogeneous

/-- The injection of six normalized local variables into a geometric face. -/
def slotEmbedding (f : Fin 8) : Fin 6 ↪ CubeVertex :=
  ⟨fun i ↦ vertex (slot f i), vertex_bijective.1.comp (slot_geometry.1 f)⟩

/-- A local normalized logarithm is the ambient log divided by its pair parameter. -/
def embed (f : Fin 8) : Series K →ₐ[K] Ambient K :=
  (rename (slotEmbedding f)).comp (rescaleAlgHom (fun i ↦ (kappa (K := K) f (pair i))⁻¹))

/-- Substitution variables of the concrete local-to-ambient embedding. -/
def faceVariables (f : Fin 8) (i : Fin 6) : Ambient K :=
  (kappa (K := K) f (pair i))⁻¹ • X (vertex (slot f i))

omit [CharZero K] in
/-- The embedding is substitution by the six recorded scaled logarithms. -/
theorem embed_eq_subst (f : Fin 8) (P : Series K) :
    embed f P = subst (faceVariables f) P := by
  rw [embed, AlgHom.comp_apply, rescaleAlgHom_apply, rescale_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X _) (HasSubst.X_comp (slotEmbedding f))]
  congr 1
  funext i
  change subst (X (R := K) ∘ slotEmbedding f) ((kappa (K := K) f (pair i))⁻¹ • (X i : Series K)) = _
  rw [subst_smul (HasSubst.X_comp (slotEmbedding f)),
    subst_X (HasSubst.X_comp (slotEmbedding f))]
  rfl

omit [CharZero K] in
/-- Local variables embed with the specified inverse diagonal scale. -/
theorem embed_X (f : Fin 8) (i : Fin 6) :
    embed (K := K) f (X i) = faceVariables f i := by
  rw [embed_eq_subst, subst_X (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))]

omit [CharZero K] in
/-- Every embedded series uses precisely the six active variables of its facet. -/
theorem embed_supported (f : Fin 8) (P : Series K) :
    StencilExactnessSeries.Supported (activeStencil (facet f)) (embed f P) := by
  intro d hd w hw
  obtain ⟨i, hi⟩ := FormalBKPCharts.rename_support (slotEmbedding f) _ d hd hw
  have he : faceEquiv.symm (facet f) = f := faceEquiv.symm_apply_apply f
  change vertex (slot f i) = w at hi
  exact ⟨i, by rw [he]; exact hi⟩

omit [CharZero K] in
/-- Differentiation of the concrete embedding has the exact required covector scale. -/
theorem embed_derivative (f : Fin 8) (P : Series K) (v : Fin 16) :
    pderiv (vertex v) (embed f P) =
      ∑ i, if slot f i = v then
        (kappa (K := K) f (pair i))⁻¹ • embed f (pderiv i P) else 0 := by
  classical
  simp_rw [embed_eq_subst]
  rw [FormalBKPCharts.substitution_chain_rule _ (by simp [faceVariables])]
  apply sum_congr rfl
  intro i _
  by_cases hi : slot f i = v
  · simp [faceVariables, hi, smul_eq_mul, smul_eq_C_mul, mul_comm]
  · have hv : vertex (slot f i) ≠ vertex v := vertex_bijective.1.ne hi
    simp [faceVariables, Derivation.map_smul, pderiv_X_of_ne hv, hi]

/-- The diagonal scaling cancels on both indices of the explicit LNQ block. -/
theorem reference_identity (f : Fin 8) (v : Fin 16) :
    (∑ i, if slot f i = v then
      (kappa (K := K) f (pair i))⁻¹ • embed f (reference (kappa (K := K) f) i) else 0) =
      referenceGlobal (K := K) f v := by
  classical
  have hterm (i j : Fin 6) :
      (kappa (K := K) f (pair i))⁻¹ •
        (C (kappa f (pair i) * kappa f (pair j) *
          (lnqGradMat (orderedSlot i) (orderedSlot j) : K)) * embed f (X j)) =
      C (lnqGradMat (orderedSlot i) (orderedSlot j) : K) * X (vertex (slot f j)) := by
    rw [embed_X, faceVariables, smul_eq_C_mul, smul_eq_C_mul]
    simp only [← mul_assoc, ← map_mul]
    congr 1
    field_simp [kappa_ne]
  have hC (a : K) : embed f (C a) = C a := (embed f).commutes a
  have hl : (∑ i, if slot f i = v then
      (kappa (K := K) f (pair i))⁻¹ • embed f (reference (kappa f) i) else 0) =
      ∑ i : Fin 6, if slot f i = v then
        ∑ j : Fin 6, C (lnqGradMat (orderedSlot i) (orderedSlot j) : K) *
          X (vertex (slot f j)) else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs
    · rw [reference, map_sum, smul_sum]
      apply sum_congr rfl
      intro j _
      rw [map_mul, hC]
      exact hterm i j
    · rfl
  rw [hl]
  have hg : referenceGlobal (K := K) f v =
      ∑ i : Fin 6, ∑ j : Fin 6,
        if kpFaceSlot f i = v then
          C (lnqGradMat i j : K) * X (vertex (kpFaceSlot f j)) else 0 := by
    simp only [referenceGlobal, embeddedLnqGradMat, Int.cast_sum, map_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases hi : kpFaceSlot f i = v
    · rw [sum_eq_single (kpFaceSlot f j)]
      · simp [hi]
      · intro w _ hw
        simp [Ne.symm hw]
      · simp
    · simp [hi]
  rw [hg]
  conv_rhs => rw [← orderedSlot.sum_comp]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [← orderedSlot.sum_comp]
  by_cases hi : slot f i = v <;> simp [slot] at hi ⊢

/-- Concrete embeddings with their support, derivative and reference identities. -/
def coordinates : Coordinates (data (K := K)) where
  embed := embed
  six_series := embed_supported
  derivative := embed_derivative
  reference_identity := reference_identity

section Exponential

variable {σ τ : Type*}

/-- Formal exponential of a zero-centred series, interpreted by substitution. -/
def exp (a : MvPowerSeries σ K) : MvPowerSeries σ K := (PowerSeries.exp K).subst a

/-- Formal logarithm of a unit with constant coefficient one. -/
def log (a : MvPowerSeries σ K) : MvPowerSeries σ K :=
  (PowerSeries.log K).subst (a - 1)

/-- Exponentiation has constant coefficient one on zero-centred series. -/
theorem exp_constant (a : MvPowerSeries σ K) (ha : constantCoeff a = 0) :
    constantCoeff (exp a) = 1 := by
  rw [exp, PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha,
    PowerSeries.constantCoeff_exp, map_one]

/-- The formal logarithm is zero-centred on units centred at one. -/
theorem log_constant (a : MvPowerSeries σ K) (ha : constantCoeff a = 1) :
    constantCoeff (log a) = 0 := by
  exact PowerSeries.constantCoeff_subst_eq_zero (by simp [ha]) _ PowerSeries.constantCoeff_log

/-- Formal exponentiation and logarithm are inverse on the stated units. -/
theorem exp_log (a : MvPowerSeries σ K) (ha : constantCoeff a = 1) : exp (log a) = a := by
  have hs : PowerSeries.HasSubst (a - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [ha])
  rw [exp, log, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hs,
    PowerSeries.subst_exp_log]
  simp only [PowerSeries.subst_add hs, PowerSeries.subst_X hs,
    ← PowerSeries.coe_substAlgHom hs, map_one]
  ring

/-- The other inverse identity fixes arbitrary centred formal logarithms. -/
theorem log_exp (a : MvPowerSeries σ K) (ha : constantCoeff a = 0) : log (exp a) = a := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hone : (PowerSeries.exp K - 1).subst a = exp a - 1 := by
    rw [PowerSeries.subst_sub hs, ← PowerSeries.coe_substAlgHom hs, map_one]
    simp only [PowerSeries.coe_substAlgHom, exp]
  rw [log, ← hone, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hs,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hs]

/-- Arbitrary zero-centred substitutions commute with exponentiation. -/
theorem subst_exp [Finite σ] [Finite τ] (b : σ → MvPowerSeries τ K)
    (hb : ∀ i, constantCoeff (b i) = 0) (a : MvPowerSeries σ K)
    (ha : constantCoeff a = 0) : subst b (exp a) = exp (subst b a) := by
  exact subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (fun _ : Unit ↦ ha))
    (hasSubst_of_constantCoeff_zero hb) (PowerSeries.exp K)

/-- Chain rule for the formal exponential on zero-centred series. -/
theorem exp_derivative (a : MvPowerSeries σ K) (ha : constantCoeff a = 0) (i : σ) :
    pderiv i (exp a) = exp a * pderiv i a := by
  change pderiv i (subst (fun _ : Unit ↦ a) (PowerSeries.exp K)) = _
  rw [FormalBKPCharts.substitution_chain_rule _ (fun _ ↦ ha)]
  have he : pderiv () (PowerSeries.exp K) = PowerSeries.exp K := PowerSeries.derivative_exp K
  simp only [Fintype.sum_unique, he, exp, PowerSeries.subst_def]

private theorem linear_ode_unique [Fintype σ] (a : σ → K) (F G : MvPowerSeries σ K)
    (h0 : constantCoeff F = constantCoeff G)
    (hF : ∀ i, pderiv i F = a i • F) (hG : ∀ i, pderiv i G = a i • G) : F = G := by
  classical
  suffices ∀ n (d : σ →₀ ℕ), d.degree = n → coeff d F = coeff d G from
    MvPowerSeries.ext (fun d ↦ this d.degree d rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hd
    by_cases hz : d = 0
    · subst d; exact h0
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hz
    simp only [Finsupp.zero_apply] at hi
    have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (by omega)
    let e := d - Finsupp.single i 1
    have he : e + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
    have hdeg : e.degree < n := by
      have hh := congrArg Finsupp.degree he
      simp only [map_add, Finsupp.degree_single] at hh
      omega
    have hf := congrArg (coeff e) (hF i)
    have hg := congrArg (coeff e) (hG i)
    rw [coeff_pderiv, he, coeff_smul] at hf hg
    rw [ih e.degree hdeg e rfl] at hf
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero (e i)) (hf.trans hg.symm)

/-- The coefficientwise six-variable exponential is substitution of Mathlib's
univariate exponential at the same linear form. -/
theorem linearExp_eq_exp (a : Fin 6 → K) :
    linearExp a = exp (∑ i, a i • (X i : Series K)) := by
  apply linear_ode_unique a
  · rw [linearExp_constant, exp_constant _ (by simp)]
  · exact linearExp_pderiv a
  · intro i
    rw [exp_derivative _ (by simp)]
    simp [pderiv_X, Pi.single_apply, smul_eq_C_mul, mul_comm]

/-- Formal exponentiation converts addition of zero-centred series to multiplication. -/
theorem exp_add [Finite σ] (a b : MvPowerSeries σ K)
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    exp (a + b) = exp a * exp b := by
  have hh : exp (X 0 + X 1 : MvPowerSeries (Fin 2) K) = exp (X 0) * exp (X 1) := by
    apply linear_ode_unique (fun _ ↦ (1 : K))
    · simp [exp_constant]
    · intro i; fin_cases i <;> simp [exp_derivative]
    · intro i; fin_cases i <;> simp [Derivation.leibniz, exp_derivative, smul_eq_mul, mul_comm]
  have hs : ∀ i : Fin 2, constantCoeff (![a, b] i) = 0 := by
    intro i; fin_cases i <;> assumption
  have h := congrArg (substAlgHom (hasSubst_of_constantCoeff_zero hs)) hh
  simp only [map_mul, substAlgHom_apply] at h
  change subst ![a, b] (exp (X 0 + X 1 : MvPowerSeries (Fin 2) K)) =
    subst ![a, b] (exp (X 0 : MvPowerSeries (Fin 2) K)) *
      subst ![a, b] (exp (X 1 : MvPowerSeries (Fin 2) K)) at h
  rw [subst_exp _ hs (X 0 + X 1) (by simp),
    subst_exp _ hs (X 0) (by simp), subst_exp _ hs (X 1) (by simp)] at h
  simpa only [subst_add (hasSubst_of_constantCoeff_zero hs),
    subst_X (hasSubst_of_constantCoeff_zero hs), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] using h

end Exponential

/-- Signed-axis chart labels; weight three also uses global complementation. -/
def relabel : Fin 16 → Fin 16 → Fin 16 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    ![0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    ![0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15],
    ![0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15],
    ![0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15],
    ![15, 7, 13, 5, 11, 3, 9, 1, 14, 6, 12, 4, 10, 2, 8, 0],
    ![0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15],
    ![0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15],
    ![0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15],
    ![15, 11, 13, 9, 14, 10, 12, 8, 7, 3, 5, 1, 6, 2, 4, 0],
    ![0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15],
    ![15, 13, 14, 12, 11, 9, 10, 8, 7, 5, 6, 4, 3, 1, 2, 0],
    ![15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]

/-- Exterior orientation signs accompanying the axis relabellings. -/
def sign : Fin 16 → Fin 16 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1],
    ![1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1],
    ![1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1],
    ![1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1],
    ![1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1],
    ![1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1],
    ![1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1],
    ![1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1],
    ![1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1],
    ![1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The corresponding relabelling of the eight geometric facets. -/
def faceMap : Fin 16 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![2, 3, 0, 1, 4, 5, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![4, 5, 2, 3, 0, 1, 6, 7],
    ![0, 1, 4, 5, 2, 3, 6, 7],
    ![4, 5, 2, 3, 0, 1, 6, 7],
    ![7, 6, 3, 2, 5, 4, 1, 0],
    ![6, 7, 2, 3, 4, 5, 0, 1],
    ![0, 1, 6, 7, 4, 5, 2, 3],
    ![6, 7, 2, 3, 4, 5, 0, 1],
    ![5, 4, 3, 2, 1, 0, 7, 6],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![3, 2, 1, 0, 5, 4, 7, 6],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![0, 1, 2, 3, 4, 5, 6, 7]]

/-- Overall signs of the transformed homogeneous equations. -/
def faceEps : Fin 16 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, -1, -1, -1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, -1, -1, -1, -1, -1, -1, -1],
    ![-1, -1, 1, -1, 1, -1, -1, -1],
    ![-1, -1, -1, -1, -1, -1, -1, -1],
    ![-1, 1, -1, -1, -1, -1, -1, 1],
    ![1, -1, -1, -1, -1, -1, 1, -1],
    ![-1, -1, -1, -1, -1, -1, -1, -1],
    ![1, -1, -1, -1, -1, -1, 1, -1],
    ![-1, -1, -1, -1, -1, -1, -1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, -1, -1, -1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1]]

/-- Each chosen change of vertex labels is its own inverse. -/
theorem relabel_involutive : ∀ v, Function.Involutive (relabel v) := by
  unfold Function.Involutive
  decide +kernel

/-- Applying a chart relabelling twice fixes every vertex. -/
theorem relabel_twice (v w : Fin 16) : relabel v (relabel v w) = w :=
  relabel_involutive v w

/-- All orientation factors square to one. -/
theorem sign_sq {R : Type*} [CommRing R] (v w : Fin 16) :
    (sign v w : R) * (sign v w : R) = 1 := by
  have hs : ∀ v w : Fin 16, sign v w * sign v w = 1 := by decide +kernel
  simpa only [Int.cast_mul, Int.cast_one] using
    congrArg (fun n : ℤ ↦ (n : R)) (hs v w)

set_option maxHeartbeats 800000 in
/-- Signed relabelling transports the actual face quadrics over any commutative ring. -/
theorem relabel_quadric {R : Type*} [CommRing R] (y : Fin 16 → R) (v : Fin 16) (f : Fin 8) :
    quadric (fun i ↦ (sign v (relabel v (kpFaceSlot f i)) : R) *
      y (relabel v (kpFaceSlot f i))) =
      (faceEps v f : R) * quadric (fun i ↦ y (kpFaceSlot (faceMap v f) i)) := by
  fin_cases v <;> fin_cases f <;>
    norm_num [quadric, relabel, sign, faceEps, faceMap, kpFaceSlot] <;> ring

/-- Weight-two centres use the nine-coordinate pivot chart. -/
def weightTwo (v : Fin 16) : Bool := v ∈ ({3, 5, 6, 9, 10, 12} : Finset (Fin 16))

/-- Source free coordinates for the two chart types. -/
def sourceFree (b : Bool) : Fin 9 → Fin 16 :=
  if b then ![1, 2, 3, 5, 9, 6, 10, 7, 11] else ![1, 2, 4, 8, 3, 5, 9, 7, 11]

/-- The actual nine free masks at each centre. -/
def freeMask (v : Fin 16) (i : Fin 9) : Fin 16 := relabel v (sourceFree (weightTwo v) i)

/-- No two free coordinates coincide in any chart. -/
theorem freeMask_injective : ∀ v, Function.Injective (freeMask v) := by decide +kernel

/-- The free masks are all active. -/
theorem freeMask_active : ∀ v i, freeMask v i ≠ 0 ∧ freeMask v i ≠ 15 := by decide +kernel

/-- Original face slots are all active. -/
theorem faceSlot_active : ∀ f i, kpFaceSlot f i ≠ 0 ∧ kpFaceSlot f i ≠ 15 := by decide +kernel

/-- The free coordinates as an ambient cubical embedding. -/
def free (v : Fin 16) : Fin 9 ↪ CubeVertex :=
  ⟨fun i ↦ vertex (freeMask v i), vertex_bijective.1.comp (freeMask_injective v)⟩

/-- Ring-valued rational completion, with its two inverses supplied separately.
For weight two only `t`, the inverse of `x₂`, is used. -/
def completion {R : Type*} [CommRing R] (b : Bool) (x : Fin 9 → R) (u t : R) : Fin 16 → R :=
  if b then
    ![1, x 0, x 1, x 2, (x 1 * x 3 - x 0 * x 5) * t, x 3, x 5, x 7,
      (x 1 * x 4 - x 0 * x 6) * t, x 4, x 6, x 8,
      (x 3 * x 6 - x 4 * x 5) * t, (x 3 * x 8 - x 4 * x 7) * t,
      (x 5 * x 8 - x 6 * x 7) * t, 1]
  else
    ![1, x 0, x 1, x 4, x 2, x 5, (x 1 * x 5 - x 2 * x 4) * u, x 7,
      x 3, x 6, (x 1 * x 6 - x 3 * x 4) * u, x 8,
      (x 2 * x 6 - x 3 * x 5) * u, (x 5 * x 8 - x 6 * x 7) * t,
      ((x 1 * x 5 - x 2 * x 4) * u * x 8 -
        (x 1 * x 6 - x 3 * x 4) * u * x 7) * t, 1]

/-- The completion fixes all nine specified coordinates. -/
theorem completion_free {R : Type*} [CommRing R] (b : Bool) (x : Fin 9 → R) (u t : R)
    (i : Fin 9) : completion b x u t (sourceFree b i) = x i := by
  cases b <;> fin_cases i <;> rfl

/-- All eight equations follow from the pivot inverse identities, over any commutative ring. -/
theorem completion_solution {R : Type*} [CommRing R] (b : Bool) (x : Fin 9 → R) (u t : R)
    (hu : x 0 * u = 1) (ht : x (if b then 2 else 4) * t = 1) (f : Fin 8) :
    quadric (fun i ↦ completion b x u t (kpFaceSlot f i)) = 0 := by
  cases b <;> fin_cases f <;> simp [quadric, completion, kpFaceSlot] at * <;> grind

/-- Initial tau values use centred log variables and the transformed base point. -/
def initial (v : Fin 16) (i : Fin 9) : FormalKP.Star K :=
  C ((sign v (sourceFree (weightTwo v) i) : K) * point (freeMask v i)) * exp (X i)

/-- Tau completion in source labels. All denominators are formal units. -/
def sourceTau (v : Fin 16) : Fin 16 → FormalKP.Star K :=
  completion (weightTwo v) (initial v) (initial v 0)⁻¹
    (initial v (if weightTwo v then 2 else 4))⁻¹

/-- Tau values returned to the original cube labels. -/
def tau (v w : Fin 16) : FormalKP.Star K :=
  if w = 0 ∨ w = 15 then 1 else (sign v (relabel v w) : K) • sourceTau v (relabel v w)

/-- Each free tau value is exactly its base value times the formal exponential. -/
theorem tau_free (v : Fin 16) (i : Fin 9) :
    tau v (freeMask v i) = C (point (K := K) (freeMask v i)) * exp (X i) := by
  rw [tau, ite_eq_right (not_or.mpr (freeMask_active v i))]
  simp only [freeMask, relabel_twice, sourceTau, completion_free, initial,
    smul_eq_C_mul]
  rw [← mul_assoc, ← map_mul]
  congr 1
  rw [← mul_assoc, sign_sq, one_mul]

/-- Scalar base values in source labels, before extending coefficients to K. -/
def baseInitial (v : Fin 16) (i : Fin 9) : ℚ :=
  (sign v (sourceFree (weightTwo v) i) : ℚ) * point (freeMask v i)

/-- The rational completion at the chosen point, with all signs restored. -/
def baseTau (v w : Fin 16) : ℚ :=
  if w = 0 ∨ w = 15 then 1 else (sign v (relabel v w) : ℚ) * completion (weightTwo v) (baseInitial v)
    (baseInitial v 0)⁻¹ (baseInitial v (if weightTwo v then 2 else 4))⁻¹ (relabel v w)

section BaseCheck
attribute [local semireducible] Rat.mul Rat.inv Rat.add Rat.sub

/-- A finite rational check identifies all 256 completed base values. -/
theorem baseTau_eq : ∀ v w, baseTau v w = point (K := ℚ) w := by decide +kernel

end BaseCheck

omit [CharZero K] in
/-- Extending the rational base values to a characteristic-zero field preserves them. -/
theorem point_cast (w : Fin 16) : ((point (K := ℚ) w : ℚ) : K) = point w := by
  fin_cases w <;> norm_num [point]

/-- Ring homomorphisms commute with the polynomial part of the completion. -/
theorem completion_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (b : Bool) (x : Fin 9 → R) (u t : R) (w : Fin 16) :
    φ (completion b x u t w) = completion b (φ ∘ x) (φ u) (φ t) w := by
  cases b <;> fin_cases w <;> simp [completion]

/-- The initial formal tau constants are the extended rational source values. -/
theorem initial_constant (v : Fin 16) (i : Fin 9) :
    constantCoeff (initial (K := K) v i) = (baseInitial v i : K) := by
  simp [initial, baseInitial, exp_constant, point_cast]

/-- The completed tau values have exactly the prescribed rational constant coefficients. -/
theorem tau_constant (v w : Fin 16) : constantCoeff (tau (K := K) v w) = point w := by
  by_cases hw : w = 0 ∨ w = 15
  · rcases hw with rfl | rfl <;> simp [tau, point]
  rw [tau, ite_eq_right hw, constantCoeff_smul, sourceTau, completion_map]
  simp only [Function.comp_def, constantCoeff_inv, initial_constant, smul_eq_mul]
  have h := congrArg (algebraMap ℚ K) (baseTau_eq v w)
  rw [baseTau, ite_eq_right hw, map_mul, completion_map] at h
  simpa only [map_intCast, map_inv₀, Function.comp_def, eq_ratCast, point_cast] using h

/-- Every completed tau chart solves all eight physical face equations. -/
theorem tau_solution (v : Fin 16) (f : Fin 8) :
    quadric (fun i ↦ tau (K := K) v (kpFaceSlot f i)) = 0 := by
  have hh (i : Fin 6) : tau (K := K) v (kpFaceSlot f i) =
      (sign v (relabel v (kpFaceSlot f i)) : K) • sourceTau v (relabel v (kpFaceSlot f i)) := by
    rw [tau, ite_eq_right (not_or.mpr (faceSlot_active f i))]
  simp only [hh, smul_eq_C_mul, map_intCast]
  rw [relabel_quadric]
  have hi (j : Fin 9) : constantCoeff (initial (K := K) v j) ≠ 0 := by
    simp only [initial, map_mul, constantCoeff_C, exp_constant (X j : FormalKP.Star K) (by simp), mul_one]
    apply mul_ne_zero _ (point_ne _)
    have h := sign_sq (R := K) v (sourceFree (weightTwo v) j)
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  rw [sourceTau, completion_solution _ _ _ _
    (MvPowerSeries.mul_inv_cancel _ (hi 0)) (MvPowerSeries.mul_inv_cancel _ (hi _)), mul_zero]

/-- Ambient log variables pulled back by the normalized formal logarithm of tau. -/
def chartVariables (v : Fin 16) (w : CubeVertex) : FormalKP.Star K :=
  log (C ((point (vertexEquiv.symm w))⁻¹) * tau v (vertexEquiv.symm w))

/-- Every chart substitution has zero constant coefficient. -/
theorem chartVariables_constant (v : Fin 16) (w : CubeVertex) :
    constantCoeff (chartVariables (K := K) v w) = 0 := by
  apply log_constant
  simp [tau_constant, point_ne]

/-- The concrete pullback in centred global log coordinates. -/
def pull (v : Fin 16) : Ambient K →ₐ[K] FormalKP.Star K :=
  substAlgHom (hasSubst_of_constantCoeff_zero (chartVariables_constant v))

/-- Pullback fixes every free log variable exactly. -/
theorem chartVariables_free (v : Fin 16) (i : Fin 9) :
    chartVariables (K := K) v (free v i) = X i := by
  change log (C ((point (vertexEquiv.symm (vertexEquiv (freeMask v i))))⁻¹) *
    tau v (vertexEquiv.symm (vertexEquiv (freeMask v i)))) = _
  rw [Equiv.symm_apply_apply, tau_free, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (point_ne _), map_one, one_mul, log_exp _ (by simp)]

/-- The free-coordinate left inverse holds for every formal series. -/
theorem free_identity (v : Fin 16) (R : FormalKP.Star K) : pull v (rename (free v) R) = R := by
  rw [pull, substAlgHom_apply, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp (free v))
      (hasSubst_of_constantCoeff_zero (chartVariables_constant v))]
  simp only [Function.comp_apply,
    subst_X (hasSubst_of_constantCoeff_zero (chartVariables_constant v)),
    chartVariables_free, subst_self, id_eq]

/-- Fully specified nine-variable charts; their solution property is proved below. -/
def charts : StarCharts (K := K) where
  pull := pull
  free := free
  free_identity := free_identity

/-- Physical tau written in ambient centred log variables. -/
def ambientTau (w : Fin 16) : Ambient K := C (point w) * exp (X (vertex w))

/-- The representative slot of an antipodal pair. -/
def rep (p : Fin 3) : Fin 6 := ⟨p.val, by omega⟩

/-- Embedding each pair exponential gives the product of the two physical log exponentials. -/
theorem embed_pairExp (f : Fin 8) (p : Fin 3) :
    embed f (pairExp (kappa (K := K) f) p) =
      exp (X (vertex (slot f (rep p)))) *
        exp (X (vertex (slot f (UniversalSymbol.octBar (rep p))))) := by
  have hs : ∀ i, constantCoeff (faceVariables (K := K) f i) = 0 := by
    intro i; simp [faceVariables]
  rw [pairExp, linearExp_eq_exp, embed_eq_subst,
    subst_exp _ hs _ (by
      rw [map_sum]; apply sum_eq_zero; intro j _; split_ifs <;> simp)]
  simp only [← coe_substAlgHom (hasSubst_of_constantCoeff_zero hs), map_sum, map_smul,
    substAlgHom_X, faceVariables, smul_smul]
  have he : (∑ i : Fin 6, ((if pair i = p then kappa (K := K) f p else 0) *
      (kappa (K := K) f (pair i))⁻¹) • (X (vertex (slot f i)) : Ambient K)) =
      X (vertex (slot f (rep p))) +
        X (vertex (slot f (UniversalSymbol.octBar (rep p)))) := by
    fin_cases p <;>
      simp [Fin.sum_univ_succ, pair, UniversalSymbol.octPair, rep,
        UniversalSymbol.octBar, kappa_ne]
  rw [he, exp_add _ _ (by simp) (by simp)]

/-- The embedded normalized exponential equation is exactly the original homogeneous
KP quadric in physical tau, with no unspecified nonzero factor. -/
theorem embed_equation (f : Fin 8) :
    embed (K := K) f (data.equation f) =
      quadric (fun i ↦ ambientTau (kpFaceSlot f i)) := by
  change embed f (logEquation (kappa f)) = _
  simp only [logEquation, map_sum, map_smul, embed_pairExp]
  simp [Fin.sum_univ_succ, kappa, quadric, ambientTau, rep,
    UniversalSymbol.octBar, slot, orderedSlot, Equiv.swap_apply_def,
    smul_eq_C_mul, map_mul, map_neg]
  ring

/-- Every ambient physical tau pulls back to its completed chart value. -/
theorem pull_ambientTau (v w : Fin 16) :
    pull (K := K) v (ambientTau w) = tau v w := by
  have hs := chartVariables_constant (K := K) v
  have hc : constantCoeff (C ((point (K := K) w)⁻¹) * tau v w) = 1 := by
    simp [tau_constant, point_ne]
  rw [ambientTau, map_mul, show pull v (C (point w)) = C (point w) from (pull v).commutes _,
    pull, substAlgHom_apply]
  change (C (point (K := K) w) : FormalKP.Star K) *
    subst (chartVariables v) (exp (X (vertex w) : Ambient K)) = _
  rw [subst_exp _ hs _ (by simp),
    subst_X (hasSubst_of_constantCoeff_zero hs)]
  have he : vertexEquiv.symm (vertex w) = w := vertexEquiv.symm_apply_apply w
  rw [chartVariables, he]
  rw [exp_log _ hc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (point_ne _),
    map_one, one_mul]

/-- All eight face equations pull back to zero in all sixteen explicit charts. -/
theorem pull_solution (v : Fin 16) (f : Fin 8) :
    pull (K := K) v (embed f (data.equation f)) = 0 := by
  rw [embed_equation]
  simpa only [quadric, map_add, map_sub, map_mul, pull_ambientTau] using tau_solution v f



/-- Five free local slots on an incident face, indexed in the star coordinates. -/
def localStencil (v : Fin 16) (f : Fin 8) : Finset (Fin 9) :=
  univ.filter fun k ↦ ∃ i, slot f i = v ∧ ∃ j,
    j ≠ UniversalSymbol.octBar i ∧ slot f j = freeMask v k

/-- Every non-antipodal incident slot is one of the five recorded free coordinates. -/
theorem local_free : ∀ f i j, j ≠ UniversalSymbol.octBar i →
    ∃ k, freeMask (slot f i) k = slot f j ∧ k ∈ localStencil (slot f i) f := by
  unfold localStencil freeMask sourceFree weightTwo relabel slot orderedSlot kpFaceSlot
    UniversalSymbol.octBar
  decide +kernel

/-- Every allowed triangle through a centre lies among its nine free variables. -/
theorem triangle_free : ∀ f i t, i ∈ faceSet t → ∀ j ∈ faceSet t,
    ∃ k, freeMask (slot f i) k = slot f j := by
  unfold freeMask sourceFree weightTwo relabel slot orderedSlot kpFaceSlot
    faceSet UniversalSymbol.octFaces
  decide +kernel

/-- Pairwise incident face-stencil intersections lie in an actual local triangle
through the differential slot. Nonincident faces contribute the empty stencil. -/
theorem triangle_geometry : ∀ f i g, g ≠ f → ∃ t : Face, i ∈ faceSet t ∧
    ∀ k ∈ localStencil (slot f i) f ∩ localStencil (slot f i) g,
      ∃ j ∈ faceSet t, freeMask (slot f i) k = slot f j := by
  unfold localStencil freeMask sourceFree weightTwo relabel slot orderedSlot kpFaceSlot
    faceSet UniversalSymbol.octFaces UniversalSymbol.octBar
  decide +kernel

/-- On each incident face all completed tau values use only its five free coordinates.
The antipode follows by differentiating the actual face equation and cancelling
the nonzero central tau. -/
theorem incident_tau_derivative (f : Fin 8) (i j : Fin 6) (k : Fin 9)
    (hk : k ∉ localStencil (slot f i) f) :
    pderiv k (tau (K := K) (slot f i) (slot f j)) = 0 := by
  have hf (a : Fin 6) (ha : a ≠ UniversalSymbol.octBar i) :
      pderiv k (tau (K := K) (slot f i) (slot f a)) = 0 := by
    obtain ⟨b, hb, hbs⟩ := local_free f i a ha
    have hbk : b ≠ k := fun h ↦ hk (h ▸ hbs)
    rw [← hb, tau_free]
    simp [Derivation.leibniz, exp_derivative, pderiv_X_of_ne hbk, smul_eq_mul]
  by_cases hj : j = UniversalSymbol.octBar i
  · subst j
    have hq : quadric (fun a ↦ tau (K := K) (slot f i) (slot f a)) = 0 := by
      convert tau_solution (K := K) (slot f i) f using 1
      simp [quadric, slot, orderedSlot, Equiv.swap_apply_def]
      ring
    have hd := congrArg (pderiv k) hq
    simp only [quadric, map_add, map_sub, map_zero, Derivation.leibniz, smul_eq_mul] at hd
    have hz : tau (K := K) (slot f i) (slot f i) *
        pderiv k (tau (slot f i) (slot f (UniversalSymbol.octBar i))) = 0 := by
      fin_cases i
      · rw [show UniversalSymbol.octBar (⟨0, by decide⟩ : Fin 6) = 5 from by decide]
        rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide)] at hd
        simpa using hd
      · rw [show UniversalSymbol.octBar (⟨1, by decide⟩ : Fin 6) = 4 from by decide]
        rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 5 (by decide)] at hd
        simpa using hd
      · rw [show UniversalSymbol.octBar (⟨2, by decide⟩ : Fin 6) = 3 from by decide]
        rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 4 (by decide), hf 5 (by decide)] at hd
        simpa using hd
      · rw [show UniversalSymbol.octBar (⟨3, by decide⟩ : Fin 6) = 2 from by decide]
        rw [hf 0 (by decide), hf 1 (by decide), hf 3 (by decide), hf 4 (by decide), hf 5 (by decide)] at hd
        simpa using hd
      · rw [show UniversalSymbol.octBar (⟨4, by decide⟩ : Fin 6) = 1 from by decide]
        rw [hf 0 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide), hf 5 (by decide)] at hd
        simpa using hd
      · rw [show UniversalSymbol.octBar (⟨5, by decide⟩ : Fin 6) = 0 from by decide]
        rw [hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide), hf 5 (by decide)] at hd
        simpa using hd
    apply (mul_eq_zero.mp hz).resolve_left
    intro he
    have hc := congrArg constantCoeff he
    exact point_ne (K := K) (slot f i) (by simpa only [tau_constant, map_zero] using hc)
  · exact hf j hj

/-- Every local chart logarithm on an incident face has the same five-variable support. -/
theorem incident_log_supported (f : Fin 8) (i j : Fin 6) :
    FormalSupported (localStencil (slot f i) f)
      (chartVariables (K := K) (slot f i) (vertex (slot f j))) := by
  apply (formalSupported_iff_pderiv _ _).mpr
  intro k hk
  have he : vertexEquiv.symm (vertex (slot f j)) = slot f j := vertexEquiv.symm_apply_apply _
  rw [chartVariables, he, log]
  change pderiv k (subst (fun _ : Unit ↦
    C ((point (K := K) (slot f j))⁻¹) * tau (slot f i) (slot f j) - 1) (PowerSeries.log K)) = 0
  rw [FormalBKPCharts.substitution_chain_rule _ (fun _ : Unit ↦ by
    simp [tau_constant, point_ne])]
  simp [Derivation.leibniz, smul_eq_mul, incident_tau_derivative f i j k hk]

/-- Pulling an embedded series back is the displayed six-variable substitution. -/
theorem pull_embed_subst (v : Fin 16) (f : Fin 8) (P : Series K) :
    pull v (embed f P) = subst
      (fun i ↦ (kappa (K := K) f (pair i))⁻¹ • chartVariables v (vertex (slot f i))) P := by
  rw [pull, substAlgHom_apply, embed_eq_subst,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))
      (hasSubst_of_constantCoeff_zero (chartVariables_constant v))]
  congr 1
  funext i
  simp [faceVariables, subst_smul (hasSubst_of_constantCoeff_zero
    (chartVariables_constant v)), subst_X (hasSubst_of_constantCoeff_zero
    (chartVariables_constant v))]

/-- Raw density derivatives have the claimed stencil, without using any corner equation. -/
theorem density_local (L : Fin 8 → Series K) (v : Fin 16) (f : Fin 8) :
    FormalSupported (localStencil v f)
      (pull v (pderiv (vertex v) (embed f (L f)))) := by
  rw [embed_derivative, map_sum]
  apply FormalBKPCharts.sum_supported
  intro i
  split_ifs with hi
  · subst v
    rw [map_smul, pull_embed_subst]
    apply formalSupported_smul
    apply FormalBKPCharts.substitution_supported
    · intro j; simp [chartVariables_constant]
    · intro j
      exact formalSupported_smul (incident_log_supported f i j) _
  · simp only [map_zero]
    intro d hd
    exact False.elim (hd (map_zero _))

/-- Undo the nonzero diagonal normalization after restricting ambient coefficients. -/
def retract (f : Fin 8) : Ambient K →ₐ[K] Series K :=
  (rescaleAlgHom (fun i ↦ kappa f (pair i))).comp (killCompl (slotEmbedding f))

/-- Restriction and inverse scaling recover every local formal series. -/
theorem retract_embed (f : Fin 8) (P : Series K) : retract f (embed f P) = P := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply, killCompl_rename_app,
    rescale_rescale]
  have he : (fun i ↦ kappa (K := K) f (pair i)) *
      (fun i ↦ (kappa f (pair i))⁻¹) = 1 := by
    funext i; exact mul_inv_cancel₀ (kappa_ne f _)
  rw [mul_comm, he, rescale_one, RingHom.id_apply]

/-- Embedded local series are faithful, independently of the solution chart. -/
theorem embed_injective (f : Fin 8) : Function.Injective (embed (K := K) f) :=
  Function.LeftInverse.injective (retract_embed f)

/-- Re-embedding recovers every ambient series supported on the active face. -/
theorem embed_retract (f : Fin 8) (P : Ambient K)
    (hP : StencilExactnessSeries.Supported (activeStencil (facet f)) P) :
    embed f (retract f P) = P := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply, rescale_rescale]
  have he : (fun i ↦ (kappa (K := K) f (pair i))⁻¹) *
      (fun i ↦ kappa f (pair i)) = 1 := by
    funext i; exact inv_mul_cancel₀ (kappa_ne f _)
  rw [mul_comm, he, rescale_one, RingHom.id_apply]
  apply FormalCorner.rename_killCompl_of_support
  intro d hd w hw
  obtain ⟨i, hi⟩ := hP d hd hw
  have heq : faceEquiv.symm (facet f) = f := faceEquiv.symm_apply_apply f
  refine ⟨i, ?_⟩
  change vertex (slot f i) = w
  simpa only [heq] using hi

/-- The six local triangle masks, retained as finite sets for support transport. -/
def triangle (t : Face) : Finset (Fin 6) := by
  classical
  exact univ.filter fun i ↦ i ∈ faceSet t

/-- Membership in the finite triangle is the original geometric membership. -/
@[simp] theorem mem_triangle (t : Face) (i : Fin 6) : i ∈ triangle t ↔ i ∈ faceSet t := by
  classical
  simp [triangle]

omit [CharZero K] in
/-- Embedding preserves a triangle's exact ambient support. -/
theorem embed_triangle (f : Fin 8) (t : Face) (P : Series K) (hP : OnFace t P) :
    FormalSupported ((triangle t).image (slotEmbedding f)) (embed f P) := by
  simp only [embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  apply FormalBKPCharts.rename_supported
  apply FormalBKPCharts.rescale_supported
  intro d hd i hi
  exact (mem_triangle t i).mpr (hP d hd hi)

omit [CharZero K] in
/-- Coefficient restriction recovers a local triangle support bound. -/
theorem retract_triangle (f : Fin 8) (t : Face) (P : Ambient K)
    (hP : FormalSupported ((triangle t).image (slotEmbedding f)) P) :
    OnFace t (retract f P) := by
  intro d hd i hi
  change coeff d (rescaleAlgHom _ (killCompl (slotEmbedding f) P)) ≠ 0 at hd
  rw [rescaleAlgHom_apply, coeff_rescale, coeff_killCompl] at hd
  have hc := (mul_ne_zero_iff.mp hd).2
  have hm : slotEmbedding f i ∈ (triangle t).image (slotEmbedding f) :=
    hP _ hc (by rw [Finsupp.support_embDomain]; exact mem_map.mpr ⟨i, hi, rfl⟩)
  obtain ⟨j, hj, he⟩ := mem_image.mp hm
  exact (slotEmbedding f).injective he ▸ ((mem_triangle t _).mp hj)

/-- Pairwise stencil intersections lift to genuine local triangles, by coefficient
restriction and the already proved free-chart left inverse. -/
theorem triangles (f : Fin 8) (i : Fin 6) (g : Fin 8) (hg : g ≠ f) :
    ∃ t : Face, i ∈ faceSet t ∧ ∀ P : FormalKP.Star K,
      FormalSupported (localStencil (slot f i) f ∩ localStencil (slot f i) g) P →
      ∃ R : Series K, OnFace t R ∧ pull (slot f i) (embed f R) = P := by
  obtain ⟨t, hi, ht⟩ := triangle_geometry f i g hg
  refine ⟨t, hi, fun P hP ↦ ?_⟩
  let B := rename (free (slot f i)) P
  have hb : FormalSupported ((triangle t).image (slotEmbedding f)) B := by
    have hs := FormalBKPCharts.rename_supported (free (slot f i)) _ P hP
    intro d hd w hw
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (hs d hd hw)
    obtain ⟨j, hj, he⟩ := ht k hk
    exact mem_image.mpr ⟨j, (mem_triangle t j).mpr hj,
      congrArg vertex he.symm⟩
  have hface : StencilExactnessSeries.Supported (activeStencil (facet f)) B := by
    intro d hd w hw
    obtain ⟨j, _, rfl⟩ := mem_image.mp (hb d hd hw)
    have heq : faceEquiv.symm (facet f) = f := faceEquiv.symm_apply_apply f
    exact ⟨j, by rw [heq]; rfl⟩
  refine ⟨retract f B, retract_triangle f t B hb, ?_⟩
  rw [embed_retract f B hface]
  exact free_identity _ P

/-- Every triangle-supported extended component depends only on free star variables. -/
theorem extension_local (f : Fin 8) (p : Fin 6 → Series K) (hp : Supported p) (v : Fin 16) :
    StencilExactnessSeries.Supported ((charts (K := K)).stencil v)
      (globalForm data coordinates (fun _ ↦ p) f v) := by
  classical
  obtain ⟨q, hq, hqs⟩ := hp
  change StencilExactnessSeries.Supported (Set.range (free v)) _
  intro d hd w hw
  by_contra hn
  apply hd
  rw [globalForm, map_sum]
  apply sum_eq_zero
  intro i _
  split_ifs with hi
  · rw [hq i, map_sum, smul_sum, map_sum]
    apply sum_eq_zero
    intro t _
    by_cases hit : i ∈ faceSet t
    · have hs := embed_triangle f t (q t i) (hqs t i).1
      have hz : coeff d (embed f (q t i)) = 0 := by
        by_contra hc
        obtain ⟨j, hj, he⟩ := mem_image.mp (hs d hc hw)
        obtain ⟨k, hk⟩ := triangle_free f i t hit j ((mem_triangle t _).mp hj)
        apply hn
        refine ⟨k, ?_⟩
        change vertex (freeMask v k) = w
        rw [← hi, hk]
        exact he
      change coeff d ((kappa (K := K) f (pair i))⁻¹ • embed f (q t i)) = 0
      rw [coeff_smul, hz, mul_zero]
    · rw [(hqs t i).2 hit, map_zero, smul_zero, map_zero]
  · exact map_zero _


/-- Straightening gives a tangential representative modulo the actual face equation. -/
theorem tangential_remainder (f : Fin 8) (a : Fin 6) (R : Series K) :
    ∃ S : Series K, pderiv a S = 0 ∧ data.equation f ∣ R - S := by
  classical
  let : UniformSpace K := ⊥
  let e := formalStraightening a (data.equation (K := K) f) (data.normalized f).constant
    (normalized_unit (data.normalized f) a)
  let B := formalCoefficientPart (fun d ↦ d a = 0) (e.symm R)
  have hB : pderiv a B = 0 := by
    ext d
    simp [coeff_pderiv, B, coeff_formalCoefficientPart, Finsupp.add_apply]
  have hd : (X a : Series K) ∣ e.symm R - B := by
    apply X_dvd_iff.mpr
    intro d hd
    simp [B, coeff_formalCoefficientPart, hd]
  refine ⟨e B, ?_, ?_⟩
  · change pderiv a (e.toAlgHom B) = 0
    rw [FormalCorner.continuous_endomorphism_chain_rule e.toAlgHom
      (formalStraightening_continuous a (data.equation (K := K) f) (data.normalized f).constant
        (normalized_unit (data.normalized f) a)).1 B a]
    apply sum_eq_zero
    intro j _
    by_cases hj : j = a
    · subst j; rw [hB, map_zero, zero_mul]
    · change e (pderiv j B) * pderiv a (e (X j)) = 0
      rw [show e (X j) = X j from formalStraightening_X_of_ne _ _ _ _ j hj,
        pderiv_X_of_ne hj, mul_zero]
  · obtain ⟨b, hb⟩ := hd
    refine ⟨e b, ?_⟩
    have he := congrArg e hb
    simpa only [map_sub, AlgEquiv.apply_symm_apply, map_mul,
      e, formalStraightening_X] using he

/-- A series independent of the local antipode embeds into the free star variables. -/
theorem tangential_free (f : Fin 8) (i : Fin 6) (S : Series K)
    (hS : pderiv (UniversalSymbol.octBar i) S = 0) :
    ∃ U : FormalKP.Star K, embed f S = rename (free (slot f i)) U := by
  classical
  have hs : FormalSupported (univ.erase (UniversalSymbol.octBar i)) S := by
    apply (formalSupported_iff_pderiv _ _).mpr
    intro j hj
    have he : j = UniversalSymbol.octBar i := by simpa using hj
    simpa only [he] using hS
  have hb := FormalBKPCharts.rename_supported (slotEmbedding f) _
    (rescale (fun j ↦ (kappa (K := K) f (pair j))⁻¹) S)
    (FormalBKPCharts.rescale_supported _ _ S hs)
  refine ⟨killCompl (free (slot f i)) (embed f S), ?_⟩
  symm
  apply FormalCorner.rename_killCompl_of_support
  intro d hd w hw
  rw [embed, AlgHom.comp_apply, rescaleAlgHom_apply] at hd
  obtain ⟨j, hj, he⟩ := mem_image.mp (hb d hd hw)
  obtain ⟨k, hk, _⟩ := local_free f i j (mem_erase.mp hj).1
  exact ⟨k, (congrArg vertex hk).trans he⟩

/-- The local restriction kernel is the principal face-equation ideal.
The solution property also proves the reverse inclusion. -/
theorem face_restriction_kernel (f : Fin 8) (i : Fin 6) (R : Series K)
    (hR : pull (slot f i) (embed f R) = 0) : data.equation f ∣ R := by
  obtain ⟨S, hS, hd⟩ := tangential_remainder f (UniversalSymbol.octBar i) R
  have hz : pull (slot f i) (embed f (R - S)) = 0 := by
    obtain ⟨q, hq⟩ := hd
    rw [hq, map_mul, map_mul, pull_solution, zero_mul]
  rw [map_sub, map_sub, hR, zero_sub, neg_eq_zero] at hz
  obtain ⟨U, hU⟩ := tangential_free f i S hS
  rw [hU, free_identity] at hz
  have hamb : embed f S = 0 := by rw [hU, hz, map_zero]
  have he : S = 0 := embed_injective f (hamb.trans (map_zero _).symm)
  simpa only [he, sub_zero] using hd

/-- All geometric separation obligations follow from the explicit charts,
coefficient restriction, and formal hypersurface straightening. -/
def separation : SeparationCharts (data (K := K)) coordinates charts where
  localStencil := localStencil
  density_local := density_local
  kernel := face_restriction_kernel
  triangles := triangles
  extension_local := extension_local

end FormalKPCharts

open FormalKPCharts FormalKP FormalOctahedron MvPowerSeries in
/-- **Concrete formal KP four-cube uniqueness at the specified rational torus point.**
Over any characteristic-zero field, the fourteen displayed active corner equations
on eight arbitrary six-variable formal densities give a unique common LNQ scalar
in their derivative classes modulo the actual normalized exponential face equations.
The constructed supported representatives have triangle potentials and one jointly
active square primitive, as specified by FormalKP.Decomposition. Every coordinate,
solution-chart, locality, kernel and triangle-lift condition is proved in this module.
This statement is local at this single formal point and asserts no convergence or
density-level LNQ primitive. -/
theorem formalKP_four_cube_uniqueness_concrete {K : Type*} [Field K] [CharZero K]
    (L : Fin 8 → Series K)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → FormalKPCharts.pull v
      (∑ f, (kpFaceEps f : K) •
        pderiv (FormalKP.vertex v) (FormalKPCharts.embed f (L f))) = 0) :
    ∃! c : K, ∃ q : Fin 8 → Fin 6 → Series K,
      (∀ f, Supported (q f)) ∧
      (∀ f i, FormalKPCharts.data.equation f ∣ pderiv i (L f) - q f i) ∧
      Decomposition FormalKPCharts.data FormalKPCharts.coordinates q c := by
  exact formalKP_four_cube_uniqueness FormalKPCharts.data FormalKPCharts.coordinates
    FormalKPCharts.charts FormalKPCharts.separation L FormalKPCharts.pull_solution hc


end IntegrableSystems.Variational.VBKP

end
