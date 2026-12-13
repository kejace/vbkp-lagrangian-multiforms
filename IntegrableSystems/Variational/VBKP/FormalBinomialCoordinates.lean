module

public import IntegrableSystems.Variational.VBKP.FormalBinomialCensus
public import IntegrableSystems.Variational.VBKP.FormalCornerBridges
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# Formal exponential coordinates about an arbitrary torus point

The forward coordinate homomorphism sends the centered multiplicative variable
`Z_i = X_i-a_i` to `a_i*(exp(Y_i)-1)`. Its inverse is the formal logarithm
`log(1+Z_i/a_i)`. These are mutually inverse algebra homomorphisms, constructed
from Mathlib's formal exp/log identities. In particular the construction fixes
the coefficient field and makes no assertion about analytic convergence.

The chain rule gives `partial_Y_i (E f) = (a_i exp Y_i) E(partial_Z_i f)`.
The diagonal factors are units. Thus corner stationarity transports for arbitrary
formal series, both exactly and modulo the mapped constraint ideal. Ring
isomorphisms also transport constraint squares. This coordinate result does not
identify the formal density quotient with the pair-value matrix kernel.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalBinomialCoordinates

open MvPowerSeries Finsupp
open FormalBinomialCensus
open scoped MvPowerSeries.WithPiTopology

variable {K σ τ : Type*} [Field K] [CharZero K]

/-- Formal logarithm of `1+f`, evaluated by substitution. -/
def logAt (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  (PowerSeries.log K).subst f

@[simp] theorem constantCoeff_logAt (f : MvPowerSeries σ K)
    (hf : constantCoeff f = 0) : constantCoeff (logAt f) = 0 := by
  rw [logAt, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf]
  simp

/-- Logarithmic evaluation commutes with centered formal substitutions. -/
theorem subst_logAt (f : MvPowerSeries σ K) (hf : constantCoeff f = 0)
    (b : σ → MvPowerSeries τ K) (hb : HasSubst b) :
    subst b (logAt f) = logAt (subst b f) := by
  exact subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hf).const hb _

/-- The exp/log inverse identity at every centered multivariate series. -/
theorem expAt_logAt (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    expAt (logAt f) = 1 + f := by
  have hf' := PowerSeries.HasSubst.of_constantCoeff_zero hf
  have he := congrArg (PowerSeries.substAlgHom hf') (PowerSeries.subst_exp_log K)
  simp only [PowerSeries.coe_substAlgHom] at he
  rw [PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hf'] at he
  simpa [expAt, logAt, ← PowerSeries.coe_substAlgHom hf', map_add, map_one,
    PowerSeries.substAlgHom_X hf'] using he

/-- The log/exp inverse identity at every centered multivariate series. -/
theorem logAt_expAt_sub_one (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    logAt (expAt f - 1) = f := by
  have hf' := PowerSeries.HasSubst.of_constantCoeff_zero hf
  have he := congrArg (PowerSeries.substAlgHom hf') (PowerSeries.subst_log_exp_sub_one K)
  simp only [PowerSeries.coe_substAlgHom] at he
  rw [PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hf'] at he
  simpa [expAt, logAt, ← PowerSeries.coe_substAlgHom hf', map_sub, map_one,
    PowerSeries.substAlgHom_X hf'] using he

/-- Centered multiplicative variables as functions of centered logarithms. -/
def expVars (a : σ → K) (i : σ) : MvPowerSeries σ K :=
  C (a i) * (expAt (X i) - 1)

/-- Centered logarithms as functions of centered multiplicative variables. -/
def logVars (a : σ → K) (i : σ) : MvPowerSeries σ K :=
  logAt (C ((a i)⁻¹) * X i)

@[simp] theorem constantCoeff_expVars (a : σ → K) (i : σ) :
    constantCoeff (expVars a i) = 0 := by
  simp [expVars, constantCoeff_expAt _ (constantCoeff_X i)]

@[simp] theorem constantCoeff_logVars (a : σ → K) (i : σ) :
    constantCoeff (logVars a i) = 0 := by
  apply constantCoeff_logAt
  simp

variable [Fintype σ]

/-- The forward family admits formal substitution. -/
theorem hasSubst_expVars (a : σ → K) : HasSubst (expVars a) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_expVars a)

/-- The inverse family admits formal substitution. -/
theorem hasSubst_logVars (a : σ → K) : HasSubst (logVars a) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_logVars a)

/-- Pulling back an inverse coordinate along the exponential map recovers `Y_i`. -/
theorem exp_log_cancel (a : σ → K) (ha : ∀ i, a i ≠ 0) (i : σ) :
    subst (expVars a) (logVars a i) = X i := by
  rw [logVars, subst_logAt _ (by simp) _ (hasSubst_expVars a),
    subst_mul (hasSubst_expVars a), subst_C, subst_X (hasSubst_expVars a)]
  simp only [expVars, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (ha i), map_one, one_mul]
  exact logAt_expAt_sub_one _ (by simp)

/-- Pulling back an exponential coordinate along the logarithm recovers `Z_i`. -/
theorem log_exp_cancel (a : σ → K) (ha : ∀ i, a i ≠ 0) (i : σ) :
    subst (logVars a) (expVars a i) = X i := by
  have hb := hasSubst_logVars a
  rw [expVars, subst_mul hb, subst_C, subst_sub hb,
    subst_expAt _ (by simp) _ hb, subst_X hb]
  have hone : subst (logVars a) (1 : MvPowerSeries σ K) = 1 := by
    rw [← coe_substAlgHom hb, map_one]
  rw [hone, logVars, expAt_logAt _ (by simp), add_sub_cancel_left]
  simp only [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ha i), map_one, one_mul]

/-- Exponential coordinates give an actual algebra equivalence of formal rings.
The argument `ha` is precisely the torus condition. -/
def coordinates (a : σ → K) (ha : ∀ i, a i ≠ 0) :
    MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K :=
  AlgEquiv.ofAlgHom (substAlgHom (hasSubst_expVars a))
    (substAlgHom (hasSubst_logVars a))
    (by
      ext f : 1
      simp only [AlgHom.comp_apply, substAlgHom_apply, AlgHom.id_apply]
      rw [subst_comp_subst_apply (hasSubst_logVars a) (hasSubst_expVars a)]
      simp only [exp_log_cancel a ha, subst_self, id_eq])
    (by
      ext f : 1
      simp only [AlgHom.comp_apply, substAlgHom_apply, AlgHom.id_apply]
      rw [subst_comp_subst_apply (hasSubst_expVars a) (hasSubst_logVars a)]
      simp only [log_exp_cancel a ha, subst_self, id_eq])

/-- The equivalence is the specified exponential substitution. -/
theorem coordinates_apply (a : σ → K) (ha : ∀ i, a i ≠ 0) (f : MvPowerSeries σ K) :
    coordinates a ha f = subst (expVars a) f := by
  change substAlgHom (hasSubst_expVars a) f = _
  exact substAlgHom_apply _ _

/-- The inverse is the specified logarithmic substitution. -/
theorem coordinates_symm_apply (a : σ → K) (ha : ∀ i, a i ≠ 0)
    (f : MvPowerSeries σ K) :
    (coordinates a ha).symm f = subst (logVars a) f := by
  change substAlgHom (hasSubst_logVars a) f = _
  exact substAlgHom_apply _ _

/-- The coefficient field is fixed by the coordinate equivalence. -/
@[simp] theorem coordinates_C (a : σ → K) (ha : ∀ i, a i ≠ 0) (k : K) :
    coordinates a ha (C k) = C k := (coordinates a ha).commutes k

@[simp] theorem coordinates_X (a : σ → K) (ha : ∀ i, a i ≠ 0) (i : σ) :
    coordinates a ha (X i) = expVars a i := by
  rw [coordinates_apply, subst_X (hasSubst_expVars a)]

/-- The original multiplicative coordinate `a_i+Z_i` pulls back to
`a_i*exp(Y_i)`, so the centered chart agrees with the census factorization. -/
theorem coordinates_torus_variable (a : σ → K) (ha : ∀ i, a i ≠ 0) (i : σ) :
    coordinates a ha (C (a i) + X i) = C (a i) * expAt (X i) := by
  rw [map_add, coordinates_C, coordinates_X, expVars]
  ring

/-- The actual centered quartic binomial pulls back to the exponential binomial
used in `FormalBinomialCensus.binomial_factor`. -/
theorem coordinates_binomial (a : Fin 8 → K) (ha : ∀ i, a i ≠ 0)
    (c : Fin 7) (κ : K) :
    coordinates a ha (binomial c (C κ) (fun i ↦ C (a i) + X i)) =
      binomial c (C κ) (torusCoords a X) := by
  simp only [binomial, map_sub, map_mul, map_prod, coordinates_C,
    coordinates_torus_variable, torusCoords]

omit [CharZero K] [Fintype σ] in
/-- Formal substitution of a single variable commutes with the corresponding
partial derivative; derivatives in all other variables vanish. -/
theorem pderiv_univariate [DecidableEq σ] (P : PowerSeries K) (i j : σ) :
    pderiv i (P.subst (X j) : MvPowerSeries σ K) =
      if i = j then (PowerSeries.derivative P).subst (X j) else 0 := by
  classical
  ext d
  rw [coeff_pderiv, PowerSeries.coeff_subst_single]
  by_cases hij : i = j
  · subst i
    have he : d + single j 1 = single j ((d + single j 1 : σ →₀ ℕ) j) ↔
        d = single j (d j) := by
      simp only [Finsupp.add_apply, single_eq_same, single_add]
      exact add_right_cancel_iff
    rw [ite_eq_left (show j = j from rfl), PowerSeries.coeff_subst_single]
    simp only [he]
    split_ifs <;> simp only [Finsupp.add_apply, single_eq_same,
      PowerSeries.coeff_derivative, zero_mul]
  · have he : d + single i 1 ≠ single j ((d + single i 1 : σ →₀ ℕ) j) := by
      intro he
      have hi := congrArg (fun e : σ →₀ ℕ ↦ e i) he
      simp [hij, Ne.symm hij] at hi
    rw [ite_eq_right hij, coeff_zero, ite_eq_right he, zero_mul]

omit [Fintype σ] in
/-- The exponential Jacobian is diagonal, with invertible diagonal entries. -/
theorem pderiv_expVars [DecidableEq σ] (a : σ → K) (i j : σ) :
    pderiv i (expVars a j) =
      if i = j then C (a i) * expAt (X i) else 0 := by
  classical
  rw [expVars, Derivation.leibniz, pderiv_C, smul_zero, add_zero]
  simp only [map_sub, pderiv_one, sub_zero, expAt, pderiv_univariate,
    PowerSeries.derivative_exp, smul_eq_mul]
  split_ifs with h
  · subst j; rfl
  · simp

/-- Chain rule for all formal densities in centered multiplicative variables. -/
theorem coordinates_chain_rule (a : σ → K) (ha : ∀ i, a i ≠ 0)
    (f : MvPowerSeries σ K) (i : σ) :
    pderiv i (coordinates a ha f) =
      (C (a i) * expAt (X i)) * coordinates a ha (pderiv i f) := by
  classical
  let : UniformSpace K := ⊥
  rw [coordinates_apply,
    FormalCorner.zero_constant_substitution_chain_rule _ (constantCoeff_expVars a)]
  simp_rw [pderiv_expVars]
  simp [coordinates_apply, mul_comm]

omit [Fintype σ] in
/-- The diagonal chain-rule entries are units at every torus base point. -/
theorem isUnit_jacobian (a : σ → K) (ha : ∀ i, a i ≠ 0) (i : σ) :
    IsUnit (C (a i) * expAt (X i) : MvPowerSeries σ K) :=
  ((isUnit_iff_ne_zero.mpr (ha i)).map C).mul (isUnit_expAt _ (by simp))

/-- Exact formal corner stationarity is equivalent in the two coordinate systems. -/
theorem coordinates_stationarity (a : σ → K) (ha : ∀ i, a i ≠ 0)
    (f : MvPowerSeries σ K) :
    (∀ i, pderiv i (coordinates a ha f) = 0) ↔ ∀ i, pderiv i f = 0 := by
  simp_rw [coordinates_chain_rule]
  rw [zero_unit_diagonal _ _ (isUnit_jacobian a ha)]
  constructor
  · intro h i
    apply (coordinates a ha).injective
    simpa using h i
  · intro h i
    simp [h i]

/-- Ideal membership transports through the constructed coordinate equivalence. -/
theorem mem_map_coordinates (a : σ → K) (ha : ∀ i, a i ≠ 0)
    (I : Ideal (MvPowerSeries σ K)) (f : MvPowerSeries σ K) :
    coordinates a ha f ∈ Ideal.map (coordinates a ha).toRingHom I ↔ f ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective (coordinates a ha).toRingHom (coordinates a ha).surjective]
  constructor
  · rintro ⟨g, hg, he⟩
    exact (coordinates a ha).injective he ▸ hg
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- On-shell stationarity transports with the actual mapped ideal, for all
formal series. This is the formal `X_i partial_X_i = partial_Y_i` argument. -/
theorem coordinates_stationarity_mod (a : σ → K) (ha : ∀ i, a i ≠ 0)
    (I : Ideal (MvPowerSeries σ K)) (f : MvPowerSeries σ K) :
    (∀ i, pderiv i (coordinates a ha f) ∈ Ideal.map (coordinates a ha).toRingHom I) ↔
      ∀ i, pderiv i f ∈ I := by
  simp_rw [coordinates_chain_rule]
  rw [stationarity_unit_diagonal _ _ _ (isUnit_jacobian a ha)]
  simp only [mem_map_coordinates]

/-- Coordinate pullback commutes with every ideal power, including squares. -/
theorem coordinates_ideal_pow (a : σ → K) (ha : ∀ i, a i ≠ 0)
    (I : Ideal (MvPowerSeries σ K)) (n : ℕ) :
    Ideal.map (coordinates a ha).toRingHom (I ^ n) =
      Ideal.map (coordinates a ha).toRingHom I ^ n := by
  rw [Ideal.map_pow]

end IntegrableSystems.Variational.VBKP.FormalBinomialCoordinates
