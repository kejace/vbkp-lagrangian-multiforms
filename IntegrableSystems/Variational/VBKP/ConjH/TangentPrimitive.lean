module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic

/-!
# Homogeneous primitives with a passive normal coordinate

The parameter version uses symmetry only between indices distinct from `a`.
In particular, its hypotheses impose no equation involving `pderiv a (b i)`.
The primitive is obtained by dividing the active radial polynomial coefficient
by coefficient. For a monomial of total degree `n + 1`, the divisor is its
active degree, namely `n + 1 - m a`. A pure normal monomial has divisor zero
and is assigned coefficient zero. This fixes the otherwise arbitrary normal
power without imposing a condition on the passive component of the data.

All statements concern ordinary multivariate polynomials and ordinary partial
derivatives. No choice of coordinates or power series substitution is needed.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.TangentPrimitive

open MvPolynomial Finsupp

variable {σ K : Type*} [Field K] [CharZero K]

/-- Multiply each coefficient by an independently specified scalar. -/
def scaleCoefficients (w : (σ →₀ ℕ) → K) (p : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ m ∈ p.support, monomial m (w m * p.coeff m)

omit [CharZero K] in
/-- Coefficientwise scaling does not mix monomials. -/
theorem coeff_scaleCoefficients (w : (σ →₀ ℕ) → K)
    (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (scaleCoefficients w p).coeff m = w m * p.coeff m := by
  classical
  simp only [scaleCoefficients, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

omit [CharZero K] in
/-- Coefficientwise scaling preserves every homogeneous degree. -/
theorem homogeneous_scaleCoefficients {p : MvPolynomial σ K} {n : ℕ}
    (hp : p.IsHomogeneous n) (w : (σ →₀ ℕ) → K) :
    (scaleCoefficients w p).IsHomogeneous n := by
  intro m hm
  rw [coeff_scaleCoefficients] at hm
  exact hp (right_ne_zero_of_mul hm)

omit [CharZero K] in
/-- The coefficient form of the Euler operator in a single variable. -/
theorem coeff_X_mul_pderiv (p : MvPolynomial σ K) (i : σ) (m : σ →₀ ℕ) :
    (X i * pderiv i p).coeff m = (m i : K) * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [X_mul_pderiv_monomial]
    by_cases h : d = m
    · subst d
      simp only [coeff_smul, coeff_monomial, ite_true]
      simp [nsmul_eq_mul, mul_comm]
    · simp only [coeff_smul, coeff_monomial, h, ite_false, smul_zero, mul_zero]
  | add p q hp hq =>
    simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

/-- A zero partial derivative kills every coefficient using that variable. -/
theorem coeff_eq_zero_of_pderiv_eq_zero {p : MvPolynomial σ K} {i : σ}
    (hp : pderiv i p = 0) (m : σ →₀ ℕ) (hm : m i ≠ 0) : p.coeff m = 0 := by
  have h := coeff_X_mul_pderiv p i m
  simp only [hp, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hm)

variable [Fintype σ] [DecidableEq σ]

/-- The radial polynomial on a specified set of active coordinates. -/
def radial (s : Finset σ) (b : σ → MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ i ∈ s, X i * b i

omit [CharZero K] [Fintype σ] in
/-- Symmetry on active coordinates gives the radial differentiation identity. -/
theorem pderiv_radial (s : Finset σ) (b : σ → MvPolynomial σ K)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, pderiv i (b j) = pderiv j (b i))
    {i : σ} (hi : i ∈ s) :
    pderiv i (radial s b) = b i + ∑ j ∈ s, X j * pderiv j (b i) := by
  simp only [radial, map_sum, pderiv_mul, Finset.sum_add_distrib]
  congr 1
  · simp [pderiv_X, Pi.single_apply, hi]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hsym i hi j hj]

/-- The passive-coordinate primitive, normalized to have zero pure normal term. -/
def primitive (a : σ) (n : ℕ) (b : σ → MvPolynomial σ K) : MvPolynomial σ K :=
  scaleCoefficients (fun m => ((n + 1 : ℕ) - (m a : K))⁻¹)
    (radial (Finset.univ.erase a) b)

omit [CharZero K] [Fintype σ] [DecidableEq σ] in
/-- The radial polynomial raises total homogeneous degree by one. -/
theorem homogeneous_radial (s : Finset σ) {n : ℕ} {b : σ → MvPolynomial σ K}
    (hb : ∀ i ∈ s, (b i).IsHomogeneous n) :
    (radial s b).IsHomogeneous (n + 1) := by
  apply IsHomogeneous.sum
  intro i hi
  simpa [Nat.add_comm] using (isHomogeneous_X K i).mul (hb i hi)

omit [CharZero K] in
/-- The normalized primitive is homogeneous, including for `n = 0`. -/
theorem homogeneous_primitive (a : σ) {n : ℕ} {b : σ → MvPolynomial σ K}
    (hb : ∀ i, i ≠ a → (b i).IsHomogeneous n) :
    (primitive a n b).IsHomogeneous (n + 1) := by
  apply homogeneous_scaleCoefficients
  exact homogeneous_radial _ (fun i hi => hb i (Finset.mem_erase.mp hi).1)

omit [CharZero K] in
/-- The derivative of the radial polynomial, with the normal Euler term retained. -/
theorem pderiv_radial_add_normal (a : σ) {n : ℕ} {b : σ → MvPolynomial σ K}
    (hb : ∀ i, i ≠ a → (b i).IsHomogeneous n)
    (hsym : ∀ i, i ≠ a → ∀ j, j ≠ a → pderiv i (b j) = pderiv j (b i))
    {i : σ} (hi : i ≠ a) :
    pderiv i (radial (Finset.univ.erase a) b) + X a * pderiv a (b i) =
      (n + 1) • b i := by
  rw [pderiv_radial _ b (fun i hi j hj =>
    hsym i (Finset.mem_erase.mp hi).1 j (Finset.mem_erase.mp hj).1)
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
  rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ a),
    (hb i hi).sum_X_mul_pderiv, add_nsmul, one_nsmul]
  exact add_comm _ _

/-- Every active derivative of the primitive is the prescribed component.
Only the active Jacobian is required to be symmetric. -/
theorem pderiv_primitive (a : σ) {n : ℕ} {b : σ → MvPolynomial σ K}
    (hb : ∀ i, i ≠ a → (b i).IsHomogeneous n)
    (hsym : ∀ i, i ≠ a → ∀ j, j ≠ a → pderiv i (b j) = pderiv j (b i))
    {i : σ} (hi : i ≠ a) : pderiv i (primitive a n b) = b i := by
  ext m
  have he := congrArg (fun p : MvPolynomial σ K => p.coeff m) (pderiv_radial_add_normal a hb hsym hi)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_pderiv,
    coeff_smul] at he
  simp only [nsmul_eq_mul] at he
  have hm : (m + single i 1 : σ →₀ ℕ) a = m a := by simp [hi]
  simp only [primitive, coeff_pderiv, coeff_scaleCoefficients, hm]
  rw [mul_assoc, ← coeff_pderiv]
  have hrad : (pderiv i (radial (Finset.univ.erase a) b)).coeff m =
      ((n + 1 : ℕ) - (m a : K)) * (b i).coeff m := by
    push_cast at he ⊢
    linear_combination he
  rw [hrad, ← mul_assoc]
  by_cases hc : (b i).coeff m = 0
  · simp [hc]
  have hd : m.degree = n := by
    simpa only [← degree_eq_weight_one, Pi.one_def] using hb i hi hc
  have hle : m a ≤ n := hd ▸ le_degree a m
  have hnz : ((n + 1 : ℕ) - (m a : K)) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n + 1 ≠ m a by omega))
  rw [inv_mul_cancel₀ hnz, one_mul]

omit [CharZero K] in
/-- The normalization removes precisely the pure normal coefficient. -/
theorem coeff_primitive_normal (a : σ) (n : ℕ) (b : σ → MvPolynomial σ K) :
    (primitive a n b).coeff (single a (n + 1)) = 0 := by
  simp [primitive, coeff_scaleCoefficients]

/-- Homogeneous polynomial Poincare integration with one passive variable. -/
theorem exists_primitive (a : σ) {n : ℕ} (b : σ → MvPolynomial σ K)
    (hb : ∀ i, i ≠ a → (b i).IsHomogeneous n)
    (hsym : ∀ i, i ≠ a → ∀ j, j ≠ a → pderiv i (b j) = pderiv j (b i)) :
    ∃ p : MvPolynomial σ K, p.IsHomogeneous (n + 1) ∧
      ∀ i, i ≠ a → pderiv i p = b i :=
  ⟨primitive a n b, homogeneous_primitive a hb, fun _ hi => pderiv_primitive a hb hsym hi⟩

omit [Fintype σ] in
/-- A homogeneous polynomial with zero active gradient is a pure normal power. -/
theorem eq_normal_power_of_pderiv_eq_zero (a : σ) {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) (hz : ∀ i, i ≠ a → pderiv i p = 0) :
    p = C (p.coeff (single a d)) * X a ^ d := by
  have hcoeff : ∀ m : σ →₀ ℕ, m ≠ single a d → p.coeff m = 0 := by
    intro m hm
    by_contra hc
    have hdeg : m.degree = d := by
      simpa only [← degree_eq_weight_one, Pi.one_def] using hp hc
    have hactive : ∀ i, i ≠ a → m i = 0 := by
      intro i hi
      by_contra hmi
      exact hc (coeff_eq_zero_of_pderiv_eq_zero (hz i hi) m hmi)
    have heq : m = single a (m a) := by
      ext i
      by_cases hi : i = a
      · subst i; simp
      · simp [hi, hactive i hi]
    have ha : m a = d := by
      have hdeg' := hdeg
      rw [heq, degree_single] at hdeg'
      exact hdeg'
    exact hm (by rw [heq, ha])
  ext m
  rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
  by_cases hm : single a d = m
  · subst m; simp
  · simp [hm, hcoeff m (Ne.symm hm)]

omit [Fintype σ] in
/-- The ambiguity of two homogeneous primitives is exactly a normal power. -/
theorem primitive_difference (a : σ) {p q : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (heq : ∀ i, i ≠ a → pderiv i p = pderiv i q) :
    ∃ c : K, p - q = C c * X a ^ d := by
  refine ⟨(p - q).coeff (single a d), eq_normal_power_of_pderiv_eq_zero a (hp.sub hq) ?_⟩
  intro i hi
  simp [heq i hi]

omit [CharZero K] [Fintype σ] [DecidableEq σ] in
/-- The ambiguity term really has zero derivative in each active variable. -/
theorem pderiv_normal_power (a : σ) (c : K) (d : ℕ) {i : σ} (hi : i ≠ a) :
    pderiv i (C c * X a ^ d : MvPolynomial σ K) = 0 := by
  classical
  rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hi)]
  simp

omit [Fintype σ] in
/-- Fixing the pure normal coefficient makes the active primitive unique. -/
theorem normalized_primitive_unique (a : σ) {p q : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (heq : ∀ i, i ≠ a → pderiv i p = pderiv i q)
    (hc : p.coeff (single a d) = q.coeff (single a d)) : p = q := by
  have hz : ∀ i, i ≠ a → pderiv i (p - q) = 0 := by
    intro i hi
    simp [heq i hi]
  have h := eq_normal_power_of_pderiv_eq_zero a (hp.sub hq) hz
  have hcoeff : (p - q).coeff (single a d) = 0 := by simp [hc]
  rw [hcoeff, map_zero, zero_mul] at h
  exact sub_eq_zero.mp h

/-- A unique normalized primitive exists without any passive derivative condition. -/
theorem existsUnique_normalizedPrimitive (a : σ) {n : ℕ} (b : σ → MvPolynomial σ K)
    (hb : ∀ i, i ≠ a → (b i).IsHomogeneous n)
    (hsym : ∀ i, i ≠ a → ∀ j, j ≠ a → pderiv i (b j) = pderiv j (b i)) :
    ∃! p : MvPolynomial σ K, p.IsHomogeneous (n + 1) ∧
      (∀ i, i ≠ a → pderiv i p = b i) ∧ p.coeff (single a (n + 1)) = 0 := by
  refine ⟨primitive a n b, ⟨homogeneous_primitive a hb,
    (fun i hi => pderiv_primitive a hb hsym hi), coeff_primitive_normal a n b⟩, ?_⟩
  intro q hq
  apply normalized_primitive_unique a hq.1 (homogeneous_primitive a hb)
  · intro i hi
    rw [hq.2.1 i hi, pderiv_primitive a hb hsym hi]
  · rw [hq.2.2, coeff_primitive_normal]

/-- With all variables active, the ordinary Euler primitive suffices. -/
def fullPrimitive (n : ℕ) (b : σ → MvPolynomial σ K) : MvPolynomial σ K :=
  C ((n + 1 : K)⁻¹) * radial Finset.univ b

omit [CharZero K] [DecidableEq σ] in
/-- The ordinary Euler primitive is homogeneous of the required degree. -/
theorem homogeneous_fullPrimitive {n : ℕ} {b : σ → MvPolynomial σ K}
    (hb : ∀ i, (b i).IsHomogeneous n) :
    (fullPrimitive n b).IsHomogeneous (n + 1) :=
  (homogeneous_radial Finset.univ (fun i _ => hb i)).C_mul _

/-- The Euler primitive differentiates to every component of a symmetric Jacobian. -/
theorem pderiv_fullPrimitive {n : ℕ} {b : σ → MvPolynomial σ K}
    (hb : ∀ i, (b i).IsHomogeneous n)
    (hsym : ∀ i j, pderiv i (b j) = pderiv j (b i)) (i : σ) :
    pderiv i (fullPrimitive n b) = b i := by
  rw [fullPrimitive, pderiv_C_mul, pderiv_radial _ b
    (fun i _ j _ => hsym i j) (Finset.mem_univ i),
    (hb i).sum_X_mul_pderiv]
  have hn : (n + 1 : K) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  rw [nsmul_eq_mul]
  have hn' : (n : MvPolynomial σ K) + 1 = C (n + 1 : K) := by simp
  rw [← one_add_mul, ← Nat.cast_one, ← Nat.cast_add]
  simp only [Nat.cast_add, Nat.cast_one] at hn' ⊢
  rw [add_comm 1, hn', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

/-- Poincare integration when every coordinate is active. -/
theorem exists_fullPrimitive {n : ℕ} (b : σ → MvPolynomial σ K)
    (hb : ∀ i, (b i).IsHomogeneous n)
    (hsym : ∀ i j, pderiv i (b j) = pderiv j (b i)) :
    ∃ p : MvPolynomial σ K, p.IsHomogeneous (n + 1) ∧ ∀ i, pderiv i p = b i :=
  ⟨fullPrimitive n b, homogeneous_fullPrimitive hb, pderiv_fullPrimitive hb hsym⟩

omit [DecidableEq σ] in
/-- A positive homogeneous polynomial with zero full gradient vanishes. -/
theorem eq_zero_of_pderiv_eq_zero {p : MvPolynomial σ K} {d : ℕ}
    (hd : d ≠ 0) (hp : p.IsHomogeneous d) (hz : ∀ i, pderiv i p = 0) : p = 0 := by
  have he := hp.sum_X_mul_pderiv
  simp only [hz, mul_zero, Finset.sum_const_zero] at he
  ext m
  have hm := congrArg (fun p : MvPolynomial σ K => p.coeff m) he
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_smul] at hm
  simp only [nsmul_eq_mul] at hm
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact (mul_eq_zero.mp hm.symm).resolve_left (Nat.cast_ne_zero.mpr hd)

omit [DecidableEq σ] in
/-- In positive homogeneous degree, full-gradient primitives are unique. -/
theorem fullPrimitive_unique {p q : MvPolynomial σ K} {d : ℕ}
    (hd : d ≠ 0) (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (heq : ∀ i, pderiv i p = pderiv i q) : p = q := by
  apply sub_eq_zero.mp
  exact eq_zero_of_pderiv_eq_zero hd (hp.sub hq) (fun i => by simp [heq i])

/-- The all-active Poincare primitive exists uniquely in degree `n + 1`. -/
theorem existsUnique_fullPrimitive {n : ℕ} (b : σ → MvPolynomial σ K)
    (hb : ∀ i, (b i).IsHomogeneous n)
    (hsym : ∀ i j, pderiv i (b j) = pderiv j (b i)) :
    ∃! p : MvPolynomial σ K, p.IsHomogeneous (n + 1) ∧ ∀ i, pderiv i p = b i := by
  refine ⟨fullPrimitive n b, ⟨homogeneous_fullPrimitive hb, pderiv_fullPrimitive hb hsym⟩, ?_⟩
  intro q hq
  apply fullPrimitive_unique (by omega) hq.1 (homogeneous_fullPrimitive hb)
  intro i
  rw [hq.2 i, pderiv_fullPrimitive hb hsym i]

end IntegrableSystems.Variational.VBKP.ConjH.TangentPrimitive
