module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial linear equations and analytic matrix left inverses

The degree-shell ℓ¹ norm satisfies the Cauchy product estimate and converts the
Euler radial equation into an elementary scalar majorant recurrence. Geometric
shell bounds are equivalent to absolute coefficient summability on a positive
polydisc. These are coefficient estimates; no identification of a formal series
with a holomorphic function is assumed.

For rectangular matrices, a fixed linear left inverse at zero reduces the problem
to a square analytic matrix. The adjugate formula then gives an analytic inverse
on a neighborhood of zero. All assertions include zero-dimensional cases.
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Filter

namespace IntegrableSystems.Variational.VBKP.Analytic.RadialODE

/-- Total degree of a multi-index. -/
def multiDeg {d : ℕ} (α : Fin d →₀ ℕ) : ℕ := α.sum fun _ k ↦ k

/-- The finite shell of multi-indices of a given total degree. -/
noncomputable def degFinset (d n : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finsupp.finite_of_degree_eq n).toFinset

@[simp] theorem mem_degFinset {d n : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ degFinset d n ↔ multiDeg α = n := by
  classical
  simp only [degFinset, Set.Finite.mem_toFinset]
  rfl

private theorem multiDeg_add {d : ℕ} (α β : Fin d →₀ ℕ) :
    multiDeg (α + β) = multiDeg α + multiDeg β := Finsupp.degree.map_add α β

private theorem multiDeg_single {d : ℕ} (i : Fin d) (n : ℕ) :
    multiDeg (Finsupp.single i n) = n := Finsupp.degree_single i n

/-- The coefficient ℓ¹ norm on a homogeneous shell. -/
noncomputable def degNorm {d : ℕ} (n : ℕ) (F : MvPowerSeries (Fin d) ℂ) : ℝ :=
  ∑ α ∈ degFinset d n, ‖MvPowerSeries.coeff α F‖

/-- Geometric growth of the homogeneous coefficient ℓ¹ norms. -/
def HasGeomDegBound {d : ℕ} (F : MvPowerSeries (Fin d) ℂ) : Prop :=
  ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ∀ n : ℕ, degNorm n F ≤ C * ρ ^ n

theorem degNorm_nonneg {d : ℕ} (n : ℕ) (F : MvPowerSeries (Fin d) ℂ) :
    0 ≤ degNorm n F := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem degNorm_add_le {d : ℕ} (n : ℕ) (F G : MvPowerSeries (Fin d) ℂ) :
    degNorm n (F + G) ≤ degNorm n F + degNorm n G := by
  classical
  simp only [degNorm, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _

theorem degNorm_smul {d : ℕ} (n : ℕ) (c : ℂ) (F : MvPowerSeries (Fin d) ℂ) :
    degNorm n (c • F) = ‖c‖ * degNorm n F := by
  classical
  simp [degNorm, Finset.mul_sum]

@[simp] theorem degNorm_zero {d : ℕ} (n : ℕ) :
    degNorm n (0 : MvPowerSeries (Fin d) ℂ) = 0 := by simp [degNorm]

private theorem degNorm_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin d) ℂ) (n : ℕ) :
    degNorm n (∑ i ∈ s, F i) ≤ ∑ i ∈ s, degNorm n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (degNorm_add_le n _ _).trans (add_le_add le_rfl ih)

/-- Multiplication by a variable shifts the homogeneous coefficient norm. -/
theorem degNorm_X_mul {d : ℕ} (i : Fin d) (n : ℕ)
    (F : MvPowerSeries (Fin d) ℂ) :
    degNorm (n + 1) (MvPowerSeries.X i * F) = degNorm n F := by
  classical
  let e := Finsupp.single i 1
  have he : multiDeg e = 1 := multiDeg_single i 1
  have ht : (degFinset d n).image (e + ·) ⊆ degFinset d (n + 1) := by
    intro α hα
    obtain ⟨β, hβ, rfl⟩ := mem_image.mp hα
    simp [multiDeg_add, he, mem_degFinset.mp hβ, Nat.add_comm]
  unfold degNorm
  rw [← Finset.sum_subset ht]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
    apply Finset.sum_congr rfl
    intro α _
    simp [e, MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul]
  · intro α hα hnot
    have h : ¬e ≤ α := by
      intro h
      have hdeg : multiDeg (α - e) = n := by
        have := multiDeg_add (α - e) e
        rw [tsub_add_cancel_of_le h, mem_degFinset.mp hα, he] at this
        omega
      exact hnot (mem_image.mpr ⟨α - e, mem_degFinset.mpr hdeg,
        add_tsub_cancel_of_le h⟩)
    change ¬Finsupp.single i 1 ≤ α at h
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, ite_eq_right h]
    exact norm_zero

@[simp] theorem degNorm_zero_X_mul {d : ℕ} (i : Fin d)
    (F : MvPowerSeries (Fin d) ℂ) : degNorm 0 (MvPowerSeries.X i * F) = 0 := by
  classical
  have h : degFinset d 0 = {0} := by
    ext α
    simp only [mem_degFinset, mem_singleton]
    exact Finsupp.degree_eq_zero_iff α
  simp [degNorm, h, MvPowerSeries.coeff_zero_X_mul]

private theorem shell_convolution {d : ℕ} (n : ℕ)
    (f : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) → ℝ) :
    (∑ α ∈ degFinset d n, ∑ p ∈ antidiagonal α, f p) =
      ∑ k ∈ range (n + 1), ∑ α ∈ degFinset d k,
        ∑ β ∈ degFinset d (n - k), f (α, β) := by
  classical
  simp_rw [← Finset.sum_product]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun a _ ↦ ⟨multiDeg a.2.1, a.2⟩)
  · rintro ⟨α, a, b⟩ ha
    simp only [mem_sigma, mem_degFinset, mem_antidiagonal] at ha
    have hdeg : multiDeg a + multiDeg b = n := by rw [← multiDeg_add, ha.2, ha.1]
    simp only [mem_sigma, mem_product, mem_degFinset, mem_range]
    exact ⟨by omega, trivial, by omega⟩
  · rintro ⟨α, a, b⟩ ha ⟨β, c, e⟩ hb h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
    simp only [mem_sigma, mem_antidiagonal] at ha hb
    obtain ⟨rfl, rfl⟩ := h.2
    congr 1
    exact ha.2.symm.trans hb.2
  · rintro ⟨k, a, b⟩ hb
    simp only [mem_sigma, mem_product, mem_degFinset, mem_range] at hb
    refine ⟨⟨a + b, (a, b)⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_degFinset, mem_antidiagonal, multiDeg_add]
      exact ⟨by omega, trivial⟩
    · simp [hb.2.1]
  · intro _ _; rfl

/-- The homogeneous coefficient ℓ¹ norms satisfy the Cauchy product inequality. -/
theorem degNorm_mul_le {d : ℕ} (n : ℕ) (F G : MvPowerSeries (Fin d) ℂ) :
    degNorm n (F * G) ≤ ∑ k ∈ range (n + 1), degNorm k F * degNorm (n - k) G := by
  classical
  calc
    _ ≤ ∑ α ∈ degFinset d n, ∑ p ∈ antidiagonal α,
        ‖MvPowerSeries.coeff p.1 F‖ * ‖MvPowerSeries.coeff p.2 G‖ := by
      apply Finset.sum_le_sum
      intro α _
      rw [MvPowerSeries.coeff_mul]
      exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
    _ = _ := by
      rw [shell_convolution]
      simp only [degNorm, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem coeff_X_pderiv {d : ℕ} (F : MvPowerSeries (Fin d) ℂ)
    (α : Fin d →₀ ℕ) (i : Fin d) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * MvPowerSeries.pderiv i F) =
      (α i : ℂ) * MvPowerSeries.coeff α F := by
  classical
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single i 1 ≤ α
  · have hi : 1 ≤ α i := by simpa using h i
    rw [ite_eq_left h, one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le h]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Nat.cast_sub hi, Nat.cast_one, sub_add_cancel, mul_comm]
  · have hi : α i = 0 := by
      by_contra hi
      apply h
      intro j
      by_cases hj : j = i
      · subst j; simpa using Nat.one_le_iff_ne_zero.mpr hi
      · simp [Finsupp.single_eq_of_ne hj]
    simp [h, hi]

/-- The Euler operator multiplies a coefficient by its total degree. -/
theorem coeff_euler_eq {d : ℕ} (F : MvPowerSeries (Fin d) ℂ)
    (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (∑ i : Fin d,
      MvPowerSeries.X i * MvPowerSeries.pderiv i F) =
      (multiDeg α : ℂ) * MvPowerSeries.coeff α F := by
  classical
  simp only [map_sum, coeff_X_pderiv, ← Finset.sum_mul, ← Nat.cast_sum]
  congr 2
  exact (Finsupp.degree_eq_sum α).symm

/-- The Euler identity on homogeneous ℓ¹ norms, including degree zero. -/
theorem degNorm_euler_eq {d : ℕ} (F : MvPowerSeries (Fin d) ℂ) (n : ℕ) :
    degNorm n (∑ i : Fin d, MvPowerSeries.X i * MvPowerSeries.pderiv i F) =
      (n : ℝ) * degNorm n F := by
  classical
  unfold degNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [coeff_euler_eq, mem_degFinset.mp hα, norm_mul]
  simp

/-- A geometric shell bound gives absolute summability on a smaller polydisc. -/
theorem HasGeomDegBound.summable_polydisc {d : ℕ} {F : MvPowerSeries (Fin d) ℂ}
    (h : HasGeomDegBound F) :
    ∃ R : ℝ, 0 < R ∧ Summable (fun α : Fin d →₀ ℕ ↦
      ‖MvPowerSeries.coeff α F‖ * R ^ multiDeg α) := by
  classical
  obtain ⟨C, ρ, hC, hρ, hF⟩ := h
  let R := (2 * (ρ + 1))⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  have hlt : ρ * R < 1 := (mul_inv_lt_iff₀ (by positivity)).mpr (by linarith)
  have hs : Summable (fun n : ℕ ↦ C * (ρ * R) ^ n) :=
    (summable_geometric_of_lt_one (mul_nonneg hρ hR.le) hlt).mul_left C
  refine ⟨R, hR, summable_of_sum_le (c := ∑' n : ℕ, C * (ρ * R) ^ n)
    (fun _ ↦ by positivity) (fun u ↦ ?_)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun α hα ↦ mem_image_of_mem multiDeg hα)]
  refine (Finset.sum_le_sum (fun n hn ↦ ?_)).trans
    (hs.sum_le_tsum _ (fun _ _ ↦ by positivity))
  calc
    _ ≤ ∑ α ∈ degFinset d n, ‖MvPowerSeries.coeff α F‖ * R ^ n := by
      have he : ∀ α ∈ u.filter (multiDeg · = n), multiDeg α = n :=
        fun α hα ↦ (mem_filter.mp hα).2
      calc
        _ = ∑ α ∈ u.filter (multiDeg · = n), ‖MvPowerSeries.coeff α F‖ * R ^ n :=
          Finset.sum_congr rfl (fun α hα ↦ by rw [he α hα])
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun α hα ↦ mem_degFinset.mpr (he α hα)) (fun _ _ _ ↦ by positivity)
    _ = degNorm n F * R ^ n := by rw [degNorm, Finset.sum_mul]
    _ ≤ C * (ρ * R) ^ n := by rw [mul_pow]; nlinarith [hF n, pow_nonneg hR.le n]

/-- Absolute coefficient summability on any positive polydisc bounds every shell. -/
theorem hasGeomDegBound_of_summable_polydisc {d : ℕ} (F : MvPowerSeries (Fin d) ℂ)
    {R : ℝ} (hR : 0 < R)
    (hs : Summable (fun α : Fin d →₀ ℕ ↦
      ‖MvPowerSeries.coeff α F‖ * R ^ multiDeg α)) : HasGeomDegBound F := by
  classical
  refine ⟨∑' α : Fin d →₀ ℕ, ‖MvPowerSeries.coeff α F‖ * R ^ multiDeg α,
    R⁻¹, tsum_nonneg (fun _ ↦ by positivity), by positivity, fun n ↦ ?_⟩
  have h := hs.sum_le_tsum (degFinset d n) (fun _ _ ↦ by positivity)
  have he : (∑ α ∈ degFinset d n, ‖MvPowerSeries.coeff α F‖ * R ^ multiDeg α) =
      degNorm n F * R ^ n := by
    rw [degNorm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α hα ↦ by rw [mem_degFinset.mp hα]
  rw [he] at h
  simpa [div_eq_mul_inv, inv_pow] using (le_div_iff₀ (pow_pos hR n)).mpr h

private theorem uniform_geom {d : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPowerSeries (Fin d) ℂ) (hF : ∀ i, HasGeomDegBound (F i)) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ∀ i n, degNorm n (F i) ≤ C * ρ ^ n := by
  classical
  choose C ρ hC hρ h using hF
  refine ⟨∑ i, C i, ∑ i, ρ i, Finset.sum_nonneg (fun i _ ↦ hC i),
    Finset.sum_nonneg (fun i _ ↦ hρ i), fun i n ↦ (h i n).trans ?_⟩
  apply mul_le_mul
  · exact Finset.single_le_sum (fun j _ ↦ hC j) (mem_univ i)
  · exact pow_le_pow_left₀ (hρ i) (Finset.single_le_sum (fun j _ ↦ hρ j) (mem_univ i)) n
  · exact pow_nonneg (hρ i) n
  · exact Finset.sum_nonneg (fun j _ ↦ hC j)

-- Carry the Cauchy convolution as an auxiliary sequence. Its recurrence is first order.
private theorem geom_of_recurrence (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (C ρ : ℝ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hrec : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * u (n + 1) ≤
      C * ((∑ j ∈ range (n + 1), ρ ^ j * u (n - j)) + ρ ^ n)) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧ ∀ n, u n ≤ K * R ^ n := by
  let T := fun n ↦ (∑ j ∈ range (n + 1), ρ ^ j * u (n - j)) + ρ ^ n
  have hsmall (n : ℕ) : u (n + 1) ≤ C * T n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := hrec n
    simp only [Nat.cast_add, Nat.cast_one] at h
    dsimp [T]
    nlinarith [hu (n + 1)]
  have hstep (n : ℕ) : T (n + 1) = u (n + 1) + ρ * T n := by
    dsimp [T]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, one_mul, pow_succ]
    simp_rw [mul_right_comm (ρ ^ _) ρ, ← Finset.sum_mul]
    ring
  have hT (n : ℕ) : T n ≤ (u 0 + 1) * (C + ρ) ^ n := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [hstep, pow_succ]
      nlinarith [hsmall n, mul_le_mul_of_nonneg_left ih (add_nonneg hC hρ)]
  refine ⟨u 0 + 1, C + ρ, by linarith [hu 0], add_nonneg hC hρ, fun n ↦ ?_⟩
  apply le_trans ?_ (hT n)
  dsimp [T]
  have h := Finset.single_le_sum (f := fun j ↦ ρ ^ j * u (n - j))
    (fun j _ ↦ mul_nonneg (pow_nonneg hρ j) (hu _)) (show 0 ∈ range (n + 1) by simp)
  simp only [pow_zero, one_mul, Nat.sub_zero] at h
  exact h.trans (le_add_of_nonneg_right (pow_nonneg hρ n))

/-- A formal solution of a radial linear system with geometrically bounded coefficients
has geometrically bounded homogeneous coefficient ℓ¹ norms. No compatibility of the
individual partial differential equations is required. -/
theorem radial_linear_ode_geom_bound {d N : ℕ}
    (A : Fin d → Fin N → Fin N → MvPowerSeries (Fin d) ℂ)
    (b : Fin d → Fin N → MvPowerSeries (Fin d) ℂ)
    (Y : Fin N → MvPowerSeries (Fin d) ℂ)
    (hA : ∀ i k l, HasGeomDegBound (A i k l))
    (hb : ∀ i k, HasGeomDegBound (b i k))
    (hODE : ∀ k : Fin N, ∑ i : Fin d,
      MvPowerSeries.X i * MvPowerSeries.pderiv i (Y k) =
      ∑ i : Fin d, MvPowerSeries.X i * ((∑ l : Fin N, A i k l * Y l) + b i k)) :
    ∀ k : Fin N, HasGeomDegBound (Y k) := by
  classical
  let f : (Fin d × Fin N × Option (Fin N)) → MvPowerSeries (Fin d) ℂ :=
    fun ⟨i, k, l⟩ ↦ match l with | none => b i k | some l => A i k l
  have hf : ∀ t, HasGeomDegBound (f t) := by
    rintro ⟨i, k, _ | l⟩
    · exact hb i k
    · exact hA i k l
  obtain ⟨C₀, ρ, hC₀, hρ, h⟩ := uniform_geom f hf
  have ha (i k l) (n : ℕ) : degNorm n (A i k l) ≤ C₀ * ρ ^ n := h (i, k, some l) n
  have hb' (i k) (n : ℕ) : degNorm n (b i k) ≤ C₀ * ρ ^ n := h (i, k, none) n
  let u := fun n ↦ ∑ k : Fin N, degNorm n (Y k)
  have hu (n : ℕ) : 0 ≤ u n := Finset.sum_nonneg fun _ _ ↦ degNorm_nonneg _ _
  have hy (k : Fin N) (n : ℕ) : degNorm n (Y k) ≤ u n :=
    Finset.single_le_sum (fun _ _ ↦ degNorm_nonneg _ _) (mem_univ k)
  let v := fun n ↦ ∑ j ∈ range (n + 1), ρ ^ j * u (n - j)
  have hv (n : ℕ) : 0 ≤ v n :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hρ j) (hu _)
  have hp (i k l) (n : ℕ) : degNorm n (A i k l * Y l) ≤ C₀ * v n := by
    refine (degNorm_mul_le n _ _).trans ?_
    dsimp [v]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ (C₀ * ρ ^ j) * u (n - j) :=
        mul_le_mul (ha i k l j) (hy l _) (degNorm_nonneg _ _) (by positivity)
      _ = _ := mul_assoc _ _ _
  have hbound (n : ℕ) : (N : ℝ) * (C₀ * v n) + C₀ * ρ ^ n ≤
      ((N : ℝ) + 1) * C₀ * (v n + ρ ^ n) := by
    nlinarith [mul_nonneg hC₀ (hv n),
      mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hC₀ (pow_nonneg hρ n))]
  have hk (k : Fin N) (n : ℕ) : ((n + 1 : ℕ) : ℝ) * degNorm (n + 1) (Y k) ≤
      (d : ℝ) * ((N : ℝ) + 1) * C₀ * (v n + ρ ^ n) := by
    calc
      _ = degNorm (n + 1) (∑ i : Fin d,
          MvPowerSeries.X i * MvPowerSeries.pderiv i (Y k)) :=
        (degNorm_euler_eq _ _).symm
      _ = degNorm (n + 1) (∑ i : Fin d,
          MvPowerSeries.X i * ((∑ l : Fin N, A i k l * Y l) + b i k)) :=
        congrArg (degNorm (n + 1)) (hODE k)
      _ ≤ ∑ i : Fin d, degNorm (n + 1)
          (MvPowerSeries.X i * ((∑ l : Fin N, A i k l * Y l) + b i k)) :=
        degNorm_sum _ _ _
      _ = ∑ i : Fin d, degNorm n ((∑ l : Fin N, A i k l * Y l) + b i k) :=
        Finset.sum_congr rfl fun i _ ↦ degNorm_X_mul i n _
      _ ≤ ∑ _i : Fin d, ((∑ _l : Fin N, C₀ * v n) + C₀ * ρ ^ n) := by
        apply Finset.sum_le_sum
        intro i _
        exact (degNorm_add_le _ _ _).trans (add_le_add
          ((degNorm_sum _ _ _).trans (Finset.sum_le_sum fun l _ ↦ hp i k l n)) (hb' i k n))
      _ = (d : ℝ) * ((N : ℝ) * (C₀ * v n) + C₀ * ρ ^ n) := by
        simp [nsmul_eq_mul]
        ring
      _ ≤ (d : ℝ) * (((N : ℝ) + 1) * C₀ * (v n + ρ ^ n)) :=
        mul_le_mul_of_nonneg_left (hbound n) (Nat.cast_nonneg d)
      _ = _ := by ring
  let C := (N : ℝ) * d * ((N : ℝ) + 1) * C₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrec (n : ℕ) : ((n + 1 : ℕ) : ℝ) * u (n + 1) ≤ C * (v n + ρ ^ n) := by
    dsimp [u]
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _k : Fin N, (d : ℝ) * ((N : ℝ) + 1) * C₀ * (v n + ρ ^ n) :=
        Finset.sum_le_sum fun k _ ↦ hk k n
      _ = _ := by simp [C, nsmul_eq_mul]; ring
  obtain ⟨K, R, hK, hR, hKR⟩ := geom_of_recurrence u hu C ρ hC hρ hrec
  exact fun k ↦ ⟨K, R, hK, hR, fun n ↦ (hy k n).trans (hKR n)⟩

/-- The usual first-order linear system implies the radial system. -/
theorem firstOrder_linear_ode_geom_bound {d N : ℕ}
    (A : Fin d → Fin N → Fin N → MvPowerSeries (Fin d) ℂ)
    (b : Fin d → Fin N → MvPowerSeries (Fin d) ℂ)
    (Y : Fin N → MvPowerSeries (Fin d) ℂ)
    (hA : ∀ i k l, HasGeomDegBound (A i k l))
    (hb : ∀ i k, HasGeomDegBound (b i k))
    (hODE : ∀ i k, MvPowerSeries.pderiv i (Y k) =
      (∑ l : Fin N, A i k l * Y l) + b i k) :
    ∀ k : Fin N, HasGeomDegBound (Y k) := by
  apply radial_linear_ode_geom_bound A b Y hA hb
  intro k
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (MvPowerSeries.X i * ·) (hODE i k)

private theorem analytic_det {d n : ℕ}
    (S : (Fin d → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (hS : ∀ i j, AnalyticAt ℂ (fun z ↦ S z i j) 0) :
    AnalyticAt ℂ (fun z ↦ (S z).det) 0 := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum univ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod univ fun i _ ↦ hS (σ i) i)

private theorem analytic_matrix_inv {d n : ℕ}
    (S : (Fin d → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (hS : ∀ i j, AnalyticAt ℂ (fun z ↦ S z i j) 0)
    (h0 : (S 0).det ≠ 0) (i j : Fin n) :
    AnalyticAt ℂ (fun z ↦ (S z)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  refine ((analytic_det S hS).inv h0).mul (analytic_det _ ?_)
  intro a b
  by_cases h : a = j
  · subst a
    simpa [Matrix.updateRow_apply] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : Fin d → ℂ ↦ (Pi.single i (1 : ℂ) : Fin n → ℂ) b) 0)
  · simpa [Matrix.updateRow_apply, h] using hS a b

/-- An injective column map admits an analytic left inverse on a neighborhood of zero. -/
theorem exists_analytic_matrix_left_inverse {d m n : ℕ}
    (M : (Fin d → ℂ) → Matrix (Fin m) (Fin n) ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) 0)
    (hinj : Function.Injective (Matrix.mulVec (M 0))) :
    ∃ L : (Fin d → ℂ) → Matrix (Fin n) (Fin m) ℂ,
      (∀ j i, AnalyticAt ℂ (fun z ↦ L z j i) 0) ∧
      (fun z ↦ L z * M z) =ᶠ[𝓝 0] fun _ ↦ 1 := by
  obtain ⟨g, hg⟩ := (M 0).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let P := LinearMap.toMatrix' g
  have hP : P * M 0 = 1 := by
    simpa [P, LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply'] using congrArg LinearMap.toMatrix' hg
  let S := fun z ↦ P * M z
  have hS : ∀ i j, AnalyticAt ℂ (fun z ↦ S z i j) 0 := by
    intro i j
    change AnalyticAt ℂ (fun z ↦ ∑ k, P i k * M z k j) 0
    exact Finset.analyticAt_fun_sum univ fun k _ ↦ analyticAt_const.mul (hM k j)
  have h0 : (S 0).det ≠ 0 := by simp [S, hP]
  refine ⟨fun z ↦ (S z)⁻¹ * P, ?_, ?_⟩
  · intro j i
    change AnalyticAt ℂ (fun z ↦ ∑ k, (S z)⁻¹ j k * P k i) 0
    exact Finset.analyticAt_fun_sum univ fun k _ ↦
      (analytic_matrix_inv S hS h0 j k).mul analyticAt_const
  · filter_upwards [(analytic_det S hS).continuousAt.eventually_ne h0] with z hz
    exact (Matrix.mul_assoc _ _ _).trans (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz))

/-- An invertible row submatrix supplies the injective column map in the preceding theorem.
The row selector need not be separately assumed injective. -/
theorem exists_analytic_matrix_left_inverse_of_rows {d m n : ℕ}
    (M : (Fin d → ℂ) → Matrix (Fin m) (Fin n) ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) 0)
    (rows : Fin n → Fin m) (hrows : ((M 0).submatrix rows id).det ≠ 0) :
    ∃ L : (Fin d → ℂ) → Matrix (Fin n) (Fin m) ℂ,
      (∀ j i, AnalyticAt ℂ (fun z ↦ L z j i) 0) ∧
      (fun z ↦ L z * M z) =ᶠ[𝓝 0] fun _ ↦ 1 := by
  apply exists_analytic_matrix_left_inverse M hM
  intro x y hxy
  apply (Matrix.mulVec_injective_iff_isUnit.mpr
    (((M 0).submatrix rows id).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hrows)))
  exact funext fun k ↦ congrFun hxy (rows k)

end IntegrableSystems.Variational.VBKP.Analytic.RadialODE
