module

public import IntegrableSystems.Variational.VBKP.StencilExactnessSeries
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polydisc power series and holomorphic stencil exactness

Convergent multivariable power series over a finite index type `σ` (for example `Fin r`)
are identified with germs of analytic functions on `σ → ℂ`.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.Variational.VBKP.Analytic

open Finset Filter MvPowerSeries
open scoped Topology

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### Polydisc convergence -/

/-- Total degree of a multi-index. -/
def multiDeg (α : σ →₀ ℕ) : ℕ := α.sum fun _ k ↦ k

theorem multiDeg_eq (α : σ →₀ ℕ) : multiDeg α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ fun _ ↦ rfl

@[simp] theorem multiDeg_add (α β : σ →₀ ℕ) : multiDeg (α + β) = multiDeg α + multiDeg β := by
  simp [multiDeg_eq, sum_add_distrib]

@[simp] theorem multiDeg_zero : multiDeg (0 : σ →₀ ℕ) = 0 := by simp [multiDeg_eq]

@[simp] theorem multiDeg_single (i : σ) (k : ℕ) : multiDeg (Finsupp.single i k) = k := by
  simp [multiDeg_eq, Finsupp.single_apply]

/-- Weighted absolute convergence on the closed polydisc of radius `R`. -/
def HasPolydiscRadius (F : MvPowerSeries σ ℂ) (R : ℝ) : Prop :=
  0 < R ∧ Summable fun α : σ →₀ ℕ ↦ ‖coeff α F‖ * R ^ multiDeg α

/-- A series converging on some nondegenerate polydisc. -/
def IsConvergentSeries (F : MvPowerSeries σ ℂ) : Prop := ∃ R, HasPolydiscRadius F R

/-- Evaluation of a series centred at `a`. -/
def evalPolydisc (F : MvPowerSeries σ ℂ) (a x : σ → ℂ) : ℂ :=
  ∑' α : σ →₀ ℕ, coeff α F * ∏ i, (x i - a i) ^ α i

/-- The monomial `y ^ α`. -/
def mono (y : σ → ℂ) (α : σ →₀ ℕ) : ℂ := ∏ i, y i ^ α i

theorem mono_add (y : σ → ℂ) (α β : σ →₀ ℕ) : mono y (α + β) = mono y α * mono y β := by
  simp [mono, pow_add, prod_mul_distrib]

@[simp] theorem mono_zero (y : σ → ℂ) : mono y 0 = 1 := by simp [mono]

theorem norm_mono_le {y : σ → ℂ} {R : ℝ} (hy : ‖y‖ ≤ R) (α : σ →₀ ℕ) :
    ‖mono y α‖ ≤ R ^ multiDeg α := by
  rw [mono, norm_prod, multiDeg_eq, ← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm y i).trans hy) _

theorem evalPolydisc_eq (F : MvPowerSeries σ ℂ) (a x : σ → ℂ) :
    evalPolydisc F a x = ∑' α, coeff α F * mono (x - a) α := rfl

variable {F G : MvPowerSeries σ ℂ} {R R' : ℝ}

theorem HasPolydiscRadius.pos (h : HasPolydiscRadius F R) : 0 < R := h.1

theorem HasPolydiscRadius.of_norm_le (h : HasPolydiscRadius F R)
    (hG : ∀ α, ‖coeff α G‖ ≤ ‖coeff α F‖) : HasPolydiscRadius G R :=
  ⟨h.1, h.2.of_nonneg_of_le (fun _ ↦ by have := h.1; positivity) fun α ↦
    mul_le_mul_of_nonneg_right (hG α) (by have := h.1; positivity)⟩

theorem HasPolydiscRadius.mono (h : HasPolydiscRadius F R) (h0 : 0 < R') (hR : R' ≤ R) :
    HasPolydiscRadius F R' :=
  ⟨h0, h.2.of_nonneg_of_le (fun _ ↦ by positivity) fun α ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hR _) (norm_nonneg _)⟩

theorem hasPolydiscRadius_of_finite (F : MvPowerSeries σ ℂ) (s : Finset (σ →₀ ℕ))
    (hs : ∀ α ∉ s, coeff α F = 0) {R : ℝ} (hR : 0 < R) : HasPolydiscRadius F R :=
  ⟨hR, summable_of_ne_finset_zero (s := s) fun α hα ↦ by simp [hs α hα]⟩

theorem hasPolydiscRadius_zero (hR : 0 < R) : HasPolydiscRadius (0 : MvPowerSeries σ ℂ) R :=
  hasPolydiscRadius_of_finite _ ∅ (by simp) hR

theorem hasPolydiscRadius_C (c : ℂ) (hR : 0 < R) : HasPolydiscRadius (C c : MvPowerSeries σ ℂ) R :=
  hasPolydiscRadius_of_finite _ {0} (fun α hα ↦ coeff_C_of_ne_zero (by simpa using hα) c) hR

theorem hasPolydiscRadius_X (i : σ) (hR : 0 < R) :
    HasPolydiscRadius (X i : MvPowerSeries σ ℂ) R :=
  hasPolydiscRadius_of_finite _ {Finsupp.single i 1} (fun α hα ↦ by
    rw [coeff_X, if_neg (by simpa using hα)]) hR

theorem HasPolydiscRadius.add (hF : HasPolydiscRadius F R) (hG : HasPolydiscRadius G R) :
    HasPolydiscRadius (F + G) R :=
  ⟨hF.1, (hF.2.add hG.2).of_nonneg_of_le (fun _ ↦ by have := hF.1; positivity) fun α ↦ by
    rw [← add_mul, map_add]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by have := hF.1; positivity)⟩

theorem HasPolydiscRadius.neg (hF : HasPolydiscRadius F R) : HasPolydiscRadius (-F) R :=
  hF.of_norm_le fun α ↦ by simp

theorem HasPolydiscRadius.sub (hF : HasPolydiscRadius F R) (hG : HasPolydiscRadius G R) :
    HasPolydiscRadius (F - G) R := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem HasPolydiscRadius.smul (c : ℂ) (hF : HasPolydiscRadius F R) :
    HasPolydiscRadius (c • F) R :=
  ⟨hF.1, (hF.2.mul_left ‖c‖).congr fun α ↦ by simp [mul_assoc]⟩

theorem HasPolydiscRadius.mul (hF : HasPolydiscRadius F R) (hG : HasPolydiscRadius G R) :
    HasPolydiscRadius (F * G) R ∧
      ∑' α, ‖coeff α (F * G)‖ * R ^ multiDeg α ≤
        (∑' α, ‖coeff α F‖ * R ^ multiDeg α) * ∑' α, ‖coeff α G‖ * R ^ multiDeg α := by
  have hR := hF.1
  set u : (σ →₀ ℕ) → ℝ := fun α ↦ ‖coeff α F‖ * R ^ multiDeg α
  set v : (σ →₀ ℕ) → ℝ := fun α ↦ ‖coeff α G‖ * R ^ multiDeg α
  have huv : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ u x.1 * v x.2 :=
    hF.2.mul_of_nonneg hG.2 (fun _ ↦ by positivity) fun _ ↦ by positivity
  have hs := summable_sum_mul_antidiagonal_of_summable_mul huv
  have hle : ∀ n, ‖coeff n (F * G)‖ * R ^ multiDeg n ≤
      ∑ kl ∈ antidiagonal n, u kl.1 * v kl.2 := fun n ↦ by
    rw [coeff_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun kl hkl ↦ ?_
    rw [mem_antidiagonal] at hkl
    simp only [u, v, ← hkl, multiDeg_add, pow_add, norm_mul]
    exact le_of_eq (by ring)
  refine ⟨⟨hR, hs.of_nonneg_of_le (fun _ ↦ by positivity) hle⟩, ?_⟩
  rw [hF.2.tsum_mul_tsum_eq_tsum_sum_antidiagonal hG.2 huv]
  exact (hs.of_nonneg_of_le (fun _ ↦ by positivity) hle).tsum_le_tsum hle hs

theorem HasPolydiscRadius.sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ ℂ}
    (hR : 0 < R) (h : ∀ i ∈ s, HasPolydiscRadius (F i) R) :
    HasPolydiscRadius (∑ i ∈ s, F i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPolydiscRadius_zero hR
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem HasPolydiscRadius.prod {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ ℂ}
    (hR : 0 < R) (h : ∀ i ∈ s, HasPolydiscRadius (F i) R) :
    HasPolydiscRadius (∏ i ∈ s, F i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPolydiscRadius_C (σ := σ) 1 hR
  | insert j s hj ih =>
    rw [prod_insert hj]
    exact ((h j (mem_insert_self _ _)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))).1

theorem HasPolydiscRadius.pow (hF : HasPolydiscRadius F R) (n : ℕ) :
    HasPolydiscRadius (F ^ n) R := by
  simpa using HasPolydiscRadius.prod (range n) hF.1 fun _ _ ↦ hF

private theorem succ_mul_half_pow_le (m : ℕ) : ((m : ℝ) + 1) * (1 / 2) ^ m ≤ 2 := by
  have h : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [pow_succ] at h
  calc ((m : ℝ) + 1) * (1 / 2) ^ m ≤ 2 ^ m * 2 * (1 / 2) ^ m := by gcongr
    _ = 2 := by rw [mul_comm, ← mul_assoc, ← mul_pow]; norm_num

theorem HasPolydiscRadius.pderiv (hF : HasPolydiscRadius F R) (i : σ) :
    HasPolydiscRadius (MvPowerSeries.pderiv i F) (R / 2) := by
  have hR := hF.1
  refine ⟨by positivity, ?_⟩
  have hinj : Function.Injective fun β : σ →₀ ℕ ↦ β + Finsupp.single i 1 := add_left_injective _
  have hs := ((hF.2.comp_injective hinj).mul_left (2 / R))
  refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun β ↦ ?_
  simp only [Function.comp, coeff_pderiv, norm_mul, multiDeg_add, multiDeg_single, pow_succ]
  have hβ : ‖((β i : ℂ) + 1)‖ = (β i : ℝ) + 1 := by norm_cast
  rw [hβ, div_pow]
  have h1 : ((β i : ℝ) + 1) * (1 / 2) ^ multiDeg β ≤ 2 := by
    refine le_trans ?_ (succ_mul_half_pow_le (multiDeg β))
    gcongr
    rw [multiDeg_eq]; exact_mod_cast single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have h2 : (R : ℝ) ^ multiDeg β / 2 ^ multiDeg β = R ^ multiDeg β * (1 / 2) ^ multiDeg β := by
    rw [div_eq_mul_one_div, one_div_pow]
  rw [h2]
  calc ‖coeff (β + Finsupp.single i 1) F‖ * ((β i : ℝ) + 1) * (R ^ multiDeg β * (1 / 2) ^ multiDeg β)
      = ‖coeff (β + Finsupp.single i 1) F‖ * R ^ multiDeg β *
          (((β i : ℝ) + 1) * (1 / 2) ^ multiDeg β) := by ring
    _ ≤ ‖coeff (β + Finsupp.single i 1) F‖ * R ^ multiDeg β * 2 := by gcongr
    _ = 2 / R * (‖coeff (β + Finsupp.single i 1) F‖ * (R ^ multiDeg β * R)) := by
      field_simp

/-- Finitely many convergent series converge on a common polydisc. -/
theorem exists_common_radius {ι : Type*} [Fintype ι] {F : ι → MvPowerSeries σ ℂ}
    (h : ∀ i, IsConvergentSeries (F i)) : ∃ R, 0 < R ∧ ∀ i, HasPolydiscRadius (F i) R := by
  choose R hR using h
  have hpos : ∀ i, 0 < R i := fun i ↦ (hR i).1
  have h1 : 0 < 1 + ∑ i, (R i)⁻¹ := by
    have := sum_nonneg fun i (_ : i ∈ univ) ↦ (inv_pos.mpr (hpos i)).le; linarith
  refine ⟨(1 + ∑ i, (R i)⁻¹)⁻¹, inv_pos.mpr h1, fun i ↦ (hR i).mono (inv_pos.mpr h1) ?_⟩
  rw [inv_le_comm₀ h1 (hpos i)]
  have := single_le_sum (fun j _ ↦ (inv_pos.mpr (hpos j)).le) (mem_univ i)
  linarith

theorem IsConvergentSeries.zero : IsConvergentSeries (0 : MvPowerSeries σ ℂ) :=
  ⟨1, hasPolydiscRadius_zero one_pos⟩

theorem IsConvergentSeries.C (c : ℂ) : IsConvergentSeries (C c : MvPowerSeries σ ℂ) :=
  ⟨1, hasPolydiscRadius_C c one_pos⟩

theorem IsConvergentSeries.one : IsConvergentSeries (1 : MvPowerSeries σ ℂ) := by
  simpa using IsConvergentSeries.C (σ := σ) 1

theorem IsConvergentSeries.X (i : σ) : IsConvergentSeries (X i : MvPowerSeries σ ℂ) :=
  ⟨1, hasPolydiscRadius_X i one_pos⟩

private theorem common₂ (hF : IsConvergentSeries F) (hG : IsConvergentSeries G) :
    ∃ R, HasPolydiscRadius F R ∧ HasPolydiscRadius G R := by
  obtain ⟨R, -, hR⟩ := exists_common_radius (F := ![F, G]) (fun i ↦ by fin_cases i <;> assumption)
  exact ⟨R, hR 0, hR 1⟩

theorem IsConvergentSeries.add (hF : IsConvergentSeries F) (hG : IsConvergentSeries G) :
    IsConvergentSeries (F + G) :=
  let ⟨R, h₁, h₂⟩ := common₂ hF hG; ⟨R, h₁.add h₂⟩

theorem IsConvergentSeries.neg (hF : IsConvergentSeries F) : IsConvergentSeries (-F) :=
  let ⟨R, h⟩ := hF; ⟨R, h.neg⟩

theorem IsConvergentSeries.sub (hF : IsConvergentSeries F) (hG : IsConvergentSeries G) :
    IsConvergentSeries (F - G) :=
  let ⟨R, h₁, h₂⟩ := common₂ hF hG; ⟨R, h₁.sub h₂⟩

theorem IsConvergentSeries.mul (hF : IsConvergentSeries F) (hG : IsConvergentSeries G) :
    IsConvergentSeries (F * G) :=
  let ⟨R, h₁, h₂⟩ := common₂ hF hG; ⟨R, (h₁.mul h₂).1⟩

theorem IsConvergentSeries.smul (c : ℂ) (hF : IsConvergentSeries F) :
    IsConvergentSeries (c • F) :=
  let ⟨R, h⟩ := hF; ⟨R, h.smul c⟩

theorem IsConvergentSeries.sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ ℂ}
    (h : ∀ i ∈ s, IsConvergentSeries (F i)) : IsConvergentSeries (∑ i ∈ s, F i) := by
  obtain ⟨R, hR0, hR⟩ := exists_common_radius (F := fun i : s ↦ F i) fun i ↦ h i i.2
  exact ⟨R, HasPolydiscRadius.sum s hR0 fun i hi ↦ hR ⟨i, hi⟩⟩

theorem IsConvergentSeries.pderiv (hF : IsConvergentSeries F) (i : σ) :
    IsConvergentSeries (MvPowerSeries.pderiv i F) :=
  let ⟨R, h⟩ := hF; ⟨R / 2, h.pderiv i⟩

/-! ### Evaluation on the polydisc -/

theorem summable_eval_norm (hF : HasPolydiscRadius F R) {y : σ → ℂ} (hy : ‖y‖ ≤ R) :
    Summable fun α ↦ ‖coeff α F * mono y α‖ :=
  hF.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_mono_le hy α) (norm_nonneg _)

theorem summable_eval (hF : HasPolydiscRadius F R) {y : σ → ℂ} (hy : ‖y‖ ≤ R) :
    Summable fun α ↦ coeff α F * mono y α :=
  (summable_eval_norm hF hy).of_norm

theorem eventually_norm_sub_le (a : σ → ℂ) (hR : 0 < R) : ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ R := by
  filter_upwards [Metric.closedBall_mem_nhds a hR] with x hx
  rwa [Metric.mem_closedBall, dist_eq_norm] at hx

@[simp] theorem evalPolydisc_zero (a x : σ → ℂ) : evalPolydisc (0 : MvPowerSeries σ ℂ) a x = 0 := by
  simp [evalPolydisc]

@[simp] theorem evalPolydisc_C (c : ℂ) (a x : σ → ℂ) :
    evalPolydisc (C c : MvPowerSeries σ ℂ) a x = c := by
  rw [evalPolydisc_eq, tsum_eq_single 0 fun α hα ↦ by simp [coeff_C_of_ne_zero hα]]
  simp

theorem evalPolydisc_add (hF : HasPolydiscRadius F R) (hG : HasPolydiscRadius G R)
    {a x : σ → ℂ} (hx : ‖x - a‖ ≤ R) :
    evalPolydisc (F + G) a x = evalPolydisc F a x + evalPolydisc G a x := by
  simp only [evalPolydisc_eq, map_add, add_mul]
  exact (summable_eval hF hx).tsum_add (summable_eval hG hx)

theorem evalPolydisc_smul (c : ℂ) (F : MvPowerSeries σ ℂ) (a x : σ → ℂ) :
    evalPolydisc (c • F) a x = c * evalPolydisc F a x := by
  simp only [evalPolydisc_eq, map_smul, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem evalPolydisc_neg (F : MvPowerSeries σ ℂ) (a x : σ → ℂ) :
    evalPolydisc (-F) a x = -evalPolydisc F a x := by
  simp only [evalPolydisc_eq, map_neg, neg_mul, tsum_neg]

theorem evalPolydisc_mul (hF : HasPolydiscRadius F R) (hG : HasPolydiscRadius G R)
    {a x : σ → ℂ} (hx : ‖x - a‖ ≤ R) :
    evalPolydisc (F * G) a x = evalPolydisc F a x * evalPolydisc G a x := by
  have hf := summable_eval_norm hF hx
  have hg := summable_eval_norm hG hx
  rw [evalPolydisc_eq, evalPolydisc_eq, evalPolydisc_eq,
    hf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_norm
      (summable_mul_of_summable_norm hf hg)]
  congr 1
  ext n
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun kl hkl ↦ ?_
  rw [mem_antidiagonal] at hkl
  rw [← hkl, mono_add]
  ring

/-! ### Words and the explicit multilinear series -/

/-- The multi-index counting the letters of a word. -/
def wordDeg {n : ℕ} (w : Fin n → σ) : σ →₀ ℕ := ∑ k, Finsupp.single (w k) 1

/-- Words of length `n` with letter counts `α`. -/
def wordClass (n : ℕ) (α : σ →₀ ℕ) : Finset (Fin n → σ) := {w | wordDeg w = α}

/-- Multi-indices of total degree `n`. -/
def degFinset (n : ℕ) : Finset (σ →₀ ℕ) := Finset.finsuppAntidiag univ n

@[simp] theorem mem_degFinset {n : ℕ} {α : σ →₀ ℕ} : α ∈ degFinset n ↔ multiDeg α = n := by
  simp [degFinset, multiDeg_eq]

@[simp] theorem mem_wordClass {n : ℕ} {α : σ →₀ ℕ} {w : Fin n → σ} :
    w ∈ wordClass n α ↔ wordDeg w = α := by
  simp [wordClass]

theorem wordDeg_apply {n : ℕ} (w : Fin n → σ) (i : σ) :
    wordDeg w i = ∑ k, if w k = i then 1 else 0 := by
  simp [wordDeg, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem multiDeg_wordDeg {n : ℕ} (w : Fin n → σ) : multiDeg (wordDeg w) = n := by
  rw [multiDeg_eq]
  simp only [wordDeg_apply]
  rw [sum_comm]
  simp

theorem mono_wordDeg {n : ℕ} (y : σ → ℂ) (w : Fin n → σ) : mono y (wordDeg w) = ∏ k, y (w k) := by
  simp only [mono, wordDeg_apply, ← prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp only [pow_ite, pow_one, pow_zero, prod_ite_eq, mem_univ, ite_true]

theorem wordDeg_comp_perm {n : ℕ} (w : Fin n → σ) (π : Equiv.Perm (Fin n)) :
    wordDeg (w ∘ π) = wordDeg w :=
  Equiv.sum_comp π fun k ↦ Finsupp.single (w k) 1

theorem wordDeg_cons {n : ℕ} (i : σ) (w : Fin n → σ) :
    wordDeg (Fin.cons i w : Fin (n + 1) → σ) = Finsupp.single i 1 + wordDeg w := by
  simp [wordDeg, Fin.sum_univ_succ]

theorem exists_wordDeg {n : ℕ} {α : σ →₀ ℕ} (h : multiDeg α = n) :
    ∃ w : Fin n → σ, wordDeg w = α := by
  induction n generalizing α with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have : α = 0 := by
      ext i
      rw [multiDeg_eq] at h
      exact (Finset.sum_eq_zero_iff.mp h) i (mem_univ i)
    simp [wordDeg, this]
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! h0
      rw [multiDeg_eq, sum_eq_zero fun i _ ↦ h0 i] at h
      omega
    have hle : Finsupp.single i 1 ≤ α :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    obtain ⟨w, hw⟩ := ih (α := α - Finsupp.single i 1) (by
      have := multiDeg_add (α - Finsupp.single i 1) (Finsupp.single i 1)
      rw [tsub_add_cancel_of_le hle, h, multiDeg_single] at this
      omega)
    exact ⟨Fin.cons i w, by rw [wordDeg_cons, hw, add_tsub_cancel_of_le hle]⟩

theorem card_wordClass_pos {n : ℕ} {α : σ →₀ ℕ} (h : multiDeg α = n) : 0 < #(wordClass n α) := by
  obtain ⟨w, hw⟩ := exists_wordDeg h
  exact card_pos.mpr ⟨w, mem_wordClass.mpr hw⟩

theorem sum_words {M : Type*} [AddCommMonoid M] (n : ℕ) (g : (Fin n → σ) → M) :
    ∑ w, g w = ∑ α ∈ degFinset n, ∑ w ∈ wordClass n α, g w := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := degFinset n) (g := wordDeg)
    (fun w _ ↦ mem_degFinset.mpr (multiDeg_wordDeg w))]
  rfl

/-- Expansion of a multilinear map on a diagonal in the coordinate basis. -/
theorem multilinear_diag {n : ℕ} (D : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ σ → ℂ) ℂ)
    (y : σ → ℂ) : D (fun _ ↦ y) =
      ∑ α ∈ degFinset n, mono y α * ∑ w ∈ wordClass n α, D (fun k ↦ Pi.single (w k) 1) := by
  have hy : y = ∑ i, y i • (Pi.single i 1 : σ → ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hy]
  rw [D.map_sum (fun _ j ↦ y j • (Pi.single j 1 : σ → ℂ))]
  simp only [D.map_smul_univ, smul_eq_mul]
  rw [sum_words]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun w hw ↦ ?_
  rw [← mono_wordDeg, mem_wordClass.mp hw]

/-- The product of the selected coordinates of `n` vectors. -/
def wordML {n : ℕ} (w : Fin n → σ) : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    fun k ↦ ContinuousLinearMap.proj (w k)

@[simp] theorem wordML_apply {n : ℕ} (w : Fin n → σ) (v : Fin n → σ → ℂ) :
    wordML w v = ∏ k, v k (w k) := by
  simp [wordML]

theorem norm_wordML_le {n : ℕ} (w : Fin n → σ) : ‖wordML w‖ ≤ 1 :=
  ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ by
    rw [wordML_apply, norm_prod, one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ norm_le_pi_norm _ _

/-- The explicit symmetric Taylor series of a polydisc series. -/
def polySeries (F : MvPowerSeries σ ℂ) : FormalMultilinearSeries ℂ (σ → ℂ) ℂ := fun n ↦
  ∑ w : Fin n → σ, (coeff (wordDeg w) F * (#(wordClass n (wordDeg w)) : ℂ)⁻¹) • wordML w

theorem polySeries_diag (F : MvPowerSeries σ ℂ) (n : ℕ) (y : σ → ℂ) :
    polySeries F n (fun _ ↦ y) = ∑ α ∈ degFinset n, coeff α F * mono y α := by
  simp only [polySeries, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smul_apply, wordML_apply, smul_eq_mul]
  rw [sum_words]
  refine sum_congr rfl fun α hα ↦ ?_
  have hne : (#(wordClass n α) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_wordClass_pos (mem_degFinset.mp hα)).ne'
  rw [sum_congr rfl fun w hw ↦ by rw [← mono_wordDeg, mem_wordClass.mp hw], sum_const,
    nsmul_eq_mul]
  field_simp

theorem polySeries_basis (F : MvPowerSeries σ ℂ) {n : ℕ} (v : Fin n → σ) :
    polySeries F n (fun k ↦ Pi.single (v k) 1) =
      coeff (wordDeg v) F * (#(wordClass n (wordDeg v)) : ℂ)⁻¹ := by
  simp only [polySeries, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smul_apply, wordML_apply, smul_eq_mul]
  rw [sum_eq_single v]
  · simp
  · intro w _ hw
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    rw [prod_eq_zero (mem_univ k) (by simp [Pi.single_apply, hk]), mul_zero]
  · simp

theorem norm_polySeries_le (F : MvPowerSeries σ ℂ) (n : ℕ) :
    ‖polySeries F n‖ ≤ ∑ α ∈ degFinset n, ‖coeff α F‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_words]
  refine sum_le_sum fun α hα ↦ ?_
  have hne : (0 : ℝ) < #(wordClass n α) := by
    exact_mod_cast card_wordClass_pos (mem_degFinset.mp hα)
  calc ∑ w ∈ wordClass n α,
        ‖(coeff (wordDeg w) F * (#(wordClass n (wordDeg w)) : ℂ)⁻¹) • wordML w‖
      ≤ ∑ w ∈ wordClass n α, ‖coeff α F‖ * (#(wordClass n α) : ℝ)⁻¹ :=
        sum_le_sum fun w hw ↦ by
          rw [mem_wordClass.mp hw, norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
          exact mul_le_of_le_one_right (by positivity) (norm_wordML_le w)
    _ = ‖coeff α F‖ := by rw [sum_const, nsmul_eq_mul]; field_simp

theorem hasSum_degree {t : (σ →₀ ℕ) → ℂ} (ht : Summable t) :
    HasSum (fun n ↦ ∑ α ∈ degFinset n, t α) (∑' α, t α) := by
  have h := ht.hasSum.tsum_fiberwise multiDeg
  have hs : ∀ n, multiDeg ⁻¹' {n} = (↑(degFinset (σ := σ) n) : Set (σ →₀ ℕ)) := fun n ↦ by
    ext; simp
  convert h using 2 with n
  rw [hs n, Finset.tsum_subtype']

theorem summable_of_degree_le {u : (σ →₀ ℕ) → ℝ} (hu : ∀ α, 0 ≤ u α) {g : ℕ → ℝ}
    (hg : Summable g) (h : ∀ n, ∑ α ∈ degFinset n, u α ≤ g n) : Summable u := by
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ (sum_nonneg fun α _ ↦ hu α).trans (h n)
  refine summable_of_sum_le hu (c := ∑' n, g n) fun s ↦ ?_
  rw [← sum_fiberwise_of_maps_to (t := s.image multiDeg) (g := multiDeg)
    (fun α hα ↦ mem_image_of_mem _ hα)]
  refine (sum_le_sum fun n _ ↦ ?_).trans (hg.sum_le_tsum _ fun n _ ↦ hg0 n)
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun α _ _ ↦ hu α) (h n)
  intro α hα
  simpa using (mem_filter.mp hα).2

theorem hasFPowerSeriesOnBall_evalPolydisc (hF : HasPolydiscRadius F R) (a : σ → ℂ) :
    HasFPowerSeriesOnBall (evalPolydisc F a) (polySeries F) a R.toNNReal where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_bound _
      (∑' α, ‖coeff α F‖ * R ^ multiDeg α) fun n ↦ ?_
    have hR := hF.1
    rw [Real.coe_toNNReal _ hR.le]
    calc ‖polySeries F n‖ * R ^ n ≤ (∑ α ∈ degFinset n, ‖coeff α F‖) * R ^ n := by
          gcongr; exact norm_polySeries_le F n
      _ = ∑ α ∈ degFinset n, ‖coeff α F‖ * R ^ multiDeg α := by
          rw [sum_mul]; exact sum_congr rfl fun α hα ↦ by rw [mem_degFinset.mp hα]
      _ ≤ _ := hF.2.sum_le_tsum _ fun _ _ ↦ by positivity
  r_pos := by simpa using hF.1
  hasSum {y} hy := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Real.coe_toNNReal _ hF.1.le] at hy
    have := hasSum_degree (summable_eval hF hy.le)
    rw [evalPolydisc_eq]
    simpa only [polySeries_diag, add_sub_cancel_left] using this

/-- A polydisc series evaluates to a function analytic at its centre. -/
theorem evalPolydisc_analyticAt (hF : HasPolydiscRadius F R) (a : σ → ℂ) :
    AnalyticAt ℂ (evalPolydisc F a) a :=
  (hasFPowerSeriesOnBall_evalPolydisc hF a).analyticAt

/-! ### Taylor coefficients -/

/-- Taylor coefficients: `(n!)⁻¹ ∑ D^n f(a)(e_w)` over words `w` with letter counts `α`.
By symmetry of `D^n f(a)` this is `(α!)⁻¹ D^n f(a)(e_w)` for any single such word. -/
def taylorMvSeries (f : (σ → ℂ) → ℂ) (a : σ → ℂ) : MvPowerSeries σ ℂ := fun α ↦
  ((multiDeg α).factorial : ℂ)⁻¹ * ∑ w ∈ wordClass (multiDeg α) α,
    ftaylorSeries ℂ f a (multiDeg α) (fun k ↦ Pi.single (w k) 1)

theorem coeff_taylorMvSeries (f : (σ → ℂ) → ℂ) (a : σ → ℂ) (α : σ →₀ ℕ) :
    coeff α (taylorMvSeries f a) = ((multiDeg α).factorial : ℂ)⁻¹ *
      ∑ w ∈ wordClass (multiDeg α) α,
        iteratedFDeriv ℂ (multiDeg α) f a (fun k ↦ Pi.single (w k) 1) := rfl

theorem coeff_taylorMvSeries_of_hasFPowerSeriesOnBall {f : (σ → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ} {a : σ → ℂ} {r : ENNReal}
    (h : HasFPowerSeriesOnBall f p a r) (α : σ →₀ ℕ) :
    coeff α (taylorMvSeries f a) =
      ∑ w ∈ wordClass (multiDeg α) α, p (multiDeg α) (fun k ↦ Pi.single (w k) 1) := by
  rw [coeff_taylorMvSeries]
  simp only [h.iteratedFDeriv_eq_sum_of_completeSpace]
  rw [sum_comm]
  have hperm : ∀ π : Equiv.Perm (Fin (multiDeg α)),
      ∑ w ∈ wordClass (multiDeg α) α, p (multiDeg α) (fun i ↦ Pi.single (w (π i)) 1) =
        ∑ w ∈ wordClass (multiDeg α) α, p (multiDeg α) (fun k ↦ Pi.single (w k) 1) :=
    fun π ↦ sum_nbij' (fun w ↦ w ∘ π) (fun w ↦ w ∘ π.symm)
      (fun w hw ↦ by simpa [wordDeg_comp_perm] using hw)
      (fun w hw ↦ by simpa [wordDeg_comp_perm] using hw)
      (fun w _ ↦ by ext; simp) (fun w _ ↦ by ext; simp) fun w _ ↦ rfl
  simp only [hperm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) _

/-- The Taylor series of an evaluated polydisc series is the series itself. -/
theorem taylorMvSeries_evalPolydisc (hF : HasPolydiscRadius F R) (a : σ → ℂ) :
    taylorMvSeries (evalPolydisc F a) a = F := by
  ext α
  rw [coeff_taylorMvSeries_of_hasFPowerSeriesOnBall (hasFPowerSeriesOnBall_evalPolydisc hF a)]
  simp only [polySeries_basis]
  have hne : (#(wordClass (multiDeg α) α) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_wordClass_pos rfl).ne'
  rw [sum_congr rfl fun w hw ↦ by rw [mem_wordClass.mp hw], sum_const, nsmul_eq_mul]
  field_simp

theorem norm_pi_single_one_le (j : σ) : ‖(Pi.single j (1 : ℂ) : σ → ℂ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    by_cases h : i = j <;> simp [Pi.single_apply, h]

/-- An analytic germ has a convergent Taylor series which represents it near the centre. -/
theorem analyticAt_hasPolydiscRadius {f : (σ → ℂ) → ℂ} {a : σ → ℂ} (hf : AnalyticAt ℂ f a) :
    ∃ R, HasPolydiscRadius (taylorMvSeries f a) R ∧
      f =ᶠ[𝓝 a] evalPolydisc (taylorMvSeries f a) a := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ', hρ'0, hρ'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρ'0' : (0 : ℝ) < ρ' := by exact_mod_cast hρ'0
  set N : ℝ := Fintype.card σ + 1
  have hN : 0 < N := by positivity
  set ρ : ℝ := ρ' / N
  have hρ : 0 < ρ := by positivity
  have hcoeff := coeff_taylorMvSeries_of_hasFPowerSeriesOnBall hp
  have hbound : ∀ α, ‖coeff α (taylorMvSeries f a)‖ ≤
      #(wordClass (multiDeg α) α) * ‖p (multiDeg α)‖ := fun α ↦ by
    rw [hcoeff]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun w _ ↦ ((p _).le_opNorm _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ norm_pi_single_one_le _)
  have hsum := p.summable_norm_mul_pow (hρ'r.trans_le hp.r_le)
  have hR : HasPolydiscRadius (taylorMvSeries f a) ρ := by
    refine ⟨hρ, summable_of_degree_le (fun _ ↦ by positivity) hsum fun n ↦ ?_⟩
    have hcard : ∑ α ∈ degFinset (σ := σ) n, (#(wordClass n α) : ℝ) = (Fintype.card σ : ℝ) ^ n := by
      have := sum_words (σ := σ) n fun _ ↦ (1 : ℝ)
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at this
      exact_mod_cast this.symm
    calc ∑ α ∈ degFinset n, ‖coeff α (taylorMvSeries f a)‖ * ρ ^ multiDeg α
        ≤ ∑ α ∈ degFinset n, (#(wordClass n α) : ℝ) * ‖p n‖ * ρ ^ n :=
          sum_le_sum fun α hα ↦ by
            obtain rfl := mem_degFinset.mp hα
            exact mul_le_mul_of_nonneg_right (hbound α) (by positivity)
      _ = ((Fintype.card σ : ℝ) * ρ) ^ n * ‖p n‖ := by
          rw [← sum_mul, ← sum_mul, hcard, mul_pow]; ring
      _ ≤ ‖p n‖ * (ρ' : ℝ) ^ n := by
          rw [mul_comm]
          gcongr
          rw [show ρ = ρ' / N from rfl, mul_div_assoc']
          rw [div_le_iff₀ hN]
          nlinarith
  refine ⟨ρ, hR, ?_⟩
  have hball : ∀ᶠ x in 𝓝 a, ‖x - a‖ < ρ := by
    filter_upwards [Metric.ball_mem_nhds a hρ] with x hx
    rwa [Metric.mem_ball, dist_eq_norm] at hx
  filter_upwards [hball] with x hx
  have hy : x - a ∈ Metric.eball (0 : σ → ℂ) r := by
    refine Metric.eball_subset_eball hρ'r.le ?_
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact hx.trans_le (div_le_self hρ'0'.le (by simp [N]))
  have h1 := hp.hasSum hy
  rw [add_sub_cancel] at h1
  have h2 := hasSum_degree (summable_eval hR hx.le)
  rw [← evalPolydisc_eq] at h2
  have he : (fun n ↦ p n fun _ ↦ x - a) =
      fun n ↦ ∑ α ∈ degFinset n, coeff α (taylorMvSeries f a) * mono (x - a) α := by
    funext n
    rw [multilinear_diag]
    refine sum_congr rfl fun α hα ↦ ?_
    obtain rfl := mem_degFinset.mp hα
    rw [hcoeff α, mul_comm]
  rw [he] at h1
  exact h1.unique h2

/-! ### Germs and Taylor series -/

variable {f g : (σ → ℂ) → ℂ} {a : σ → ℂ}

theorem taylorMvSeries_congr (h : f =ᶠ[𝓝 a] g) : taylorMvSeries f a = taylorMvSeries g a := by
  have := (h.ftaylorSeries ℂ).eq_of_nhds
  unfold taylorMvSeries
  rw [this]

theorem taylorMvSeries_eq_of_eventuallyEq (hF : HasPolydiscRadius F R)
    (h : f =ᶠ[𝓝 a] evalPolydisc F a) : taylorMvSeries f a = F :=
  (taylorMvSeries_congr h).trans (taylorMvSeries_evalPolydisc hF a)

theorem isConvergentSeries_taylorMvSeries (hf : AnalyticAt ℂ f a) :
    IsConvergentSeries (taylorMvSeries f a) :=
  let ⟨R, h, _⟩ := analyticAt_hasPolydiscRadius hf; ⟨R, h⟩

theorem eventuallyEq_evalPolydisc_taylorMvSeries (hf : AnalyticAt ℂ f a) :
    f =ᶠ[𝓝 a] evalPolydisc (taylorMvSeries f a) a :=
  (analyticAt_hasPolydiscRadius hf).choose_spec.2

theorem eventuallyEq_of_taylorMvSeries_eq (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : taylorMvSeries f a = taylorMvSeries g a) : f =ᶠ[𝓝 a] g := by
  have hf' := eventuallyEq_evalPolydisc_taylorMvSeries hf
  rw [h] at hf'
  exact hf'.trans (eventuallyEq_evalPolydisc_taylorMvSeries hg).symm

theorem eventuallyEq_iff_taylorMvSeries_eq (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    f =ᶠ[𝓝 a] g ↔ taylorMvSeries f a = taylorMvSeries g a :=
  ⟨taylorMvSeries_congr, eventuallyEq_of_taylorMvSeries_eq hf hg⟩

theorem ftaylorSeries_eq_iff_taylorMvSeries_eq (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    ftaylorSeries ℂ f a = ftaylorSeries ℂ g a ↔ taylorMvSeries f a = taylorMvSeries g a :=
  ⟨fun h ↦ by unfold taylorMvSeries; rw [h],
    fun h ↦ ((eventuallyEq_of_taylorMvSeries_eq hf hg h).ftaylorSeries ℂ).eq_of_nhds⟩

/-! ### `taylorMvSeries` is an algebra homomorphism on analytic germs -/

theorem taylorMvSeries_const (c : ℂ) (a : σ → ℂ) : taylorMvSeries (fun _ ↦ c) a = C c :=
  taylorMvSeries_eq_of_eventuallyEq (hasPolydiscRadius_C c one_pos)
    (Eventually.of_forall fun x ↦ (evalPolydisc_C c a x).symm)

theorem taylorMvSeries_zero (a : σ → ℂ) : taylorMvSeries (0 : (σ → ℂ) → ℂ) a = 0 := by
  rw [show (0 : (σ → ℂ) → ℂ) = fun _ ↦ 0 from rfl, taylorMvSeries_const, map_zero]

theorem taylorMvSeries_one (a : σ → ℂ) : taylorMvSeries (1 : (σ → ℂ) → ℂ) a = 1 := by
  rw [show (1 : (σ → ℂ) → ℂ) = fun _ ↦ 1 from rfl, taylorMvSeries_const, map_one]

private theorem rep₂ (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    ∃ R, HasPolydiscRadius (taylorMvSeries f a) R ∧ HasPolydiscRadius (taylorMvSeries g a) R ∧
      ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ R ∧ f x = evalPolydisc (taylorMvSeries f a) a x ∧
        g x = evalPolydisc (taylorMvSeries g a) a x := by
  obtain ⟨R, h1, h2⟩ := common₂ (isConvergentSeries_taylorMvSeries hf)
    (isConvergentSeries_taylorMvSeries hg)
  refine ⟨R, h1, h2, ?_⟩
  filter_upwards [eventually_norm_sub_le a h1.1, eventuallyEq_evalPolydisc_taylorMvSeries hf,
    eventuallyEq_evalPolydisc_taylorMvSeries hg] with x hx h h' using ⟨hx, h, h'⟩

theorem taylorMvSeries_add (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    taylorMvSeries (f + g) a = taylorMvSeries f a + taylorMvSeries g a := by
  obtain ⟨R, h1, h2, h⟩ := rep₂ hf hg
  refine taylorMvSeries_eq_of_eventuallyEq (h1.add h2) ?_
  filter_upwards [h] with x ⟨hx, hfx, hgx⟩
  rw [Pi.add_apply, hfx, hgx, evalPolydisc_add h1 h2 hx]

theorem taylorMvSeries_mul (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    taylorMvSeries (f * g) a = taylorMvSeries f a * taylorMvSeries g a := by
  obtain ⟨R, h1, h2, h⟩ := rep₂ hf hg
  refine taylorMvSeries_eq_of_eventuallyEq (h1.mul h2).1 ?_
  filter_upwards [h] with x ⟨hx, hfx, hgx⟩
  rw [Pi.mul_apply, hfx, hgx, evalPolydisc_mul h1 h2 hx]

theorem taylorMvSeries_smul (c : ℂ) (hf : AnalyticAt ℂ f a) :
    taylorMvSeries (c • f) a = c • taylorMvSeries f a := by
  obtain ⟨R, h1, h⟩ := analyticAt_hasPolydiscRadius hf
  refine taylorMvSeries_eq_of_eventuallyEq (h1.smul c) ?_
  filter_upwards [h] with x hx
  rw [Pi.smul_apply, hx, evalPolydisc_smul, smul_eq_mul]

theorem taylorMvSeries_neg (hf : AnalyticAt ℂ f a) :
    taylorMvSeries (-f) a = -taylorMvSeries f a := by
  obtain ⟨R, h1, h⟩ := analyticAt_hasPolydiscRadius hf
  refine taylorMvSeries_eq_of_eventuallyEq h1.neg ?_
  filter_upwards [h] with x hx
  rw [Pi.neg_apply, hx, evalPolydisc_neg]

theorem taylorMvSeries_sub (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    taylorMvSeries (f - g) a = taylorMvSeries f a - taylorMvSeries g a := by
  rw [sub_eq_add_neg, taylorMvSeries_add hf hg.neg, taylorMvSeries_neg hg, ← sub_eq_add_neg]

theorem taylorMvSeries_sum {ι : Type*} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    taylorMvSeries (∑ i ∈ s, f i) a = ∑ i ∈ s, taylorMvSeries (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylorMvSeries_zero a
  | insert j s hj ih =>
    have hs : AnalyticAt ℂ (∑ i ∈ s, f i) a := by
      exact Finset.analyticAt_sum s fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [sum_insert hj, sum_insert hj, taylorMvSeries_add (hf j (mem_insert_self _ _)) hs,
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-! ### Coordinate support -/

/-- An analytic function depending only on the coordinates in `S` has an `S`-supported
Taylor series. -/
theorem supported_taylorMvSeries {S : Set σ} (hf : AnalyticAt ℂ f a)
    (hS : DependsOn f S) :
    StencilExactnessSeries.Supported S (taylorMvSeries f a) := by
  classical
  obtain ⟨R, hR, he⟩ := analyticAt_hasPolydiscRadius hf
  let FS : MvPowerSeries σ ℂ := fun α ↦
    if (↑α.support : Set σ) ⊆ S then coeff α (taylorMvSeries f a) else 0
  have hcoeff : ∀ α, coeff α FS =
      if (↑α.support : Set σ) ⊆ S then coeff α (taylorMvSeries f a) else 0 := fun _ ↦ rfl
  let π : (σ → ℂ) → (σ → ℂ) := fun x i ↦ if i ∈ S then x i else a i
  have hπ : Continuous π := continuous_pi fun i ↦ by
    by_cases hi : i ∈ S
    · simpa [π, hi] using continuous_apply i
    · simpa [π, hi] using continuous_const
  have hπa : π a = a := by ext i; simp [π]
  have hfπ : ∀ x, f x = f (π x) := fun x ↦ hS fun i hi ↦ by simp [π, hi]
  have hterm : ∀ x α, coeff α (taylorMvSeries f a) * mono (π x - a) α =
      coeff α FS * mono (x - a) α := fun x α ↦ by
    rw [hcoeff]
    split_ifs with h
    · congr 1
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [π, hi]
      · have : α i = 0 := by
          by_contra h0; exact hi (h (Finsupp.mem_support_iff.mpr h0))
        simp [this]
    · obtain ⟨i, hi, hiS⟩ := Set.not_subset.mp h
      rw [mono, prod_eq_zero (mem_univ i)
        (by simp [π, hiS, zero_pow (Finsupp.mem_support_iff.mp hi)]), mul_zero, zero_mul]
  have hFS : HasPolydiscRadius FS R := hR.of_norm_le fun α ↦ by
    rw [hcoeff]; split_ifs <;> simp
  have h1 : taylorMvSeries f a = FS := by
    refine taylorMvSeries_eq_of_eventuallyEq hFS ?_
    have ht : Tendsto π (𝓝 a) (𝓝 a) := by have := hπ.tendsto a; rwa [hπa] at this
    filter_upwards [ht.eventually he] with x hx
    rw [hfπ x, hx, evalPolydisc_eq, evalPolydisc_eq]
    exact tsum_congr (hterm x)
  intro μ hμ
  rw [h1, hcoeff] at hμ
  split_ifs at hμ with h
  exacts [h, absurd rfl hμ]

/-- A supported polydisc series evaluates to a function of the supported coordinates only. -/
theorem dependsOn_evalPolydisc {S : Set σ} (hF : StencilExactnessSeries.Supported S F)
    (a : σ → ℂ) : DependsOn (evalPolydisc F a) S := by
  intro x y hxy
  refine tsum_congr fun α ↦ ?_
  by_cases h : coeff α F = 0
  · simp [h]
  · congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · rw [hxy i hi]
    · have : α i = 0 := by
        by_contra h0; exact hi (hF α h (Finsupp.mem_support_iff.mpr h0))
      simp [this]

/-! ### Holomorphic radial integration -/

/-- A formal series whose partial derivatives all converge converges itself. -/
theorem isConvergentSeries_of_pderiv
    (h : ∀ i, IsConvergentSeries (MvPowerSeries.pderiv i F)) : IsConvergentSeries F := by
  obtain ⟨R, hR0, hR⟩ := exists_common_radius h
  refine ⟨R, hR0, ?_⟩
  let g : σ → (σ →₀ ℕ) → ℝ := fun i α ↦ if α i = 0 then 0 else
    ‖coeff (α - Finsupp.single i 1) (MvPowerSeries.pderiv i F)‖ * R ^ multiDeg α
  have hg0 : ∀ i α, 0 ≤ g i α := fun i α ↦ by
    simp only [g]; split_ifs <;> positivity
  have hg : ∀ i, Summable (g i) := fun i ↦ by
    have hinj : Function.Injective fun β : σ →₀ ℕ ↦ β + Finsupp.single i 1 :=
      add_left_injective _
    refine (hinj.summable_iff fun α hα ↦ ?_).mp ?_
    · have : α i = 0 := by
        by_contra h0
        exact hα ⟨α - Finsupp.single i 1, tsub_add_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0))⟩
      simp [g, this]
    · refine ((hR i).2.mul_left R).congr fun β ↦ ?_
      simp only [g, Function.comp, Finsupp.add_apply, Finsupp.single_eq_same,
        Nat.add_one_ne_zero, ite_false, add_tsub_cancel_right, multiDeg_add, multiDeg_single,
        pow_succ]
      ring
  have h0 : Summable fun α : σ →₀ ℕ ↦ if α = 0 then ‖coeff 0 F‖ else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by simp_all
  refine (h0.add (summable_sum (s := univ) fun i _ ↦ hg i)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun α ↦ ?_
  have hsum0 : 0 ≤ ∑ i, g i α := sum_nonneg fun i _ ↦ hg0 i α
  by_cases hα : α = 0
  · subst hα; simpa using hsum0
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hα
  replace hi : α i ≠ 0 := by simpa using hi
  have hle : Finsupp.single i 1 ≤ α :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hgi : ‖coeff α F‖ * R ^ multiDeg α ≤ g i α := by
    simp only [g, if_neg hi, coeff_pderiv, tsub_add_cancel_of_le hle, norm_mul]
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) ?_) (by positivity)
    have : (((α - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : ℂ) + 1 = (α i : ℂ) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      push_cast [Nat.one_le_iff_ne_zero.mpr hi]; ring
    rw [this, Complex.norm_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  simp only [hα, ite_false, zero_add]
  exact hgi.trans (single_le_sum (fun j _ ↦ hg0 j α) (mem_univ i))

/-! ### Partial derivatives -/

private theorem mono_sub_single (y : σ → ℂ) (α : σ →₀ ℕ) (j : σ) :
    (∏ k ∈ univ.erase j, y k ^ α k) * ((α j : ℂ) * y j ^ (α j - 1)) =
      α j * mono y (α - Finsupp.single j 1) := by
  have hp : ∏ k ∈ univ.erase j, y k ^ (α - Finsupp.single j 1 : σ →₀ ℕ) k =
      ∏ k ∈ univ.erase j, y k ^ α k := prod_congr rfl fun k hk ↦ by
    rw [Finsupp.tsub_apply]; simp [Finsupp.single_apply, (ne_of_mem_erase hk).symm]
  rw [mono, ← mul_prod_erase univ _ (mem_univ j), hp]
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
  ring

/-- The derivative of the `α` term of a polydisc series. -/
def termDeriv (F : MvPowerSeries σ ℂ) (a : σ → ℂ) (α : σ →₀ ℕ) (y : σ → ℂ) :
    (σ → ℂ) →L[ℂ] ℂ :=
  ∑ j, (coeff α F * ((α j : ℂ) * mono (y - a) (α - Finsupp.single j 1))) •
    ContinuousLinearMap.proj j

theorem hasFDerivAt_term (F : MvPowerSeries σ ℂ) (a x : σ → ℂ) (α : σ →₀ ℕ) :
    HasFDerivAt (fun y ↦ coeff α F * mono (y - a) α) (termDeriv F a α x) x := by
  have hj : ∀ j ∈ (univ : Finset σ), HasFDerivAt (fun y : σ → ℂ ↦ (y j - a j) ^ α j)
      ((α j • (x j - a j) ^ (α j - 1)) • ContinuousLinearMap.proj j) x := fun j _ ↦
    HasFDerivAt.pow (f := fun y : σ → ℂ ↦ y j - a j)
      ((hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : σ ↦ ℂ) j x).sub_const (a j)) (α j)
  refine ((HasFDerivAt.finsetProd hj).const_mul (coeff α F)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [termDeriv, ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_sum',
    Pi.smul_apply, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
    mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have := mono_sub_single (x - a) α j
  simp only [Pi.sub_apply] at this
  rw [← this]
  ring

theorem norm_proj_le_one (j : σ) : ‖(ContinuousLinearMap.proj j : (σ → ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_le_pi_norm v j

theorem termDeriv_single (F : MvPowerSeries σ ℂ) (a : σ → ℂ) (α : σ →₀ ℕ) (y : σ → ℂ)
    (i : σ) : termDeriv F a α y (Pi.single i 1) =
      coeff α F * ((α i : ℂ) * mono (y - a) (α - Finsupp.single i 1)) := by
  simp [termDeriv, Pi.single_apply]

private theorem pow_sub_single_mul (α : σ →₀ ℕ) (j : σ) (ρ : ℝ) :
    (α j : ℝ) * ρ ^ multiDeg (α - Finsupp.single j 1) * ρ = α j * ρ ^ multiDeg α := by
  rcases Nat.eq_zero_or_pos (α j) with h | h
  · simp [h]
  · have hle : Finsupp.single j 1 ≤ α := Finsupp.single_le_iff.mpr h
    have := multiDeg_add (α - Finsupp.single j 1) (Finsupp.single j 1)
    rw [tsub_add_cancel_of_le hle, multiDeg_single] at this
    rw [mul_assoc, ← pow_succ, ← this]

theorem norm_termDeriv_le (F : MvPowerSeries σ ℂ) (a : σ → ℂ) (α : σ →₀ ℕ) {y : σ → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hy : ‖y - a‖ ≤ ρ) :
    ‖termDeriv F a α y‖ * ρ ≤ ‖coeff α F‖ * (multiDeg α * ρ ^ multiDeg α) := by
  have h1 : ‖termDeriv F a α y‖ ≤
      ∑ j, ‖coeff α F‖ * ((α j : ℝ) * ρ ^ multiDeg (α - Finsupp.single j 1)) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_proj_le_one j)).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    gcongr
    exact norm_mono_le hy _
  have h2 : ∑ j, (α j : ℝ) = multiDeg α := by rw [multiDeg_eq]; push_cast; rfl
  calc ‖termDeriv F a α y‖ * ρ
      ≤ (∑ j, ‖coeff α F‖ * ((α j : ℝ) * ρ ^ multiDeg (α - Finsupp.single j 1))) * ρ := by
        gcongr
    _ = ‖coeff α F‖ * (multiDeg α * ρ ^ multiDeg α) := by
        rw [← mul_sum, mul_assoc, sum_mul]
        simp only [pow_sub_single_mul, ← sum_mul, h2]

private theorem deg_half_pow_le (R : ℝ) (hR : 0 < R) (m : ℕ) :
    (m : ℝ) * (R / 2) ^ m ≤ 2 * R ^ m := by
  have h3 : (m : ℝ) * (1 / 2) ^ m ≤ 2 :=
    le_trans (by gcongr; linarith) (succ_mul_half_pow_le m)
  calc (m : ℝ) * (R / 2) ^ m = R ^ m * ((m : ℝ) * (1 / 2) ^ m) := by
        rw [div_eq_mul_one_div R 2, mul_pow]; ring
    _ ≤ R ^ m * 2 := by gcongr
    _ = 2 * R ^ m := by ring

/-- Termwise differentiation of a polydisc series on the half-radius ball. -/
theorem fderiv_evalPolydisc (hF : HasPolydiscRadius F R) (a : σ → ℂ) {x : σ → ℂ}
    (hx : ‖x - a‖ < R / 2) (i : σ) :
    fderiv ℂ (evalPolydisc F a) x (Pi.single i 1) =
      evalPolydisc (MvPowerSeries.pderiv i F) a x := by
  have hR := hF.1
  have hρ0 : 0 < R / 2 := by positivity
  have hDb : ∀ α y, y ∈ Metric.ball a (R / 2) →
      ‖termDeriv F a α y‖ ≤ 4 / R * (‖coeff α F‖ * R ^ multiDeg α) := by
    intro α y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h := norm_termDeriv_le F a α hρ0 hy.le
    have h2 := deg_half_pow_le R hR (multiDeg α)
    rw [← le_div_iff₀ hρ0] at h
    refine h.trans ?_
    rw [div_le_iff₀ hρ0]
    calc ‖coeff α F‖ * (multiDeg α * (R / 2) ^ multiDeg α)
        ≤ ‖coeff α F‖ * (2 * R ^ multiDeg α) := by gcongr
      _ = 4 / R * (‖coeff α F‖ * R ^ multiDeg α) * (R / 2) := by field_simp; ring
  have hxs : x ∈ Metric.ball a (R / 2) := by rwa [Metric.mem_ball, dist_eq_norm]
  have h := hasFDerivAt_tsum_of_isPreconnected (hF.2.mul_left (4 / R)) Metric.isOpen_ball
    (convex_ball a (R / 2)).isPreconnected (fun α y _ ↦ hasFDerivAt_term F a y α) hDb
    (Metric.mem_ball_self hρ0) (summable_eval hF (by simp [hR.le])) hxs
  have hsum : Summable fun α ↦ termDeriv F a α x :=
    Summable.of_norm_bounded (hF.2.mul_left (4 / R)) fun α ↦ hDb α x hxs
  have hmap := (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).map_tsum hsum
  simp only [ContinuousLinearMap.apply_apply] at hmap
  rw [show evalPolydisc F a = fun y ↦ ∑' α, coeff α F * mono (y - a) α from rfl, h.fderiv,
    hmap]
  simp only [termDeriv_single]
  have hinj : Function.Injective fun β : σ →₀ ℕ ↦ β + Finsupp.single i 1 := add_left_injective _
  rw [evalPolydisc_eq, ← hinj.tsum_eq]
  · refine tsum_congr fun β ↦ ?_
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_same, add_tsub_cancel_right]
    push_cast
    ring
  · intro α hα
    have : α i ≠ 0 := fun h ↦ hα (by simp [h])
    exact ⟨α - Finsupp.single i 1, tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr this))⟩

/-- Taylor series turn coordinate partial derivatives into formal partial derivatives. -/
theorem taylorMvSeries_fderiv_basis (hf : AnalyticAt ℂ f a) (i : σ) :
    taylorMvSeries (fun x ↦ fderiv ℂ f x (Pi.single i 1)) a =
      MvPowerSeries.pderiv i (taylorMvSeries f a) := by
  obtain ⟨R, hR, he⟩ := analyticAt_hasPolydiscRadius hf
  refine taylorMvSeries_eq_of_eventuallyEq (hR.pderiv i) ?_
  have hball : ∀ᶠ x in 𝓝 a, ‖x - a‖ < R / 2 := by
    filter_upwards [Metric.ball_mem_nhds a (half_pos hR.1)] with x hx
    rwa [Metric.mem_ball, dist_eq_norm] at hx
  filter_upwards [he.eventuallyEq_nhds, hball] with x hx hxa
  rw [hx.fderiv_eq, fderiv_evalPolydisc hR a hxa i]


/-! ### Composition -/

/-- The weighted `ℓ¹` norm on the polydisc of radius `ρ`. -/
def wnorm (F : MvPowerSeries σ ℂ) (ρ : ℝ) : ℝ := ∑' α, ‖coeff α F‖ * ρ ^ multiDeg α

theorem wnorm_nonneg (F : MvPowerSeries σ ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ wnorm F ρ :=
  tsum_nonneg fun _ ↦ by positivity

theorem wnorm_prod_le {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ ℂ} (hR : 0 < R)
    (h : ∀ i ∈ s, HasPolydiscRadius (F i) R) :
    wnorm (∏ i ∈ s, F i) R ≤ ∏ i ∈ s, wnorm (F i) R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, wnorm]
    rw [tsum_eq_single 0 fun α hα ↦ by simp [coeff_one, hα]]
    simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj]
    have hs := HasPolydiscRadius.prod s hR fun i hi ↦ h i (mem_insert_of_mem hi)
    exact ((h j (mem_insert_self _ _)).mul hs).2.trans (mul_le_mul_of_nonneg_left
      (ih fun i hi ↦ h i (mem_insert_of_mem hi)) (wnorm_nonneg _ hR.le))

theorem evalPolydisc_prod {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ ℂ} (hR : 0 < R)
    (h : ∀ i ∈ s, HasPolydiscRadius (F i) R) {a x : σ → ℂ} (hx : ‖x - a‖ ≤ R) :
    evalPolydisc (∏ i ∈ s, F i) a x = ∏ i ∈ s, evalPolydisc (F i) a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalPolydisc_C (σ := σ) 1 a x
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, evalPolydisc_mul (h j (mem_insert_self _ _))
      (HasPolydiscRadius.prod s hR fun i hi ↦ h i (mem_insert_of_mem hi)) hx,
      ih fun i hi ↦ h i (mem_insert_of_mem hi)]

theorem multiDeg_ne_zero {α : σ →₀ ℕ} (hα : α ≠ 0) : multiDeg α ≠ 0 := fun h ↦ hα <| by
  ext i
  rw [multiDeg_eq] at h
  exact (Finset.sum_eq_zero_iff.mp h) i (mem_univ i)

theorem evalPolydisc_self (F : MvPowerSeries σ ℂ) (a : σ → ℂ) :
    evalPolydisc F a a = coeff 0 F := by
  rw [evalPolydisc_eq, tsum_eq_single 0 fun α hα ↦ ?_]
  · simp
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hα
    rw [mono, prod_eq_zero (mem_univ i) (by simpa using hi), mul_zero]

theorem coeff_zero_taylorMvSeries (hf : AnalyticAt ℂ f a) : coeff 0 (taylorMvSeries f a) = f a := by
  rw [← evalPolydisc_self, ← (eventuallyEq_evalPolydisc_taylorMvSeries hf).eq_of_nhds]

theorem wnorm_pow_le {P : MvPowerSeries σ ℂ} (hP : HasPolydiscRadius P R) (n : ℕ) :
    wnorm (P ^ n) R ≤ wnorm P R ^ n := by
  simpa [prod_const] using wnorm_prod_le (range n) hP.1 fun _ _ ↦ hP

theorem evalPolydisc_pow {P : MvPowerSeries σ ℂ} (hP : HasPolydiscRadius P R) (n : ℕ)
    {a x : σ → ℂ} (hx : ‖x - a‖ ≤ R) : evalPolydisc (P ^ n) a x = evalPolydisc P a x ^ n := by
  simpa [prod_const] using evalPolydisc_prod (range n) hP.1 (fun _ _ ↦ hP) hx

/-- A series without constant term is small on small polydiscs. -/
theorem wnorm_le_of_coeff_zero {P : MvPowerSeries σ ℂ} (hP : HasPolydiscRadius P R)
    (h0 : coeff 0 P = 0) {ρ : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ R) :
    wnorm P ρ ≤ ρ / R * wnorm P R := by
  have hR := hP.1
  rw [wnorm, wnorm, ← tsum_mul_left]
  refine (hP.mono hρ hle).2.tsum_le_tsum (fun α ↦ ?_) (hP.2.mul_left _)
  by_cases hα : α = 0
  · simp [hα, h0]
  have hq : (ρ / R) ^ multiDeg α ≤ ρ / R :=
    pow_le_of_le_one (by positivity) ((div_le_one hR).mpr hle) (multiDeg_ne_zero hα)
  calc ‖coeff α P‖ * ρ ^ multiDeg α = ‖coeff α P‖ * ((ρ / R) ^ multiDeg α * R ^ multiDeg α) := by
        rw [← mul_pow, div_mul_cancel₀ _ hR.ne']
    _ ≤ ‖coeff α P‖ * (ρ / R * R ^ multiDeg α) := by gcongr
    _ = ρ / R * (‖coeff α P‖ * R ^ multiDeg α) := by ring

theorem exists_small_radius {τ : Type*} [Fintype τ] [DecidableEq τ] {P : σ → MvPowerSeries τ ℂ}
    (h0 : ∀ i, coeff 0 (P i) = 0) (hP : ∀ i, IsConvergentSeries (P i)) (hR : 0 < R) :
    ∃ ρ, 0 < ρ ∧ ∀ i, HasPolydiscRadius (P i) ρ ∧ wnorm (P i) ρ ≤ R := by
  obtain ⟨ρ₀, hρ₀, hPρ₀⟩ := exists_common_radius hP
  have hW : 0 ≤ ∑ i, wnorm (P i) ρ₀ := sum_nonneg fun i _ ↦ wnorm_nonneg _ hρ₀.le
  have ht0 : 0 < R / (R + ∑ i, wnorm (P i) ρ₀) := by positivity
  have ht1 : R / (R + ∑ i, wnorm (P i) ρ₀) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hρ : 0 < ρ₀ * (R / (R + ∑ i, wnorm (P i) ρ₀)) := by positivity
  have hle : ρ₀ * (R / (R + ∑ i, wnorm (P i) ρ₀)) ≤ ρ₀ := mul_le_of_le_one_right hρ₀.le ht1
  refine ⟨_, hρ, fun i ↦ ⟨(hPρ₀ i).mono hρ hle, ?_⟩⟩
  refine (wnorm_le_of_coeff_zero (hPρ₀ i) (h0 i) hρ hle).trans ?_
  rw [mul_div_cancel_left₀ _ hρ₀.ne', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hi : wnorm (P i) ρ₀ ≤ ∑ i, wnorm (P i) ρ₀ :=
    single_le_sum (f := fun i ↦ wnorm (P i) ρ₀) (fun i _ ↦ wnorm_nonneg _ hρ₀.le) (mem_univ i)
  nlinarith

/-- Convergence and evaluation of a substitution into a convergent series. -/
theorem subst_core {τ : Type*} [Fintype τ] [DecidableEq τ] {P : σ → MvPowerSeries τ ℂ}
    {G : MvPowerSeries σ ℂ} {ρ : ℝ} (h0 : ∀ i, coeff 0 (P i) = 0) (hG : HasPolydiscRadius G R)
    (hρ : 0 < ρ) (hP : ∀ i, HasPolydiscRadius (P i) ρ) (hPw : ∀ i, wnorm (P i) ρ ≤ R) :
    HasPolydiscRadius (MvPowerSeries.subst P G) ρ ∧ ∀ z₀ z : τ → ℂ, ‖z - z₀‖ ≤ ρ →
      evalPolydisc (MvPowerSeries.subst P G) z₀ z =
        ∑' α, coeff α G * mono (fun i ↦ evalPolydisc (P i) z₀ z) α := by
  have hsubst : HasSubst P := hasSubst_of_constantCoeff_zero fun i ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact h0 i
  have hQρ : ∀ α : σ →₀ ℕ, HasPolydiscRadius (∏ i, P i ^ α i) ρ := fun α ↦
    HasPolydiscRadius.prod _ hρ fun i _ ↦ (hP i).pow _
  have hQw : ∀ α : σ →₀ ℕ, wnorm (∏ i, P i ^ α i) ρ ≤ R ^ multiDeg α := fun α ↦ by
    refine (wnorm_prod_le _ hρ fun i _ ↦ (hP i).pow _).trans ?_
    rw [multiDeg_eq, ← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ ↦ wnorm_nonneg _ hρ.le) fun i _ ↦
      (wnorm_pow_le (hP i) _).trans (pow_le_pow_left₀ (wnorm_nonneg _ hρ.le) (hPw i) _)
  have hS : ∀ μ, coeff μ (MvPowerSeries.subst P G) =
      ∑' α, coeff α G * coeff μ (∏ i, P i ^ α i) := fun μ ↦ by
    rw [coeff_subst hsubst, ← tsum_eq_finsum (L := SummationFilter.unconditional _)
      (coeff_subst_finite hsubst G μ)]
    refine tsum_congr fun α ↦ ?_
    rw [Finsupp.prod_fintype α (fun s e ↦ P s ^ e) fun _ ↦ pow_zero _, smul_eq_mul]
  let v : (σ →₀ ℕ) × (τ →₀ ℕ) → ℝ := fun p ↦
    ‖coeff p.1 G‖ * ‖coeff p.2 (∏ i, P i ^ p.1 i)‖ * ρ ^ multiDeg p.2
  have hv0 : ∀ p, 0 ≤ v p := fun p ↦ by positivity
  have hv : Summable v := by
    refine (summable_prod_of_nonneg hv0).mpr ⟨fun α ↦ ?_, ?_⟩
    · exact ((hQρ α).2.mul_left ‖coeff α G‖).congr fun μ ↦ by simp only [v, mul_assoc]
    · refine hG.2.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hv0 _) fun α ↦ ?_
      simp only [v, mul_assoc]
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hQw α) (norm_nonneg _)
  obtain ⟨hvμ, hvsum⟩ := (summable_prod_of_nonneg fun p ↦ hv0 p.swap).mp hv.prod_symm
  simp only [Prod.swap_prod_mk] at hvμ hvsum
  have hv1 : ∀ μ, Summable fun α ↦ ‖coeff α G * coeff μ (∏ i, P i ^ α i)‖ := fun μ ↦
    ((hvμ μ).div_const (ρ ^ multiDeg μ)).congr fun α ↦ by
      simp only [v, norm_mul]
      exact mul_div_cancel_right₀ _ (by positivity)
  refine ⟨⟨hρ, hvsum.of_nonneg_of_le (fun _ ↦ by positivity) fun μ ↦ ?_⟩, fun z₀ z hz ↦ ?_⟩
  · rw [hS]
    calc ‖∑' α, coeff α G * coeff μ (∏ i, P i ^ α i)‖ * ρ ^ multiDeg μ
        ≤ (∑' α, ‖coeff α G * coeff μ (∏ i, P i ^ α i)‖) * ρ ^ multiDeg μ := by
          exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hv1 μ)) (by positivity)
      _ = ∑' α, v (α, μ) := by rw [← tsum_mul_right]; simp only [v, norm_mul]
  let u : (σ →₀ ℕ) → (τ →₀ ℕ) → ℂ := fun α μ ↦
    coeff α G * (coeff μ (∏ i, P i ^ α i) * mono (z - z₀) μ)
  have hu : Summable (Function.uncurry u) :=
    Summable.of_norm_bounded hv fun p ↦ by
      simp only [Function.uncurry, u, v, norm_mul, mul_assoc]
      gcongr
      exact norm_mono_le hz _
  have h1 : ∑' α, ∑' μ, u α μ = ∑' α, coeff α G * mono (fun i ↦ evalPolydisc (P i) z₀ z) α := by
    refine tsum_congr fun α ↦ ?_
    rw [tsum_mul_left, ← evalPolydisc_eq, evalPolydisc_prod _ hρ (fun i _ ↦ (hP i).pow _) hz,
      mono]
    congr 1
    exact prod_congr rfl fun i _ ↦ evalPolydisc_pow (hP i) _ hz
  have h2 : ∑' μ, ∑' α, u α μ = evalPolydisc (MvPowerSeries.subst P G) z₀ z := by
    rw [evalPolydisc_eq]
    refine tsum_congr fun μ ↦ ?_
    simp only [u, ← mul_assoc]
    rw [tsum_mul_right, hS]
  rw [← h1, ← h2, hu.tsum_comm]

/-- **Chain rule.** The Taylor series of `g ∘ φ` is the formal substitution of the centred
Taylor series of the components of `φ` into the Taylor series of `g`. -/
theorem taylorMvSeries_comp {τ : Type*} [Fintype τ] [DecidableEq τ]
    {φ : (τ → ℂ) → (σ → ℂ)} {z₀ : τ → ℂ} (hφ : AnalyticAt ℂ φ z₀) (hφa : φ z₀ = a)
    (hg : AnalyticAt ℂ g a) :
    taylorMvSeries (g ∘ φ) z₀ = MvPowerSeries.subst
      (fun i ↦ taylorMvSeries (fun z ↦ φ z i - a i) z₀) (taylorMvSeries g a) := by
  have hPan : ∀ i, AnalyticAt ℂ (fun z ↦ φ z i - a i) z₀ :=
    fun i ↦ ((analyticAt_pi_iff.mp hφ) i).sub analyticAt_const
  have hP0 : ∀ i, coeff 0 (taylorMvSeries (fun z ↦ φ z i - a i) z₀) = 0 := fun i ↦ by
    rw [coeff_zero_taylorMvSeries (hPan i), hφa, sub_self]
  obtain ⟨R, hG, hge⟩ := analyticAt_hasPolydiscRadius hg
  obtain ⟨ρ, hρ, hPρ⟩ :=
    exists_small_radius hP0 (fun i ↦ isConvergentSeries_taylorMvSeries (hPan i)) hG.1
  obtain ⟨hSρ, heval⟩ := subst_core hP0 hG hρ (fun i ↦ (hPρ i).1) fun i ↦ (hPρ i).2
  refine taylorMvSeries_eq_of_eventuallyEq hSρ ?_
  have hφt : Tendsto φ (𝓝 z₀) (𝓝 a) := hφa ▸ hφ.continuousAt.tendsto
  filter_upwards [eventually_norm_sub_le z₀ hρ, hφt.eventually hge,
    eventually_all.mpr fun i ↦ eventuallyEq_evalPolydisc_taylorMvSeries (hPan i)]
    with z hz hgz hPz
  rw [Function.comp_apply, hgz, heval z₀ z hz, evalPolydisc_eq]
  refine tsum_congr fun α ↦ ?_
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  change (φ z i - a i) ^ α i =
    evalPolydisc (taylorMvSeries (fun z ↦ φ z i - a i) z₀) z₀ z ^ α i
  rw [← hPz i]

/-! ### Holomorphic off-shell stencil exactness -/

section Stencil

open StencilExactnessSeries

/-- Coefficient two-cochains whose faces all contain the vertex set `S`. -/
private def locTwo (S : Finset CubeVertex) : Submodule ℂ (TwoFace → ℂ) where
  carrier := {m | ∀ q, m q ≠ 0 → (↑S : Set CubeVertex) ⊆ twoFaceVertices q}
  zero_mem' := by simp
  add_mem' := by
    intro m m' hm hm' q hq
    by_cases h : m q = 0
    · exact hm' q (by simpa [h] using hq)
    · exact hm q h
  smul_mem' c m hm q hq := hm q fun h ↦ hq (by simp [h])

/-- Closed coefficient three-cochains supported on faces containing `S`. -/
private def closedThree (S : Finset CubeVertex) : Submodule ℂ (ThreeFace → ℂ) where
  carrier := {c | (∀ f, c f ≠ 0 → (↑S : Set CubeVertex) ⊆ threeFaceVertices f) ∧
    boundaryTop (K := ℂ) c = 0}
  zero_mem' := ⟨by simp, by simp [boundaryTop]⟩
  add_mem' := by
    rintro c c' ⟨hc, hc0⟩ ⟨hc', hc0'⟩
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · by_cases h : c f = 0
      · exact hc' f (by simpa [h] using hf)
      · exact hc f h
    · unfold boundaryTop at *
      simp only [Pi.add_apply, smul_add, sum_add_distrib, hc0, hc0', add_zero]
  smul_mem' := by
    rintro r c ⟨hc, hc0⟩
    refine ⟨fun f hf ↦ hc f fun h ↦ hf (by simp [h]), ?_⟩
    unfold boundaryTop at *
    simp only [Pi.smul_apply, smul_comm _ r, ← smul_sum, hc0, smul_zero]

private theorem boundaryTop_boundaryTwo (m : TwoFace → ℂ) :
    boundaryTop (K := ℂ) (boundaryTwo (K := ℂ) m) = 0 := by
  simp only [boundaryTop, boundaryTwo, smul_smul, faceSign_sq, one_smul]
  rw [← Fintype.sum_prod_type (fun p : ThreeFace × ThreeFace ↦ pairValue m p.1 p.2)]
  refine sum_involution (fun p _ ↦ p.swap) ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  · intro p _
    rcases lt_trichotomy p.1.1 p.2.1 with h | h | h
    · simp [pairValue, h, not_lt_of_gt h]
    · simp [pairValue, h]
    · simp [pairValue, h, not_lt_of_gt h]
  · intro p _ hp he
    have heq : p.2 = p.1 := congrArg Prod.fst he
    exact hp (by simp [heq, pairValue])

private theorem boundaryTwo_mem (S : Finset CubeVertex) {m : TwoFace → ℂ} (hm : m ∈ locTwo S) :
    boundaryTwo (K := ℂ) m ∈ closedThree S := by
  refine ⟨fun f hf ↦ ?_, boundaryTop_boundaryTwo m⟩
  have hs : ∑ g, pairValue m f g ≠ 0 := fun h ↦ hf (by simp [boundaryTwo, h])
  obtain ⟨g, -, hg⟩ := exists_ne_zero_of_sum_ne_zero hs
  unfold pairValue at hg
  split_ifs at hg with h1 h2
  · exact (hm _ hg).trans fun v hv ↦ hv.1
  · exact (hm _ (neg_ne_zero.mp hg)).trans fun v hv ↦ hv.2
  · exact absurd rfl hg

private theorem embedThree_pure' (M : ThreeFace → MvPowerSeries CubeVertex ℂ) :
    Pure 3 (embedThree M) := by
  rintro ⟨s, t, u, v, ⟨⟩⟩ h
  cases s <;> cases t <;> cases u <;> cases v <;> simp_all [dimension, embedThree]

private theorem embedThree_local' (M : ThreeFace → MvPowerSeries CubeVertex ℂ)
    (hM : ∀ f, Supported (threeFaceVertices f) (M f)) :
    SeriesLocal (fun i v ↦ v i) (embedThree M) := by
  rintro ⟨s, t, u, v, ⟨⟩⟩ μ h
  cases s <;> cases t <;> cases u <;> cases v <;> simp only [embedThree] at h
  all_goals first
    | exact (h (map_zero _)).elim
    | simpa [← vertices_facet, facet, ofAxes] using hM _ μ h

private theorem differential_embed_zero (M : ThreeFace → MvPowerSeries CubeVertex ℂ)
    (hM : boundaryTop (K := ℂ) M = 0) : differential 4 (embedThree M) = 0 := by
  funext f
  by_cases hf : dimension f = 4
  · obtain ⟨s, t, u, v, ⟨⟩⟩ := f
    cases s <;> cases t <;> cases u <;> cases v <;> simp [dimension] at hf
    rw [Pi.zero_apply, ← hM]
    simp [differential, embedThree, boundaryTop, Fintype.sum_prod_type, Fin.sum_univ_succ,
      faceSign, pow_succ, neg_smul, one_smul]
    abel
  · exact differential_pure (embedThree_pure' M) _ hf

private theorem exists_local_primitive (S : Finset CubeVertex) {c : ThreeFace → ℂ}
    (hc : c ∈ closedThree S) : ∃ m ∈ locTwo S, boundaryTwo (K := ℂ) m = c := by
  classical
  obtain ⟨hcl, hc0⟩ := hc
  let μ : CubeVertex →₀ ℕ := ∑ v ∈ S, Finsupp.single v 1
  have hμ : (↑μ.support : Set CubeVertex) = ↑S := by
    ext v; simp [μ, Finsupp.finsetSum_apply, Finsupp.single_apply]
  let M : ThreeFace → MvPowerSeries CubeVertex ℂ := fun f ↦ monomial μ (c f)
  have hM : ∀ f, Supported (threeFaceVertices f) (M f) := fun f ν hν ↦ by
    rw [coeff_monomial] at hν
    split_ifs at hν with h
    · subst h; rw [hμ]; exact hcl f hν
    · exact absurd rfl hν
  have hMt : boundaryTop (K := ℂ) M = 0 := by
    have := map_boundaryTop (K := ℂ) (monomial μ : ℂ →ₗ[ℂ] MvPowerSeries CubeVertex ℂ) c
    rw [hc0, map_zero] at this
    exact this.symm
  obtain ⟨m, -, hl, hm, -⟩ := series_exact (fun i v ↦ v i) (embedThree M) (by decide : 2 + 1 < 4)
    (embedThree_pure' M) (embedThree_local' M hM) (differential_embed_zero M hMt)
  refine ⟨fun q ↦ coeff μ (orientedSquares m q), fun q hq ↦ ?_, funext fun f ↦ ?_⟩
  · rw [← hμ, ← vertices_square]
    exact hl (square q) μ fun hz ↦ hq (by simp [orientedSquares, hz])
  · have he := congrArg (coeff μ) (congrFun hm (facet f))
    rw [embedThree_facet, ← boundaryTwo_orientedSquares] at he
    rw [← map_boundaryTwo (K := ℂ) (coeff μ), he]
    simp [M]

/-- The cubical boundary on coefficient cochains. -/
private def bdMap (S : Finset CubeVertex) : locTwo S →ₗ[ℂ] closedThree S where
  toFun m := ⟨boundaryTwo (K := ℂ) m.1, boundaryTwo_mem S m.2⟩
  map_add' m m' := Subtype.ext <| funext fun f ↦ by
    change boundaryTwo (K := ℂ) (m.1 + m'.1) f = boundaryTwo (K := ℂ) m.1 f +
      boundaryTwo (K := ℂ) m'.1 f
    simp only [boundaryTwo, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun g _ ↦ ?_
    unfold pairValue
    split_ifs <;> simp <;> ring
  map_smul' r m := Subtype.ext <| funext fun f ↦ by
    change boundaryTwo (K := ℂ) (r • m.1) f = r * boundaryTwo (K := ℂ) m.1 f
    simp only [boundaryTwo, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    unfold pairValue
    split_ifs <;> simp <;> ring

private theorem exists_primInv (S : Finset CubeVertex) :
    ∃ g : closedThree S →ₗ[ℂ] locTwo S, (bdMap S).comp g = LinearMap.id :=
  (bdMap S).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr fun c ↦ by
    obtain ⟨m, hm, he⟩ := exists_local_primitive S c.2
    exact ⟨⟨m, hm⟩, Subtype.ext he⟩)

/-- A chosen linear primitive on each coefficient complex. -/
private def primInv (S : Finset CubeVertex) : closedThree S →ₗ[ℂ] locTwo S :=
  (exists_primInv S).choose

private theorem bdMap_primInv (S : Finset CubeVertex) (c : closedThree S) :
    boundaryTwo (K := ℂ) (primInv S c : TwoFace → ℂ) = c :=
  congrArg Subtype.val (LinearMap.congr_fun (exists_primInv S).choose_spec c)

/-- A uniform bound for all the coefficient primitives: there are finitely many supports. -/
private def primConst : ℝ :=
  ∑ S : Finset CubeVertex, ‖LinearMap.toContinuousLinearMap (primInv S)‖

private theorem primConst_nonneg : 0 ≤ primConst :=
  sum_nonneg fun S _ ↦ norm_nonneg (LinearMap.toContinuousLinearMap (primInv S))

private theorem norm_primInv_le (S : Finset CubeVertex) (c : closedThree S) :
    ‖(primInv S c : TwoFace → ℂ)‖ ≤ primConst * ‖(c : ThreeFace → ℂ)‖ := by
  have h1 := (LinearMap.toContinuousLinearMap (primInv S)).le_opNorm c
  rw [LinearMap.coe_toContinuousLinearMap'] at h1
  have h2 : ‖LinearMap.toContinuousLinearMap (primInv S)‖ ≤ primConst :=
    single_le_sum (f := fun S ↦ ‖LinearMap.toContinuousLinearMap (primInv S)‖)
      (fun T _ ↦ norm_nonneg (LinearMap.toContinuousLinearMap (primInv T))) (mem_univ S)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

theorem analyticAt_pairExtension {m : TwoFace → (CubeVertex → ℂ) → ℂ} {a : CubeVertex → ℂ}
    (hm : ∀ q, AnalyticAt ℂ (m q) a) (f g : ThreeFace) :
    AnalyticAt ℂ (pairExtension m f g) a := by
  unfold pairExtension
  split_ifs
  · exact hm _
  · exact (hm _).neg
  · exact analyticAt_const

theorem analyticAt_d_h {m : TwoFace → (CubeVertex → ℂ) → ℂ} {a : CubeVertex → ℂ}
    (hm : ∀ q, AnalyticAt ℂ (m q) a) (f : ThreeFace) : AnalyticAt ℂ (d_h m f) a :=
  (Finset.analyticAt_sum _ fun g _ ↦ analyticAt_pairExtension hm f g).const_smul

/-- Taylor series commute with the horizontal stencil differential. -/
theorem taylorMvSeries_d_h {m : TwoFace → (CubeVertex → ℂ) → ℂ} {a : CubeVertex → ℂ}
    (hm : ∀ q, AnalyticAt ℂ (m q) a) (f : ThreeFace) :
    taylorMvSeries (d_h m f) a = boundaryTwo (K := ℂ) (fun q ↦ taylorMvSeries (m q) a) f := by
  rw [d_h, taylorMvSeries_smul _ (Finset.analyticAt_sum _ fun g _ ↦
    analyticAt_pairExtension hm f g), taylorMvSeries_sum _ fun g _ ↦
      analyticAt_pairExtension hm f g, boundaryTwo]
  congr 1
  refine sum_congr rfl fun g _ ↦ ?_
  unfold pairExtension pairValue
  split_ifs
  · rfl
  · exact taylorMvSeries_neg (hm _)
  · exact taylorMvSeries_zero a

/-- **Holomorphic off-shell stencil exactness** (`prop:stencil`). A face-local analytic
three-cochain whose alternating facet sum vanishes near `a` is, near `a`, the horizontal
boundary of a globally square-local two-cochain analytic at `a`. -/
theorem holomorphic_stencil_exactness (a : CubeVertex → ℂ)
    (M : ThreeFace → (CubeVertex → ℂ) → ℂ) (hM : IsThreeCochain M)
    (ha : ∀ f, AnalyticAt ℂ (M f) a) (hd : d_top M =ᶠ[𝓝 a] 0) :
    ∃ m : TwoFace → (CubeVertex → ℂ) → ℂ, IsTwoCochain m ∧ (∀ q, AnalyticAt ℂ (m q) a) ∧
      ∀ f, d_h m f =ᶠ[𝓝 a] M f := by
  classical
  let T : ThreeFace → MvPowerSeries CubeVertex ℂ := fun f ↦ taylorMvSeries (M f) a
  obtain ⟨R, hR0, hR⟩ := exists_common_radius fun f ↦ isConvergentSeries_taylorMvSeries (ha f)
  have hloc : ∀ f, Supported (threeFaceVertices f) (T f) :=
    fun f ↦ supported_taylorMvSeries (ha f) (hM f)
  have htop : boundaryTop (K := ℂ) T = 0 := by
    have h1 : taylorMvSeries (d_top M) a = 0 :=
      (taylorMvSeries_congr hd).trans (taylorMvSeries_zero a)
    rw [d_top, taylorMvSeries_sum _ fun f _ ↦ (ha f).const_smul] at h1
    rw [← h1, boundaryTop]
    exact sum_congr rfl fun f _ ↦ (taylorMvSeries_smul _ (ha f)).symm
  have hc : ∀ μ, (fun f ↦ coeff μ (T f)) ∈ closedThree μ.support := fun μ ↦
    ⟨fun f hf ↦ hloc f μ hf, by
      have := map_boundaryTop (K := ℂ) (coeff μ) T
      rw [htop, map_zero] at this
      exact this.symm⟩
  let mF : TwoFace → MvPowerSeries CubeVertex ℂ := fun q μ ↦
    (primInv μ.support ⟨_, hc μ⟩ : TwoFace → ℂ) q
  have hmF : ∀ q μ, coeff μ (mF q) = (primInv μ.support ⟨_, hc μ⟩ : TwoFace → ℂ) q :=
    fun _ _ ↦ rfl
  have hmF_bd : ∀ f, boundaryTwo (K := ℂ) mF f = T f := fun f ↦ by
    ext μ
    rw [map_boundaryTwo (K := ℂ) (coeff μ)]
    simp only [hmF]
    exact congrFun (bdMap_primInv μ.support ⟨_, hc μ⟩) f
  have hmF_loc : ∀ q, Supported (twoFaceVertices q) (mF q) := fun q μ hμ ↦
    (primInv μ.support ⟨_, hc μ⟩).2 q hμ
  have hmF_rad : ∀ q, HasPolydiscRadius (mF q) R := fun q ↦ by
    refine ⟨hR0, ?_⟩
    have hs : Summable fun μ ↦ primConst * ∑ f, ‖coeff μ (T f)‖ * R ^ multiDeg μ :=
      (summable_sum fun f _ ↦ (hR f).2).mul_left _
    refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun μ ↦ ?_
    rw [← sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ‖coeff μ (mF q)‖ ≤ ‖(primInv μ.support ⟨_, hc μ⟩ : TwoFace → ℂ)‖ :=
          norm_le_pi_norm _ q
      _ ≤ primConst * ‖(fun f ↦ coeff μ (T f))‖ := norm_primInv_le _ _
      _ ≤ primConst * ∑ f, ‖coeff μ (T f)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ primConst_nonneg
          exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun f ↦
            single_le_sum (f := fun f ↦ ‖coeff μ (T f)‖) (fun _ _ ↦ norm_nonneg _) (mem_univ f)
  refine ⟨fun q ↦ evalPolydisc (mF q) a, fun q ↦ dependsOn_evalPolydisc (hmF_loc q) a,
    fun q ↦ evalPolydisc_analyticAt (hmF_rad q) a, fun f ↦ ?_⟩
  have han : ∀ q, AnalyticAt ℂ (evalPolydisc (mF q) a) a :=
    fun q ↦ evalPolydisc_analyticAt (hmF_rad q) a
  refine eventuallyEq_of_taylorMvSeries_eq (analyticAt_d_h han f) (ha f) ?_
  rw [taylorMvSeries_d_h han f]
  simp only [fun q ↦ taylorMvSeries_evalPolydisc (hmF_rad q) a]
  exact hmF_bd f

end Stencil

end IntegrableSystems.Variational.VBKP.Analytic
