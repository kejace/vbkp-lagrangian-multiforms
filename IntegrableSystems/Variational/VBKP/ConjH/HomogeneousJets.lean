module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic

/-!
# Homogeneous jets of centered substitutions

All cutoffs in this file are strict: `truncTotal (k + 1)` retains degree `k`.
The polynomial `jet k f` retains just degree `k`. The source and target variable
sets may be arbitrary finite types. No coordinate ordering is imposed here.

The substitution is Mathlib's actual `MvPowerSeries.subst`, with its
`HasSubst` witness obtained from vanishing constant coefficients. Polynomial
inputs are evaluated by `MvPolynomial.aeval`. The next homogeneous component
uses ordinary partial derivatives, without divided-power normalization.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.HomogeneousJets

open Finset

variable {K σ τ : Type*} [Field K]

/-- The polynomial consisting of exactly one homogeneous block. -/
noncomputable def jet [Finite σ] (d : ℕ) :
    MvPowerSeries σ K →ₗ[K] MvPolynomial σ K :=
  MvPowerSeries.truncFinset K (Finsupp.finite_of_degree_eq d).toFinset

/-- Exact coefficient formula, including blocks which vanish. -/
theorem coeff_jet [Finite σ] (d : ℕ) (f : MvPowerSeries σ K) (e : σ →₀ ℕ) :
    (jet d f).coeff e = if e.degree = d then MvPowerSeries.coeff e f else 0 := by
  classical
  simp [jet, MvPowerSeries.coeff_truncFinset]

/-- Polynomial and formal-series homogeneous components agree. -/
theorem coe_jet [Finite σ] (d : ℕ) (f : MvPowerSeries σ K) :
    (jet d f : MvPowerSeries σ K) = f.homogeneousComponent d := by
  ext e
  simp [coeff_jet, MvPowerSeries.coeff_homogeneousComponent]

/-- The extracted polynomial is homogeneous in its stated degree. -/
theorem jet_homogeneous [Finite σ] (d : ℕ) (f : MvPowerSeries σ K) :
    (jet d f).IsHomogeneous d := by
  intro e he
  change Finsupp.weight (fun _ ↦ (1 : ℕ)) e = d
  rw [← Finsupp.degree_eq_weight_one]
  by_contra h
  exact he (by simp [coeff_jet, h])

/-- Zeroth jets are constants. -/
theorem jet_zero [Finite σ] (f : MvPowerSeries σ K) :
    jet 0 f = MvPolynomial.C f.constantCoeff := by
  classical
  ext e
  by_cases he : e = 0
  · subst e
    simp [coeff_jet, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [coeff_jet, MvPolynomial.coeff_C, he, Ne.symm he,
      Finsupp.degree_eq_zero_iff]

/-- Jet extraction commutes with ordinary partial derivatives. -/
theorem jet_pderiv [Finite σ] (d : ℕ) (i : σ) (f : MvPowerSeries σ K) :
    MvPolynomial.pderiv i (jet (d + 1) f) =
      jet d (MvPowerSeries.pderiv i f) := by
  ext e
  simp [MvPolynomial.coeff_pderiv, coeff_jet, MvPowerSeries.coeff_pderiv,
    map_add, Finsupp.degree_single, ite_mul]

/-- A homogeneous polynomial is recovered by its own jet. -/
theorem jet_coe [Finite σ] {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) : jet d (p : MvPowerSeries σ K) = p := by
  ext e
  by_cases he : e.degree = d
  · simp [coeff_jet, he]
  · simp [coeff_jet, he, hp.coeff_eq_zero he]

/-- A homogeneous polynomial has no coefficients below its degree. -/
theorem order_coe {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (d : ℕ∞) ≤ (p : MvPowerSeries σ K).order := by
  apply MvPowerSeries.nat_le_order
  intro e he
  simpa using hp.coeff_eq_zero (Nat.ne_of_lt he)

/-- Vanishing lower coefficients imply vanishing lower jets. -/
theorem jet_eq_zero_of_lt_order [Finite σ] {f : MvPowerSeries σ K} {d : ℕ}
    (h : (d : ℕ∞) < f.order) : jet d f = 0 := by
  apply MvPolynomial.coe_injective (R := K) (σ := σ)
  simpa [coe_jet] using MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero h

/-- Jets detect equality of formal series. -/
theorem ext_jets [Finite σ] {f g : MvPowerSeries σ K}
    (h : ∀ d, jet d f = jet d g) : f = g := by
  ext e
  have he := congrArg (fun p : MvPolynomial σ K ↦ p.coeff e) (h e.degree)
  simpa [coeff_jet] using he

/-- The leading jet of a product uses only the two leading jets. -/
theorem jet_mul_leading [Finite σ] (f g : MvPowerSeries σ K) (r s : ℕ)
    (hf : (r : ℕ∞) ≤ f.order) (hg : (s : ℕ∞) ≤ g.order) :
    jet (r + s) (f * g) = jet r f * jet s g := by
  apply MvPolynomial.coe_injective (R := K) (σ := σ)
  simpa only [MvPolynomial.coe_mul, coe_jet] using
    MvPowerSeries.homogeneousComponent_mul_of_le_order hf hg

/-- One degree after the leading product, exactly one factor advances one degree. -/
theorem jet_mul_next [Finite σ] (f g : MvPowerSeries σ K) (r s : ℕ)
    (hf : (r : ℕ∞) ≤ f.order) (hg : (s : ℕ∞) ≤ g.order) :
    jet (r + s + 1) (f * g) =
      jet (r + 1) f * jet s g + jet r f * jet (s + 1) g := by
  classical
  ext e
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    ← Finset.sum_add_distrib, coeff_jet]
  by_cases he : e.degree = r + s + 1
  · rw [ite_eq_left he, MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_antidiagonal.mp hx
    have hdeg : x.1.degree + x.2.degree = r + s + 1 := by
      rw [← map_add, hx', he]
    by_cases hlowf : x.1.degree < r
    · have hz : MvPowerSeries.coeff x.1 f = 0 :=
        MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hlowf) hf)
      simp [coeff_jet, hz]
    by_cases hlowg : x.2.degree < s
    · have hz : MvPowerSeries.coeff x.2 g = 0 :=
        MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hlowg) hg)
      simp [coeff_jet, hz]
    by_cases hleft : x.1.degree = r
    · have hright : x.2.degree = s + 1 := by omega
      simp [coeff_jet, hleft, hright]
    · have hleft' : x.1.degree = r + 1 := by omega
      have hright : x.2.degree = s := by omega
      simp [coeff_jet, hleft', hright]
  · rw [ite_eq_right he]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hdeg : x.1.degree + x.2.degree = e.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx]
    simp only [coeff_jet]
    split_ifs <;> simp_all <;> omega

/-- Centered substitution preserves every lower bound on order. -/
theorem order_subst [Finite σ] (u : σ → MvPowerSeries τ K)
    (hu : ∀ i, (u i).constantCoeff = 0) (f : MvPowerSeries σ K) :
    f.order ≤ (f.subst u).order := by
  have h := MvPowerSeries.le_order_subst
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hu) f
  calc
    f.order = 1 * f.order := (one_mul _).symm
    _ ≤ (⨅ i, (u i).order) * f.order := by
      exact mul_le_mul_left (le_iInf fun i ↦
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hu i)) _
    _ ≤ _ := h

/-- For polynomial inputs the substitution is exactly polynomial evaluation. -/
theorem subst_coe [Finite σ] (u : σ → MvPowerSeries τ K)
    (hu : ∀ i, (u i).constantCoeff = 0) (p : MvPolynomial σ K) :
    (p : MvPowerSeries σ K).subst u = MvPolynomial.aeval u p := by
  rw [← MvPowerSeries.substAlgHom_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hu)]
  exact MvPowerSeries.substAlgHom_coe _ p

/-- Evaluation of a homogeneous polynomial in centered series has the expected order. -/
theorem order_aeval [Finite σ] (u : σ → MvPowerSeries τ K)
    (hu : ∀ i, (u i).constantCoeff = 0) {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (d : ℕ∞) ≤ (MvPolynomial.aeval u p).order := by
  rw [← subst_coe u hu]
  exact (order_coe hp).trans (order_subst u hu p)

/-- Finite truncation agrees coefficientwise with the sum of the retained jets. -/
theorem truncTotal_eq_sum_jets [Finite σ] (f : MvPowerSeries σ K) (k : ℕ) :
    f.truncTotal k = ∑ d ∈ range k, jet d f := by
  classical
  ext e
  simp [MvPowerSeries.coeff_truncTotal_eq_ite, coeff_jet]


/-- The jet of an included polynomial is its polynomial homogeneous component. -/
theorem jet_coe_eq_component [Finite σ] (d : ℕ) (p : MvPolynomial σ K) :
    jet d (p : MvPowerSeries σ K) = MvPolynomial.homogeneousComponent d p := by
  ext e
  simp [coeff_jet, MvPolynomial.coeff_homogeneousComponent]

/-- Jets in a degree different from that of a homogeneous polynomial vanish. -/
theorem jet_coe_of_ne [Finite σ] {p : MvPolynomial σ K} {d k : ℕ}
    (hp : p.IsHomogeneous d) (hkd : k ≠ d) :
    jet k (p : MvPowerSeries σ K) = 0 := by
  rw [jet_coe_eq_component, MvPolynomial.homogeneousComponent_of_mem hp,
    ite_eq_right hkd]

/-- Inclusion of polynomials commutes with finite sums. -/
theorem coe_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial τ K) :
    ((∑ i ∈ s, p i : MvPolynomial τ K) : MvPowerSeries τ K) =
      ∑ i ∈ s, (p i : MvPowerSeries τ K) :=
  map_sum MvPolynomial.coeToMvPowerSeries.ringHom p s

/-- Polynomial evaluation commutes with inclusion in formal series. -/
theorem coe_aeval (L : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    (MvPolynomial.aeval L p : MvPowerSeries τ K) =
      MvPolynomial.aeval (fun i ↦ (L i : MvPowerSeries τ K)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coe_C]
    rfl
  | add p q hp hq => simp only [map_add, MvPolynomial.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.coe_mul, hp]

section Expansion

variable [Fintype σ] [Finite τ]
variable (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)

/-- The first variation of polynomial evaluation, using ordinary partials. -/
noncomputable def firstVariation (L q : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) : MvPolynomial τ K :=
  ∑ i, MvPolynomial.aeval L (MvPolynomial.pderiv i p) * q i

private def LeadingNext (p : MvPolynomial σ K) (d : ℕ) : Prop :=
  jet d (MvPolynomial.aeval u p) = MvPolynomial.aeval (fun i ↦ jet 1 (u i)) p ∧
  jet (d + 1) (MvPolynomial.aeval u p) =
    firstVariation (fun i ↦ jet 1 (u i)) (fun i ↦ jet 2 (u i)) p

private theorem leadingNext_C (c : K) : LeadingNext u (MvPolynomial.C c) 0 := by
  constructor
  · simp [jet_zero, MvPowerSeries.algebraMap_apply]
  · simpa [firstVariation, MvPowerSeries.algebraMap_apply] using
      jet_coe_of_ne (σ := τ) (MvPolynomial.isHomogeneous_C τ c) (by decide : 1 ≠ 0)

private theorem leadingNext_X (i : σ) : LeadingNext u (MvPolynomial.X i) 1 := by
  classical
  constructor
  · simp
  · simp [firstVariation, MvPolynomial.pderiv_X, Pi.single_apply]

include hu

private theorem leadingNext_mul {p q : MvPolynomial σ K} {r s : ℕ}
    (hp : p.IsHomogeneous r) (hq : q.IsHomogeneous s)
    (ep : LeadingNext u p r) (eq : LeadingNext u q s) :
    LeadingNext u (p * q) (r + s) := by
  constructor
  · rw [map_mul, jet_mul_leading _ _ _ _ (order_aeval u hu hp) (order_aeval u hu hq),
      ep.1, eq.1, map_mul]
  · rw [map_mul, jet_mul_next _ _ _ _ (order_aeval u hu hp) (order_aeval u hu hq),
      ep.1, ep.2, eq.1, eq.2]
    simp only [firstVariation, MvPolynomial.pderiv_mul, map_add, map_mul,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem leadingNext_monomial (e : σ →₀ ℕ) (c : K) :
    LeadingNext u (MvPolynomial.monomial e c) e.degree := by
  classical
  induction e using Finsupp.induction with
  | zero => simpa using leadingNext_C u c
  | single_add i n e _ _ ih =>
    have hn : ∀ n : ℕ,
        LeadingNext u (MvPolynomial.monomial e c * MvPolynomial.X i ^ n)
          (e.degree + n) := by
      intro n
      induction n with
      | zero => simpa using ih
      | succ n ihn =>
        have hp : (MvPolynomial.monomial e c * MvPolynomial.X i ^ n).IsHomogeneous
            (e.degree + n) :=
          (MvPolynomial.isHomogeneous_monomial c rfl).mul
            (MvPolynomial.isHomogeneous_X_pow i n)
        simpa only [pow_succ, ← mul_assoc, Nat.add_assoc] using
          leadingNext_mul u hu hp (MvPolynomial.isHomogeneous_X K i) ihn (leadingNext_X u i)
    simpa [MvPolynomial.monomial_single_add, map_add, Finsupp.degree_single, mul_comm,
      Nat.add_comm] using hn n

private theorem leadingNext_homogeneous {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) : LeadingNext u p d := by
  classical
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => constructor <;> simp [firstVariation]
  | add p q hp hq ep eq =>
    constructor
    · simpa only [map_add] using congrArg₂ (· + ·) ep.1 eq.1
    · simpa only [map_add, firstVariation, add_mul, Finset.sum_add_distrib] using
        congrArg₂ (· + ·) ep.2 eq.2
  | monomial e c he =>
    have hed : e.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact he
    rw [← hed]
    exact leadingNext_monomial u hu e c

/-- The leading homogeneous component is evaluation on the linear chart block. -/
theorem jet_aeval_leading {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    jet d (MvPolynomial.aeval u p) = MvPolynomial.aeval (fun i ↦ jet 1 (u i)) p :=
  (leadingNext_homogeneous u hu hp).1

/-- The next homogeneous component is the first variation on the quadratic block. -/
theorem jet_aeval_next {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    jet (d + 1) (MvPolynomial.aeval u p) =
      ∑ i, MvPolynomial.aeval (fun j ↦ jet 1 (u j)) (MvPolynomial.pderiv i p) *
        jet 2 (u i) :=
  (leadingNext_homogeneous u hu hp).2

end Expansion


/-- The leading formula for actual formal substitution of a homogeneous polynomial. -/
theorem jet_subst_homogeneous [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    jet d ((p : MvPowerSeries σ K).subst u) =
      MvPolynomial.aeval (fun i ↦ jet 1 (u i)) p := by
  rw [subst_coe u hu, jet_aeval_leading u hu hp]

/-- The next-degree formula for actual substitution, with ordinary partials. -/
theorem jet_subst_homogeneous_next [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    jet (d + 1) ((p : MvPowerSeries σ K).subst u) =
      ∑ i, MvPolynomial.aeval (fun j ↦ jet 1 (u j)) (MvPolynomial.pderiv i p) *
        jet 2 (u i) := by
  rw [subst_coe u hu, jet_aeval_next u hu hp]

/-- The leading formula expressed entirely using formal homogeneous components. -/
theorem homogeneousComponent_subst [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    ((p : MvPowerSeries σ K).subst u).homogeneousComponent d =
      MvPolynomial.aeval (fun i ↦ (u i).homogeneousComponent 1) p := by
  rw [← coe_jet, jet_subst_homogeneous u hu hp, coe_aeval]
  simp only [coe_jet]

/-- The first nonlinear correction, expressed using formal homogeneous components. -/
theorem homogeneousComponent_subst_next [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    ((p : MvPowerSeries σ K).subst u).homogeneousComponent (d + 1) =
      ∑ i, MvPolynomial.aeval (fun j ↦ (u j).homogeneousComponent 1)
        (MvPolynomial.pderiv i p) * (u i).homogeneousComponent 2 := by
  rw [← coe_jet, jet_subst_homogeneous_next u hu hp]
  simp only [coe_sum, MvPolynomial.coe_mul, coe_aeval, coe_jet]

/-- A jet below the strict truncation cutoff is unchanged by truncation. -/
theorem jet_truncTotal [Finite σ] (f : MvPowerSeries σ K) {d k : ℕ} (hdk : d < k) :
    jet d (f.truncTotal k : MvPowerSeries σ K) = jet d f := by
  ext e
  by_cases he : e.degree = d
  · simp [coeff_jet, he, MvPowerSeries.coeff_truncTotal_eq_ite, hdk]
  · simp [coeff_jet, he]

/-- Every output block is a finite sum of substitutions of the input blocks.
This applies to arbitrary formal series, not just polynomial inputs. -/
theorem jet_subst_eq_sum [Finite σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    (f : MvPowerSeries σ K) (k : ℕ) :
    jet k (f.subst u) =
      ∑ d ∈ range (k + 1), jet k (MvPolynomial.aeval u (jet d f)) := by
  have ht := MvPowerSeries.truncTotal_subst_eq_truncTotal_sum_subst
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hu) hu (f := f) (k := k + 1)
  have hj := congrArg (fun p : MvPolynomial τ K ↦ jet k (p : MvPowerSeries τ K)) ht
  simp only [jet_truncTotal _ (Nat.lt_succ_self k)] at hj
  simpa only [map_sum, ← coe_jet, subst_coe u hu] using hj

/-- An order bound removes every smaller input block from the finite substitution sum. -/
theorem jet_subst_eq_sum_of_order [Finite σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    (f : MvPowerSeries σ K) {d : ℕ} (hf : (d : ℕ∞) ≤ f.order) (k : ℕ) :
    jet k (f.subst u) =
      ∑ e ∈ (range (k + 1)).filter (d ≤ ·), jet k (MvPolynomial.aeval u (jet e f)) := by
  classical
  rw [jet_subst_eq_sum u hu]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro e he hen
  have hed : e < d := by simpa only [Finset.mem_filter, he, true_and, not_le] using hen
  have hz : jet e f = 0 := jet_eq_zero_of_lt_order
    (lt_of_lt_of_le (by exact_mod_cast hed) hf)
  rw [hz, map_zero, map_zero]

/-- For an input of order at least `d`, its leading block sees just the linear chart. -/
theorem jet_subst_leading [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    (f : MvPowerSeries σ K) {d : ℕ} (hf : (d : ℕ∞) ≤ f.order) :
    jet d (f.subst u) = MvPolynomial.aeval (fun i ↦ jet 1 (u i)) (jet d f) := by
  classical
  rw [jet_subst_eq_sum_of_order u hu f hf]
  have hs : (range (d + 1)).filter (d ≤ ·) = {d} := by
    ext e
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  rw [hs, Finset.sum_singleton, jet_aeval_leading u hu (jet_homogeneous d f)]

/-- For arbitrary input of order at least `d`, the next output block has exactly
 two contributions: the first variation of the degree-`d` block, and linear
 evaluation of the degree-`d+1` block. -/
theorem jet_subst_next [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    (f : MvPowerSeries σ K) {d : ℕ} (hf : (d : ℕ∞) ≤ f.order) :
    jet (d + 1) (f.subst u) =
      (∑ i, MvPolynomial.aeval (fun j ↦ jet 1 (u j))
        (MvPolynomial.pderiv i (jet d f)) * jet 2 (u i)) +
      MvPolynomial.aeval (fun i ↦ jet 1 (u i)) (jet (d + 1) f) := by
  classical
  rw [jet_subst_eq_sum_of_order u hu f hf]
  have hs : (range (d + 1 + 1)).filter (d ≤ ·) = {d, d + 1} := by
    ext e
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    omega
  rw [hs, Finset.sum_pair (by omega : d ≠ d + 1),
    jet_aeval_next u hu (jet_homogeneous d f),
    jet_aeval_leading u hu (jet_homogeneous (d + 1) f)]


/-- Leading block of an arbitrary substituted series, in the formal representation. -/
theorem homogeneousComponent_subst_of_order [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    (f : MvPowerSeries σ K) {d : ℕ} (hf : (d : ℕ∞) ≤ f.order) :
    (f.subst u).homogeneousComponent d =
      MvPolynomial.aeval (fun i ↦ (u i).homogeneousComponent 1) (jet d f) := by
  rw [← coe_jet, jet_subst_leading u hu f hf, coe_aeval]
  simp only [coe_jet]

/-- Next block of an arbitrary substituted series, in the formal representation. -/
theorem homogeneousComponent_subst_next_of_order [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    (f : MvPowerSeries σ K) {d : ℕ} (hf : (d : ℕ∞) ≤ f.order) :
    (f.subst u).homogeneousComponent (d + 1) =
      (∑ i, MvPolynomial.aeval (fun j ↦ (u j).homogeneousComponent 1)
        (MvPolynomial.pderiv i (jet d f)) * (u i).homogeneousComponent 2) +
      MvPolynomial.aeval (fun i ↦ (u i).homogeneousComponent 1) (jet (d + 1) f) := by
  rw [← coe_jet, jet_subst_next u hu f hf]
  simp only [MvPolynomial.coe_add, coe_sum, MvPolynomial.coe_mul, coe_aeval, coe_jet]

/-- Leading-jet interface for the centered substitution algebra homomorphism. -/
theorem jet_substAlgHom_leading [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    (f : MvPowerSeries σ K) {d : ℕ} (hf : (d : ℕ∞) ≤ f.order) :
    jet d (MvPowerSeries.substAlgHom
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hu) f) =
      MvPolynomial.aeval (fun i ↦ jet 1 (u i)) (jet d f) := by
  rw [MvPowerSeries.substAlgHom_apply, jet_subst_leading u hu f hf]

/-- Next-jet interface for the centered substitution algebra homomorphism. -/
theorem jet_substAlgHom_next [Fintype σ] [Finite τ]
    (u : σ → MvPowerSeries τ K) (hu : ∀ i, (u i).constantCoeff = 0)
    (f : MvPowerSeries σ K) {d : ℕ} (hf : (d : ℕ∞) ≤ f.order) :
    jet (d + 1) (MvPowerSeries.substAlgHom
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hu) f) =
      (∑ i, MvPolynomial.aeval (fun j ↦ jet 1 (u j))
        (MvPolynomial.pderiv i (jet d f)) * jet 2 (u i)) +
      MvPolynomial.aeval (fun i ↦ jet 1 (u i)) (jet (d + 1) f) := by
  rw [MvPowerSeries.substAlgHom_apply, jet_subst_next u hu f hf]

end IntegrableSystems.Variational.VBKP.ConjH.HomogeneousJets
