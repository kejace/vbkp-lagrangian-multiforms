module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic

/-!
# Algebraic engine for Conjecture H

An ideal square kills both a polynomial and its first derivatives modulo the ideal.
Consequently, a constant-coefficient second-order differential operator, multiplied
by any polynomial weight, restricts to a polynomial-linear map on any ideal contained
in that square. The opposite-face application takes the intersection/product equality
(the consequence of Tor-independence) as an explicit hypothesis.

The remaining lemmas isolate two finite reductions: propagation of equality of graded
pieces under degree-one generation, and equality of all solution jets with exact trivial
jets from a finite base and injective prolongation on the quotient by trivial jets.
Degree-one generation, compatibility of truncations, and exact trivial lifts are explicit.
These results do not supply the BKP geometric identifications, rank certificates,
Zariski-openness, or an inverse-limit exactness theorem.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace ConjectureHLinearity

open MvPolynomial

section IdealSquares

variable {R σ : Type*} [CommRing R]
variable {J : Ideal (MvPolynomial σ R)} {D : MvPolynomial σ R}

/-- Double zero implies zero modulo the constraint ideal. -/
theorem mem_of_mem_square (hD : D ∈ J ^ 2) : D ∈ J :=
  (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0)) hD

/-- Leibniz annihilation: every first derivative of an ideal square lies in the ideal. -/
theorem pderiv_mem_of_mem_square (hD : D ∈ J ^ 2) (i : σ) : pderiv i D ∈ J := by
  rw [pow_two] at hD
  refine Submodule.mul_induction_on hD ?_ ?_
  · intro a ha b hb
    rw [pderiv_mul]
    exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_right _ ha)
  · intro a b ha hb
    simpa only [map_add] using J.add_mem ha hb

/-- The second-order Leibniz error vanishes modulo the ideal on its square. -/
theorem pderiv_pderiv_mul_sub_mem (hD : D ∈ J ^ 2) (i j : σ)
    (g : MvPolynomial σ R) :
    pderiv i (pderiv j (g * D)) - g * pderiv i (pderiv j D) ∈ J := by
  have hexpand : pderiv i (pderiv j (g * D)) - g * pderiv i (pderiv j D) =
      pderiv i (pderiv j g) * D + pderiv j g * pderiv i D +
        pderiv i g * pderiv j D := by
    simp only [pderiv_mul, map_add]
    ring
  rw [hexpand]
  exact J.add_mem
    (J.add_mem (J.mul_mem_left _ (mem_of_mem_square hD))
      (J.mul_mem_left _ (pderiv_mem_of_mem_square hD i)))
    (J.mul_mem_left _ (pderiv_mem_of_mem_square hD j))

/-- Products of two constraint ideals always lie in the square of their sum. -/
theorem mul_le_sup_square (I₁ I₂ : Ideal (MvPolynomial σ R)) :
    I₁ * I₂ ≤ (I₁ ⊔ I₂) ^ 2 := by
  rw [pow_two]
  exact Ideal.mul_mono le_sup_left le_sup_right

/-- The intersection/product identity is the only Tor-independence input needed here. -/
theorem obs_le_sup_square {I_obs I₁ I₂ : Ideal (MvPolynomial σ R)}
    (hobs : I_obs ≤ I₁ ⊓ I₂) (htor : I₁ ⊓ I₂ = I₁ * I₂) :
    I_obs ≤ (I₁ ⊔ I₂) ^ 2 := by
  rw [htor] at hobs
  exact hobs.trans (mul_le_sup_square I₁ I₂)

end IdealSquares

section DifferentialOperators

variable {R σ κ : Type*} [CommRing R]

/-- A finite constant-coefficient second-order differential operator, linear over `R`. -/
def secondOrder (s : Finset κ) (c : κ → R) (i j : κ → σ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ k ∈ s, c k • ((pderiv (i k)).toLinearMap.comp (pderiv (j k)).toLinearMap)

/-- Evaluation exposes the usual sum of second partial derivatives. -/
theorem secondOrder_apply (s : Finset κ) (c : κ → R) (i j : κ → σ)
    (D : MvPolynomial σ R) :
    secondOrder s c i j D = ∑ k ∈ s, c k • pderiv (i k) (pderiv (j k) D) := by
  simp [secondOrder]

/-- Any constant-coefficient combination has zero Leibniz error on the ideal square. -/
theorem secondOrder_mul_sub_mem (s : Finset κ) (c : κ → R) (i j : κ → σ)
    {J : Ideal (MvPolynomial σ R)} {D : MvPolynomial σ R} (hD : D ∈ J ^ 2)
    (g : MvPolynomial σ R) :
    secondOrder s c i j (g * D) - g * secondOrder s c i j D ∈ J := by
  simp only [secondOrder_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply J.sum_mem
  intro k hk
  have h := J.mul_mem_left (C (c k)) (pderiv_pderiv_mul_sub_mem hD (i k) (j k) g)
  simpa only [mul_sub, ← smul_eq_C_mul, mul_smul_comm] using h

/-- Polynomial weights preserve strict polynomial-linearity modulo the constraint ideal. -/
theorem weighted_secondOrder_mul_sub_mem (s : Finset κ) (c : κ → R) (i j : κ → σ)
    {J : Ideal (MvPolynomial σ R)} {D : MvPolynomial σ R} (hD : D ∈ J ^ 2)
    (w g : MvPolynomial σ R) :
    w * secondOrder s c i j (g * D) - g * (w * secondOrder s c i j D) ∈ J := by
  have h := J.mul_mem_left w (secondOrder_mul_sub_mem s c i j hD g)
  convert h using 1; ring

/-- The weighted operator on an observation ideal is exactly polynomial-linear in the quotient. -/
def secondOrderQuotientLinearMap (s : Finset κ) (c : κ → R) (i j : κ → σ)
    (w : MvPolynomial σ R) (I_obs J : Ideal (MvPolynomial σ R))
    (hobs : I_obs ≤ J ^ 2) : I_obs →ₗ[MvPolynomial σ R] MvPolynomial σ R ⧸ J where
  toFun D := Ideal.Quotient.mk J (w * secondOrder s c i j D)
  map_add' D E := by
    simp only [Submodule.coe_add, map_add, mul_add]
  map_smul' g D := by
    change Ideal.Quotient.mk J (w * secondOrder s c i j (g * (D : MvPolynomial σ R))) =
      Ideal.Quotient.mk J (g * (w * secondOrder s c i j D))
    exact Ideal.Quotient.eq.mpr (weighted_secondOrder_mul_sub_mem s c i j (hobs D.2) w g)

/-- The linear map retains the specified differential-operator formula. -/
theorem secondOrderQuotientLinearMap_apply (s : Finset κ) (c : κ → R) (i j : κ → σ)
    (w : MvPolynomial σ R) (I_obs J : Ideal (MvPolynomial σ R))
    (hobs : I_obs ≤ J ^ 2) (D : I_obs) :
    secondOrderQuotientLinearMap s c i j w I_obs J hobs D =
      Ideal.Quotient.mk J (w * secondOrder s c i j D) := rfl

/-- An observation intersection contained in the sum-square gives the required linear map. -/
def oppositeFaceLinearMap (s : Finset κ) (c : κ → R) (i j : κ → σ)
    (w : MvPolynomial σ R) (I_obs I₁ I₂ : Ideal (MvPolynomial σ R))
    (hobs : I_obs ≤ I₁ ⊓ I₂) (hsquare : I₁ ⊓ I₂ ≤ (I₁ ⊔ I₂) ^ 2) :
    I_obs →ₗ[MvPolynomial σ R] MvPolynomial σ R ⧸ (I₁ ⊔ I₂) :=
  secondOrderQuotientLinearMap s c i j w I_obs (I₁ ⊔ I₂) (hobs.trans hsquare)

/-- In particular, the Tor-independent intersection/product identity supplies that map. -/
def torIndependentLinearMap (s : Finset κ) (c : κ → R) (i j : κ → σ)
    (w : MvPolynomial σ R) (I_obs I₁ I₂ : Ideal (MvPolynomial σ R))
    (hobs : I_obs ≤ I₁ ⊓ I₂) (htor : I₁ ⊓ I₂ = I₁ * I₂) :
    I_obs →ₗ[MvPolynomial σ R] MvPolynomial σ R ⧸ (I₁ ⊔ I₂) :=
  secondOrderQuotientLinearMap s c i j w I_obs (I₁ ⊔ I₂) (obs_le_sup_square hobs htor)

end DifferentialOperators

section GradedGeneration

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Checking a finite generating family in a submodule proves equality of the whole modules.
The scalars may themselves be a polynomial ring; no degree convention is needed. -/
theorem eq_of_finite_generators (M N : Submodule R V) (s : Finset V)
    (hgen : Submodule.span R (s : Set V) = M) (hNM : N ≤ M)
    (hcheck : ∀ x ∈ s, x ∈ N) : M = N := by
  apply le_antisymm _ hNM
  rw [← hgen]
  exact Submodule.span_le.mpr hcheck

/-- For bounded homogeneous generators, checking their degrees proves equality.
The ring `R` can be a polynomial algebra over `K`; graded pieces are `K`-submodules.
Checking all degrees up to `d₀` in particular supplies `hcheck`. -/
theorem eq_of_bounded_homogeneous_generators
    {K : Type*} [CommRing K] [Algebra K R] [Module K V] [IsScalarTower K R V]
    (M N : Submodule R V) (G : ℕ → Submodule K V) (s : Finset V)
    (degree : V → ℕ) (d₀ : ℕ)
    (hgen : Submodule.span R (s : Set V) = M) (hNM : N ≤ M)
    (hhom : ∀ x ∈ s, x ∈ G (degree x)) (hbound : ∀ x ∈ s, degree x ≤ d₀)
    (hcheck : ∀ x ∈ s, degree x ≤ d₀ →
      M.restrictScalars K ⊓ G (degree x) ≤ N.restrictScalars K ⊓ G (degree x)) :
    M = N := by
  apply eq_of_finite_generators M N s hgen hNM
  intro x hx
  have hxM : x ∈ M := hgen ▸ Submodule.subset_span hx
  exact (hcheck x hx (hbound x hx) ⟨hxM, hhom x hx⟩).1

/-- The finite generator checks imply equality of every graded piece, hence of the tail. -/
theorem graded_eq_of_bounded_homogeneous_generators
    {K : Type*} [CommRing K] [Algebra K R] [Module K V] [IsScalarTower K R V]
    (M N : Submodule R V) (G : ℕ → Submodule K V) (s : Finset V)
    (degree : V → ℕ) (d₀ : ℕ)
    (hgen : Submodule.span R (s : Set V) = M) (hNM : N ≤ M)
    (hhom : ∀ x ∈ s, x ∈ G (degree x)) (hbound : ∀ x ∈ s, degree x ≤ d₀)
    (hcheck : ∀ x ∈ s, degree x ≤ d₀ →
      M.restrictScalars K ⊓ G (degree x) ≤ N.restrictScalars K ⊓ G (degree x))
    (d : ℕ) : M.restrictScalars K ⊓ G d = N.restrictScalars K ⊓ G d := by
  rw [eq_of_bounded_homogeneous_generators M N G s degree d₀ hgen hNM hhom hbound hcheck]

/-- A single-degree containment propagates whenever degree-one operators generate the tail.
For a standard graded polynomial module generated in degrees at most `d₀`, `hgen` is
the usual multiplication-by-variables recurrence. Stability of `N` is essential. -/
theorem graded_le_of_degree_one_generation (M N : ℕ → Submodule R V)
    (X : ι → V →ₗ[R] V) (d₀ : ℕ)
    (hgen : ∀ d, d₀ ≤ d → M (d + 1) ≤ ⨆ i, (M d).map (X i))
    (hstable : ∀ d i, (N d).map (X i) ≤ N (d + 1))
    (hbase : M d₀ ≤ N d₀) : ∀ d, d₀ ≤ d → M d ≤ N d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact hbase
  | succ d hd ih =>
    exact (hgen d hd).trans (iSup_le fun i ↦ (Submodule.map_mono ih).trans (hstable d i))

/-- Finite-degree surjectivity gives equality of every subsequent graded piece. -/
theorem graded_eq_of_degree_one_generation (M N : ℕ → Submodule R V)
    (X : ι → V →ₗ[R] V) (d₀ : ℕ)
    (hNM : ∀ d, N d ≤ M d)
    (hgen : ∀ d, d₀ ≤ d → M (d + 1) ≤ ⨆ i, (M d).map (X i))
    (hstable : ∀ d i, (N d).map (X i) ≤ N (d + 1))
    (hbase : M d₀ ≤ N d₀) (d : ℕ) (hd : d₀ ≤ d) : M d = N d :=
  le_antisymm (graded_le_of_degree_one_generation M N X d₀ hgen hstable hbase d hd) (hNM d)

/-- A finite degree check of an image proves surjectivity onto every subsequent piece. -/
theorem graded_range_eq_of_degree_one_generation
    {U : Type*} [AddCommGroup U] [Module R U]
    (f : U →ₗ[R] V) (M : ℕ → Submodule R V) (X : ι → V →ₗ[R] V) (d₀ : ℕ)
    (hgen : ∀ d, d₀ ≤ d → M (d + 1) ≤ ⨆ i, (M d).map (X i))
    (hstable : ∀ d i, (M d ⊓ LinearMap.range f).map (X i) ≤
      M (d + 1) ⊓ LinearMap.range f)
    (hbase : M d₀ ≤ LinearMap.range f) (d : ℕ) (hd : d₀ ≤ d) :
    M d ≤ LinearMap.range f := by
  have h := graded_le_of_degree_one_generation M (fun k ↦ M k ⊓ LinearMap.range f)
    X d₀ hgen hstable (le_inf le_rfl hbase) d hd
  exact h.trans inf_le_right

end GradedGeneration

section JetInduction

variable {R Sol : Type*} [CommRing R] [AddCommGroup Sol] [Module R Sol]
variable {Jet : ℕ → Type*} [∀ d, AddCommGroup (Jet d)] [∀ d, Module R (Jet d)]

/-- Compatible adjacent jet truncations imply the descending chain of projection kernels. -/
theorem jet_ker_antitone (π : ∀ d, Sol →ₗ[R] Jet d)
    (truncate : ∀ d, Jet (d + 1) →ₗ[R] Jet d)
    (hcompat : ∀ d x, truncate d (π (d + 1) x) = π d x) :
    ∀ d e, d ≤ e → LinearMap.ker (π e) ≤ LinearMap.ker (π d) := by
  intro d e hde
  induction e, hde using Nat.le_induction with
  | base => exact le_rfl
  | succ e he ih =>
    intro x hx
    apply ih
    change π e x = 0
    rw [← hcompat e x]
    change π (e + 1) x = 0 at hx
    rw [hx, map_zero]

/-- Finite-base jet induction with exact trivial lifts.
Here `T` consists of actual trivial solutions, so membership in `(T.map (π d))`
provides an exact element that can be subtracted before applying the next step.
The conclusion concerns every finite jet, without a completeness assumption on `Sol`. -/
theorem jet_range_eq_of_finite_base (π : ∀ d, Sol →ₗ[R] Jet d)
    (T : Submodule R Sol) (d₀ : ℕ)
    (hker : ∀ d e, d ≤ e → LinearMap.ker (π e) ≤ LinearMap.ker (π d))
    (hbase : LinearMap.range (π d₀) = T.map (π d₀))
    (hstep : ∀ d, d₀ ≤ d → ∀ x, π d x = 0 → π (d + 1) x ∈ T.map (π (d + 1))) :
    ∀ d, LinearMap.range (π d) = T.map (π d) := by
  have hup : ∀ d, d₀ ≤ d → LinearMap.range (π d) = T.map (π d) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => exact hbase
    | succ d hd ih =>
      apply le_antisymm _ LinearMap.map_le_range
      rintro y ⟨x, rfl⟩
      obtain ⟨t, ht, htx⟩ := ih.le (LinearMap.mem_range_self (π d) x)
      have hz : π d (x - t) = 0 := by rw [map_sub, htx, sub_self]
      have hnext := hstep d hd (x - t) hz
      have ht' : π (d + 1) t ∈ T.map (π (d + 1)) :=
        Submodule.mem_map.mpr ⟨t, ht, rfl⟩
      simpa only [map_sub, sub_add_cancel] using (T.map (π (d + 1))).add_mem hnext ht'
  intro d
  by_cases hd : d₀ ≤ d
  · exact hup d hd
  · apply le_antisymm _ LinearMap.map_le_range
    rintro y ⟨x, rfl⟩
    obtain ⟨t, ht, htx⟩ := hbase.le (LinearMap.mem_range_self (π d₀) x)
    have hz : π d₀ (x - t) = 0 := by rw [map_sub, htx, sub_self]
    have hlower : π d (x - t) = 0 := hker d d₀ (by omega) hz
    have heq : π d t = π d x := (sub_eq_zero.mp ((π d).map_sub x t ▸ hlower)).symm
    exact Submodule.mem_map.mpr ⟨t, ht, heq⟩

/-- Injective prolongation on the quotient by trivial jets supplies the exact induction step.
`hclosed` is the degree-next closure equation after the current jet has been killed. -/
theorem jet_range_eq_of_injective_prolongation (π : ∀ d, Sol →ₗ[R] Jet d)
    (T : Submodule R Sol) (d₀ : ℕ)
    {Obs : ℕ → Type*} [∀ d, AddCommGroup (Obs d)] [∀ d, Module R (Obs d)]
    (δ₁ : ∀ d, (Jet (d + 1) ⧸ T.map (π (d + 1))) →ₗ[R] Obs d)
    (hker : ∀ d e, d ≤ e → LinearMap.ker (π e) ≤ LinearMap.ker (π d))
    (hbase : LinearMap.range (π d₀) = T.map (π d₀))
    (hinj : ∀ d, d₀ ≤ d → Function.Injective (δ₁ d))
    (hclosed : ∀ d, d₀ ≤ d → ∀ x, π d x = 0 →
      δ₁ d ((T.map (π (d + 1))).mkQ (π (d + 1) x)) = 0) :
    ∀ d, LinearMap.range (π d) = T.map (π d) := by
  apply jet_range_eq_of_finite_base π T d₀ hker hbase
  intro d hd x hx
  apply (Submodule.Quotient.mk_eq_zero (T.map (π (d + 1)))).mp
  exact hinj d hd ((hclosed d hd x hx).trans (map_zero (δ₁ d)).symm)

end JetInduction

end ConjectureHLinearity
end IntegrableSystems.Variational.VBKP
