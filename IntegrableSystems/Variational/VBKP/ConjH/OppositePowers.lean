module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic

/-!
# Powers of opposite-face linear forms

This module supplies the characteristic-zero polynomial argument used in the
opposite-face intersection induction and in the derivative proof of injectivity
of the higher obstruction maps. Its input is independence of the squares of a
finite family of homogeneous linear forms. No determinant computation is made
here: that finite geometric input must be provided by the caller.

The variables and the family may be any finite types, in particular `Fin 11`
and the six transverse faces. All derivatives are ordinary `MvPolynomial.pderiv`.
The principal exports are `linearIndependent_powers`,
`exists_power_expansion_of_partials`, and `mem_powerSpan_iff_partials`.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositePowers

open MvPolynomial
open scoped BigOperators

variable {K σ ι : Type*} [Field K]

/-- The coefficient of a variable in a linear form. -/
def slope (u : MvPolynomial σ K) (i : σ) : K :=
  u.coeff (Finsupp.single i 1)

/-- The derivative of a homogeneous linear form is its scalar coefficient. -/
theorem pderiv_linear {u : MvPolynomial σ K} (hu : u.IsHomogeneous 1) (i : σ) :
    pderiv i u = C (slope u i) := by
  have h : (pderiv i u).IsHomogeneous 0 := hu.pderiv
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  simpa [slope, coeff_pderiv] using h

/-- Differentiating a power introduces only a scalar and a lower power. -/
theorem pderiv_power {u : MvPolynomial σ K} (hu : u.IsHomogeneous 1)
    (n : ℕ) (i : σ) :
    pderiv i (u ^ n) = ((n : K) * slope u i) • u ^ (n - 1) := by
  rw [pderiv_pow, pderiv_linear hu, smul_eq_C_mul, map_mul, map_natCast]
  ring

variable [Fintype σ]

/-- Euler's identity writes a linear form in the original coordinates. -/
theorem linear_eq_sum {u : MvPolynomial σ K} (hu : u.IsHomogeneous 1) :
    u = ∑ i, slope u i • (X i : MvPolynomial σ K) := by
  calc
    u = ∑ i, X i * pderiv i u := by simpa using hu.sum_X_mul_pderiv.symm
    _ = _ := by simp only [pderiv_linear hu, smul_eq_C_mul, mul_comm]

/-- A nonzero linear form has a nonzero coordinate coefficient. -/
theorem exists_slope_ne_zero {u : MvPolynomial σ K}
    (hu : u.IsHomogeneous 1) (hne : u ≠ 0) : ∃ i, slope u i ≠ 0 := by
  by_contra h
  push Not at h
  apply hne
  rw [linear_eq_sum hu]
  simp [h]

variable [Fintype ι] {u : ι → MvPolynomial σ K}

/-- The scalar span of the indicated degree powers. -/
def powerSpan (u : ι → MvPolynomial σ K) (d : ℕ) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K (Set.range fun g => u g ^ d)

omit [Fintype σ] in
/-- Explicit finite expansions are equivalent to membership in the power span. -/
theorem mem_powerSpan_iff {P : MvPolynomial σ K} {d : ℕ} :
    P ∈ powerSpan u d ↔ ∃ a : ι → K, ∑ g, a g • u g ^ d = P :=
  Submodule.mem_span_range_iff_exists_fun K

omit [Fintype σ] in
/-- Taking one partial of a power expansion is a scalar coefficient operation. -/
theorem pderiv_power_sum (hu : ∀ g, (u g).IsHomogeneous 1)
    (a : ι → K) (n : ℕ) (i : σ) :
    pderiv i (∑ g, a g • u g ^ n) =
      ∑ g, (a g * ((n : K) * slope (u g) i)) • u g ^ (n - 1) := by
  simp only [map_sum, Derivation.map_smul, pderiv_power (hu _), smul_smul]

variable [CharZero K]

/-- Independence propagates from degree `n` to degree `n + 1`.
Nonvanishing of the linear forms is listed separately for use at any base degree. -/
theorem linearIndependent_powers_succ (hu : ∀ g, (u g).IsHomogeneous 1)
    (hne : ∀ g, u g ≠ 0) {n : ℕ}
    (hind : LinearIndependent K (fun g => u g ^ n)) :
    LinearIndependent K (fun g => u g ^ (n + 1)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha g
  obtain ⟨i, hi⟩ := exists_slope_ne_zero (hu g) (hne g)
  have hdiff := congrArg (pderiv i) ha
  rw [pderiv_power_sum hu] at hdiff
  simp only [Nat.add_sub_cancel, map_zero] at hdiff
  have hz := Fintype.linearIndependent_iff.mp hind _ hdiff g
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hn hi)

/-- Independence of the squares implies independence of all powers of degree at least two.
The only finite input to this theorem is the independence of the squares. -/
theorem linearIndependent_powers (hu : ∀ g, (u g).IsHomogeneous 1)
    (h2 : LinearIndependent K (fun g => u g ^ 2)) {d : ℕ} (hd : 2 ≤ d) :
    LinearIndependent K (fun g => u g ^ d) := by
  have hne : ∀ g, u g ≠ 0 := by
    intro g hg
    exact h2.ne_zero g (by simp [hg])
  induction d, hd using Nat.le_induction with
  | base => exact h2
  | succ n _ ih => exact linearIndependent_powers_succ hu hne ih

omit [CharZero K] [Fintype σ] in
/-- A partial derivative lowers the power span by one. -/
theorem pderiv_mem_powerSpan (hu : ∀ g, (u g).IsHomogeneous 1)
    {P : MvPolynomial σ K} {d : ℕ} (hP : P ∈ powerSpan u d) (i : σ) :
    pderiv i P ∈ powerSpan u (d - 1) := by
  obtain ⟨a, rfl⟩ := mem_powerSpan_iff.mp hP
  rw [pderiv_power_sum hu]
  exact mem_powerSpan_iff.mpr ⟨_, rfl⟩

/-- Commuting partial derivatives forces each coefficient covector to be
proportional to its corresponding linear form. Independence is needed in degree
`d - 2`, which is why the application starts at degree four. -/
theorem gradient_coefficients_commute (hu : ∀ g, (u g).IsHomogeneous 1)
    (h2 : LinearIndependent K (fun g => u g ^ 2))
    {P : MvPolynomial σ K} {d : ℕ} (hd : 4 ≤ d)
    (a : σ → ι → K)
    (ha : ∀ i, ∑ g, a i g • u g ^ (d - 1) = pderiv i P)
    (i j : σ) (g : ι) :
    a i g * slope (u g) j = a j g * slope (u g) i := by
  have hind := linearIndependent_powers hu h2 (d := d - 2) (by omega)
  have heq : pderiv j (∑ g, a i g • u g ^ (d - 1)) =
      pderiv i (∑ g, a j g • u g ^ (d - 1)) := by
    rw [ha i, ha j, pderiv_comm]
  simp only [pderiv_power_sum hu] at heq
  have hsub : d - 1 - 1 = d - 2 := by omega
  rw [hsub] at heq
  have hcoef := hind.eq_coords_of_eq heq g
  have hn : ((d - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ hn
  calc
    a i g * slope (u g) j * (d - 1 : ℕ) =
        a i g * ((d - 1 : ℕ) * slope (u g) j) := by ring
    _ = a j g * ((d - 1 : ℕ) * slope (u g) i) := hcoef
    _ = _ := by ring

/-- The gradient expansion coefficients are scalar multiples of the slopes.
This result concerns an actual polynomial gradient, with no curl assumption
standing in for the commutation proof. -/
theorem exists_gradient_scalars (hu : ∀ g, (u g).IsHomogeneous 1)
    (h2 : LinearIndependent K (fun g => u g ^ 2))
    {P : MvPolynomial σ K} {d : ℕ} (hd : 4 ≤ d)
    (a : σ → ι → K)
    (ha : ∀ i, ∑ g, a i g • u g ^ (d - 1) = pderiv i P) :
    ∃ b : ι → K, ∀ i g, a i g = b g * slope (u g) i := by
  classical
  have hex : ∀ g, ∃ j, slope (u g) j ≠ 0 := by
    intro g
    apply exists_slope_ne_zero (hu g)
    intro hz
    exact h2.ne_zero g (by simp [hz])
  choose j hj using hex
  refine ⟨fun g => a (j g) g / slope (u g) (j g), ?_⟩
  intro i g
  apply mul_right_cancel₀ (hj g)
  calc
    a i g * slope (u g) (j g) = a (j g) g * slope (u g) i :=
      gradient_coefficients_commute hu h2 hd a ha i (j g) g
    _ = _ := by field_simp [hj g]

omit [CharZero K] in
/-- Euler integrates the aligned gradient into a power expansion. -/
theorem euler_power_expansion (hu : ∀ g, (u g).IsHomogeneous 1)
    {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d)
    (a : σ → ι → K) (b : ι → K)
    (ha : ∀ i, ∑ g, a i g • u g ^ (d - 1) = pderiv i P)
    (hb : ∀ i g, a i g = b g * slope (u g) i) (hd : 1 ≤ d) :
    (d : K) • P = ∑ g, b g • u g ^ d := by
  classical
  calc
    (d : K) • P = ∑ i, X i * pderiv i P := by
      simpa only [Nat.cast_smul_eq_nsmul] using hP.sum_X_mul_pderiv.symm
    _ = ∑ i, ∑ g, b g • ((slope (u g) i • X i) * u g ^ (d - 1)) := by
      simp_rw [← ha, Finset.mul_sum, hb, smul_eq_C_mul, map_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = ∑ g, b g • ((∑ i, slope (u g) i • X i) * u g ^ (d - 1)) := by
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum, Finset.sum_mul]
    _ = ∑ g, b g • u g ^ d := by
      simp_rw [← linear_eq_sum (hu _), ← pow_succ', Nat.sub_add_cancel hd]

/-- A homogeneous polynomial of degree at least four whose coordinate partials
lie in the preceding power span has an explicit degree-`d` power expansion. -/
theorem exists_power_expansion_of_partials (hu : ∀ g, (u g).IsHomogeneous 1)
    (h2 : LinearIndependent K (fun g => u g ^ 2))
    {P : MvPolynomial σ K} {d : ℕ} (hd : 4 ≤ d) (hP : P.IsHomogeneous d)
    (hpartials : ∀ i, pderiv i P ∈ powerSpan u (d - 1)) :
    ∃ c : ι → K, ∑ g, c g • u g ^ d = P := by
  classical
  choose a ha using fun i => mem_powerSpan_iff.mp (hpartials i)
  obtain ⟨b, hb⟩ := exists_gradient_scalars hu h2 hd a ha
  have heuler := euler_power_expansion hu hP a b ha hb (by omega)
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun g => (d : K)⁻¹ * b g, ?_⟩
  calc
    ∑ g, ((d : K)⁻¹ * b g) • u g ^ d = (d : K)⁻¹ • ∑ g, b g • u g ^ d := by
      simp only [mul_smul, Finset.smul_sum]
    _ = P := by rw [← heuler, smul_smul, inv_mul_cancel₀ hd0, one_smul]

/-- Concrete span criterion for the opposite-face intersection induction and
the derivative proof of injectivity of the higher obstruction maps. -/
theorem mem_powerSpan_iff_partials (hu : ∀ g, (u g).IsHomogeneous 1)
    (h2 : LinearIndependent K (fun g => u g ^ 2))
    {P : MvPolynomial σ K} {d : ℕ} (hd : 4 ≤ d) (hP : P.IsHomogeneous d) :
    P ∈ powerSpan u d ↔ ∀ i, pderiv i P ∈ powerSpan u (d - 1) := by
  constructor
  · exact fun h i => pderiv_mem_powerSpan hu h i
  · intro h
    exact mem_powerSpan_iff.mpr (exists_power_expansion_of_partials hu h2 hd hP h)

end IntegrableSystems.Variational.VBKP.ConjH.OppositePowers
