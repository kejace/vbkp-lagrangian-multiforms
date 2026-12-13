module

public import IntegrableSystems.Variational.VBKP.PlanarEL3DDivergence
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Formal planar Euler exactness on the three-cube

The off-shell polynomial translation-orbit argument extends to arbitrary formal
power series. Each total-degree block is a polynomial; the Euler operator lowers
degree by one and face renaming preserves degree. Apply polynomial exactness in
each block and assemble the face primitives by taking a coefficient only from the
block of its own degree. No infinite sum in the coefficient ring is used.

The main result `planarEL3DSeries_exact` applies to every eight-slot formal density,
and `planarEL3DSeries_twoFace_exact` specializes it to a sum of six face series.
The coefficient ring is a commutative ring with no natural-number torsion. These
are off-shell formal identities: on-shell separation and analytic convergence are
outside the scope of this module.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

noncomputable section

open Finset

variable {R : Type*} [CommRing R]

/-- The three forward differences of formal series in the four variables of a face. -/
def div3DSeries (A B D : MvPowerSeries (Fin 4) R) : MvPowerSeries (Fin 8) R :=
  (MvPowerSeries.rename faceX1 A - MvPowerSeries.rename faceX0 A) +
    (MvPowerSeries.rename faceY1 B - MvPowerSeries.rename faceY0 B) +
    (MvPowerSeries.rename faceZ1 D - MvPowerSeries.rename faceZ0 D)

/-- The autonomous off-shell Euler operator on the surrounding eight cubes, for formal series. -/
def planarEL3DSeries (L : MvPowerSeries (Fin 8) R) : MvPowerSeries Grid3 R :=
  ∑ s : CubeIdx, MvPowerSeries.rename (shiftCube s)
    (MvPowerSeries.pderiv (originSlot s) L)

/-- Polynomial and formal-series face divergences agree under the coefficient inclusion. -/
theorem div3DSeries_coe (A B D : MvPolynomial (Fin 4) R) :
    div3DSeries (A : MvPowerSeries (Fin 4) R) B D =
      (div3D A B D : MvPowerSeries (Fin 8) R) := by
  change div3DSeries (A : MvPowerSeries (Fin 4) R) B D =
    MvPolynomial.coeToMvPowerSeries.ringHom (div3D A B D)
  unfold div3D
  rw [map_add, map_add, map_sub, map_sub, map_sub]
  simp only [div3DSeries, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPowerSeries.rename_coe]

/-- The formal Euler operator restricts to the existing polynomial Euler operator. -/
theorem planarEL3DSeries_coe (L : MvPolynomial (Fin 8) R) :
    planarEL3DSeries (L : MvPowerSeries (Fin 8) R) =
      (planarEL3D L : MvPowerSeries Grid3 R) := by
  simp only [planarEL3DSeries, planarEL3D, MvPowerSeries.pderiv_coe,
    MvPowerSeries.rename_coe]
  exact (map_sum (MvPolynomial.coeToMvPowerSeries.ringHom) _ _).symm

namespace PlanarDivergenceSeries

variable {σ τ : Type*} [Finite σ] [Finite τ]

/-- The finite polynomial containing exactly the coefficients of total degree `n`. -/
def degreeBlock (n : ℕ) : MvPowerSeries σ R →ₗ[R] MvPolynomial σ R :=
  MvPowerSeries.truncFinset R (Finsupp.finite_of_degree_eq n).toFinset

/-- A degree block keeps precisely the coefficients of the indicated degree. -/
theorem coeff_degreeBlock (n : ℕ) (F : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    (degreeBlock n F).coeff d = if d.degree = n then F.coeff d else 0 := by
  classical
  simp [degreeBlock, MvPowerSeries.coeff_truncFinset]

omit [Finite τ] in
/-- Equality of input coefficients in degree `d.degree` suffices after renaming at `d`.
The renaming fiber is finite, and every exponent in that fiber has this same degree. -/
theorem coeff_rename_of_degree (f : σ → τ) (F G : MvPowerSeries σ R)
    (d : τ →₀ ℕ) (h : ∀ e : σ →₀ ℕ, e.degree = d.degree → F.coeff e = G.coeff e) :
    (MvPowerSeries.rename f F).coeff d = (MvPowerSeries.rename f G).coeff d := by
  classical
  simp only [MvPowerSeries.coeff_rename]
  apply sum_congr rfl
  intro e he
  have heq : e.mapDomain f = d := by simpa using he
  apply h e
  rw [← heq, Finsupp.degree_mapDomain]

/-- Taking a degree block commutes with variable renaming between finite sets. -/
theorem degreeBlock_rename (f : σ → τ) (n : ℕ) (F : MvPowerSeries σ R) :
    degreeBlock n (MvPowerSeries.rename f F) =
      MvPolynomial.rename f (degreeBlock n F) := by
  classical
  apply MvPolynomial.coe_injective τ R
  ext d
  rw [MvPolynomial.coeff_coe, coeff_degreeBlock, ← MvPowerSeries.rename_coe]
  by_cases hd : d.degree = n
  · rw [ite_eq_left hd]
    apply coeff_rename_of_degree
    intro e he
    simp [coeff_degreeBlock, he, hd]
  · rw [ite_eq_right hd, MvPowerSeries.coeff_rename]
    symm
    apply sum_eq_zero
    intro e he
    have heq : e.mapDomain f = d := by simpa using he
    have hdeg : e.degree = d.degree := by rw [← heq, Finsupp.degree_mapDomain]
    simp [coeff_degreeBlock, hdeg, hd]

/-- Formal differentiation takes degree `n + 1` to degree `n`, with polynomial coefficients. -/
theorem degreeBlock_pderiv (n : ℕ) (i : σ) (F : MvPowerSeries σ R) :
    MvPolynomial.pderiv i (degreeBlock (n + 1) F) =
      degreeBlock n (MvPowerSeries.pderiv i F) := by
  classical
  ext d
  simp [MvPolynomial.coeff_pderiv, coeff_degreeBlock, MvPowerSeries.coeff_pderiv,
    map_add, Finsupp.degree_single, ite_mul]

/-- The zeroth degree block is the constant coefficient. -/
theorem degreeBlock_zero (F : MvPowerSeries σ R) :
    degreeBlock 0 F = MvPolynomial.C (MvPowerSeries.constantCoeff F) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    simp [coeff_degreeBlock, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · have hdeg : d.degree ≠ 0 := (Finsupp.degree_eq_zero_iff d).not.mpr hd
    simp [coeff_degreeBlock, MvPolynomial.coeff_C, Ne.symm hd, hdeg]

/-- A coefficientwise assembly: degree `n` of the output uses only the polynomial `P n`. -/
def assemble (P : ℕ → MvPolynomial σ R) : MvPowerSeries σ R :=
  fun d ↦ (P d.degree).coeff d

omit [Finite σ] in
/-- Assembly involves one coefficient, with no infinite addition in `R`. -/
theorem coeff_assemble (P : ℕ → MvPolynomial σ R) (d : σ →₀ ℕ) :
    (assemble P).coeff d = (P d.degree).coeff d := rfl

omit [Finite τ] in
/-- After renaming an assembly, its degree `n` coefficient uses only `P n`. -/
theorem coeff_rename_assemble (f : σ → τ) (P : ℕ → MvPolynomial σ R)
    (d : τ →₀ ℕ) :
    (MvPowerSeries.rename f (assemble P)).coeff d =
      (MvPolynomial.rename f (P d.degree)).coeff d := by
  rw [← MvPolynomial.coeff_coe, ← MvPowerSeries.rename_coe]
  apply coeff_rename_of_degree
  intro e he
  simp [coeff_assemble, he]

end PlanarDivergenceSeries

open PlanarDivergenceSeries

/-- Homogeneous blocks of the series divergence are polynomial divergences on the same faces. -/
theorem degreeBlock_div3DSeries (n : ℕ) (A B D : MvPowerSeries (Fin 4) R) :
    degreeBlock n (div3DSeries A B D) =
      div3D (degreeBlock n A) (degreeBlock n B) (degreeBlock n D) := by
  simp only [div3DSeries, div3D, map_add, map_sub, degreeBlock_rename]

/-- The degree-`n` Euler block is the polynomial Euler operator on degree `n + 1`. -/
theorem degreeBlock_planarEL3DSeries (n : ℕ) (L : MvPowerSeries (Fin 8) R) :
    degreeBlock n (planarEL3DSeries L) = planarEL3D (degreeBlock (n + 1) L) := by
  simp only [planarEL3DSeries, planarEL3D, map_sum, degreeBlock_rename,
    degreeBlock_pderiv]

/-- A formal series is zero if all its finite homogeneous polynomial blocks vanish. -/
theorem eq_zero_of_degreeBlock_eq_zero {σ : Type*} [Finite σ]
    (F : MvPowerSeries σ R) (h : ∀ n, degreeBlock n F = 0) : F = 0 := by
  ext d
  have hd := congrArg (fun P : MvPolynomial σ R ↦ P.coeff d) (h d.degree)
  simpa [coeff_degreeBlock] using hd

/-- An off-shell Euler identity gives the polynomial Euler identity in every degree,
including the constant block. No natural-number torsion hypothesis is needed here. -/
theorem planarEL3D_degreeBlock_eq_zero (L : MvPowerSeries (Fin 8) R)
    (hL : planarEL3DSeries L = 0) (n : ℕ) : planarEL3D (degreeBlock n L) = 0 := by
  cases n with
  | zero => rw [degreeBlock_zero, planarEL3D_C]
  | succ n => rw [← degreeBlock_planarEL3DSeries, hL, map_zero]

/-- Formal divergences plus constants have identically vanishing off-shell Euler series. -/
theorem planarEL3DSeries_div3D_add_C (A B D : MvPowerSeries (Fin 4) R) (c : R) :
    planarEL3DSeries (div3DSeries A B D + MvPowerSeries.C c) = 0 := by
  apply eq_zero_of_degreeBlock_eq_zero
  intro n
  rw [degreeBlock_planarEL3DSeries, map_add, degreeBlock_div3DSeries]
  have hc : degreeBlock (n + 1) (MvPowerSeries.C c : MvPowerSeries (Fin 8) R) = 0 := by
    classical
    ext d
    by_cases hd : d = 0
    · subst d; simp [coeff_degreeBlock]
    · simp [coeff_degreeBlock, MvPowerSeries.coeff_C, hd]
  rw [hc, add_zero]
  simpa using planarEL3D_div3D_add_C (degreeBlock (n + 1) A)
    (degreeBlock (n + 1) B) (degreeBlock (n + 1) D) (0 : R)

/-- Off-shell formal exactness: over a commutative ring without natural-number torsion,
every eight-slot formal density with zero Euler series is a sum of three forward
differences of four-variable face series and its own constant coefficient. -/
theorem planarEL3DSeries_exact [NoZeroSMulDivisors ℕ R] (L : MvPowerSeries (Fin 8) R)
    (hL : planarEL3DSeries L = 0) :
    ∃ A B D : MvPowerSeries (Fin 4) R,
      L = div3DSeries A B D + MvPowerSeries.C (MvPowerSeries.constantCoeff L) := by
  classical
  have hex (n : ℕ) := planarEL3D_exact (degreeBlock n L)
    (planarEL3D_degreeBlock_eq_zero L hL n)
  choose A B D c hc using hex
  refine ⟨assemble A, assemble B, assemble D, ?_⟩
  ext d
  have hd := congrArg (fun P : MvPolynomial (Fin 8) R ↦ P.coeff d) (hc d.degree)
  by_cases hz : d = 0
  · subst d
    simp [div3DSeries, MvPowerSeries.constantCoeff_rename,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simpa [div3DSeries, div3D, coeff_rename_assemble, coeff_degreeBlock,
      MvPolynomial.coeff_C, MvPowerSeries.coeff_C, hz, Ne.symm hz] using hd

/-- The off-shell formal Euler kernel is exactly face divergences plus constants;
the coefficient ring is assumed to have no natural-number torsion. -/
theorem planarEL3DSeries_eq_zero_iff [NoZeroSMulDivisors ℕ R]
    (L : MvPowerSeries (Fin 8) R) :
    planarEL3DSeries L = 0 ↔
      ∃ A B D : MvPowerSeries (Fin 4) R, ∃ c : R,
        L = div3DSeries A B D + MvPowerSeries.C c := by
  constructor
  · intro h
    obtain ⟨A, B, D, he⟩ := planarEL3DSeries_exact L h
    exact ⟨A, B, D, _, he⟩
  · rintro ⟨A, B, D, c, rfl⟩
    exact planarEL3DSeries_div3D_add_C A B D c

/-- For six formal two-face series over a ring without natural-number torsion,
vanishing of their sum's off-shell planar Euler series implies formal divergence
exactness modulo a constant. The primitives have four face variables each. -/
theorem planarEL3DSeries_twoFace_exact [NoZeroSMulDivisors ℕ R]
    (F0 F1 G0 G1 H0 H1 : MvPowerSeries (Fin 4) R)
    (hM : planarEL3DSeries
      ((MvPowerSeries.rename faceX0 F0 + MvPowerSeries.rename faceX1 F1) +
        (MvPowerSeries.rename faceY0 G0 + MvPowerSeries.rename faceY1 G1) +
        (MvPowerSeries.rename faceZ0 H0 + MvPowerSeries.rename faceZ1 H1)) = 0) :
    ∃ A B D : MvPowerSeries (Fin 4) R, ∃ c : R,
      (MvPowerSeries.rename faceX0 F0 + MvPowerSeries.rename faceX1 F1) +
        (MvPowerSeries.rename faceY0 G0 + MvPowerSeries.rename faceY1 G1) +
        (MvPowerSeries.rename faceZ0 H0 + MvPowerSeries.rename faceZ1 H1) =
          div3DSeries A B D + MvPowerSeries.C c :=
  (planarEL3DSeries_eq_zero_iff _).mp hM

/-- For a polynomial input, formal Euler vanishing is equivalent to a polynomial
face-divergence representation. Thus the formal result agrees with polynomial exactness. -/
theorem planarEL3DSeries_polynomial_iff [NoZeroSMulDivisors ℕ R]
    (L : MvPolynomial (Fin 8) R) :
    planarEL3DSeries (L : MvPowerSeries (Fin 8) R) = 0 ↔
      ∃ A B D : MvPolynomial (Fin 4) R, ∃ c : R,
        L = div3D A B D + MvPolynomial.C c := by
  rw [planarEL3DSeries_coe, MvPolynomial.coe_eq_zero_iff, planarEL3D_eq_zero_iff]

end

end IntegrableSystems.Variational.VBKP
