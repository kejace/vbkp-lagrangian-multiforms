module

public import IntegrableSystems.Variational.VBKP.FormalCensusLinear
public import IntegrableSystems.Variational.VBKP.FormalBKPCharts

/-!
# Exact formal multipliers for the linear census

The variables are centred deviations, in the local order `0,1,2,3,12,13,23,123`
of `FormalCorner`. For a linear residual `Q = ∑ nᵢ Xᵢ` and pair values `ρ`, the
multiplier is `-γ/2`, where `γ = ∑ nᵢ ρᵢ Xᵢ`. Its derivative is congruent modulo
`Q` to the skew form with coefficients `nᵢ nⱼ (ρᵢ-ρⱼ)/2`.

The face pair values below are the actual twenty-four character coefficients
of `FormalCensusLinear`, rather than independently specified cell data. The
construction is formal and uses no solution charts or implicit functions.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalLinearMultiplier

open Finset MvPowerSeries
open FormalCensusLinear (Col bit character normal other)

variable {K : Type*} [Field K]

section LinearAlgebra

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A finite linear form, interpreted in the actual formal series ring. -/
def linear (a : σ → K) : MvPowerSeries σ K := ∑ i, C (a i) * X i

/-- Differentiation reads a coefficient of a linear series. -/
@[simp] theorem pderiv_linear (a : σ → K) (i : σ) :
    pderiv i (linear a) = C (a i) := by
  classical
  simp [linear, Derivation.leibniz, pderiv_X, Pi.single_apply,
    mul_ite, eq_comm]

omit [DecidableEq σ] in
/-- Linear series have vanishing constant term. -/
@[simp] theorem constantCoeff_linear (a : σ → K) : constantCoeff (linear a) = 0 := by
  simp [linear]

/-- A linear form is zero precisely when all its coefficients are zero. -/
theorem linear_eq_zero (a : σ → K) : linear a = 0 ↔ ∀ i, a i = 0 := by
  constructor
  · intro h i
    have he := congrArg (pderiv i) h
    simpa using he
  · intro h
    simp [linear, h]

/-- Coefficient extraction for a linear series. -/
@[simp] theorem coeff_linear_single (a : σ → K) (i : σ) :
    coeff (Finsupp.single i 1) (linear a) = a i := by
  classical
  simp only [linear, map_sum, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]
  simp only [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  simp

/-- The exact linear multiplier; no division by a slope is used here. -/
def multiplier (n rho : σ → K) : MvPowerSeries σ K :=
  C (- (2 : K)⁻¹) * linear (fun i ↦ n i * rho i)

/-- Its quadratic density, a literal multiple of the residual. -/
def density (n rho : σ → K) : MvPowerSeries σ K := multiplier n rho * linear n

/-- The canonical skew supported derivative representative. -/
def skew (n rho : σ → K) (i : σ) : MvPowerSeries σ K :=
  linear (fun j ↦ (2 : K)⁻¹ * n i * n j * (rho i - rho j))

/-- The skew representative equals the multiplier derivative up to the residual.
This is the exact, all-orders identity needed in paper part (iv). -/
theorem derivative_density [CharZero K] (n rho : σ → K) (i : σ) :
    pderiv i (density n rho) = skew n rho i - C (n i * rho i) * linear n := by
  have htwo : (2 : K) ≠ 0 := by norm_num
  have hs : skew n rho i = C ((2 : K)⁻¹ * n i * rho i) * linear n -
      C ((2 : K)⁻¹ * n i) * linear (fun j ↦ n j * rho j) := by
    simp only [skew, linear, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [map_mul, map_sub]
    ring
  rw [density, Derivation.leibniz, multiplier, Derivation.leibniz]
  simp only [pderiv_C, pderiv_linear]
  rw [hs]
  have hc : C ((2 : K)⁻¹) * (2 : MvPowerSeries σ K) = 1 := by
    rw [← map_ofNat C, ← map_mul, inv_mul_cancel₀ htwo, map_one]
  simp only [map_neg, map_mul]
  linear_combination
    -(linear n * C (n i) * C (rho i)) * hc

/-- Applying any algebra map killing the residual identifies the actual
restricted derivative with the skew representative. -/
theorem derivative_mod_residual [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPowerSeries σ K →ₐ[K] A) (n rho : σ → K)
    (hQ : φ (linear n) = 0) (i : σ) :
    φ (pderiv i (density n rho)) = φ (skew n rho i) := by
  rw [derivative_density, map_sub, map_mul, hQ, mul_zero, sub_zero]

omit [DecidableEq σ] in
/-- The density itself vanishes under every restriction killing its residual. -/
theorem density_mod_residual {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPowerSeries σ K →ₐ[K] A) (n rho : σ → K)
    (hQ : φ (linear n) = 0) : φ (density n rho) = 0 := by
  simp [density, hQ]

/-- The ambient curl records pair-value differences with the actual slopes. -/
theorem skew_curl [CharZero K] (n rho : σ → K) (i j : σ) :
    pderiv j (skew n rho i) - pderiv i (skew n rho j) =
      C (n i * n j * (rho i - rho j)) := by
  simp only [skew, pderiv_linear, ← map_sub]
  congr 1
  have htwo : (2 : K) ≠ 0 := by norm_num
  field_simp
  ring

/-- The representative has zero coefficient in its own differential slot. -/
@[simp] theorem skew_diagonal (n rho : σ → K) (i : σ) :
    pderiv i (skew n rho i) = 0 := by simp [skew]

/-- Antipodal pair constancy eliminates the only forbidden linear variable. -/
theorem skew_antipode (n rho : σ → K) (bar : σ → σ)
    (hpair : ∀ i, rho (bar i) = rho i) (i : σ) :
    pderiv (bar i) (skew n rho i) = 0 := by simp [skew, hpair]

/-- Equal skew representatives have pair values differing by one constant,
provided every slope is nonzero. -/
theorem skew_injective_mod_constant [CharZero K] (n rho tau : σ → K)
    (hn : ∀ i, n i ≠ 0) (he : skew n rho = skew n tau) (base : σ) :
    ∀ i, rho i - tau i = rho base - tau base := by
  intro i
  have hc := congrArg (fun p : σ → MvPowerSeries σ K ↦
    pderiv base (p i) - pderiv i (p base)) he
  rw [skew_curl, skew_curl] at hc
  have h := (C_injective hc)
  have h' := (mul_left_cancel₀ (mul_ne_zero (hn i) (hn base))) h
  linear_combination h'

end LinearAlgebra

/-- Facet labels are `2*l+s`, matching `FormalCorner.facet`. -/
def direction (f : Fin 8) : Fin 4 := ⟨f.val / 2, by omega⟩

/-- The fixed side of a labelled facet. -/
def side (f : Fin 8) : Fin 2 := ⟨f.val % 2, by omega⟩

/-- The unique facet supporting a character coefficient. -/
def columnFace (c : Col) : Fin 8 := ⟨2 * (other c.1 c.2.1).val + c.2.2.val, by omega⟩

/-- Binary-mask slots in the same O2 ordering as the formal corner modules. -/
def maskSlot (f : Fin 8) (i : Fin 8) : Fin 16 :=
  O2CensusGluing.faceSlots (direction f) (side f = 1) i

/-- The concrete slots agree with `FormalCorner`'s geometric slots. -/
theorem maskSlot_compatible (f i : Fin 8) :
    FormalBKPCharts.vertex (maskSlot f i) = FormalBKPCharts.slot f i := by
  have h : ∀ f i : Fin 8,
      FormalBKPCharts.vertex (maskSlot f i) = FormalBKPCharts.slot f i := by
    decide +kernel
  exact h f i

/-- Pair values on a facet, expressed using the actual census columns. -/
def rho (h : Col → K) (f : Fin 8) (v : Fin 16) : K :=
  ∑ c, if columnFace c = f then h c * character (other c.1 c.2.1) c.1 v else 0

/-- The actual eight slopes of the linear residual on a facet. -/
def slopes (p q r : K) (f : Fin 8) (i : Fin 8) : K := normal p q r (direction f) (maskSlot f i)

/-- Pair values in the local eight-slot formal series ring. -/
def localRho (h : Col → K) (f : Fin 8) (i : Fin 8) : K := rho h f (maskSlot f i)

/-- The linear face residual in actual formal variables. -/
def residual (p q r : K) (f : Fin 8) : FormalCell.Series K := linear (slopes p q r f)

/-- Canonical quadratic multiplier density on every facet. -/
def faceDensity (p q r : K) (h : Col → K) (f : Fin 8) : FormalCell.Series K :=
  density (slopes p q r f) (localRho h f)

/-- Canonical skew derivative representative on every facet. -/
def faceSkew (p q r : K) (h : Col → K) (f i : Fin 8) : FormalCell.Series K :=
  skew (slopes p q r f) (localRho h f) i

/-- The constructed densities are literal linear-multiplier times linear-residual
series, without imposing any gluing equation. -/
theorem faceDensity_factor (p q r : K) (h : Col → K) (f : Fin 8) :
    faceDensity p q r h f = multiplier (slopes p q r f) (localRho h f) * residual p q r f := rfl

/-- All face derivative representatives are realized modulo their residual. -/
theorem face_derivative [CharZero K] (p q r : K) (h : Col → K) (f i : Fin 8) :
    pderiv i (faceDensity p q r h f) = faceSkew p q r h f i -
      C (slopes p q r f i * localRho h f i) * residual p q r f :=
  derivative_density _ _ _

variable [CharZero K]

/-- Rational signs transport unchanged to the coefficient field. -/
theorem character_cast (l k : Fin 4) (v : Fin 16) :
    ((character (K := ℚ) l k v : ℚ) : K) = character l k v := by
  fin_cases l <;> fin_cases k <;> simp [character, FormalCensusLinear.z]

/-- Character orthogonality on each labelled facet, including the side label. -/
theorem character_orthogonal (c d : Col) :
    (if columnFace d = columnFace c then
      ∑ i : Fin 8, character (other d.1 d.2.1) d.1 (maskSlot (columnFace c) i) *
        character (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i)
      else 0 : K) = if d = c then 8 else 0 := by
  have h : ∀ c d : Col,
      (if columnFace d = columnFace c then
        ∑ i : Fin 8, character (K := ℚ) (other d.1 d.2.1) d.1
          (maskSlot (columnFace c) i) *
          character (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i)
        else 0) = if d = c then 8 else 0 := by
    decide +kernel
  have he := congrArg (fun x : ℚ ↦ (x : K)) (h c d)
  split_ifs at he ⊢
  · simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat, character_cast] using he
  · simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, character_cast] using he
  · simpa only [Rat.cast_zero, Rat.cast_ofNat] using he
  · rfl

/-- Fourier inversion recovers the original census coefficient, with no
nonzero-slope assumption and without discarding any of the twenty-four entries. -/
theorem rho_fourier (h : Col → K) (c : Col) :
    ∑ i : Fin 8, localRho h (columnFace c) i *
      character (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i) = 8 * h c := by
  simp only [localRho, rho, sum_mul]
  rw [sum_comm]
  have he (d : Col) :
      (∑ i : Fin 8, (if columnFace d = columnFace c then
        h d * character (other d.1 d.2.1) d.1 (maskSlot (columnFace c) i) else 0) *
          character (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i)) =
        h d * (if d = c then 8 else 0) := by
    rw [← character_orthogonal c d]
    split_ifs <;> simp_all [mul_sum, mul_assoc]
  simp_rw [he]
  simp [mul_comm]

/-- Every pair value has zero average: its constant character has been fixed
canonically, so the recovery from skew data has no constant ambiguity. -/
theorem rho_sum_zero (h : Col → K) (f : Fin 8) :
    ∑ i, localRho h f i = 0 := by
  have hz : ∀ c : Col, ∑ i : Fin 8,
      character (K := ℚ) (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i) = 0 := by
    decide +kernel
  simp only [localRho, rho]
  rw [sum_comm]
  apply sum_eq_zero
  intro c _
  by_cases hc : columnFace c = f
  · subst f
    simp only [ite_true, ← mul_sum]
    have he := congrArg (fun x : ℚ ↦ (x : K)) (hz c)
    rw [show (∑ i : Fin 8, character (other c.1 c.2.1) c.1
      (maskSlot (columnFace c) i) : K) = 0 by
        simpa only [Rat.cast_sum, Rat.cast_zero, character_cast] using he]
    exact mul_zero _
  · simp [hc]

/-- Pair constancy in exactly the local antipodal slot convention. -/
theorem localRho_antipode (h : Col → K) (f i : Fin 8) :
    localRho h f (tripleAntipode i) = localRho h f i := by
  have hp : ∀ c : Col, ∀ i : Fin 8,
      character (K := ℚ) (other c.1 c.2.1) c.1
        (maskSlot (columnFace c) (tripleAntipode i)) =
      character (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i) := by
    decide +kernel
  simp only [localRho, rho]
  apply sum_congr rfl
  intro c _
  by_cases hc : columnFace c = f
  · subst f
    simp only [ite_true]
    congr 1
    have he := congrArg (fun x : ℚ ↦ (x : K)) (hp c i)
    simpa only [character_cast] using he
  · simp [hc]

omit [CharZero K] in
/-- Positional residuals are exactly the O2 rank-one rule on both sides. -/
theorem residual_eq_ell (p q r : K) (f : Fin 8) :
    residual p q r f = O2CensusGluing.ell (C p) (C q) (C r) X := by
  fin_cases f <;>
    simp [residual, linear, slopes, normal, maskSlot, direction, side,
      O2CensusGluing.faceSlots, O2CensusGluing.lowerSlots, bit,
      O2CensusGluing.ell, Fin.sum_univ_succ, map_mul] <;> ring

omit [CharZero K] in
/-- Regular parameters give nonzero slopes on all eight facets. -/
theorem slopes_ne (p q r : K) (hpqr : p * q * r ≠ 0) (f i : Fin 8) :
    slopes p q r f i ≠ 0 := by
  have hp := LinearCensusFormula.left_ne_zero_of_triple hpqr
  have hq := LinearCensusFormula.mid_ne_zero_of_triple hpqr
  have hr := LinearCensusFormula.right_ne_zero_of_triple hpqr
  fin_cases f <;> fin_cases i <;>
    simp [slopes, normal, maskSlot, direction, side,
      O2CensusGluing.faceSlots, O2CensusGluing.lowerSlots, bit, hp, hq, hr]

/-- Equality of all local skew representatives recovers the original full
coefficient vector. This is an injection before taking any density quotient. -/
theorem faceSkew_injective (p q r : K) (hpqr : p * q * r ≠ 0)
    (h t : Col → K) (he : faceSkew p q r h = faceSkew p q r t) : h = t := by
  have hn (f : Fin 8) : ∀ i, slopes p q r f i ≠ 0 := slopes_ne p q r hpqr f
  have hdiff (f : Fin 8) := skew_injective_mod_constant (slopes p q r f)
    (localRho h f) (localRho t f) (hn f) (congrFun he f) 0
  have hrho (f i : Fin 8) : localRho h f i = localRho t f i := by
    have hsum := congrArg (fun a : Fin 8 → K ↦ ∑ i, a i) (funext (hdiff f))
    simp only [sum_sub_distrib, rho_sum_zero, sub_self, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hz : localRho h f 0 - localRho t f 0 = 0 := by
      linear_combination -(8 : K)⁻¹ * hsum
    exact sub_eq_zero.mp ((hdiff f i).trans hz)
  funext c
  have hf : (8 : K) * h c = 8 * t c := by
    rw [← rho_fourier h c, ← rho_fourier t c]
    simp_rw [hrho]
  exact mul_left_cancel₀ (by norm_num : (8 : K) ≠ 0) hf

/-- Pair-constant skew representatives have actual formal square-face support,
including support of the differential slot. -/
theorem skew_supported (n rho : Fin 8 → K)
    (hpair : ∀ i, rho (tripleAntipode i) = rho i) :
    FormalCell.Supported (skew n rho) := by
  classical
  let P : Fin 8 → TriplePoly K := fun i ↦
    ∑ j, MvPolynomial.C ((2 : K)⁻¹ * n i * n j * (rho i - rho j)) * MvPolynomial.X j
  have hcover : ∀ i j : Fin 8, j ≠ tripleAntipode i →
      ∃ f : FormalCell.Face, i ∈ FormalCell.faceSet f ∧ j ∈ FormalCell.faceSet f := by
    unfold FormalCell.faceSet tripleCubeFaces tripleAntipode
    decide +kernel
  have hh : ∀ i, (P i).IsHomogeneous 1 := by
    intro i
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (MvPolynomial.isHomogeneous_X K j).C_mul _
  have hp : ∀ i, MvPolynomial.pderiv (tripleAntipode i) (P i) = 0 := by
    intro i
    simp [P, MvPolynomial.pderiv_X, Pi.single_apply,
      mul_ite, hpair]
  obtain ⟨q, hq, hs⟩ := UniversalSymbol.supported_linear_of_antipode
    FormalCell.faceSet tripleAntipode hcover P hh hp
  refine ⟨fun f i ↦ (q f i : FormalCell.Series K), ?_, ?_⟩
  · intro i
    have he := congrArg (MvPolynomial.coeToMvPowerSeries.ringHom :
      TriplePoly K →+* FormalCell.Series K) (hq i)
    simpa only [P, skew, linear, map_sum, map_mul,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
      MvPolynomial.coe_X] using he
  · intro f i
    constructor
    · intro d hd
      exact FormalCell.polynomial_face_coeff (hs f i).2.2 d (by
        simpa only [MvPolynomial.coeff_coe] using hd)
    · intro hi
      simp [(hs f i).2.1 hi]

/-- Every constructed local representative has the exact support required by
`FormalCell`; this conclusion does not assume membership in the census kernel. -/
theorem faceSkew_supported (p q r : K) (h : Col → K) (f : Fin 8) :
    FormalCell.Supported (faceSkew p q r h f) :=
  skew_supported _ _ (localRho_antipode h f)

/-- An explicit decoder from ambient curls of the local representatives.
Taking differences with slot zero removes the irrelevant constant pair value. -/
def recover (p q r : K) (P : Fin 8 → Fin 8 → FormalCell.Series K) (c : Col) : K :=
  (8 : K)⁻¹ * ∑ i : Fin 8,
    (constantCoeff (pderiv 0 (P (columnFace c) i) -
      pderiv i (P (columnFace c) 0)) /
        (slopes p q r (columnFace c) i * slopes p q r (columnFace c) 0)) *
      character (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i)

/-- The decoder recovers every one of the original twenty-four coefficients
from the actual skew supported formal derivative. -/
theorem recover_faceSkew (p q r : K) (hpqr : p * q * r ≠ 0) (h : Col → K) :
    recover p q r (faceSkew p q r h) = h := by
  funext c
  have hmean : ∑ i : Fin 8,
      character (K := ℚ) (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i) = 0 := by
    have hc : ∀ c : Col, ∑ i : Fin 8,
        character (K := ℚ) (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i) = 0 := by
      decide +kernel
    exact hc c
  have hmeanK : (∑ i : Fin 8,
      character (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i) : K) = 0 := by
    have he := congrArg (fun x : ℚ ↦ (x : K)) hmean
    simpa only [Rat.cast_sum, Rat.cast_zero, character_cast] using he
  have hc (i : Fin 8) :
      constantCoeff (pderiv 0 (faceSkew p q r h (columnFace c) i) -
        pderiv i (faceSkew p q r h (columnFace c) 0)) /
          (slopes p q r (columnFace c) i * slopes p q r (columnFace c) 0) =
        localRho h (columnFace c) i - localRho h (columnFace c) 0 := by
    rw [faceSkew, faceSkew, skew_curl, constantCoeff_C]
    exact mul_div_cancel_left₀ _ (mul_ne_zero
      (slopes_ne p q r hpqr _ _) (slopes_ne p q r hpqr _ _))
  simp only [recover, hc, sub_mul, sum_sub_distrib, ← mul_sum, hmeanK,
    mul_zero, sub_zero, rho_fourier]
  field_simp

end IntegrableSystems.Variational.VBKP.FormalLinearMultiplier
