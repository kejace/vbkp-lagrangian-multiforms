module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianCell

/-!
# Translation and inverse-slope normalization of the cleared Schwarzian cell

All derivatives below are derivatives of the actual cleared polynomial. The
formal equation is its affine substitution at an arbitrary point, with each
deviation multiplied by the inverse of the corresponding slope. No logarithmic
equation or auxiliary quadratic model is substituted for this equation.

The normalization theorem assumes exactly that the point is a solution and
that every slope is nonzero. The open-locus module supplies these conditions
and the additional sufficient Hessian tests by polynomial nonvanishing.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianNormalization

open Finset
open FormalSchwarzianCell (cleared)

variable {K : Type*} [Field K]

/-- The cleared cell polynomial, before translation or normalization. -/
def polynomial : TriplePoly K := cleared MvPolynomial.X

/-- The gradient consists of polynomial functions of the centre. -/
def slopePoly (i : Fin 8) : TriplePoly K := MvPolynomial.pderiv i polynomial

/-- The unnormalized Hessian also consists of polynomial functions. -/
def hessianPoly (i j : Fin 8) : TriplePoly K :=
  MvPolynomial.pderiv i (MvPolynomial.pderiv j polynomial)

/-- Evaluation of a slope of the cleared polynomial. -/
def slope (x : Fin 8 → K) (i : Fin 8) : K := MvPolynomial.eval x (slopePoly i)

/-- Affine substitution into genuine formal series, including its translation. -/
def affine (x b : Fin 8 → K) : TriplePoly K →+* FormalCell.Series K :=
  MvPolynomial.eval₂Hom MvPowerSeries.C
    (fun i ↦ MvPowerSeries.C (x i) + MvPowerSeries.C (b i) * MvPowerSeries.X i)

/-- The constant term of affine substitution is evaluation at the centre. -/
theorem constant_affine (x b : Fin 8 → K) (P : TriplePoly K) :
    MvPowerSeries.constantCoeff (affine x b P) = MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [affine]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P j hP => simpa [affine, map_mul] using congrArg (fun z : K ↦ z * x j) hP

/-- The diagonal chain rule for affine substitution into formal series. -/
theorem pderiv_affine (x b : Fin 8 → K) (P : TriplePoly K) (i : Fin 8) :
    MvPowerSeries.pderiv i (affine x b P) =
      MvPowerSeries.C (b i) * affine x b (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [affine]
  | add P Q hP hQ => simp [map_add, hP, hQ, mul_add]
  | mul_X P j hP =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hP]
    by_cases h : j = i
    · subst j
      simp [affine, Derivation.leibniz, smul_eq_mul]
      ring
    · simp [affine, Derivation.leibniz, smul_eq_mul, h, MvPolynomial.pderiv_X]
      ring

/-- Actual second derivatives after a diagonal affine substitution. -/
theorem hessian_affine (x b : Fin 8 → K) (P : TriplePoly K) (i j : Fin 8) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i
      (MvPowerSeries.pderiv j (affine x b P))) =
      b i * b j * MvPolynomial.eval x
        (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) := by
  rw [pderiv_affine]
  have hd : MvPowerSeries.pderiv i
      (MvPowerSeries.C (b j) * affine x b (MvPolynomial.pderiv j P)) =
      MvPowerSeries.C (b j) *
        (MvPowerSeries.C (b i) * affine x b (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) := by
    simp [Derivation.leibniz, smul_eq_mul, pderiv_affine]
  rw [hd, map_mul, map_mul, MvPowerSeries.constantCoeff_C,
    MvPowerSeries.constantCoeff_C, constant_affine]
  ring

/-- Evaluating the unnormalized polynomial recovers the cleared equation. -/
theorem eval_polynomial (x : Fin 8 → K) :
    MvPolynomial.eval x (polynomial (K := K)) = cleared x := by
  simp [polynomial, cleared]

/-- Inverse-slope affine substitution of the actual cleared equation. -/
def equation (x : Fin 8 → K) : FormalCell.Series K :=
  affine x (fun i ↦ (slope x i)⁻¹) polynomial

/-- The normalized Hessian, as a rational function of the centre. -/
def hessian (x : Fin 8 → K) (i j : Fin 8) : K :=
  (slope x i)⁻¹ * (slope x j)⁻¹ * MvPolynomial.eval x (hessianPoly i j)

/-- The formal equation is exactly the translated cleared cross-ratio equation. -/
theorem equation_series (x : Fin 8 → K) : equation x =
    cleared (fun i ↦ MvPowerSeries.C (x i) +
      MvPowerSeries.C ((slope x i)⁻¹) * MvPowerSeries.X i) := by
  simp [equation, affine, polynomial, cleared]

/-- Constant term of the actual equation at an arbitrary centre. -/
theorem constant_equation (x : Fin 8 → K) :
    MvPowerSeries.constantCoeff (equation x) = cleared x := by
  exact (constant_affine _ _ _).trans (eval_polynomial x)

/-- The unscaled translated polynomial has the recorded actual slopes. -/
theorem original_slopes (x : Fin 8 → K) (i : Fin 8) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i
      (affine x (fun _ ↦ 1) polynomial)) = slope x i := by
  rw [pderiv_affine, map_mul, constant_affine]
  simp [slope, slopePoly]

/-- At a regular centre the inverse-slope equation has uniform normal one. -/
theorem normalized_slope (x : Fin 8 → K) (hn : ∀ i, slope x i ≠ 0) (i : Fin 8) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (equation x)) = 1 := by
  unfold equation
  rw [pderiv_affine, map_mul, constant_affine]
  simpa [slope, slopePoly] using inv_mul_cancel₀ (hn i)

/-- The displayed rational matrix is the actual normalized formal Hessian. -/
theorem actual_hessian (x : Fin 8 → K) (i j : Fin 8) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i
      (MvPowerSeries.pderiv j (equation x))) = hessian x i j :=
  hessian_affine _ _ _ _ _

/-- Symmetry holds before imposing any solution or regularity condition. -/
theorem hessian_symm (x : Fin 8 → K) (i j : Fin 8) : hessian x i j = hessian x j i := by
  unfold hessian hessianPoly
  rw [MvPolynomial.pderiv_comm i j]
  ring

variable [CharZero K]

/-- Euler's homogeneous identity identifies the full quadratic jet. -/
theorem quadratic_jet (x : Fin 8 → K) :
    FormalCell.jet 2 (equation x) = tripleQuadratic (hessian x) := by
  let Q := FormalCell.jet 2 (equation x)
  have he := (FormalCell.jet_homogeneous 2 (equation x)).sum_X_mul_pderiv
  have hd (i : Fin 8) : MvPolynomial.pderiv i Q =
      ∑ j, MvPolynomial.X j * MvPolynomial.C (hessian x i j) := by
    have hl := UniversalSymbol.linear_expansion (P := MvPolynomial.pderiv i Q)
      (FormalCell.jet_homogeneous 2 (equation x)).pderiv
    have hh (j : Fin 8) :
        (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)).coeff 0 = hessian x i j := by
      simp only [Q, FormalCell.jet_pderiv, FormalCell.jet_zero]
      simp only [MvPolynomial.coeff_C, ite_true]
      rw [actual_hessian, hessian_symm]
    simpa only [hh] using hl.symm
  change (∑ i : Fin 8, MvPolynomial.X i * MvPolynomial.pderiv i Q) = 2 • Q at he
  simp only [hd, Finset.mul_sum] at he
  have hr : (∑ i : Fin 8, ∑ j : Fin 8,
      MvPolynomial.C (hessian x i j) * MvPolynomial.X i * MvPolynomial.X j : TriplePoly K) =
      2 * Q := by
    calc
      _ = ∑ i : Fin 8, ∑ j : Fin 8, MvPolynomial.X i *
          (MvPolynomial.X j * MvPolynomial.C (hessian x i j)) := by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _
        ring
      _ = 2 * Q := by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using he
  unfold tripleQuadratic
  rw [hr]
  have htwo : (MvPolynomial.C (2⁻¹ : K) : TriplePoly K) * 2 = 1 := by
    rw [show (2 : TriplePoly K) = MvPolynomial.C (2 : K) from rfl, ← map_mul]
    norm_num
  rw [← mul_assoc, htwo, one_mul]

/-- Every regular solution supplies all normalized Taylor hypotheses. -/
theorem normalized (x : Fin 8 → K) (hx : cleared x = 0)
    (hn : ∀ i, slope x i ≠ 0) : FormalCell.Normalized (equation x) (hessian x) :=
  ⟨(constant_equation x).trans hx, normalized_slope x hn, quadratic_jet x⟩

omit [CharZero K] in
/-- The old witness slopes agree with the actual polynomial slopes. -/
theorem witness_slopes (i : Fin 8) :
    slope (FormalSchwarzianCell.point (K := K)) i = FormalSchwarzianCell.slope i := by
  rw [← original_slopes]
  have he : affine (FormalSchwarzianCell.point (K := K)) (fun _ ↦ 1) polynomial =
      cleared (fun j ↦ MvPowerSeries.C (FormalSchwarzianCell.point j) + MvPowerSeries.X j) := by
    simp [affine, polynomial, cleared]
  rw [he]
  exact FormalSchwarzianCell.original_slopes i

/-- The original witness scale is the inverse of its actual slope. -/
theorem witness_inverse (i : Fin 8) :
    (slope (FormalSchwarzianCell.point (K := K)) i)⁻¹ = FormalSchwarzianCell.scale i := by
  rw [witness_slopes]
  exact inv_eq_of_mul_eq_one_right (FormalSchwarzianCell.slope_scale i)

/-- The general translated equation specializes to the committed witness equation. -/
theorem witness_equation : equation (FormalSchwarzianCell.point (K := K)) =
    FormalSchwarzianCell.equation := by
  rw [equation_series, FormalSchwarzianCell.equation_series]
  simp only [witness_inverse]

/-- Agreement of actual Hessians transfers the existing jet certificate. -/
theorem witness_hessian (i j : Fin 8) :
    hessian (FormalSchwarzianCell.point (K := K)) i j = FormalSchwarzianCell.hessian i j := by
  rw [← actual_hessian, witness_equation]
  rfl

end IntegrableSystems.Variational.VBKP.FormalSchwarzianNormalization
