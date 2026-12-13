module

public import IntegrableSystems.Variational.VBKP.ConjH.RFullCheck
public import IntegrableSystems.Variational.VBKP.FormalBKPCharts
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The analytic cubic restriction matrix and its injectivity at the witness

For a matrix `J : Fin 11 → Fin 16 → ℂ` (the differential `dX(z)` of a star chart,
`J a v = ∂_{z_a} X_v`), `cubicRestrictionMatrix J` is the matrix, in a fixed basis of the
368-dimensional cubic ambient kernel, of the map sending an ambient cycle `P` to the
degree-three coefficients of its simultaneous linear restrictions `u ↦ P_f (J_f u)`.

* §1. Its entries are analytic in an analytic `J`; at the committed witness tangent
  matrix it is injective. The injectivity is the unconditional
  `RFullCheck.restriction_injective_tail` in degree three.
* §2. The holomorphic Pfaffian completion `completionMap` around the witness has analytic
  entries and an analytic Jacobian `completionJac`, and `completionJac 0` is exactly the
  committed tangent matrix. Thus the injectivity holds at `z = 0` for the analytic family.
* §3. Formal statements for formal ambient face series `M` with vanishing signed ambient
  sum, along a centered formal chart `x`: the first- and third-order chain rules for
  `G_f = M_f ∘ x_f`, with an explicit lower-order part, and the fact that at every
  coefficient the cubic Taylor term `(1/6) ∑ ∂ᵢ∂ⱼ∂ₖ M_f(x_f) hᵢ hⱼ hₖ` is an element of
  the cubic ambient kernel. Derivative jets are indexed by lists of local slots.

No convergence statement for formal series and no inverse-function theorem is proved here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.Analytic

open ConjH

noncomputable section

/-! ## 1. The cubic restriction matrix -/

/-- Exponents of total degree three in `r` variables. -/
abbrev Deg3Idx (r : ℕ) := {α : Fin r →₀ ℕ // α.degree = 3}

instance (r : ℕ) : Fintype (Deg3Idx r) :=
  Fintype.ofEquiv _ (AmbientBlocks.exponentEquiv r 3)

instance : Module.Free ℂ (AmbientBlocks.ambientKernel (K := ℂ) 3) :=
  Module.Free.of_basis
    (Module.Basis.ofVectorSpace ℂ (AmbientBlocks.ambientKernel (K := ℂ) 3))

/-- A fixed basis of the 368-dimensional cubic ambient kernel. -/
def b3Basis : Module.Basis (Fin 368) ℂ (AmbientBlocks.ambientKernel (K := ℂ) 3) :=
  Module.finBasisOfFinrankEq ℂ _ AmbientBlocks.finrank_ambientKernel_three

/-- The face polynomials of an ambient kernel element. -/
abbrev facePolys (P : AmbientBlocks.ambientKernel (K := ℂ) 3) : Fin 8 → MvPolynomial (Fin 8) ℂ :=
  fun f ↦ (P.1 f).1

/-- Degree-three coefficients of the simultaneous linear restriction along `J`. -/
def cubicRestrictionLin (J : Fin 11 → Fin 16 → ℂ) :
    AmbientBlocks.ambientKernel (K := ℂ) 3 →ₗ[ℂ] (Fin 8 × Deg3Idx 11 → ℂ) where
  toFun P r :=
    (NormalPowers.ambientRestriction MaskCharts.faceMask J (facePolys P) r.1).coeff r.2.1
  map_add' P Q := by
    funext r
    simp [NormalPowers.ambientRestriction, facePolys]
  map_smul' c P := by
    funext r
    simp [NormalPowers.ambientRestriction, facePolys]

/-- The matrix of `cubicRestrictionLin J` in the basis `b3Basis`. -/
def cubicRestrictionMatrix (J : Fin 11 → Fin 16 → ℂ) :
    Matrix (Fin 8 × Deg3Idx 11) (Fin 368) ℂ :=
  fun r k ↦ cubicRestrictionLin J (b3Basis k) r

theorem cubicRestrictionMatrix_mulVec (J : Fin 11 → Fin 16 → ℂ) (c : Fin 368 → ℂ) :
    Matrix.mulVec (cubicRestrictionMatrix J) c = cubicRestrictionLin J (∑ k, c k • b3Basis k) := by
  funext r
  simp [Matrix.mulVec, dotProduct, cubicRestrictionMatrix, map_sum, mul_comm]

/-- The matrix of the witness tangent map. -/
abbrev dxMatrix : Fin 11 → Fin 16 → ℂ :=
  BoundaryProlongation.slopeMatrix (WitnessTangent.dx (K := ℂ))

/-- Vanishing cubic restriction coefficients force vanishing restriction. -/
theorem restriction_eq_zero_of_lin (J : Fin 11 → Fin 16 → ℂ)
    (P : AmbientBlocks.ambientKernel (K := ℂ) 3) (h : cubicRestrictionLin J P = 0)
    (f : Fin 8) :
    NormalPowers.ambientRestriction MaskCharts.faceMask J (facePolys P) f = 0 := by
  have hhom : (NormalPowers.ambientRestriction MaskCharts.faceMask J (facePolys P) f).IsHomogeneous
      3 := by
    have hlin (i : Fin 8) :
        (NormalPowers.linearCoordinates
          (fun a j ↦ J a (MaskCharts.faceMask f j)) i).IsHomogeneous 1 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro a _
      exact (MvPolynomial.isHomogeneous_X ℂ a).C_mul _
    simpa only [NormalPowers.ambientRestriction, one_mul] using (P.1 f).2.aeval _ hlin
  ext α
  by_cases hα : α.degree = 3
  · simpa [cubicRestrictionLin] using congrFun h (f, ⟨α, hα⟩)
  · simpa using hhom.coeff_eq_zero hα

/-- Injectivity of the cubic restriction matrix at the rational witness. -/
theorem cubicRestrictionMatrix_injective_at_star :
    Function.Injective (Matrix.mulVec (cubicRestrictionMatrix dxMatrix)) := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  rw [Matrix.mulVecLin_apply, cubicRestrictionMatrix_mulVec] at hc
  have h0 : ∑ k, c k • b3Basis k = 0 := by
    generalize hPdef : ∑ k, c k • b3Basis k = P at hc
    have hz := RFullCheck.restriction_injective_tail (K := ℂ) le_rfl
      (FourthRestriction.blockPolynomials_cycle 3 P)
      (fun f ↦ restriction_eq_zero_of_lin dxMatrix P hc f)
    apply Subtype.ext
    funext f
    apply Subtype.ext
    exact congrFun hz f
  have h1 : b3Basis.equivFun.symm c = 0 := by
    rw [Module.Basis.equivFun_symm_apply]
    exact h0
  have h2 := congrArg b3Basis.equivFun h1
  rwa [LinearEquiv.apply_symm_apply, map_zero] at h2

/-- Coefficients of a polynomial substitution depend analytically on the
coefficients of the substituted polynomials. -/
theorem analyticAt_coeff_aeval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z₀ : E} (g : E → Fin 8 → MvPolynomial (Fin 11) ℂ)
    (hg : ∀ i β, AnalyticAt ℂ (fun z ↦ (g z i).coeff β) z₀)
    (p : MvPolynomial (Fin 8) ℂ) (α : Fin 11 →₀ ℕ) :
    AnalyticAt ℂ (fun z ↦ (MvPolynomial.aeval (g z) p).coeff α) z₀ := by
  induction p using MvPolynomial.induction_on generalizing α with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add]
    exact (hp α).add (hq α)
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]
    exact Finset.analyticAt_fun_sum _ fun (x : (Fin 11 →₀ ℕ) × (Fin 11 →₀ ℕ)) _ ↦
      (hp x.1).fun_mul (hg i x.2)

/-- Every entry of the cubic restriction matrix is analytic in an analytic `J`. -/
theorem cubicRestrictionMatrix_entries_polynomial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {z₀ : E} (J : E → Fin 11 → Fin 16 → ℂ)
    (hJ : ∀ a v, AnalyticAt ℂ (fun z ↦ J z a v) z₀) (r : Fin 8 × Deg3Idx 11) (k : Fin 368) :
    AnalyticAt ℂ (fun z ↦ cubicRestrictionMatrix (J z) r k) z₀ := by
  apply analyticAt_coeff_aeval
  intro i β
  simp only [NormalPowers.linearCoordinates, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul]
  exact Finset.analyticAt_fun_sum _ fun a _ ↦ (hJ a _).fun_mul analyticAt_const

/-! ## 2. The analytic completion chart and its Jacobian -/

/-- The witness values of the eleven free coordinates. -/
abbrev freePoint (i : Fin 11) : ℂ := MaskCharts.point (MaskCharts.starMask i)

/-- The holomorphic Pfaffian completion around the witness, in centered coordinates. -/
def completionMap (z : Fin 11 → ℂ) : Fin 16 → ℂ :=
  MaskCharts.completion (fun i ↦ MaskCharts.point (MaskCharts.starMask i) + z i)
    (MaskCharts.point 0 + z 0)⁻¹

/-- The coordinate projection `w ↦ w i` as a continuous linear map. -/
abbrev coordCLM (i : Fin 11) : (Fin 11 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 11 ↦ ℂ) i

/-- The `j`-th entry of the `a`-th standard basis vector. -/
abbrev ePi (a j : Fin 11) : ℂ := (Pi.single a (1 : ℂ) : Fin 11 → ℂ) j

private theorem hasFDerivAt_shift (i : Fin 11) :
    HasFDerivAt (fun w : Fin 11 → ℂ ↦ freePoint i + w i) (coordCLM i) 0 :=
  (coordCLM i).hasFDerivAt.const_add _

private theorem analyticAt_shift (i : Fin 11) :
    AnalyticAt ℂ (fun w : Fin 11 → ℂ ↦ freePoint i + w i) 0 :=
  analyticAt_const.fun_add ((coordCLM i).analyticAt 0)

/-- A Pfaffian numerator divided by the central coordinate. -/
def quadFun (i j k l m n : Fin 11) (w : Fin 11 → ℂ) : ℂ :=
  ((freePoint i + w i) * (freePoint j + w j) - (freePoint k + w k) * (freePoint l + w l) +
    (freePoint m + w m) * (freePoint n + w n)) * (freePoint 0 + w 0)⁻¹

private theorem fderiv_quadFun (i j k l m n a : Fin 11) :
    fderiv ℂ (quadFun i j k l m n) 0 (Pi.single a 1) =
      (freePoint i * ePi a j + freePoint j * ePi a i -
          (freePoint k * ePi a l + freePoint l * ePi a k) +
          (freePoint m * ePi a n + freePoint n * ePi a m)) -
        (freePoint i * freePoint j - freePoint k * freePoint l + freePoint m * freePoint n) *
          ePi a 0 := by
  have h0 : freePoint 0 + (0 : Fin 11 → ℂ) 0 ≠ 0 := by
    norm_num [freePoint, MaskCharts.point, MaskCharts.starMask]
  have hN := HasFDerivAt.add (HasFDerivAt.sub
    (HasFDerivAt.mul (hasFDerivAt_shift i) (hasFDerivAt_shift j))
    (HasFDerivAt.mul (hasFDerivAt_shift k) (hasFDerivAt_shift l)))
      (HasFDerivAt.mul (hasFDerivAt_shift m) (hasFDerivAt_shift n))
  have h := HasFDerivAt.mul hN ((hasFDerivAt_inv h0).comp (0 : Fin 11 → ℂ) (hasFDerivAt_shift 0))
  rw [(show HasFDerivAt (quadFun i j k l m n) _ 0 from h).fderiv]
  have h1 : freePoint 0 = 1 := by simp [freePoint, MaskCharts.point, MaskCharts.starMask]
  simp [h1]
  ring

private theorem quadFun_analyticAt (i j k l m n : Fin 11) :
    AnalyticAt ℂ (quadFun i j k l m n) 0 := by
  have h0 : freePoint 0 + (0 : Fin 11 → ℂ) 0 ≠ 0 := by
    norm_num [freePoint, MaskCharts.point, MaskCharts.starMask]
  exact ((((analyticAt_shift i).fun_mul (analyticAt_shift j)).fun_sub
    ((analyticAt_shift k).fun_mul (analyticAt_shift l))).fun_add
      ((analyticAt_shift m).fun_mul (analyticAt_shift n))).fun_mul
        ((analyticAt_shift 0).fun_inv h0)

private theorem completionMap_free (i : Fin 11) :
    (fun w ↦ completionMap w (MaskCharts.starMask i)) =
      fun w : Fin 11 → ℂ ↦ freePoint i + w i := by
  funext w
  exact MaskCharts.completion_free _ _ i

/-- Each completion coordinate is analytic at the witness. -/
theorem completionMap_analyticAt_zero (v : Fin 16) :
    AnalyticAt ℂ (fun z ↦ completionMap z v) 0 := by
  have hfree (i : Fin 11) : AnalyticAt ℂ (fun z ↦ completionMap z (MaskCharts.starMask i)) 0 := by
    rw [completionMap_free]
    exact analyticAt_shift i
  fin_cases v
  · exact hfree 0
  · exact hfree 1
  · exact hfree 2
  · exact hfree 3
  · exact hfree 4
  · exact hfree 5
  · exact hfree 6
  · exact quadFun_analyticAt 1 6 2 5 4 3
  · exact hfree 7
  · exact hfree 8
  · exact hfree 9
  · exact quadFun_analyticAt 1 9 2 8 7 3
  · exact hfree 10
  · exact quadFun_analyticAt 1 10 4 8 7 5
  · exact quadFun_analyticAt 2 10 4 9 7 6
  · exact quadFun_analyticAt 3 10 5 9 8 6

/-- The Jacobian of the completion chart, `completionJac z a v = ∂_{z_a} X_v(z)`. -/
def completionJac (z : Fin 11 → ℂ) (a : Fin 11) (v : Fin 16) : ℂ :=
  fderiv ℂ (fun w ↦ completionMap w v) z (Pi.single a 1)

/-- The Jacobian entries are analytic at the witness. -/
theorem completionJac_analyticAt_zero (a : Fin 11) (v : Fin 16) :
    AnalyticAt ℂ (fun z ↦ completionJac z a v) 0 := by
  have h := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a (1 : ℂ) : Fin 11 → ℂ)).analyticAt
    (fderiv ℂ (fun z ↦ completionMap z v) 0)).comp (completionMap_analyticAt_zero v).fderiv
  exact h

private theorem completionJac_free (i a : Fin 11) :
    completionJac 0 a (MaskCharts.starMask i) = dxMatrix a (MaskCharts.starMask i) := by
  rw [completionJac, completionMap_free, (hasFDerivAt_shift i).fderiv]
  simp [dxMatrix, BoundaryProlongation.slopeMatrix]

private theorem dxMatrix_eval (a : Fin 11) (v : Fin 16) :
    dxMatrix a v = MvPolynomial.eval₂ (Int.castRingHom ℂ) (Pi.single a 1)
      (ChartEntries.linear v) := rfl

/-- The Jacobian of the analytic completion at the witness is the committed tangent matrix. -/
theorem completionJac_zero_eq_dx : completionJac 0 = dxMatrix := by
  funext a v
  fin_cases v
  · exact completionJac_free 0 a
  · exact completionJac_free 1 a
  · exact completionJac_free 2 a
  · exact completionJac_free 3 a
  · exact completionJac_free 4 a
  · exact completionJac_free 5 a
  · exact completionJac_free 6 a
  · change fderiv ℂ (quadFun 1 6 2 5 4 3) 0 (Pi.single a 1) = dxMatrix a 7
    rw [fderiv_quadFun, dxMatrix_eval]
    fin_cases a <;> simp [ChartEntries.linear, freePoint, MaskCharts.point,
      MaskCharts.starMask]
    norm_num
  · exact completionJac_free 7 a
  · exact completionJac_free 8 a
  · exact completionJac_free 9 a
  · change fderiv ℂ (quadFun 1 9 2 8 7 3) 0 (Pi.single a 1) = dxMatrix a 11
    rw [fderiv_quadFun, dxMatrix_eval]
    fin_cases a <;> simp [ChartEntries.linear, freePoint, MaskCharts.point,
      MaskCharts.starMask]
    norm_num
  · exact completionJac_free 10 a
  · change fderiv ℂ (quadFun 1 10 4 8 7 5) 0 (Pi.single a 1) = dxMatrix a 13
    rw [fderiv_quadFun, dxMatrix_eval]
    fin_cases a <;> simp [ChartEntries.linear, freePoint, MaskCharts.point,
      MaskCharts.starMask]
    norm_num
  · change fderiv ℂ (quadFun 2 10 4 9 7 6) 0 (Pi.single a 1) = dxMatrix a 14
    rw [fderiv_quadFun, dxMatrix_eval]
    fin_cases a <;> simp [ChartEntries.linear, freePoint, MaskCharts.point,
      MaskCharts.starMask]
    norm_num
  · change fderiv ℂ (quadFun 3 10 5 9 8 6) 0 (Pi.single a 1) = dxMatrix a 15
    rw [fderiv_quadFun, dxMatrix_eval]
    fin_cases a <;> simp [ChartEntries.linear, freePoint, MaskCharts.point,
      MaskCharts.starMask]
    norm_num

/-- The cubic restriction matrix along the completion chart: injective at the
witness, with entries analytic there. -/
theorem cubicRestrictionMatrix_completion_injective :
    Function.Injective (Matrix.mulVec (cubicRestrictionMatrix (completionJac 0))) ∧
      ∀ r k, AnalyticAt ℂ (fun z ↦ cubicRestrictionMatrix (completionJac z) r k) 0 := by
  refine ⟨?_, fun r k ↦ cubicRestrictionMatrix_entries_polynomial completionJac
    completionJac_analyticAt_zero r k⟩
  rw [completionJac_zero_eq_dx]
  exact cubicRestrictionMatrix_injective_at_star

/-! ## 3. Formal ambient jets along a chart and the third-order chain rule -/

section Formal

open MvPowerSeries

/-- Mixed partial derivatives of face series, applied right to left: `[i, j, k]`
gives `∂ᵢ ∂ⱼ ∂ₖ`. Lists are used instead of multi-indices; by commutation of
partial derivatives the two indexings carry the same information. -/
def iterPDeriv (l : List (Fin 8)) (F : MvPowerSeries (Fin 8) ℂ) : MvPowerSeries (Fin 8) ℂ :=
  l.foldr (fun i G ↦ MvPowerSeries.pderiv i G) F

@[simp] theorem iterPDeriv_nil (F : MvPowerSeries (Fin 8) ℂ) : iterPDeriv [] F = F := rfl

@[simp] theorem iterPDeriv_cons (i : Fin 8) (l : List (Fin 8)) (F : MvPowerSeries (Fin 8) ℂ) :
    iterPDeriv (i :: l) F = MvPowerSeries.pderiv i (iterPDeriv l F) := rfl

/-- The face `f` of a global formal chart. -/
def faceChart (x : Fin 16 → MvPowerSeries (Fin 11) ℂ) (f : Fin 8) :
    Fin 8 → MvPowerSeries (Fin 11) ℂ :=
  fun i ↦ x (MaskCharts.faceMask f i)

/-- Ambient derivative jets of face `f`, evaluated along the chart. -/
def jetAlong (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (x : Fin 16 → MvPowerSeries (Fin 11) ℂ)
    (f : Fin 8) (l : List (Fin 8)) : MvPowerSeries (Fin 11) ℂ :=
  subst (faceChart x f) (iterPDeriv l (M f))

variable (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (x : Fin 16 → MvPowerSeries (Fin 11) ℂ)

/-- First-order chain rule along a centered chart, for jets of every order. -/
theorem first_pderiv_jetAlong_eq (hx : ∀ v, constantCoeff (x v) = 0) (f : Fin 8)
    (l : List (Fin 8)) (a : Fin 11) :
    MvPowerSeries.pderiv a (jetAlong M x f l) =
      ∑ i, MvPowerSeries.pderiv a (faceChart x f i) * jetAlong M x f (i :: l) := by
  simp only [jetAlong, iterPDeriv_cons]
  rw [FormalBKPCharts.substitution_chain_rule (faceChart x f) (fun i ↦ hx _)]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The explicit lower-order part of the third chain rule: jets of length at
most two, with coefficients polynomial in the first three derivatives of `x`. -/
def lowerThird (f : Fin 8) (a b c : Fin 11) : MvPowerSeries (Fin 11) ℂ :=
  let D := fun e : Fin 11 ↦ MvPowerSeries.pderiv (R := ℂ) e
  let y := faceChart x f
  ∑ k, (D a (D b (D c (y k))) * jetAlong M x f [k] +
    ∑ i, D b (D c (y k)) * D a (y i) * jetAlong M x f [i, k] +
    ∑ j, (D a (D c (y k)) * D b (y j) + D c (y k) * D a (D b (y j))) * jetAlong M x f [j, k])

/-- The third-order formal chain rule for `G_f = M_f ∘ x_f`. -/
theorem third_pderiv_comp_eq (hx : ∀ v, constantCoeff (x v) = 0) (f : Fin 8) (a b c : Fin 11) :
    MvPowerSeries.pderiv a (MvPowerSeries.pderiv b (MvPowerSeries.pderiv c
      (subst (faceChart x f) (M f)))) =
      ∑ k, ∑ j, ∑ i, MvPowerSeries.pderiv a (faceChart x f i) *
        MvPowerSeries.pderiv b (faceChart x f j) * MvPowerSeries.pderiv c (faceChart x f k) *
          jetAlong M x f [i, j, k] + lowerThird M x f a b c := by
  have h1 := first_pderiv_jetAlong_eq M x hx f
  have hG : subst (faceChart x f) (M f) = jetAlong M x f [] := rfl
  rw [hG, h1, map_sum, map_sum, lowerThird, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Derivation.leibniz, smul_eq_mul, map_add, h1, map_sum, Finset.mul_sum,
    Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_comm, mul_left_comm]
  abel

/-! ### The cubic Taylor term along the chart is an ambient cycle -/

/-- Indicator that local slot `i` of face `f` is the global vertex `u`. -/
def slotIndicator (f i : Fin 8) (u : Fin 16) : ℂ :=
  if MaskCharts.faceMask f i = u then 1 else 0

/-- The coefficient of `X_u X_v X_w` after renaming a cubic form into face `f`. -/
def cubicCoeff (f : Fin 8) (a : Fin 8 → Fin 8 → Fin 8 → ℂ) (u v w : Fin 16) : ℂ :=
  ∑ k, slotIndicator f k w * ∑ j, slotIndicator f j v * ∑ i, slotIndicator f i u * a k j i

/-- A face series written in the sixteen ambient variables. -/
def ambientEmbed (f : Fin 8) (R : MvPowerSeries (Fin 8) ℂ) : MvPowerSeries (Fin 16) ℂ :=
  subst (fun i ↦ (X (MaskCharts.faceMask f i) : MvPowerSeries (Fin 16) ℂ)) R

/-- Vanishing of the signed ambient sum of the face series. -/
def AmbientVanishes (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) : Prop :=
  ∑ f, MaskCharts.faceSign (K := ℂ) f • ambientEmbed f (M f) = 0

private theorem pderiv_ambientEmbed (f : Fin 8) (R : MvPowerSeries (Fin 8) ℂ) (w : Fin 16) :
    MvPowerSeries.pderiv w (ambientEmbed f R) =
      ∑ k, slotIndicator f k w • ambientEmbed f (MvPowerSeries.pderiv k R) := by
  rw [ambientEmbed, FormalBKPCharts.substitution_chain_rule
    (fun i ↦ (X (MaskCharts.faceMask f i) : MvPowerSeries (Fin 16) ℂ))
    (fun i ↦ constantCoeff_X _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPowerSeries.pderiv_X, slotIndicator, Pi.single_apply]
  split_ifs <;> simp [ambientEmbed]

private theorem pderiv3_ambientEmbed (f : Fin 8) (R : MvPowerSeries (Fin 8) ℂ)
    (u v w : Fin 16) :
    MvPowerSeries.pderiv u (MvPowerSeries.pderiv v (MvPowerSeries.pderiv w
      (ambientEmbed f R))) =
      ∑ k, slotIndicator f k w • ∑ j, slotIndicator f j v • ∑ i, slotIndicator f i u •
        ambientEmbed f (iterPDeriv [i, j, k] R) := by
  simp only [pderiv_ambientEmbed, map_sum, Derivation.map_smul, iterPDeriv_cons,
    iterPDeriv_nil]

private theorem subst_ambientEmbed (hx : ∀ v, constantCoeff (x v) = 0) (f : Fin 8)
    (R : MvPowerSeries (Fin 8) ℂ) :
    subst x (ambientEmbed f R) = subst (faceChart x f) R := by
  have hs : HasSubst x := hasSubst_of_constantCoeff_zero hx
  rw [ambientEmbed, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _) hs]
  congr 1
  funext i
  rw [subst_X hs]
  rfl

/-- Third derivatives of the ambient identity, evaluated along the chart. -/
theorem jet_relation (hM : AmbientVanishes M) (hx : ∀ v, constantCoeff (x v) = 0)
    (γ : Fin 11 →₀ ℕ) (u v w : Fin 16) :
    ∑ f, MaskCharts.faceSign (K := ℂ) f *
      cubicCoeff f (fun k j i ↦ coeff γ (jetAlong M x f [i, j, k])) u v w = 0 := by
  have hs : HasSubst x := hasSubst_of_constantCoeff_zero hx
  have h := congrArg (fun S ↦ coeff γ (substAlgHom hs (MvPowerSeries.pderiv u
    (MvPowerSeries.pderiv v (MvPowerSeries.pderiv w S))))) hM
  simp only [map_sum, map_smul, Derivation.map_smul, pderiv3_ambientEmbed, map_zero,
    smul_eq_mul, substAlgHom_apply, subst_ambientEmbed x hx] at h
  exact h

private theorem sum_swap33 {R : Type*} [AddCommMonoid R]
    (g : Fin 8 → Fin 8 → Fin 8 → Fin 16 → Fin 16 → Fin 16 → R) :
    ∑ w, ∑ v, ∑ u, ∑ k, ∑ j, ∑ i, g k j i w v u =
      ∑ k, ∑ j, ∑ i, ∑ w, ∑ v, ∑ u, g k j i w v u := by
  calc _ = ∑ s : Fin 16 × Fin 16 × Fin 16, ∑ t : Fin 8 × Fin 8 × Fin 8,
        g t.1 t.2.1 t.2.2 s.1 s.2.1 s.2.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ t : Fin 8 × Fin 8 × Fin 8, ∑ s : Fin 16 × Fin 16 × Fin 16,
        g t.1 t.2.1 t.2.2 s.1 s.2.1 s.2.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

private theorem sum_swap13 {R : Type*} [AddCommMonoid R]
    (g : Fin 8 → Fin 16 → Fin 16 → Fin 16 → R) :
    ∑ f, ∑ w, ∑ v, ∑ u, g f w v u = ∑ w, ∑ v, ∑ u, ∑ f, g f w v u := by
  calc _ = ∑ f, ∑ s : Fin 16 × Fin 16 × Fin 16, g f s.1 s.2.1 s.2.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ s : Fin 16 × Fin 16 × Fin 16, ∑ f, g f s.1 s.2.1 s.2.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The cubic form `∑ a_{kji} hᵢ hⱼ hₖ` in eight variables. -/
def cubicForm (a : Fin 8 → Fin 8 → Fin 8 → ℂ) : MvPolynomial (Fin 8) ℂ :=
  ∑ k, ∑ j, ∑ i, MvPolynomial.C (a k j i) *
    (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)

theorem cubicForm_isHomogeneous (a : Fin 8 → Fin 8 → Fin 8 → ℂ) :
    (cubicForm a).IsHomogeneous 3 := by
  apply MvPolynomial.IsHomogeneous.sum; intro k _
  apply MvPolynomial.IsHomogeneous.sum; intro j _
  apply MvPolynomial.IsHomogeneous.sum; intro i _
  exact ((((MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_X ℂ j)).mul
    (MvPolynomial.isHomogeneous_X ℂ k)).C_mul _ :)

private theorem C_ite (p : Prop) [Decidable p] (r : ℂ) {σ : Type*} :
    (MvPolynomial.C (if p then r else 0) : MvPolynomial σ ℂ) =
      if p then MvPolynomial.C r else 0 := by
  split_ifs <;> simp

private theorem rename_cubicForm (f : Fin 8) (a : Fin 8 → Fin 8 → Fin 8 → ℂ) :
    MvPolynomial.rename (MaskCharts.faceMask f) (cubicForm a) =
      ∑ w, ∑ v, ∑ u, MvPolynomial.C (cubicCoeff f a u v w) *
          (MvPolynomial.X u * MvPolynomial.X v * MvPolynomial.X w) := by
  have hT (u v w : Fin 16) : cubicCoeff f a u v w = ∑ k, ∑ j, ∑ i,
        slotIndicator f i u * (slotIndicator f j v * (slotIndicator f k w * a k j i)) := by
    simp only [cubicCoeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [hT, map_sum, Finset.sum_mul]
  rw [sum_swap33]
  simp only [cubicForm, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [slotIndicator, ite_mul, one_mul, zero_mul, C_ite, map_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The cubic Taylor polynomial `(1/6) ∑ ∂ᵢ∂ⱼ∂ₖ M_f(x_f) hᵢ hⱼ hₖ` at coefficient `γ`. -/
def thirdJetPoly (f : Fin 8) (γ : Fin 11 →₀ ℕ) : MvPolynomial (Fin 8) ℂ :=
  MvPolynomial.C (1 / 6 : ℂ) * cubicForm (fun k j i ↦ coeff γ (jetAlong M x f [i, j, k]))

/-- The cubic Taylor polynomials as a tuple of homogeneous face inputs. -/
def thirdJet (γ : Fin 11 →₀ ℕ) : AmbientBlocks.FaceInputs (K := ℂ) 3 :=
  fun f ↦ ⟨thirdJetPoly M x f γ, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    ((cubicForm_isHomogeneous _).C_mul _)⟩

/-- Every coefficient of the cubic Taylor term along the chart lies in the
cubic ambient kernel. -/
theorem thirdJet_mem_ambientKernel_coeff (hM : AmbientVanishes M)
    (hx : ∀ v, constantCoeff (x v) = 0) (γ : Fin 11 →₀ ℕ) :
    thirdJet M x γ ∈ AmbientBlocks.ambientKernel (K := ℂ) 3 := by
  rw [AmbientBlocks.mem_ambientKernel_iff]
  have key (f : Fin 8) : MaskCharts.faceSign (K := ℂ) f •
      MvPolynomial.rename (MaskCharts.faceMask f) (thirdJet M x γ f).val =
      ∑ w, ∑ v, ∑ u, MvPolynomial.C (1 / 6 : ℂ) * MvPolynomial.C
        (MaskCharts.faceSign (K := ℂ) f *
          cubicCoeff f (fun k j i ↦ coeff γ (jetAlong M x f [i, j, k])) u v w) *
        (MvPolynomial.X u * MvPolynomial.X v * MvPolynomial.X w) := by
    simp only [thirdJet, thirdJetPoly, map_mul, MvPolynomial.rename_C, rename_cubicForm,
      MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl fun f _ ↦ key f, sum_swap13]
  refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun v _ ↦
    Finset.sum_eq_zero fun u _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, jet_relation M x hM hx γ u v w,
    map_zero, mul_zero, zero_mul]

end Formal

end

end IntegrableSystems.Variational.VBKP.Analytic
