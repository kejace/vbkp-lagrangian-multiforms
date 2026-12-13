module

public import IntegrableSystems.Variational.VBKP.Analytic.CubicMapInjectivity
public import IntegrableSystems.Variational.VBKP.Analytic.PolydiscSeries
public import IntegrableSystems.Variational.VBKP.Analytic.RadialLinearODE

/-!
# Finite jet algebra for holomorphic Conjecture H

The finite cubic jet of an ambient cycle takes its values in the committed
368-dimensional cubic kernel.  This module records the coefficient algebra
used to express that jet in a fixed basis.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.Analytic

namespace HolomorphicConjectureHCore

open MvPowerSeries ConjH
open scoped BigOperators Topology Matrix

/-- Commutativity of formal coordinate partial derivatives. -/
theorem formal_pderiv_comm {σ : Type*} [DecidableEq σ]
    (i j : σ) (F : MvPowerSeries σ ℂ) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  ext α
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp only [h, Ne.symm h, ite_false]
    rw [show α + Finsupp.single i 1 + Finsupp.single j 1 =
      α + Finsupp.single j 1 + Finsupp.single i 1 by abel]
    ring_nf

/-- Geometric shell bounds and polydisc convergence express the same growth condition. -/
theorem isConvergentSeries_iff_hasGeomDegBound {d : ℕ}
    (F : MvPowerSeries (Fin d) ℂ) :
    IsConvergentSeries F ↔ RadialODE.HasGeomDegBound F := by
  constructor
  · rintro ⟨R, hR, hs⟩
    exact RadialODE.hasGeomDegBound_of_summable_polydisc F hR hs
  · intro h
    exact h.summable_polydisc

/-- Centered substitution preserves convergence on a sufficiently small polydisc. -/
theorem IsConvergentSeries.subst {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] {F : MvPowerSeries σ ℂ}
    {P : σ → MvPowerSeries τ ℂ} (hF : IsConvergentSeries F)
    (hP : ∀ i, IsConvergentSeries (P i)) (h0 : ∀ i, coeff 0 (P i) = 0) :
    IsConvergentSeries (MvPowerSeries.subst P F) := by
  obtain ⟨R, hR⟩ := hF
  obtain ⟨ρ, hρ, hPρ⟩ := exists_small_radius h0 hP hR.1
  exact ⟨ρ, (subst_core h0 hR hρ (fun i ↦ (hPρ i).1)
    (fun i ↦ (hPρ i).2)).1⟩

/-- A cubic polynomial with ordered tensor coefficients, over any commutative ring. -/
def cubicTensorPoly {n : ℕ} {R : Type*} [CommRing R] (T : Fin n → Fin n → Fin n → R) :
    MvPolynomial (Fin n) R :=
  ∑ k, ∑ j, ∑ i, MvPolynomial.C (T k j i) *
    (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)

/-- The third derivative at the origin is the sum over the six orders of the indices.
The formula also applies when some of the indices coincide. -/
theorem cubicTensorPoly_third_derivative {n : ℕ} {R : Type*} [CommRing R]
    (T : Fin n → Fin n → Fin n → R) (a b c : Fin n) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv a (MvPolynomial.pderiv b
      (MvPolynomial.pderiv c (cubicTensorPoly T)))) =
      T a b c + T a c b + T b a c + T b c a + T c a b + T c b a := by
  classical
  simp [cubicTensorPoly, Pi.single_apply, Finset.sum_add_distrib, mul_add]
  ring

/-- The normalized cubic jet, with formal series as polynomial coefficients. -/
def jetCubic (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → MvPowerSeries (Fin 11) ℂ) (f : Fin 8) :
    MvPolynomial (Fin 8) (MvPowerSeries (Fin 11) ℂ) :=
  MvPolynomial.C (MvPowerSeries.C (1 / 6 : ℂ)) *
    cubicTensorPoly (fun k j i ↦ jetAlong M x f [i, j, k])

/-- Coordinates of the formal cubic jet in the fixed ambient-kernel basis. -/
def thirdJetCoordinates (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → MvPowerSeries (Fin 11) ℂ) (hM : AmbientVanishes M)
    (hx : ∀ v, constantCoeff (x v) = 0) (k : Fin 368) :
    MvPowerSeries (Fin 11) ℂ := fun γ ↦
  b3Basis.equivFun ⟨thirdJet M x γ, thirdJet_mem_ambientKernel_coeff M x hM hx γ⟩ k

/-- The basis coordinates reconstruct every scalar coefficient of the cubic jet. -/
theorem thirdJetCoordinates_reconstruct (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → MvPowerSeries (Fin 11) ℂ) (hM : AmbientVanishes M)
    (hx : ∀ v, constantCoeff (x v) = 0) (γ : Fin 11 →₀ ℕ) :
    ∑ k, coeff γ (thirdJetCoordinates M x hM hx k) • b3Basis k =
      ⟨thirdJet M x γ, thirdJet_mem_ambientKernel_coeff M x hM hx γ⟩ :=
  b3Basis.sum_equivFun _

/-- Polynomial coefficient extraction commutes with extraction of a series coefficient
in a tensor polynomial. -/
theorem coeff_cubicTensorPoly (T : Fin 8 → Fin 8 → Fin 8 → MvPowerSeries (Fin 11) ℂ)
    (α : Fin 8 →₀ ℕ) (γ : Fin 11 →₀ ℕ) :
    coeff γ ((cubicTensorPoly T).coeff α) =
      (cubicTensorPoly (fun k j i ↦ coeff γ (T k j i))).coeff α := by
  classical
  simp only [cubicTensorPoly, MvPolynomial.coeff_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

/-- Every coefficient of the formal cubic polynomial is the corresponding scalar
third-jet polynomial. -/
theorem coeff_jetCubic (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → MvPowerSeries (Fin 11) ℂ) (f : Fin 8)
    (α : Fin 8 →₀ ℕ) (γ : Fin 11 →₀ ℕ) :
    coeff γ ((jetCubic M x f).coeff α) = (thirdJet M x γ f).val.coeff α := by
  rw [jetCubic, MvPolynomial.coeff_C_mul, coeff_C_mul, coeff_cubicTensorPoly]
  simp only [thirdJet, thirdJetPoly, MvPolynomial.coeff_C_mul]
  rfl

/-- The formal cubic jet is a linear combination of the fixed scalar cubic basis. -/
theorem jetCubic_eq_basis (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → MvPowerSeries (Fin 11) ℂ) (hM : AmbientVanishes M)
    (hx : ∀ v, constantCoeff (x v) = 0) (f : Fin 8) :
    jetCubic M x f = ∑ k, MvPolynomial.C (thirdJetCoordinates M x hM hx k) *
      MvPolynomial.map MvPowerSeries.C (facePolys (b3Basis k) f) := by
  apply MvPolynomial.ext
  intro α
  apply MvPowerSeries.ext
  intro γ
  rw [coeff_jetCubic]
  have h := congrArg (fun p : AmbientBlocks.ambientKernel (K := ℂ) 3 ↦
    (p.val f).val.coeff α) (thirdJetCoordinates_reconstruct M x hM hx γ)
  simp only [facePolys, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_map, map_sum, coeff_mul_C]
  simpa using h.symm

/-- The third polynomial derivative recovers the ordered ambient jet. -/
theorem jetCubic_third_derivative (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → MvPowerSeries (Fin 11) ℂ) (f i j k : Fin 8) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j
      (MvPolynomial.pderiv k (jetCubic M x f)))) = jetAlong M x f [i, j, k] := by
  have h6 : (MvPowerSeries.C (1 / 6 : ℂ) : MvPowerSeries (Fin 11) ℂ) * 6 = 1 := by
    rw [← map_ofNat MvPowerSeries.C 6, ← map_mul]
    norm_num
  simp only [jetCubic, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C,
    cubicTensorPoly_third_derivative]
  simp only [jetAlong, iterPDeriv_cons, iterPDeriv_nil, formal_pderiv_comm]
  linear_combination (subst (faceChart x f)
    (pderiv i (pderiv j (pderiv k (M f))))) * h6

/-- Scalar third-derivative coordinates of the committed cubic basis. -/
def basisThird (f i j k : Fin 8) (s : Fin 368) : ℂ :=
  MvPolynomial.eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j
    (MvPolynomial.pderiv k (facePolys (b3Basis s) f))))

/-- Every third ambient derivative is a fixed linear combination of the cubic
kernel coordinates. -/
theorem jetAlong_three_eq_coordinates (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → MvPowerSeries (Fin 11) ℂ) (hM : AmbientVanishes M)
    (hx : ∀ v, constantCoeff (x v) = 0) (f i j k : Fin 8) :
    jetAlong M x f [i, j, k] = ∑ s, thirdJetCoordinates M x hM hx s *
      MvPowerSeries.C (basisThird f i j k s) := by
  rw [← jetCubic_third_derivative, jetCubic_eq_basis M x hM hx f]
  simp only [map_sum, MvPolynomial.pderiv_C_mul, map_mul,
    MvPolynomial.pderiv_map, basisThird, MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_map]

/-- Entrywise Taylor series of a finite matrix-valued analytic germ. -/
def matrixTaylor {d : ℕ} {ι κ : Type*}
    (A : (Fin d → ℂ) → Matrix ι κ ℂ) : Matrix ι κ (MvPowerSeries (Fin d) ℂ) :=
  fun i j ↦ taylorMvSeries (fun z ↦ A z i j) 0

/-- Taking entrywise Taylor series respects finite matrix multiplication. -/
theorem matrixTaylor_mul {d : ℕ} {ι κ ν : Type*} [Fintype κ]
    (A : (Fin d → ℂ) → Matrix ι κ ℂ) (B : (Fin d → ℂ) → Matrix κ ν ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) 0) :
    matrixTaylor (fun z ↦ A z * B z) = matrixTaylor A * matrixTaylor B := by
  classical
  funext i j
  change taylorMvSeries (fun z ↦ ∑ k, A z i k * B z k j) 0 =
    ∑ k, taylorMvSeries (fun z ↦ A z i k) 0 * taylorMvSeries (fun z ↦ B z k j) 0
  have hs := taylorMvSeries_sum Finset.univ
    (f := fun k z ↦ A z i k * B z k j) (fun k _ ↦ (hA i k).mul (hB k j))
  have he : (∑ k, fun z ↦ A z i k * B z k j) = fun z ↦ ∑ k, A z i k * B z k j := by
    funext z
    exact Finset.sum_apply _ _ _
  rw [he] at hs
  exact hs.trans (Finset.sum_congr rfl fun k _ ↦ taylorMvSeries_mul (hA i k) (hB k j))

/-- Taylor series turn a germ of left inverse matrices into a literal formal left inverse. -/
theorem matrixTaylor_leftInverse {d : ℕ} {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (A : (Fin d → ℂ) → Matrix ι κ ℂ) (B : (Fin d → ℂ) → Matrix κ ι ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun z ↦ B z i j) 0)
    (h : (fun z ↦ A z * B z) =ᶠ[𝓝 0] fun _ ↦ 1) :
    matrixTaylor A * matrixTaylor B = 1 := by
  rw [← matrixTaylor_mul A B hA hB]
  funext i j
  change taylorMvSeries (fun z ↦ (A z * B z) i j) 0 = (1 : Matrix ι ι _) i j
  have he := taylorMvSeries_congr (h.mono fun z hz ↦ congrFun (congrFun hz i) j)
  rw [he, taylorMvSeries_const]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- A convergent matrix with injective constant column map has a convergent formal
left inverse.  The row index can be any finite type. -/
theorem exists_convergent_matrix_left_inverse {d N : ℕ} {κ : Type*} [Fintype κ]
    (R : Matrix κ (Fin N) (MvPowerSeries (Fin d) ℂ))
    (hR : ∀ r k, IsConvergentSeries (R r k))
    (hinj : Function.Injective (Matrix.mulVec (fun r k ↦ constantCoeff (R r k)))) :
    ∃ L : Matrix (Fin N) κ (MvPowerSeries (Fin d) ℂ),
      (∀ k r, IsConvergentSeries (L k r)) ∧ L * R = 1 := by
  classical
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let Ra : (Fin d → ℂ) → Matrix κ (Fin N) ℂ :=
    fun z r k ↦ evalPolydisc (R r k) 0 z
  have hRa : ∀ r k, AnalyticAt ℂ (fun z ↦ Ra z r k) 0 := fun r k ↦
    evalPolydisc_analyticAt (hR r k).choose_spec 0
  let Rf : (Fin d → ℂ) → Matrix (Fin (Fintype.card κ)) (Fin N) ℂ :=
    fun z r k ↦ Ra z (e r) k
  have hRf : ∀ r k, AnalyticAt ℂ (fun z ↦ Rf z r k) 0 := fun r k ↦ hRa (e r) k
  have hinjf : Function.Injective (Matrix.mulVec (Rf 0)) := by
    intro u v huv
    apply hinj
    funext r
    have h := congrFun huv (e.symm r)
    simpa [Rf, Ra, Matrix.mulVec, dotProduct, evalPolydisc_self,
      coeff_zero_eq_constantCoeff_apply] using h
  obtain ⟨Lf, hLf, hLR⟩ := RadialODE.exists_analytic_matrix_left_inverse Rf hRf hinjf
  let La : (Fin d → ℂ) → Matrix (Fin N) κ ℂ := fun z k r ↦ Lf z k (e.symm r)
  have hLa : ∀ k r, AnalyticAt ℂ (fun z ↦ La z k r) 0 := fun k r ↦ hLf k (e.symm r)
  have hLaRa : (fun z ↦ La z * Ra z) =ᶠ[𝓝 0] fun _ ↦ 1 := by
    filter_upwards [hLR] with z hz
    rw [← hz]
    funext k l
    change (∑ r, Lf z k (e.symm r) * Ra z r l) = ∑ r, Lf z k r * Ra z (e r) l
    simpa using e.symm.sum_comp (fun r ↦ Lf z k r * Ra z (e r) l)
  refine ⟨matrixTaylor La, fun k r ↦ isConvergentSeries_taylorMvSeries (hLa k r), ?_⟩
  have hRseries : matrixTaylor Ra = R := by
    funext r k
    exact taylorMvSeries_evalPolydisc (hR r k).choose_spec 0
  simpa only [hRseries] using matrixTaylor_leftInverse La Ra hLa hRa hLaRa

/-- Polynomial substitutions preserve convergence of each formal-series coefficient. -/
theorem convergent_coeff_eval₂ {d : ℕ} {σ τ : Type*} [DecidableEq τ]
    (Q : σ → MvPolynomial τ (MvPowerSeries (Fin d) ℂ))
    (hQ : ∀ i α, IsConvergentSeries ((Q i).coeff α))
    (p : MvPolynomial σ ℂ) (α : τ →₀ ℕ) :
    IsConvergentSeries ((MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp MvPowerSeries.C) Q p).coeff α) := by
  classical
  induction p using MvPolynomial.induction_on generalizing α with
  | C c =>
    simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.coeff_C]
    split_ifs
    · exact IsConvergentSeries.C c
    · exact IsConvergentSeries.zero
  | add p q hp hq =>
    simpa only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using (hp α).add (hq α)
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.coeff_mul]
    exact IsConvergentSeries.sum _ fun β _ ↦ (hp β.1).mul (hQ i β.2)

/-- Linear coordinate polynomials over a formal coefficient ring. -/
def formalLinearCoordinates {r s : ℕ} {R : Type*} [CommRing R]
    (J : Fin r → Fin s → R) (i : Fin s) : MvPolynomial (Fin r) R :=
  ∑ a, MvPolynomial.C (J a i) * MvPolynomial.X a

/-- The cubic restriction matrix over formal series, defined by polynomial substitution. -/
def formalCubicRestriction (J : Fin 11 → Fin 16 → MvPowerSeries (Fin 11) ℂ) :
    Matrix (Fin 8 × Deg3Idx 11) (Fin 368) (MvPowerSeries (Fin 11) ℂ) :=
  fun r k ↦ (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPowerSeries.C)
    (fun i ↦ formalLinearCoordinates (fun a j ↦ J a (MaskCharts.faceMask r.1 j)) i)
    (facePolys (b3Basis k) r.1)).coeff r.2.val

/-- Polynomial formation of the cubic matrix preserves convergence of its coefficients. -/
theorem formalCubicRestriction_convergent
    (J : Fin 11 → Fin 16 → MvPowerSeries (Fin 11) ℂ)
    (hJ : ∀ a v, IsConvergentSeries (J a v)) (r : Fin 8 × Deg3Idx 11) (k : Fin 368) :
    IsConvergentSeries (formalCubicRestriction J r k) := by
  apply convergent_coeff_eval₂
  intro i α
  simp only [formalLinearCoordinates, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X]
  apply IsConvergentSeries.sum
  intro a _
  split_ifs
  · simpa using hJ a (MaskCharts.faceMask r.1 i)
  · simp only [mul_zero]
    exact IsConvergentSeries.zero

/-- Constant terms of the formal cubic restriction are the cubic restriction of
the constant tangent matrix. -/
theorem formalCubicRestriction_constant
    (J : Fin 11 → Fin 16 → MvPowerSeries (Fin 11) ℂ)
    (r : Fin 8 × Deg3Idx 11) (k : Fin 368) :
    constantCoeff (formalCubicRestriction J r k) =
      cubicRestrictionMatrix (fun a v ↦ constantCoeff (J a v)) r k := by
  let q := fun i ↦ formalLinearCoordinates (fun a j ↦ J a (MaskCharts.faceMask r.1 j)) i
  have hc : (MvPolynomial.map (constantCoeff : MvPowerSeries (Fin 11) ℂ →+* ℂ)).comp
      (MvPolynomial.C.comp MvPowerSeries.C) =
        (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 11) ℂ) := by
    ext c
    simp
  have hq (i : Fin 8) :
      MvPolynomial.map (constantCoeff : MvPowerSeries (Fin 11) ℂ →+* ℂ) (q i) =
        NormalPowers.linearCoordinates
          (fun a j ↦ constantCoeff (J a (MaskCharts.faceMask r.1 j))) i := by
    simp [q, formalLinearCoordinates, NormalPowers.linearCoordinates]
  have h := MvPolynomial.map_eval₂Hom (MvPolynomial.C.comp MvPowerSeries.C) q
    (MvPolynomial.map (constantCoeff : MvPowerSeries (Fin 11) ℂ →+* ℂ))
    (facePolys (b3Basis k) r.1)
  rw [hc] at h
  simp only [hq] at h
  have he := congrArg (fun p : MvPolynomial (Fin 11) ℂ ↦ p.coeff r.2.val) h
  change constantCoeff ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPowerSeries.C) q
    (facePolys (b3Basis k) r.1)).coeff r.2.val) =
      (MvPolynomial.aeval (NormalPowers.linearCoordinates
        (fun a i ↦ constantCoeff (J a (MaskCharts.faceMask r.1 i))))
        (facePolys (b3Basis k) r.1)).coeff r.2.val
  simpa only [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.algebraMap_eq,
    MvPolynomial.coeff_map] using he

/-- The coefficient ring for the eleven star parameters. -/
abbrev StarSeries := MvPowerSeries (Fin 11) ℂ

/-- The 584 ambient derivative jets of order at most two. -/
abbrev Jet2Idx := Fin 8 × (Unit ⊕ (Fin 8 ⊕ (Fin 8 × Fin 8)))

/-- Index of the zeroth ambient jet. -/
def jet0Index (f : Fin 8) : Jet2Idx := (f, Sum.inl ())
/-- Index of a first ambient jet. -/
def jet1Index (f i : Fin 8) : Jet2Idx := (f, Sum.inr (Sum.inl i))
/-- Index of a second ambient jet. -/
def jet2Index (f i j : Fin 8) : Jet2Idx := (f, Sum.inr (Sum.inr (i, j)))

/-- All ambient jets through second order, in one finite vector. -/
def jet2Vector (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → StarSeries) (q : Jet2Idx) : StarSeries :=
  match q.2 with
  | Sum.inl _ => jetAlong M x q.1 []
  | Sum.inr (Sum.inl i) => jetAlong M x q.1 [i]
  | Sum.inr (Sum.inr (i, j)) => jetAlong M x q.1 [i, j]

/-- A finite linear expression with convergent series coefficients. -/
def ConvergentLinear {κ : Type*} [DecidableEq κ]
    (T : (κ → StarSeries) →ₗ[StarSeries] StarSeries) : Prop :=
  ∀ i, IsConvergentSeries (T (Pi.single i 1))

theorem ConvergentLinear.proj {κ : Type*} [DecidableEq κ] (i : κ) :
    ConvergentLinear (LinearMap.proj i : (κ → StarSeries) →ₗ[StarSeries] StarSeries) := by
  intro j
  simp only [LinearMap.proj_apply, Pi.single_apply]
  split_ifs
  · exact IsConvergentSeries.one
  · exact IsConvergentSeries.zero

theorem ConvergentLinear.add {κ : Type*} [DecidableEq κ]
    {T U : (κ → StarSeries) →ₗ[StarSeries] StarSeries}
    (hT : ConvergentLinear T) (hU : ConvergentLinear U) : ConvergentLinear (T + U) :=
  fun i ↦ (hT i).add (hU i)

theorem ConvergentLinear.smul {κ : Type*} [DecidableEq κ]
    {T : (κ → StarSeries) →ₗ[StarSeries] StarSeries} {c : StarSeries}
    (hc : IsConvergentSeries c) (hT : ConvergentLinear T) : ConvergentLinear (c • T) :=
  fun i ↦ hc.mul (hT i)

theorem ConvergentLinear.sum {κ ι : Type*} [DecidableEq κ]
    (s : Finset ι) (T : ι → (κ → StarSeries) →ₗ[StarSeries] StarSeries)
    (hT : ∀ i ∈ s, ConvergentLinear (T i)) : ConvergentLinear (∑ i ∈ s, T i) := by
  intro j
  simpa only [LinearMap.sum_apply] using IsConvergentSeries.sum s (fun i hi ↦ hT i hi j)

/-- A finite linear expression is the sum of its coordinate coefficients. -/
theorem linear_apply_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : (κ → StarSeries) →ₗ[StarSeries] StarSeries) (v : κ → StarSeries) :
    T v = ∑ i, T (Pi.single i 1) * v i := by
  have hv : v = ∑ i, v i • Pi.single i (1 : StarSeries) := by
    funext j
    simp [Pi.single_apply]
  calc
    T v = T (∑ i, v i • Pi.single i (1 : StarSeries)) := congrArg T hv
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]

/-- The radial theorem applies to a finite system indexed by an arbitrary finite type. -/
theorem convergent_of_finite_linear_system {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Fin 11 → κ → (κ → StarSeries) →ₗ[StarSeries] StarSeries)
    (b : Fin 11 → κ → StarSeries) (Y : κ → StarSeries)
    (hA : ∀ a k, ConvergentLinear (A a k))
    (hb : ∀ a k, IsConvergentSeries (b a k))
    (hODE : ∀ a k, pderiv a (Y k) = A a k Y + b a k) :
    ∀ k, IsConvergentSeries (Y k) := by
  classical
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hODE' (a : Fin 11) (k : Fin (Fintype.card κ)) :
      pderiv a (Y (e k)) =
        (∑ l, A a (e k) (Pi.single (e l) 1) * Y (e l)) + b a (e k) := by
    rw [hODE, linear_apply_eq_sum]
    congr 1
    exact (e.sum_comp (fun l ↦ A a (e k) (Pi.single l 1) * Y l)).symm
  have h := RadialODE.firstOrder_linear_ode_geom_bound
    (fun a k l ↦ A a (e k) (Pi.single (e l) 1))
    (fun a k ↦ b a (e k)) (fun k ↦ Y (e k))
    (fun a k l ↦ (isConvergentSeries_iff_hasGeomDegBound _).mp (hA a (e k) (e l)))
    (fun a k ↦ (isConvergentSeries_iff_hasGeomDegBound _).mp (hb a (e k))) hODE'
  intro k
  simpa only [e.apply_symm_apply] using
    (isConvergentSeries_iff_hasGeomDegBound _).mpr (h (e.symm k))

/-- The lower-order part of the third chain rule, as a linear expression in the
584 unknown jets. -/
def lowerThirdLinear (x : Fin 16 → StarSeries) (f : Fin 8) (a b c : Fin 11) :
    (Jet2Idx → StarSeries) →ₗ[StarSeries] StarSeries :=
  let D := fun e : Fin 11 ↦ pderiv (R := ℂ) e
  let y := faceChart x f
  ∑ k, (D a (D b (D c (y k))) • LinearMap.proj (jet1Index f k) +
    (∑ i, (D b (D c (y k)) * D a (y i)) • LinearMap.proj (jet2Index f i k)) +
    (∑ j, (D a (D c (y k)) * D b (y j) + D c (y k) * D a (D b (y j))) •
      LinearMap.proj (jet2Index f j k)))

/-- Evaluating the finite linear expression gives exactly the committed lower chain rule. -/
theorem lowerThirdLinear_apply (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → StarSeries) (f : Fin 8) (a b c : Fin 11) :
    lowerThirdLinear x f a b c (jet2Vector M x) = lowerThird M x f a b c := by
  simp [lowerThirdLinear, lowerThird, LinearMap.sum_apply, LinearMap.smul_apply,
    jet2Vector, jet1Index, jet2Index, smul_eq_mul]

/-- Every coefficient of the lower chain rule is convergent when the chart is convergent. -/
theorem lowerThirdLinear_convergent (x : Fin 16 → StarSeries)
    (hx : ∀ v, IsConvergentSeries (x v)) (f : Fin 8) (a b c : Fin 11) :
    ConvergentLinear (lowerThirdLinear x f a b c) := by
  dsimp only [lowerThirdLinear]
  apply ConvergentLinear.sum
  intro k _
  apply ConvergentLinear.add
  · apply ConvergentLinear.add
    · exact ConvergentLinear.smul (((hx _).pderiv c).pderiv b |>.pderiv a)
        (ConvergentLinear.proj _)
    · apply ConvergentLinear.sum
      intro i _
      exact ConvergentLinear.smul ((((hx _).pderiv c).pderiv b).mul ((hx _).pderiv a))
        (ConvergentLinear.proj _)
  · apply ConvergentLinear.sum
    intro j _
    exact ConvergentLinear.smul
      (((((hx _).pderiv c).pderiv a).mul ((hx _).pderiv b)).add
        (((hx _).pderiv c).mul (((hx _).pderiv b).pderiv a))) (ConvergentLinear.proj _)

private theorem sum_swap_triples {ι κ R : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (f : ι → ι → ι → κ → κ → κ → R) :
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c =
      ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c := by
  classical
  calc
    _ = ∑ t : ι × ι × ι, ∑ s : κ × κ × κ, f t.1 t.2.1 t.2.2 s.1 s.2.1 s.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ s : κ × κ × κ, ∑ t : ι × ι × ι, f t.1 t.2.1 t.2.2 s.1 s.2.1 s.2.2 :=
      Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- Linear substitution of a cubic tensor polynomial contracts the tensor with
the three copies of the slope matrix. -/
theorem eval_cubicTensorPoly {n m : ℕ} {R : Type*} [CommRing R]
    (J : Fin m → Fin n → R) (T : Fin n → Fin n → Fin n → R) :
    MvPolynomial.eval₂Hom MvPolynomial.C (formalLinearCoordinates J) (cubicTensorPoly T) =
      cubicTensorPoly (fun c b a ↦ ∑ k, ∑ j, ∑ i, J a i * J b j * J c k * T k j i) := by
  classical
  simp only [cubicTensorPoly, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', formalLinearCoordinates, Finset.mul_sum, Finset.sum_mul]
  rw [sum_swap_triples]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The closed linear part of the first-order jet system, once third derivatives
have been expressed affinely in the lower jets. -/
def jetLinearSystem (x : Fin 16 → StarSeries)
    (T : Fin 8 → Fin 8 → Fin 8 → Fin 8 →
      (Jet2Idx → StarSeries) →ₗ[StarSeries] StarSeries)
    (a : Fin 11) (q : Jet2Idx) : (Jet2Idx → StarSeries) →ₗ[StarSeries] StarSeries :=
  match q.2 with
  | Sum.inl _ => ∑ i, pderiv a (faceChart x q.1 i) • LinearMap.proj (jet1Index q.1 i)
  | Sum.inr (Sum.inl j) =>
    ∑ i, pderiv a (faceChart x q.1 i) • LinearMap.proj (jet2Index q.1 i j)
  | Sum.inr (Sum.inr (j, k)) => ∑ i, pderiv a (faceChart x q.1 i) • T q.1 i j k

/-- The forcing term of the first-order jet system. -/
def jetAffineSource (x : Fin 16 → StarSeries)
    (b : Fin 8 → Fin 8 → Fin 8 → Fin 8 → StarSeries) (a : Fin 11) (q : Jet2Idx) :
    StarSeries :=
  match q.2 with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (j, k)) => ∑ i, pderiv a (faceChart x q.1 i) * b q.1 i j k

/-- Affine recovery of all third jets closes the finite first-order system and
forces convergence of every ambient jet through second order. -/
theorem jet2Vector_convergent_of_affine_third
    (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (x : Fin 16 → StarSeries)
    (hx0 : ∀ v, constantCoeff (x v) = 0) (hx : ∀ v, IsConvergentSeries (x v))
    (T : Fin 8 → Fin 8 → Fin 8 → Fin 8 →
      (Jet2Idx → StarSeries) →ₗ[StarSeries] StarSeries)
    (b : Fin 8 → Fin 8 → Fin 8 → Fin 8 → StarSeries)
    (hT : ∀ f i j k, ConvergentLinear (T f i j k))
    (hb : ∀ f i j k, IsConvergentSeries (b f i j k))
    (he : ∀ f i j k, jetAlong M x f [i, j, k] = T f i j k (jet2Vector M x) + b f i j k) :
    ∀ q, IsConvergentSeries (jet2Vector M x q) := by
  have hA : ∀ a q, ConvergentLinear (jetLinearSystem x T a q) := by
    rintro a ⟨f, _ | j | ⟨j, k⟩⟩
    · dsimp only [jetLinearSystem]
      apply ConvergentLinear.sum
      intro i _
      exact ConvergentLinear.smul ((hx _).pderiv a) (ConvergentLinear.proj _)
    · dsimp only [jetLinearSystem]
      apply ConvergentLinear.sum
      intro i _
      exact ConvergentLinear.smul ((hx _).pderiv a) (ConvergentLinear.proj _)
    · dsimp only [jetLinearSystem]
      apply ConvergentLinear.sum
      intro i _
      exact ConvergentLinear.smul ((hx _).pderiv a) (hT f i j k)
  have hsource : ∀ a q, IsConvergentSeries (jetAffineSource x b a q) := by
    rintro a ⟨f, _ | j | ⟨j, k⟩⟩
    · exact IsConvergentSeries.zero
    · exact IsConvergentSeries.zero
    · apply IsConvergentSeries.sum
      intro i _
      exact ((hx _).pderiv a).mul (hb f i j k)
  apply convergent_of_finite_linear_system (jetLinearSystem x T) (jetAffineSource x b)
    (jet2Vector M x) hA hsource
  rintro a ⟨f, _ | j | ⟨j, k⟩⟩
  · simpa only [jet2Vector, jetLinearSystem, jetAffineSource, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, jet1Index, add_zero] using
      first_pderiv_jetAlong_eq M x hx0 f [] a
  · simpa only [jet2Vector, jetLinearSystem, jetAffineSource, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, jet2Index, add_zero] using
      first_pderiv_jetAlong_eq M x hx0 f [j] a
  · change pderiv a (jetAlong M x f [j, k]) =
      jetLinearSystem x T a (jet2Index f j k) (jet2Vector M x) +
        jetAffineSource x b a (jet2Index f j k)
    rw [first_pderiv_jetAlong_eq M x hx0 f [j, k] a]
    simp only [jetLinearSystem, jetAffineSource, jet2Index, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    simp_rw [he, mul_add]
    rw [Finset.sum_add_distrib]

/-- Coefficient weights of the normalized ordered cubic in star variables. -/
def thirdWeight (α : Fin 11 →₀ ℕ) (a b c : Fin 11) : ℂ :=
  (1 / 6 : ℂ) * ((MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c :
    MvPolynomial (Fin 11) ℂ).coeff α)

theorem coeff_normalized_cubicTensor (T : Fin 11 → Fin 11 → Fin 11 → StarSeries)
    (α : Fin 11 →₀ ℕ) :
    (MvPolynomial.C (MvPowerSeries.C (1 / 6 : ℂ)) * cubicTensorPoly T).coeff α =
      ∑ c, ∑ b, ∑ a, MvPowerSeries.C (thirdWeight α a b c) * T c b a := by
  simp only [MvPolynomial.coeff_C_mul, cubicTensorPoly, MvPolynomial.coeff_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  have hm := MvPolynomial.coeff_map (MvPowerSeries.C : ℂ →+* StarSeries)
    (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c) α
  simp only [map_mul, MvPolynomial.map_X] at hm
  rw [hm, thirdWeight, map_mul]
  ring

/-- The convergent part of the cubic restriction equation. -/
def thirdData (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (x : Fin 16 → StarSeries)
    (r : Fin 8 × Deg3Idx 11) : StarSeries :=
  ∑ c, ∑ b, ∑ a, MvPowerSeries.C (thirdWeight r.2.val a b c) *
    pderiv a (pderiv b (pderiv c (jetAlong M x r.1 [])))

/-- The lower-jet part of the cubic restriction equation. -/
def thirdLowerLinear (x : Fin 16 → StarSeries) (r : Fin 8 × Deg3Idx 11) :
    (Jet2Idx → StarSeries) →ₗ[StarSeries] StarSeries :=
  ∑ c, ∑ b, ∑ a, (MvPowerSeries.C (thirdWeight r.2.val a b c) : StarSeries) •
    lowerThirdLinear x r.1 a b c

theorem thirdData_convergent (M : Fin 8 → MvPowerSeries (Fin 8) ℂ)
    (x : Fin 16 → StarSeries) (hG : ∀ f, IsConvergentSeries (jetAlong M x f []))
    (r : Fin 8 × Deg3Idx 11) : IsConvergentSeries (thirdData M x r) := by
  apply IsConvergentSeries.sum
  intro c _
  apply IsConvergentSeries.sum
  intro b _
  apply IsConvergentSeries.sum
  intro a _
  exact (IsConvergentSeries.C _).mul ((((hG r.1).pderiv c).pderiv b).pderiv a)

theorem thirdLowerLinear_convergent (x : Fin 16 → StarSeries)
    (hx : ∀ v, IsConvergentSeries (x v)) (r : Fin 8 × Deg3Idx 11) :
    ConvergentLinear (thirdLowerLinear x r) := by
  dsimp only [thirdLowerLinear]
  apply ConvergentLinear.sum
  intro c _
  apply ConvergentLinear.sum
  intro b _
  apply ConvergentLinear.sum
  intro a _
  exact ConvergentLinear.smul (IsConvergentSeries.C _)
    (lowerThirdLinear_convergent x hx r.1 a b c)

theorem eval₂Hom_map_C (Q : Fin 8 → MvPolynomial (Fin 11) StarSeries)
    (p : MvPolynomial (Fin 8) ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C Q (MvPolynomial.map MvPowerSeries.C p) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPowerSeries.C) Q p := by
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

/-- The formal cubic restriction equation, with an explicit convergent datum and
an explicit linear expression in the lower jets. -/
theorem cubic_restriction_jet_equation
    (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (x : Fin 16 → StarSeries)
    (hM : AmbientVanishes M) (hx : ∀ v, constantCoeff (x v) = 0)
    (r : Fin 8 × Deg3Idx 11) :
    (formalCubicRestriction (fun a v ↦ pderiv a (x v)) *ᵥ thirdJetCoordinates M x hM hx) r =
      thirdData M x r - thirdLowerLinear x r (jet2Vector M x) := by
  let J := fun a i ↦ pderiv a (faceChart x r.1 i)
  let Q := formalLinearCoordinates J
  have hb : (MvPolynomial.eval₂Hom MvPolynomial.C Q (jetCubic M x r.1)).coeff r.2.val =
      (formalCubicRestriction (fun a v ↦ pderiv a (x v)) *ᵥ
        thirdJetCoordinates M x hM hx) r := by
    rw [jetCubic_eq_basis M x hM hx r.1]
    simp only [map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C_mul, eval₂Hom_map_C, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  rw [← hb, jetCubic, map_mul, MvPolynomial.eval₂Hom_C]
  rw [show Q = formalLinearCoordinates J from rfl, eval_cubicTensorPoly,
    coeff_normalized_cubicTensor]
  have he (a b c : Fin 11) :
      (∑ k, ∑ j, ∑ i, J a i * J b j * J c k * jetAlong M x r.1 [i, j, k]) =
        pderiv a (pderiv b (pderiv c (jetAlong M x r.1 []))) - lowerThird M x r.1 a b c := by
    exact eq_sub_of_add_eq (third_pderiv_comp_eq M x hx r.1 a b c).symm
  simp_rw [he, mul_sub]
  simp only [Finset.sum_sub_distrib, thirdData, thirdLowerLinear, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, lowerThirdLinear_apply]

/-- A finite linear combination of affine expressions is affine.  Keeping this
identity independent of the expressions prevents expansion of the jet matrices. -/
theorem affine_linear_combination {ι κ : Type*} [Fintype ι]
    (P : ι → (κ → StarSeries) →ₗ[StarSeries] StarSeries) (v u : ι → StarSeries)
    (Y : κ → StarSeries) (w : ι → StarSeries) (h : ∀ i, u i = P i Y + v i) :
    ∑ i, u i * w i = (∑ i, w i • P i) Y + ∑ i, w i * v i := by
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  calc
    _ = ∑ i, (w i * P i Y + w i * v i) := Finset.sum_congr rfl fun i _ ↦ by
      rw [h i, add_mul]
      exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
    _ = _ := Finset.sum_add_distrib

/-- Applying a matrix to an affine vector equation gives explicit affine coordinates. -/
theorem inverse_affine_coordinates {N : ℕ} {ι κ : Type*} [Fintype ι]
    (L : Matrix (Fin N) ι StarSeries)
    (B : ι → (κ → StarSeries) →ₗ[StarSeries] StarSeries) (g : ι → StarSeries)
    (Y : κ → StarSeries) (c : Fin N → StarSeries)
    (h : c = L *ᵥ (fun r ↦ g r - B r Y)) (k : Fin N) :
    c k = (∑ r, (-L k r) • B r) Y + ∑ r, L k r * g r := by
  rw [congrFun h k]
  simp only [Matrix.mulVec, dotProduct, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

set_option maxRecDepth 4096 in
/-- An injective convergent cubic observation system forces convergence of the
lower jets.  All observation operators are parameters of this finite argument. -/
theorem jet2Vector_convergent_of_coordinates {N : ℕ} {ι : Type*} [Fintype ι]
    (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (x : Fin 16 → StarSeries)
    (hx0 : ∀ v, constantCoeff (x v) = 0)
    (hx : ∀ v, IsConvergentSeries (x v))
    (R : Matrix ι (Fin N) StarSeries)
    (c : Fin N → StarSeries)
    (B : ι → (Jet2Idx → StarSeries) →ₗ[StarSeries] StarSeries)
    (g : ι → StarSeries)
    (W : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin N → ℂ)
    (hR : ∀ r k, IsConvergentSeries (R r k))
    (hB : ∀ r, ConvergentLinear (B r)) (hg : ∀ r, IsConvergentSeries (g r))
    (hinj : Function.Injective (Matrix.mulVec (fun r k ↦ constantCoeff (R r k))))
    (hobs : ∀ r, (R *ᵥ c) r = g r - B r (jet2Vector M x))
    (hjet : ∀ f i j k, jetAlong M x f [i, j, k] =
      ∑ s, c s * MvPowerSeries.C (W f i j k s)) :
    ∀ q, IsConvergentSeries (jet2Vector M x q) := by
  classical
  let Y := jet2Vector M x
  obtain ⟨L, hL, hLR⟩ := exists_convergent_matrix_left_inverse R hR hinj
  have hobs' : R *ᵥ c = fun r ↦ g r - B r Y := by
    funext r
    exact hobs r
  have hc : c = L *ᵥ (fun r ↦ g r - B r Y) := by
    calc
      c = (L * R) *ᵥ c := by rw [hLR, Matrix.one_mulVec]
      _ = L *ᵥ (R *ᵥ c) := (Matrix.mulVec_mulVec c L R).symm
      _ = _ := congrArg (Matrix.mulVec L) hobs'
  let cLin : Fin N → (Jet2Idx → StarSeries) →ₗ[StarSeries] StarSeries :=
    fun k ↦ ∑ r, (-L k r) • B r
  let cConst : Fin N → StarSeries := fun k ↦ ∑ r, L k r * g r
  have hcLin : ∀ k, ConvergentLinear (cLin k) := by
    intro k
    apply ConvergentLinear.sum
    intro r _
    exact ConvergentLinear.smul (hL k r).neg (hB r)
  have hcConst : ∀ k, IsConvergentSeries (cConst k) := by
    intro k
    apply IsConvergentSeries.sum
    intro r _
    exact (hL k r).mul (hg r)
  have hcEq (k : Fin N) : c k = cLin k Y + cConst k := by
    dsimp only [cLin, cConst]
    exact inverse_affine_coordinates L B g Y c hc k
  let T := fun f i j k ↦ ∑ s, (MvPowerSeries.C (W f i j k s) : StarSeries) • cLin s
  let b := fun f i j k ↦ ∑ s, MvPowerSeries.C (W f i j k s) * cConst s
  have hT : ∀ f i j k, ConvergentLinear (T f i j k) := by
    intro f i j k
    apply ConvergentLinear.sum
    intro s _
    exact ConvergentLinear.smul (IsConvergentSeries.C _) (hcLin s)
  have hb : ∀ f i j k, IsConvergentSeries (b f i j k) := by
    intro f i j k
    apply IsConvergentSeries.sum
    intro s _
    exact (IsConvergentSeries.C _).mul (hcConst s)
  have hAffine : ∀ f i j k, jetAlong M x f [i, j, k] = T f i j k Y + b f i j k := by
    dsimp only [T, b]
    intro f i j k
    have hw : (∑ s, c s * MvPowerSeries.C (W f i j k s)) =
        (∑ s, (MvPowerSeries.C (W f i j k s) : StarSeries) • cLin s) Y +
          ∑ s, MvPowerSeries.C (W f i j k s) * cConst s :=
      affine_linear_combination cLin cConst c Y
        (fun s ↦ MvPowerSeries.C (W f i j k s)) hcEq
    exact Eq.trans (hjet f i j k) hw
  dsimp only [Y] at hAffine
  exact jet2Vector_convergent_of_affine_third M x hx0 hx T b hT hb hAffine

/-- Cubic injectivity and the radial first-order estimate force convergence of
the complete lower-jet vector of any ambient cycle. -/
theorem jet2Vector_convergent
    (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (x : Fin 16 → StarSeries)
    (hM : AmbientVanishes M) (hx0 : ∀ v, constantCoeff (x v) = 0)
    (hx : ∀ v, IsConvergentSeries (x v))
    (hdx : ∀ a v, constantCoeff (pderiv a (x v)) = dxMatrix a v)
    (hG : ∀ f, IsConvergentSeries (jetAlong M x f [])) :
    ∀ q, IsConvergentSeries (jet2Vector M x q) := by
  classical
  apply jet2Vector_convergent_of_coordinates M x hx0 hx
    (formalCubicRestriction (fun a v ↦ pderiv a (x v))) (thirdJetCoordinates M x hM hx0)
    (thirdLowerLinear x) (thirdData M x) basisThird
    (formalCubicRestriction_convergent _ (fun a v ↦ (hx v).pderiv a))
    (thirdLowerLinear_convergent x hx) (thirdData_convergent M x hG) ?_
    (cubic_restriction_jet_equation M x hM hx0) (jetAlong_three_eq_coordinates M x hM hx0)
  have hR0 : (fun r k ↦ constantCoeff
      (formalCubicRestriction (fun a v ↦ pderiv a (x v)) r k)) =
      cubicRestrictionMatrix dxMatrix := by
    funext r k
    rw [formalCubicRestriction_constant]
    simp_rw [hdx]
  rw [hR0]
  exact cubicRestrictionMatrix_injective_at_star

/-- In particular all first ambient derivatives converge along the star chart. -/
theorem first_jets_convergent
    (M : Fin 8 → MvPowerSeries (Fin 8) ℂ) (x : Fin 16 → StarSeries)
    (hM : AmbientVanishes M) (hx0 : ∀ v, constantCoeff (x v) = 0)
    (hx : ∀ v, IsConvergentSeries (x v))
    (hdx : ∀ a v, constantCoeff (pderiv a (x v)) = dxMatrix a v)
    (hG : ∀ f, IsConvergentSeries (jetAlong M x f [])) (f i : Fin 8) :
    IsConvergentSeries (jetAlong M x f [i]) :=
  jet2Vector_convergent M x hM hx0 hx hdx hG (jet1Index f i)

/-- Substitution only uses the coordinates present in the support of its input. -/
theorem subst_eq_of_supported {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] {F : MvPowerSeries σ ℂ} {S : Set σ}
    (hF : StencilExactnessSeries.Supported S F)
    (P Q : σ → MvPowerSeries τ ℂ) (hP : HasSubst P) (hQ : HasSubst Q)
    (he : ∀ i ∈ S, P i = Q i) : subst P F = subst Q F := by
  ext μ
  rw [coeff_subst hP, coeff_subst hQ]
  apply finsum_congr
  intro α
  by_cases hα : coeff α F = 0
  · simp [hα]
  · congr 2
    exact Finsupp.prod_congr fun i hi ↦ congrArg (· ^ α i) (he i (hF α hα hi))

/-- Formal convergence descends through a centered analytic section, provided
the section is a right inverse on the coordinates used by the series. -/
theorem isConvergentSeries_of_supported_retraction
    {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {F : MvPowerSeries σ ℂ} {S : Set σ}
    (hF : StencilExactnessSeries.Supported S F)
    (P : σ → MvPowerSeries τ ℂ) (Q : τ → MvPowerSeries σ ℂ)
    (hP : ∀ i, constantCoeff (P i) = 0)
    (hQ : ∀ i, constantCoeff (Q i) = 0)
    (hQa : ∀ i, IsConvergentSeries (Q i))
    (he : ∀ i ∈ S, subst Q (P i) = X i)
    (hconv : IsConvergentSeries (subst P F)) : IsConvergentSeries F := by
  have hsP := hasSubst_of_constantCoeff_zero hP
  have hsQ := hasSubst_of_constantCoeff_zero hQ
  have hconv' := HolomorphicConjectureHCore.IsConvergentSeries.subst hconv hQa
    (fun i ↦ (coeff_zero_eq_constantCoeff_apply _).trans (hQ i))
  rw [subst_comp_subst_apply hsP hsQ] at hconv'
  have hz (i : σ) : constantCoeff (subst Q (P i)) = 0 :=
    constantCoeff_subst_eq_zero hsQ hQ (hP i)
  have heq := subst_eq_of_supported hF (fun i ↦ subst Q (P i)) X
    (hasSubst_of_constantCoeff_zero hz) (hasSubst_of_constantCoeff_zero constantCoeff_X) he
  rw [heq, ← map_algebraMap_eq_subst_X] at hconv'
  simpa using hconv'

def supportedSubmodule {σ : Type*} (S : Set σ) : Submodule ℂ (MvPowerSeries σ ℂ) where
  carrier := {F | StencilExactnessSeries.Supported S F}
  zero_mem' := by intro α hα; exact (hα (map_zero _)).elim
  add_mem' := by
    intro F G hF hG α hα
    by_cases h : coeff α F = 0
    · apply hG α
      intro hG0
      exact hα (by simp [h, hG0])
    · exact hF α h
  smul_mem' := by
    intro c F hF α hα
    exact hF α fun h ↦ hα (by simp [h])

theorem supported_rename {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (e : σ → τ) (F : MvPowerSeries σ ℂ) :
    StencilExactnessSeries.Supported (Set.range e) (rename e F) := by
  intro α hα i hi
  have hr : α ∈ Set.range (Finsupp.mapDomain e) := by
    by_contra h
    exact hα (coeff_rename_eq_zero e F h)
  obtain ⟨β, rfl⟩ := hr
  by_contra h
  exact (Finsupp.mem_support_iff.mp hi) (Finsupp.mapDomain_of_notMem_range β i h)

theorem supported_pderiv {σ : Type*} [DecidableEq σ] {S : Set σ}
    {F : MvPowerSeries σ ℂ} (hF : StencilExactnessSeries.Supported S F) (i : σ) :
    StencilExactnessSeries.Supported S (pderiv i F) := by
  intro α hα v hv
  have h : coeff (α + Finsupp.single i 1) F ≠ 0 := by
    intro he
    exact hα (by simp [coeff_pderiv, he])
  exact hF _ h (Finsupp.support_mono le_self_add hv)

theorem pderiv_zero_of_supported {σ : Type*} [DecidableEq σ] {S : Set σ}
    {F : MvPowerSeries σ ℂ} (hF : StencilExactnessSeries.Supported S F)
    (i : σ) (hi : i ∉ S) : pderiv i F = 0 := by
  ext α
  rw [coeff_pderiv, map_zero]
  have h : coeff (α + Finsupp.single i 1) F = 0 := by
    by_contra he
    exact hi (hF _ he (by simp [Finsupp.mem_support_iff]))
  rw [h, zero_mul]

end HolomorphicConjectureHCore

end IntegrableSystems.Variational.VBKP.Analytic

-- Kernel dependency audit.
#print axioms IntegrableSystems.Variational.VBKP.Analytic.HolomorphicConjectureHCore.first_jets_convergent
