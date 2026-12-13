module

public import IntegrableSystems.Variational.VBKP.FormalCensusLinear
public import IntegrableSystems.Variational.VBKP.FormalEdgeQuadricNoGo

/-!
# Normalized linear formal cells

For the exact equation `F = ∑ X`, the supported closed formal cell quotient is
parametrized by three even two-bit characters. These are the characters of
`FormalCensusLinear` on the lower face omitting direction three, whose O2 slots agree with
the local slots of `FormalCell`.

The skew representatives are actual supported formal one-forms, and their
multipliers have the same derivatives modulo `F`. Subtraction and the proved
universal higher symbol integrate the entire formal remainder. Coefficients
are unique; potentials are only asserted to exist. Everything is local to one
cell: no four-cube gluing or analytic convergence is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.FormalLinearCell

open Finset MvPowerSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The exact normalized linear equation, with no higher Taylor terms. -/
def equation : FormalCell.Series K := ∑ i, X i

/-- The three antipodal characters, in the census convention. -/
def character (k : Fin 3) (v : Fin 8) : K :=
  FormalCensusLinear.character 3 k.castSucc
    (O2CensusGluing.lowerSlots 3 v)

/-- A pair-constant covector with its constant character removed. -/
def pairValue (h : Fin 3 → K) (v : Fin 8) : K := ∑ k, h k * character k v

omit [CharZero K] in
/-- The local slot values make the change of character basis explicit. -/
theorem pairValue_table (h : Fin 3 → K) (v : Fin 8) :
    pairValue h v = ![h 0 + h 1 + h 2, h 0 - h 1 - h 2,
      -h 0 + h 1 - h 2, -h 0 - h 1 + h 2,
      -h 0 - h 1 + h 2, -h 0 + h 1 - h 2,
      h 0 - h 1 - h 2, h 0 + h 1 + h 2] v := by
  fin_cases v <;>
    simp [pairValue, character, FormalCensusLinear.character, FormalCensusLinear.z,
      FormalCensusLinear.bit, O2CensusGluing.lowerSlots,
      Fin.sum_univ_succ] <;> ring

omit [CharZero K] in
/-- The even characters are constant on antipodal pairs. -/
theorem pairValue_antipode (h : Fin 3 → K) (v : Fin 8) :
    pairValue h (tripleAntipode v) = pairValue h v := by
  simp only [pairValue_table]
  fin_cases v <;> rfl

/-- The inverse Fourier coordinates of arbitrary four pair values. -/
def coefficients (rho : Fin 4 → K) : Fin 3 → K :=
  ![(rho 0 + rho 1 - rho 2 - rho 3) / 4,
    (rho 0 - rho 1 + rho 2 - rho 3) / 4,
    (rho 0 - rho 1 - rho 2 + rho 3) / 4]

/-- The constant character is irrelevant to curls; all differences are recovered. -/
theorem coefficients_difference (rho : Fin 4 → K) (i j : Fin 8) :
    pairValue (coefficients rho) j - pairValue (coefficients rho) i =
      rho (triplePairIndex j) - rho (triplePairIndex i) := by
  simp only [pairValue_table]
  fin_cases i <;> fin_cases j <;>
    simp [coefficients, triplePairIndex] <;> ring

/-- The three character coefficients are determined by their pair differences. -/
theorem pairValue_difference_injective (h g : Fin 3 → K)
    (he : ∀ i j, pairValue h j - pairValue h i = pairValue g j - pairValue g i) :
    h = g := by
  have h1 := he 0 1
  have h2 := he 0 2
  have h3 := he 0 3
  simp [pairValue_table] at h1 h2 h3
  funext k
  fin_cases k
  · change h 0 = g 0
    linear_combination (h1 - h2 - h3) / 4
  · change h 1 = g 1
    linear_combination (-h1 + h2 - h3) / 4
  · change h 2 = g 2
    linear_combination (-h1 - h2 + h3) / 4

/-- The linear covector potential `γ`. It need not itself be square supported. -/
def gamma (h : Fin 3 → K) : FormalCell.Series K := ∑ i, C (pairValue h i) * X i

/-- The supported skew representative `½(F dγ - γ dF)`. -/
def representative (h : Fin 3 → K) (i : Fin 8) : FormalCell.Series K :=
  ((UniversalSymbol.exceptional (pairValue h) i : TriplePoly K) : FormalCell.Series K)

omit [CharZero K] in
/-- The displayed representative has its usual formal-series expression. -/
theorem representative_formula (h : Fin 3 → K) (i : Fin 8) :
    representative h i = C (1 / 2 : K) * (equation * C (pairValue h i) - gamma h) := by
  change MvPolynomial.coeToMvPowerSeries.ringHom _ = _
  simp only [UniversalSymbol.exceptional, octNormal, Pi.one_apply,
    MvPolynomial.C_1, one_mul, map_mul, map_sub, map_sum]
  simp [equation, gamma]

omit [CharZero K] in
/-- Differentiation of the normalized equation is exactly one. -/
theorem equation_derivative (i : Fin 8) : pderiv i (equation : FormalCell.Series K) = 1 := by
  simp [equation, pderiv_X, Pi.single_apply]

omit [CharZero K] in
/-- Differentiation reads the corresponding pair value. -/
theorem gamma_derivative (h : Fin 3 → K) (i : Fin 8) :
    pderiv i (gamma h) = C (pairValue h i) := by
  simp [gamma, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply]

/-- The representative's curl is the constant normal wedge with the pair vector. -/
theorem representative_curl (h : Fin 3 → K) (i j : Fin 8) :
    FormalCell.curl (representative h) i j = C (pairValue h j - pairValue h i) := by
  have he := congrArg (MvPolynomial.coeToMvPowerSeries.ringHom : TriplePoly K →+* FormalCell.Series K)
    (UniversalSymbol.exceptional_exterior (pairValue h) i j)
  simpa only [FormalCell.curl, representative, octExterior,
    MvPowerSeries.pderiv_coe, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_sub, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C] using he

/-- Every character representative is closed on the exact linear equation. -/
theorem representative_closed (h : Fin 3 → K) :
    FormalCell.Closed equation (representative h) := by
  refine ⟨fun i ↦ C (pairValue h i), 0, ?_⟩
  intro i j
  simp [representative_curl, equation_derivative]

private theorem incidence : ∀ v w : Fin 8, w ≠ tripleAntipode v →
    ∃ f : FormalCell.Face, v ∈ FormalCell.faceSet f ∧ w ∈ FormalCell.faceSet f := by
  unfold FormalCell.faceSet tripleCubeFaces tripleAntipode
  decide +kernel

/-- Pair constancy removes every antipodal coefficient. Polynomial support
then lifts coefficientwise to support of the actual formal representative. -/
theorem representative_supported (h : Fin 3 → K) :
    FormalCell.Supported (representative h) := by
  have hs := UniversalSymbol.supported_linear_of_antipode
    FormalCell.faceSet tripleAntipode incidence
    (UniversalSymbol.exceptional (pairValue h))
    (UniversalSymbol.exceptional_homogeneous _)
    (UniversalSymbol.exceptional_antipode _ _ (pairValue_antipode h))
  obtain ⟨q, hq, hs⟩ := hs
  refine ⟨fun f i ↦ (q f i : FormalCell.Series K), ?_, ?_⟩
  · intro i
    change MvPolynomial.coeToMvPowerSeries.ringHom _ = _
    rw [hq, map_sum]
    rfl
  · intro f i
    refine ⟨?_, ?_⟩
    · intro d hd
      apply FormalCell.polynomial_face_coeff (hs f i).2.2
      simpa only [MvPolynomial.coeff_coe] using hd
    · intro hi
      change (q f i : FormalCell.Series K) = 0
      rw [(hs f i).2.1 hi]
      exact MvPolynomial.coe_zero

omit [CharZero K] in
/-- The exact linear equation has zero Hessian and normalized Taylor data. -/
theorem equation_normalized :
    FormalCell.Normalized (equation : FormalCell.Series K) (fun _ _ ↦ 0) := by
  refine ⟨by simp [equation], fun i ↦ by rw [equation_derivative]; simp, ?_⟩
  ext d
  rw [FormalCell.coeff_jet]
  simp only [equation, map_sum, coeff_X, tripleQuadratic, MvPolynomial.C_0,
    zero_mul, sum_const_zero, mul_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]
  split_ifs with hd
  · apply sum_eq_zero
    intro i _
    have hn : d ≠ Finsupp.single i 1 := by
      intro he
      rw [he, Finsupp.degree_single] at hd
      omega
    simp [hn]
  · rfl

/-- The first curl of every actual supported closed form has exactly three
character coordinates. No extension of arbitrary obstruction jets is assumed. -/
theorem first_curl (p : Fin 8 → FormalCell.Series K)
    (hp : FormalCell.Supported p) (hc : FormalCell.Closed equation p) :
    ∃ h : Fin 3 → K, ∀ i j, constantCoeff (FormalCell.curl p i j) =
      pairValue h j - pairValue h i := by
  obtain ⟨rho, hg, _⟩ := FormalCell.first_order_obstruction equation_normalized hp hc
  refine ⟨coefficients rho, ?_⟩
  intro i j
  rw [coefficients_difference]
  have he := FormalEdgeQuadric.trivial_curl hg i j
  have hx := UniversalSymbol.exceptional_exterior (rho ∘ triplePairIndex) i j
  simp only [octExterior, Pi.sub_apply, map_sub] at he
  rw [sub_sub_sub_comm] at he
  change octExterior (fun v ↦ FormalCell.jet 1 (p v)) i j -
    octExterior (UniversalSymbol.exceptional (rho ∘ triplePairIndex)) i j = 0 at he
  rw [hx] at he
  have he' := sub_eq_zero.mp he
  simp only [octExterior, FormalCell.jet_pderiv, FormalCell.jet_zero, ← map_sub] at he'
  exact MvPolynomial.C_injective _ K he'

/-- **Normalized linear formal cell classification.** Every supported closed
form is a unique character representative modulo supported ambient gradients.
The universal symbol integrates every degree after the first curl is removed. -/
theorem cell_classification (p : Fin 8 → FormalCell.Series K)
    (hp : FormalCell.Supported p) (hc : FormalCell.Closed equation p) :
    ∃! h : Fin 3 → K, ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, p i = representative h i + pderiv i M := by
  obtain ⟨h, hh⟩ := first_curl p hp hc
  let q := fun i ↦ p i - representative h i
  have hs : FormalCell.Supported q := by
    simpa only [one_smul] using FormalEdgeQuadric.supported_sub_smul p _ hp
      (representative_supported h) 1
  have hcq : FormalCell.Closed equation q := by
    simpa only [one_smul] using FormalEdgeQuadric.closed_sub_smul equation p _ hc
      (representative_closed h) 1
  have hz (i j : Fin 8) : constantCoeff (FormalCell.curl q i j) = 0 := by
    have he := FormalEdgeQuadric.curl_sub_smul p (representative h) 1 i j
    simp only [one_smul] at he
    rw [he, map_sub, hh, representative_curl, constantCoeff_C, sub_self]
  obtain ⟨M, hM, hd⟩ := FormalEdgeQuadric.cell_exact_of_curl_zero
    equation_normalized q hs hcq hz
  have hr (i : Fin 8) : p i = representative h i + pderiv i M := by
    rw [hd]; dsimp [q]; abel
  refine ⟨h, ⟨M, hM, hr⟩, ?_⟩
  rintro g ⟨N, _, hN⟩
  apply pairValue_difference_injective
  intro i j
  have e1 := FormalEdgeQuadric.decomposition_curl p (representative g) 1 N
    (by simpa only [one_smul] using hN) i j
  have e2 := FormalEdgeQuadric.decomposition_curl p (representative h) 1 M
    (by simpa only [one_smul] using hr) i j
  have he := e1.symm.trans e2
  simpa only [one_smul, representative_curl, constantCoeff_C] using
    congrArg constantCoeff he

/-- The multiplier coefficient matching the skew representative. -/
def multiplierCoefficient (h : Fin 3 → K) : FormalCell.Series K := -C (1 / 2 : K) * gamma h

/-- An actual multiplier density, identically zero on the linear hypersurface. -/
def multiplier (h : Fin 3 → K) : FormalCell.Series K := multiplierCoefficient h * equation

/-- The derivative differs from the skew representative by an explicit multiple
of `F`. This is an equality of full series, rather than an equality of jets. -/
theorem multiplier_derivative (h : Fin 3 → K) (i : Fin 8) :
    pderiv i (multiplier h) - representative h i = -C (pairValue h i) * equation := by
  rw [multiplier, multiplierCoefficient, representative_formula]
  simp only [Derivation.leibniz, smul_eq_mul, map_neg, pderiv_C,
    gamma_derivative, equation_derivative]
  have hh : (C (1 / 2 : K) : FormalCell.Series K) * 2 = 1 := by
    have hh : (1 / 2 : K) * 2 = 1 := by norm_num
    simpa only [map_mul, map_one, map_ofNat] using congrArg C hh
  linear_combination -(equation * C (pairValue h i)) * hh

/-- The constructed multiplier and skew form define the same derivative class. -/
theorem multiplier_derivative_class (h : Fin 3 → K) (i : Fin 8) :
    equation ∣ pderiv i (multiplier h) - representative h i := by
  rw [multiplier_derivative]
  exact dvd_mul_left _ _

/-- Every supported closed derivative class is a multiplier plus a supported
gradient, modulo the exact linear equation. -/
theorem multiplier_classification (p : Fin 8 → FormalCell.Series K)
    (hp : FormalCell.Supported p) (hc : FormalCell.Closed equation p) :
    ∃ h : Fin 3 → K, ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, equation ∣ pderiv i (multiplier h + M) - p i := by
  obtain ⟨h, ⟨M, hM, hr⟩, _⟩ := cell_classification p hp hc
  refine ⟨h, M, hM, ?_⟩
  intro i
  simpa only [map_add, hr, add_sub_add_right_eq_sub] using multiplier_derivative_class h i

/-- A density whose derivative has a supported representative modulo `F` splits
into the constructed multiplier, a supported potential, a constant, and `F²`.
The derivative-extension hypothesis is explicit and is local to this cell. -/
theorem density_decomposition (L : FormalCell.Series K)
    (p : Fin 8 → FormalCell.Series K) (hp : FormalCell.Supported p)
    (hLp : ∀ i, equation ∣ pderiv i L - p i) :
    ∃ (h : Fin 3 → K) (M : FormalCell.Series K) (c : K) (g : FormalCell.Series K),
      FormalCell.Potential M ∧ L = multiplier h + M + C c + equation ^ 2 * g := by
  have hc : FormalCell.Closed equation p :=
    FormalCorner.representatives_closed _ _ _ hLp
  obtain ⟨h, M, hM, hd⟩ := multiplier_classification p hp hc
  have hr (i : Fin 8) : equation ∣ pderiv i (L - (multiplier h + M)) := by
    have he := dvd_sub (hLp i) (hd i)
    simpa only [map_sub, sub_sub_sub_cancel_right] using he
  obtain ⟨c, g, hg⟩ := FormalEdgeQuadric.square_division equation_normalized
    (L - (multiplier h + M)) hr
  refine ⟨h, M, c, g, hM, ?_⟩
  linear_combination hg

end
end IntegrableSystems.Variational.VBKP.FormalLinearCell
