module

public import IntegrableSystems.Variational.VBKP.FormalCellRigidity
public import IntegrableSystems.Variational.VBKP.FormalRigidityUnconditional

/-!
# Formal Schwarzian BKP cell rigidity at an explicit point

The cleared cross-ratio equation and the point are in local slot order
`0,1,2,4,3,5,6,7` of binary cube vertices. No further permutation is applied.
We normalize by the inverse gradient of the cleared polynomial itself. Its
Hessian need not equal the normalized logarithmic Hessian: multiplication by a
unit adds normal factors, which disappear on tangent arguments.

The conclusion concerns supported formal one-forms closed on one cell. There
are no assumptions about a polynomial symbol base, and no claims about global
charts, genericity, four-cube corner separation, or analytic convergence.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianCell

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The untwisted cleared cross-ratio equation in the paper's local slots. -/
def cleared {R : Type*} [CommRing R] (x : Fin 8 → R) : R :=
  (x 1 - x 3) * (x 2 - x 7) * (x 5 - x 4) * (x 6 - x 0) -
    (x 3 - x 2) * (x 7 - x 1) * (x 0 - x 5) * (x 4 - x 6)

/-- Ordered cross-ratio with exactly the convention used by the cleared equation. -/
def crossRatio (a b c d : K) : K := (a - b) * (c - d) / ((b - c) * (d - a))

omit [CharZero K] in
/-- Clearing the two nonzero denominators is equivalent to equality of the
ordered cross-ratios, with no logarithm or branch choice. -/
theorem cleared_iff_crossRatio (x : Fin 8 → K)
    (h₁ : (x 3 - x 2) * (x 7 - x 1) ≠ 0)
    (h₂ : (x 5 - x 4) * (x 6 - x 0) ≠ 0) :
    cleared x = 0 ↔ crossRatio (x 1) (x 3) (x 2) (x 7) =
      crossRatio (x 0) (x 5) (x 4) (x 6) := by
  rw [crossRatio, crossRatio, div_eq_div_iff h₁ h₂]
  unfold cleared
  constructor <;> intro h <;> linear_combination h

/-- The two ordered quadruples at this point both read `(1,2,3,4)`. -/
def point : Fin 8 → K := ![1, 1, 3, 2, 3, 2, 4, 4]

/-- The actual gradient of the cleared equation at the chosen point. -/
def slope : Fin 8 → K := ![-2, 2, 6, -6, -6, 6, 2, -2]

/-- The inverse diagonal used to give all normalized slopes value one. -/
def scale : Fin 8 → K := ![-(1/2), 1/2, 1/6, -(1/6), -(1/6), 1/6, 1/2, -(1/2)]

omit [CharZero K] in
/-- The explicit point lies on the cleared hypersurface. -/
theorem point_on_cell : cleared (point (K := K)) = 0 := by
  norm_num [cleared, point]

/-- The rational cross-ratio denominators are nonzero at the point. -/
theorem denominators_ne :
    (point (K := K) 3 - point 2) * (point 7 - point 1) ≠ 0 ∧
    (point (K := K) 5 - point 4) * (point 6 - point 0) ≠ 0 := by
  norm_num [point]

/-- Neither slope normalization nor its inverse has a zero diagonal entry. -/
theorem slope_scale (i : Fin 8) : slope (K := K) i * scale i = 1 := by
  fin_cases i <;> norm_num [slope, scale]

/-- The inverse normalization is invertible at every vertex. -/
theorem scale_ne (i : Fin 8) : scale (K := K) i ≠ 0 := by
  intro h
  have := slope_scale (K := K) i
  simp [h] at this

/-- The polynomial whose coefficients are included into formal series. -/
def equationPoly : TriplePoly K :=
  cleared (fun i ↦ MvPolynomial.C (point i) + MvPolynomial.C (scale i) * MvPolynomial.X i)

/-- The actual centred slope-normalized formal cell equation. -/
def equation : FormalCell.Series K := (equationPoly : TriplePoly K)

omit [CharZero K] in
/-- Inclusion of the cleared polynomial is the indicated formal expression. -/
theorem equation_series : equation (K := K) =
    cleared (fun i ↦ MvPowerSeries.C (point i) +
      MvPowerSeries.C (scale i) * MvPowerSeries.X i) := by
  change MvPolynomial.coeToMvPowerSeries.ringHom (equationPoly (K := K)) = _
  simp only [equationPoly, cleared, map_sub, map_mul, map_add,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]

/-- Exact normalized Hessian, taken from the cleared equation, not a logarithm. -/
def hessian (i j : Fin 8) : K :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i
    (MvPowerSeries.pderiv j (equation (K := K))))

omit [CharZero K] in
/-- Mixed formal partials commute, so this actual Hessian is symmetric. -/
theorem hessian_symm (i j : Fin 8) : hessian (K := K) i j = hessian j i := by
  unfold hessian equation
  simp only [MvPowerSeries.pderiv_coe]
  rw [MvPolynomial.pderiv_comm]

omit [CharZero K] in
/-- The cleared polynomial has exactly the eight recorded slopes before scaling. -/
theorem original_slopes (i : Fin 8) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i
      (cleared (fun j ↦ MvPowerSeries.C (point j) + MvPowerSeries.X j) :
        FormalCell.Series K)) = slope i := by
  fin_cases i <;>
    norm_num [cleared, point, slope, Derivation.leibniz, smul_eq_mul]

/-- Euler's identity reconstructs the quadratic jet from its actual Hessian. -/
theorem quadratic_jet : FormalCell.jet 2 (equation (K := K)) = tripleQuadratic hessian := by
  let Q := FormalCell.jet 2 (equation (K := K))
  have he := (FormalCell.jet_homogeneous 2 (equation (K := K))).sum_X_mul_pderiv
  have hd (i : Fin 8) : MvPolynomial.pderiv i Q =
      ∑ j, MvPolynomial.X j * MvPolynomial.C (hessian i j) := by
    have hl := UniversalSymbol.linear_expansion (P := MvPolynomial.pderiv i Q)
      (FormalCell.jet_homogeneous 2 (equation (K := K))).pderiv
    have hh (j : Fin 8) :
        (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)).coeff 0 = hessian i j := by
      simp only [Q, FormalCell.jet_pderiv, FormalCell.jet_zero]
      simp only [MvPolynomial.coeff_C, ite_true]
      exact hessian_symm (K := K) j i
    simpa only [hh] using hl.symm
  change (∑ i : Fin 8, MvPolynomial.X i * MvPolynomial.pderiv i Q) = 2 • Q at he
  simp only [hd, Finset.mul_sum] at he
  have hr : (∑ i : Fin 8, ∑ j : Fin 8,
      MvPolynomial.C (hessian i j) * MvPolynomial.X i * MvPolynomial.X j : TriplePoly K) =
      2 * Q := by
    calc
      _ = ∑ i : Fin 8, ∑ j : Fin 8, MvPolynomial.X i *
          (MvPolynomial.X j * MvPolynomial.C (hessian i j)) := by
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

/-- Constant, linear, and quadratic jets of the explicit cleared equation. -/
theorem normalized : FormalCell.Normalized (equation (K := K)) hessian := by
  refine ⟨?_, ?_, quadratic_jet⟩
  · rw [equation_series]
    norm_num [cleared, point, scale]
  · intro i
    rw [equation_series]
    fin_cases i <;>
      norm_num [cleared, point, scale, Derivation.leibniz, smul_eq_mul]

/-- The two support certificates use the actual local slot face order. -/
theorem tests_blocked :
    TripleBlocked tripleCubeFaces 0 1 7 5 2 6 ∧
    TripleBlocked tripleCubeFaces 0 1 7 4 3 6 := by
  norm_num [TripleBlocked, tripleCubeFaces]

/-- The first triple's three bilinear entries, for the cleared normalization. -/
theorem first_entries :
    hessian (K := K) 0 7 - hessian 0 5 - hessian 1 7 + hessian 1 5 = 1/3 ∧
    hessian (K := K) 0 2 - hessian 0 6 - hessian 1 2 + hessian 1 6 = -(1/12) ∧
    hessian (K := K) 7 2 - hessian 7 6 - hessian 5 2 + hessian 5 6 = 1/4 := by
  norm_num [hessian, equation_series, cleared, point, scale,
    Derivation.leibniz, smul_eq_mul]

/-- The second triple's first two entries suffice after the first triple. -/
theorem second_entries :
    hessian (K := K) 0 7 - hessian 0 4 - hessian 1 7 + hessian 1 4 = 1/12 ∧
    hessian (K := K) 0 3 - hessian 0 6 - hessian 1 3 + hessian 1 6 = -(1/3) := by
  norm_num [hessian, equation_series, cleared, point, scale,
    Derivation.leibniz, smul_eq_mul]

/-- First triple coefficient in the two-equation pair-value test. -/
def entryA (H : Fin 8 → Fin 8 → K) : K := H 0 7 - H 0 5 - H 1 7 + H 1 5

/-- Second coefficient in the first triple. -/
def entryB (H : Fin 8 → Fin 8 → K) : K := H 0 2 - H 0 6 - H 1 2 + H 1 6

/-- Third coefficient in the first triple. -/
def entryC (H : Fin 8 → Fin 8 → K) : K := H 7 2 - H 7 6 - H 5 2 + H 5 6

/-- Two explicit nonvanishing polynomial jet tests sufficient for rigidity.
This states a sufficient condition; it does not assert density or genericity. -/
def GoodJet (H : Fin 8 → Fin 8 → K) : Prop :=
  entryA H * entryB H - entryA H * entryC H - entryB H * entryC H ≠ 0 ∧
    (H 0 7 - H 0 4 - H 1 7 + H 1 4) +
      (H 0 3 - H 0 6 - H 1 3 + H 1 6) ≠ 0

/-- The explicit cleared equation satisfies both sufficient jet tests. -/
theorem goodJet : GoodJet (hessian (K := K)) := by
  unfold GoodJet entryA entryB entryC
  rw [first_entries.1, first_entries.2.1, first_entries.2.2,
    second_entries.1, second_entries.2]
  norm_num

/-- The two separated triple tests force all four antipodal pair values equal
whenever the two explicit polynomial jet conditions hold. -/
theorem pair_rigidity (q : Fin 8 → TriplePoly K) (H : Fin 8 → Fin 8 → K)
    (rho : Fin 4 → K) (hH : ∀ i j, H i j = H j i) (hg : GoodJet H)
    (hq : TripleSupported tripleCubeFaces q)
    (ho : TripleObstruction q H (rho ∘ triplePairIndex)) : ∀ i, rho i = rho 0 := by
  have h1 := triple_test_indices tripleCubeFaces q H (rho ∘ triplePairIndex)
    hq hH ho 0 1 7 5 2 6 tests_blocked.1
  have h2 := (triple_test_indices tripleCubeFaces q H (rho ∘ triplePairIndex)
    hq hH ho 0 1 7 4 3 6 tests_blocked.2).1
  change (H 0 7 - H 0 4 - H 1 7 + H 1 4) * (rho 3 - rho 1) =
    (H 0 3 - H 0 6 - H 1 3 + H 1 6) * (rho 0 - rho 3) at h2
  change entryA H * (rho 2 - rho 1) = entryB H * (rho 0 - rho 2) ∧
    entryB H * (rho 0 - rho 2) = entryC H * (rho 0 - rho 1) at h1
  let D := entryA H * entryB H - entryA H * entryC H - entryB H * entryC H
  have hx : D * (rho 0 - rho 1) = 0 := by
    dsimp [D]
    linear_combination entryB H * h1.1 + (entryA H + entryB H) * h1.2
  have h01 : rho 0 = rho 1 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hg.1)
  have hy : D * (rho 0 - rho 2) = 0 := by
    dsimp [D]
    linear_combination entryC H * h1.1 + entryA H * h1.2
  have h02 : rho 0 = rho 2 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hg.1)
  have hz : ((H 0 7 - H 0 4 - H 1 7 + H 1 4) +
      (H 0 3 - H 0 6 - H 1 3 + H 1 6)) * (rho 3 - rho 0) = 0 := by
    rw [← h01] at h2
    linear_combination h2
  have h30 : rho 3 = rho 0 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg.2)
  intro i
  fin_cases i
  · rfl
  · exact h01.symm
  · exact h02.symm
  · exact h30

/-- Every actual closed supported formal form has trivial first jet under the
sufficient jet conditions. All higher coefficients of the equation are free. -/
theorem first_jet {F : FormalCell.Series K} {H : Fin 8 → Fin 8 → K}
    {p : Fin 8 → FormalCell.Series K}
    (hH : ∀ i j, H i j = H j i) (hg : GoodJet H)
    (hF : FormalCell.Normalized F H) (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed F p) :
    UniversalSymbol.Trivial FormalCell.faceSet (fun v ↦ FormalCell.jet 1 (p v)) := by
  obtain ⟨rho, ht, ho⟩ := FormalCell.first_order_obstruction hF hp hc
  have hr := pair_rigidity _ H rho hH hg (FormalCell.triple_supported_jet hp 2) ho
  have hz : UniversalSymbol.exceptional (rho ∘ triplePairIndex) =
      (0 : Fin 8 → TriplePoly K) := by
    funext v
    simp [UniversalSymbol.exceptional, octNormal, hr, sum_mul, mul_comm]
  simpa only [hz, sub_zero] using ht

/-- Supported formal cell rigidity under explicit sufficient nonvanishing
conditions on a symmetric normalized Hessian. The symbol base is proved. -/
theorem formal_rigidity_of_goodJet {F : FormalCell.Series K}
    {H : Fin 8 → Fin 8 → K} {p : Fin 8 → FormalCell.Series K}
    (hH : ∀ i j, H i j = H j i) (hg : GoodJet H)
    (hF : FormalCell.Normalized F H) (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed F p) :
    ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, MvPowerSeries.pderiv i M = p i := by
  apply FormalCell.integrate_jets p
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst d; exact FormalCell.zeroth_jet_trivial hp
    by_cases hd1 : d = 1
    · subst d; exact first_jet hH hg hF hp hc
    have hd : 2 ≤ d := by omega
    have hi : ∀ f v, v ∈ FormalCell.faceSet f →
        tripleAntipode v ∉ FormalCell.faceSet f := by
      unfold FormalCell.faceSet tripleCubeFaces tripleAntipode
      decide +kernel
    have he := UniversalSymbol.exact_of_quadratic_base tripleAntipode hi
      (1 : Fin 8 → K) (fun _ ↦ one_ne_zero) FormalCell.quadratic_base_unconditional
      d hd (fun v ↦ FormalCell.jet d (p v)) (FormalCell.supported_jet hp d)
      (FormalCell.leading_jet_closed hF hc d hd (fun e he i j ↦ by
        obtain ⟨M, _, hm⟩ := ih e he
        rw [show (fun v ↦ FormalCell.jet e (p v)) =
          (fun v ↦ MvPolynomial.pderiv v M) by funext v; exact (hm v).symm]
        exact UniversalSymbol.exterior_gradient M i j))
    exact ⟨octEulerPrimitive d _, he⟩

/-- **Explicit Schwarzian BKP cell theorem.** Over any characteristic-zero
field, every square-supported formal one-form closed on the cleared cross-ratio
cell at the stated point is the ambient gradient of a square-supported formal
potential. This is a single-cell statement, without four-cube chart hypotheses. -/
theorem schwarzian_formal_cell_rigidity {p : Fin 8 → FormalCell.Series K}
    (hp : FormalCell.Supported p) (hc : FormalCell.Closed equation p) :
    ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, MvPowerSeries.pderiv i M = p i :=
  formal_rigidity_of_goodJet hessian_symm goodJet normalized hp hc

end IntegrableSystems.Variational.VBKP.FormalSchwarzianCell
