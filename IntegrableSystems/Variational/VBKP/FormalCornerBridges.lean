module

public import IntegrableSystems.Variational.VBKP.FormalCornerNoGo
public import IntegrableSystems.Variational.VBKP.FormalStraightening

/-!
# Chain rule and geometric descent for formal corner rigidity

The inverse chain rule is proved for the constructed straightening, without a new
algebraic hypothesis. More generally, a continuous algebra endomorphism of a
finite-variable formal series ring satisfies the chain rule. The proof first treats
polynomials and then uses their density in the coefficient topology.

In characteristic zero, restriction to a face detects its principal equation ideal:
straightening gives a tangential remainder, supported in the free star, where the
chart is injective. Separation still requires the abstract star squares to lift to
actual local squares containing the differentiated slot. This density-independent
obligation is `SquareChartDescent`. The reduction handles the diagonal slopes,
both orientation signs, and assembly of the supported one-form. It does not claim
to construct the missing square identifications.

The headline removes `InverseChainRule` and replaces `SeparationLift` by this
geometric interface. The quadratic symbol base remains an explicit hypothesis.
All assertions concern formal series; no convergence conclusion is made.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Finset MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

noncomputable section

namespace FormalCorner

section ChainRule

variable {R σ : Type*} [CommRing R] [Fintype σ]

omit [Fintype σ] in
/-- Every partial derivative is continuous in the coefficient topology over a
topological commutative ring: each output coefficient uses one input coefficient. -/
theorem continuous_formal_pderiv [TopologicalSpace R] [IsTopologicalRing R] (i : σ) :
    Continuous (pderiv i : MvPowerSeries σ R → MvPowerSeries σ R) := by
  apply continuous_pi
  intro d
  change Continuous (fun f : MvPowerSeries σ R ↦ coeff d (pderiv i f))
  simp_rw [coeff_pderiv]
  exact (WithPiTopology.continuous_coeff R _).mul continuous_const

/-- Polynomial chain rule for an arbitrary algebra endomorphism of formal series.
Continuity is unnecessary for polynomial inputs; the proof uses the polynomial
induction by constants, addition, and multiplication by a variable. -/
theorem polynomial_endomorphism_chain_rule
    (φ : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R)
    (P : MvPolynomial σ R) (i : σ) :
    pderiv i (φ (P : MvPowerSeries σ R)) =
      ∑ j, φ (pderiv j (P : MvPowerSeries σ R)) * pderiv i (φ (X j)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      have hC : φ (C a) = C a := φ.commutes a
      simp [MvPolynomial.coe_C, hC]
  | add P Q hP hQ =>
      simp only [MvPolynomial.coe_add, map_add, hP, hQ, add_mul, sum_add_distrib]
  | mul_X P k hP =>
      have hx (j : σ) : pderiv j (X k : MvPowerSeries σ R) =
          if j = k then 1 else 0 := by
        split_ifs with h
        · subst j; exact pderiv_X_self
        · exact pderiv_X_of_ne (Ne.symm h)
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul,
        Derivation.leibniz, smul_eq_mul, hP, map_add, hx, add_mul,
        sum_add_distrib]
      simp only [apply_ite φ, map_one, map_zero, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      ring

/-- A continuous algebra endomorphism of a finite-variable formal series ring
satisfies the chain rule on every series. The coefficient ring is a Hausdorff
topological commutative ring. Polynomial density extends the preceding identity;
no division, characteristic assumption, or bound on the series degree is used. -/
theorem continuous_endomorphism_chain_rule
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (φ : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) (hφ : Continuous φ)
    (f : MvPowerSeries σ R) (i : σ) :
    pderiv i (φ f) = ∑ j, φ (pderiv j f) * pderiv i (φ (X j)) := by
  refine WithPiTopology.denseRange_toMvPowerSeries.induction_on
    (p := fun f : MvPowerSeries σ R ↦ pderiv i (φ f) =
      ∑ j, φ (pderiv j f) * pderiv i (φ (X j))) f ?_ ?_
  · apply isClosed_eq ((continuous_formal_pderiv i).comp hφ)
    exact continuous_finsetSum _ fun j _ ↦
      (hφ.comp (continuous_formal_pderiv j)).mul continuous_const
  · intro P
    exact polynomial_endomorphism_chain_rule φ P i

/-- Substitution by zero-constant series in finitely many variables satisfies the
formal chain rule over a discrete coefficient ring. In particular this is a chain
rule for the actual substituted series, rather than only for its polynomial jets. -/
theorem zero_constant_substitution_chain_rule
    [UniformSpace R] [DiscreteUniformity R]
    (a : σ → MvPowerSeries σ R) (ha : ∀ j, constantCoeff (a j) = 0)
    (f : MvPowerSeries σ R) (i : σ) :
    pderiv i (subst a f) = ∑ j, subst a (pderiv j f) * pderiv i (a j) := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have hcont : Continuous (substAlgHom (R := R) hs) := by
    rw [coe_substAlgHom]
    exact continuous_subst (R := R) hs
  simpa only [substAlgHom_apply, subst_X hs] using
    continuous_endomorphism_chain_rule (substAlgHom (R := R) hs) hcont f i

end ChainRule

variable {K : Type*} [Field K]

/-- The inverse of the constructed normal chart satisfies the full formal chain
rule, for every density and in every characteristic. The discrete topology on the
coefficient field is used only inside the proof; no chart hypothesis is added. -/
theorem inverseChainRule (D : MiwaData K) : InverseChainRule D := by
  let : UniformSpace K := ⊥
  intro f R i
  exact continuous_endomorphism_chain_rule (normalChart D f).symm.toAlgHom
    (formalStraightening_continuous 0 (D.equation f) (D.normalized f).constant
      (FormalCell.normalized_unit (D.normalized f) 0)).2 R i

section Descent

variable (D : MiwaData K) (A : FaceCoordinates K) (T : StarCharts D A)

/-- A local slot lies on its geometric facet, by the stated slot-range identity. -/
theorem slot_on_face (f i : Fin 8) : A.slot f i ∈ threeFaceVertices (facet f) := by
  rw [← (A.slots f).2]
  exact ⟨i, rfl⟩

/-- The geometric direction of a face gives its incident-face label at every one
of its local slots. This follows from the face-coordinate range specification. -/
theorem slot_incident (f i : Fin 8) : incident (A.slot f i) (facet f).1 = f := by
  have hmem := slot_on_face A f i
  change A.slot f i (facet f).1 = (facet f).2 at hmem
  rw [incident, hmem]
  exact inverse_facet f

/-- The missing square identifications, independent of the densities.
For each local differential slot, use the incident direction `(facet f).1`.
Each abstract star square must be the restriction image of the series on an actual
local square containing that slot. This is precisely where
the compatibility of the arbitrary enumerations `slot`, `free`, and
`formalBKPLowerFace` must enter. This input assumes no separation, corner
stationarity, closedness, gradient representative, or potential for any density.
The restriction-kernel statement is proved separately from existing chart data. -/
structure SquareChartDescent : Prop where
  squares : ∀ f i (j : Fin 3), ∃ F : FormalCell.Face, i ∈ F.val ∧
      ∀ g : Star K, FormalSupported (formalBKPLowerFace (facet f).1 j) g →
        ∃ r : FormalCell.Series K, FormalCell.OnFace F r ∧
          T.pull (A.slot f i) (A.embed f r) = g

/-- The forward kernel inclusion is automatic from the solution equations: an
equation multiple restricts to zero in every solution chart. -/
theorem equation_multiple_restricts_zero (f : Fin 8) (v : CubeVertex)
    (R : FormalCell.Series K) (h : D.equation f ∣ R) :
    T.pull v (A.embed f R) = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, map_mul, T.solution, zero_mul]

/-- Inside a three-face containing the centre, at most one vertex is outside its
radius-two star. This is finite cube geometry, independent of all equations. -/
theorem face_nonstar_unique : ∀ f : ThreeFace, ∀ v w z : CubeVertex,
    v ∈ threeFaceVertices f → w ∈ threeFaceVertices f → z ∈ threeFaceVertices f →
    w ∉ starVertices v → z ∉ starVertices v → w = z := by
  unfold threeFaceVertices starVertices
  decide +kernel

/-- All but one local face slot lie in the free star at the chosen local slot.
No relation between local binary labels and ambient cube labels is assumed. -/
theorem exists_transverse_slot (f i : Fin 8) :
    ∃ a : Fin 8, ∀ j, j ≠ a → A.slot f j ∈ starVertices (A.slot f i) := by
  classical
  by_cases h : ∃ a, A.slot f a ∉ starVertices (A.slot f i)
  · obtain ⟨a, ha⟩ := h
    refine ⟨a, fun j hja ↦ ?_⟩
    by_contra hj
    exact hja ((A.slots f).1 (face_nonstar_unique (facet f) _ _ _
      (slot_on_face A f i) (slot_on_face A f j) (slot_on_face A f a) hj ha))
  · push Not at h
    exact ⟨0, fun j _ ↦ h j⟩

/-- Any series supported in an embedding's variable range is recovered by
renaming its coefficient restriction. This is a coefficientwise identity. -/
theorem rename_killCompl_of_support {σ τ R : Type*} [CommRing R]
    (e : σ ↪ τ) (F : MvPowerSeries τ R)
    (hF : ∀ d, coeff d F ≠ 0 → (↑d.support : Set τ) ⊆ Set.range e) :
    rename e (killCompl e F) = F := by
  classical
  ext d
  by_cases hd : d ∈ Set.range (Finsupp.embDomain e)
  · obtain ⟨a, rfl⟩ := hd
    rw [coeff_embDomain_rename, coeff_killCompl]
  · have hmap : d ∉ Set.range (Finsupp.mapDomain e) := by
      rintro ⟨a, ha⟩
      exact hd ⟨a, (Finsupp.embDomain_eq_mapDomain e a).trans ha⟩
    rw [coeff_rename_eq_zero e (killCompl e F) hmap]
    by_contra hne
    exact hd ((Finsupp.mem_range_embDomain_iff e d).mpr (hF d (Ne.symm hne)))

/-- Straightening in any local slot gives a remainder independent of that slot,
modulo the face equation. The other variables need not have zero linear slopes.
This uses the proved chain rule, with no characteristic-zero assumption. -/
theorem face_tangential_remainder (f a : Fin 8) (R : FormalCell.Series K) :
    ∃ S : FormalCell.Series K, pderiv a S = 0 ∧ D.equation f ∣ R - S := by
  classical
  let : UniformSpace K := ⊥
  let e := formalStraightening a (D.equation f) (D.normalized f).constant
    (FormalCell.normalized_unit (D.normalized f) a)
  let B := formalCoefficientPart (fun d ↦ d a = 0) (e.symm R)
  have hB : pderiv a B = 0 := by
    ext d
    simp [coeff_pderiv, B, coeff_formalCoefficientPart, Finsupp.add_apply]
  have hdiv : (X a : FormalCell.Series K) ∣ e.symm R - B := by
    apply X_dvd_iff.mpr
    intro d hd
    simp [B, coeff_formalCoefficientPart, hd]
  refine ⟨e B, ?_, ?_⟩
  · change pderiv a (e.toAlgHom B) = 0
    rw [continuous_endomorphism_chain_rule e.toAlgHom
      (formalStraightening_continuous a (D.equation f) (D.normalized f).constant
        (FormalCell.normalized_unit (D.normalized f) a)).1 B a]
    apply sum_eq_zero
    intro j _
    by_cases hj : j = a
    · subst j
      rw [hB, map_zero, zero_mul]
    · change e (pderiv j B) * pderiv a (e (X j)) = 0
      rw [show e (X j) = X j from formalStraightening_X_of_ne _ _ _ _ j hj,
        pderiv_X_of_ne hj, mul_zero]
  · obtain ⟨b, hb⟩ := hdiv
    refine ⟨e b, ?_⟩
    have he := congrArg e hb
    simpa only [map_sub, AlgEquiv.apply_symm_apply, map_mul,
      e, formalStraightening_X] using he

/-- A local series independent of the sole nonstar slot embeds into the free-star
variable image. This uses characteristic zero to turn zero derivatives into
coefficient support; it does not use the square-identification input. -/
theorem tangential_in_free_star [CharZero K] (f i a : Fin 8)
    (ha : ∀ j, j ≠ a → A.slot f j ∈ starVertices (A.slot f i))
    (S : FormalCell.Series K) (hS : pderiv a S = 0) :
    ∃ U : Star K, A.embed f S = rename (T.free (A.slot f i)) U := by
  classical
  let s : Finset CubeVertex := univ.filter (fun w ↦ w ∈ starVertices (A.slot f i))
  have hs : FormalSupported s (A.embed f S) := by
    apply (formalSupported_iff_pderiv s _).mpr
    intro w hw
    have hw' : w ∉ starVertices (A.slot f i) := by simpa [s] using hw
    rw [A.derivative]
    apply sum_eq_zero
    intro j _
    split_ifs with hj
    · have hja : j = a := by
        by_contra h
        exact hw' (hj ▸ ha j h)
      subst j
      rw [hS, map_zero, smul_zero]
    · rfl
  refine ⟨killCompl (T.free (A.slot f i)) (A.embed f S), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [T.free_range]
  exact (mem_filter.mp (hs d hd hw)).2

/-- In characteristic zero, a local face series restricting to zero in a
slot-centred star is divisible by the face equation. A tangential remainder
lies in the free-variable image, where the chart and face embeddings are faithful.
No new kernel or geometric square hypothesis is needed. -/
theorem face_restriction_kernel [CharZero K] (f i : Fin 8) (R : FormalCell.Series K)
    (hR : T.pull (A.slot f i) (A.embed f R) = 0) : D.equation f ∣ R := by
  obtain ⟨a, ha⟩ := exists_transverse_slot A f i
  obtain ⟨S, hS, hd⟩ := face_tangential_remainder D f a R
  have hz := equation_multiple_restricts_zero D A T f (A.slot f i) (R - S) hd
  rw [map_sub, map_sub, hR, zero_sub] at hz
  have hamb := free_star_descent D A T (A.slot f i) (A.embed f S)
    (tangential_in_free_star D A T f i a ha S hS) (neg_eq_zero.mp hz)
  have hSz : S = 0 := (A.injective f) (hamb.trans (map_zero _).symm)
  simpa only [hSz, sub_zero] using hd

/-- Restriction in a slot-centred chart has exactly the principal face-equation
ideal as kernel. Both inclusions follow from the existing chart data in
characteristic zero, without the square-descent input. -/
theorem restriction_zero_iff [CharZero K] (f i : Fin 8) (R : FormalCell.Series K) :
    T.pull (A.slot f i) (A.embed f R) = 0 ↔ D.equation f ∣ R :=
  ⟨face_restriction_kernel D A T f i R,
    equation_multiple_restricts_zero D A T f (A.slot f i) R⟩

/-- At the vertex of local slot `i`, the coordinate differentiation rule has just
one summand. Thus its coefficient is exactly the recorded nonzero slope. -/
theorem slot_derivative (f i : Fin 8) (R : FormalCell.Series K) :
    pderiv (A.slot f i) (A.embed f R) = A.slope f i • A.embed f (pderiv i R) := by
  classical
  rw [A.derivative, sum_eq_single i]
  · simp
  · intro j _ hji
    simp [(A.slots f).1.ne hji]
  · simp

/-- The exact scalar converting an oriented ambient chart summand to the local
normalized derivative. It includes both prescribed orientation factors. -/
def derivativeScale (f i : Fin 8) (l : Fin 4) : K :=
  bkpFaceSign (K := K) (l, false) * faceSign (K := K) (l, A.slot f i l) * A.slope f i

/-- The derivative conversion scalar is invertible over the coefficient field;
this uses only the nonzero diagonal slope and the two orientation involutions. -/
theorem derivativeScale_ne (f i : Fin 8) (l : Fin 4) :
    derivativeScale A f i l ≠ 0 := by
  have hb : bkpFaceSign (K := K) (l, false) ≠ 0 := by
    intro h
    have hs := bkpFaceSign_sq (K := K) (l, false)
    simp [h] at hs
  have hf : faceSign (K := K) (l, A.slot f i l) ≠ 0 := by
    intro h
    have hs := faceSign_sq (K := K) (l, A.slot f i l)
    simp [h] at hs
  exact mul_ne_zero (mul_ne_zero hb hf) (A.slope_ne f i)

/-- For an incident face, the oriented separated summand is precisely the
restriction of the local derivative multiplied by `derivativeScale`. -/
theorem starTerm_slot (L : Fin 8 → FormalCell.Series K) (f i : Fin 8) (l : Fin 4)
    (hl : incident (A.slot f i) l = f) :
    starTerm D A T L (A.slot f i) l =
      derivativeScale A f i l • T.pull (A.slot f i) (A.embed f (pderiv i (L f))) := by
  simp only [starTerm, hl, slot_derivative A, map_smul, smul_smul, derivativeScale,
    mul_assoc]

/-- Summing three square-supported series separately in each differential slot
gives a supported one-form, provided each chosen square contains that slot.
The square chosen for one summand need not agree with any other choice. -/
theorem supported_slot_sum (F : Fin 8 → Fin 3 → FormalCell.Face)
    (r : Fin 8 → Fin 3 → FormalCell.Series K)
    (hF : ∀ i j, i ∈ (F i j).val) (hr : ∀ i j, FormalCell.OnFace (F i j) (r i j)) :
    FormalCell.Supported (fun i ↦ ∑ j, r i j) := by
  classical
  refine ⟨fun G i ↦ ∑ j, if F i j = G then r i j else 0, ?_, ?_⟩
  · intro i
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp
  · intro G i
    constructor
    · intro d hd
      by_contra hnot
      apply hd
      rw [map_sum]
      apply sum_eq_zero
      intro j _
      split_ifs with h
      · by_contra hc
        exact hnot (h ▸ hr i j d hc)
      · exact map_zero _
    · intro hi
      apply sum_eq_zero
      intro j _
      have hne : F i j ≠ G := by
        intro h
        exact hi (h ▸ hF i j)
      simp [hne]

/-- Geometric square descent transports any separated local derivative to three
actual square series modulo the face equation. The inverse conversion scalar
accounts for the slope and both orientation signs, rather than assuming them to
be one. The conclusion is a local representative for this one differential slot. -/
theorem separated_slot_lift [CharZero K] (h : SquareChartDescent D A T)
    (L : Fin 8 → FormalCell.Series K) (hs : Separated D A T L) (f i : Fin 8) :
    ∃ (F : Fin 3 → FormalCell.Face) (r : Fin 3 → FormalCell.Series K),
      (∀ j, i ∈ (F j).val ∧ FormalCell.OnFace (F j) (r j)) ∧
      D.equation f ∣ pderiv i (L f) - ∑ j, r j := by
  classical
  let l := (facet f).1
  have hl : incident (A.slot f i) l = f := slot_incident A f i
  obtain ⟨g, hg, hgs⟩ := hs (A.slot f i) l
  have hlift (j : Fin 3) : ∃ (F : FormalCell.Face) (r : FormalCell.Series K),
      i ∈ F.val ∧ FormalCell.OnFace F r ∧ T.pull (A.slot f i) (A.embed f r) = g j := by
    obtain ⟨F, hi, hf⟩ := h.squares f i j
    obtain ⟨r, hr, he⟩ := hf (g j) (hgs j)
    exact ⟨F, r, hi, hr, he⟩
  choose F r hi hr he using hlift
  let c := derivativeScale A f i l
  have hc : c ≠ 0 := derivativeScale_ne A f i l
  refine ⟨F, fun j ↦ c⁻¹ • r j, fun j ↦ ⟨hi j, ?_⟩, ?_⟩
  · exact formalSupported_smul (hr j) c⁻¹
  · apply face_restriction_kernel D A T f i
    rw [map_sub, map_sub, map_sum, map_sum]
    simp only [map_smul, he]
    apply sub_eq_zero.mpr
    have hg' : c • T.pull (A.slot f i) (A.embed f (pderiv i (L f))) = ∑ j, g j := by
      rw [← starTerm_slot D A T L f i l hl]
      exact hg
    have hscaled := congrArg (fun x : Star K ↦ c⁻¹ • x) hg'
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_sum] using hscaled

/-- The geometric square identification suffices for the original `SeparationLift`.
No cell rigidity or quadratic symbol hypothesis is used in this reduction. -/
theorem separationLift_of_squareChartDescent [CharZero K] (h : SquareChartDescent D A T)
    (L : Fin 8 → FormalCell.Series K) : SeparationLift D A T L := by
  classical
  intro hs
  choose F r hr hd using separated_slot_lift D A T h L hs
  refine ⟨fun f i ↦ ∑ j, r f i j, fun f ↦ ⟨?_, hd f⟩⟩
  exact supported_slot_sum (F f) (r f) (fun i j ↦ (hr f i j).1)
    (fun i j ↦ (hr f i j).2)

end Descent
end FormalCorner

open FormalCorner in
/-- **Formal corner rigidity with the inverse chain rule discharged.**
Over a characteristic-zero field, assume normalized Miwa data `D`, face coordinates
`A`, solution charts `T`, seven-variable corner locality, and the sixteen corner
equations. The geometric input `hdescent` identifies abstract star squares with
local slot squares; the restriction-kernel identity follows from existing data.
Together with the explicit quadratic polynomial base `hbase`, these imply the
displayed decomposition by one square-supported formal two-cochain, constants,
and face-equation squares. The inverse chain rule and original separation-lift
Props are proved internally. Construction of `A`, `T`, and `hdescent`, and discharge
of `hbase`, are not asserted here; neither is analytic convergence. -/
theorem formalBKP_miwa_corner_no_go' {K : Type*} [Field K] [CharZero K]
    (D : MiwaData K) (A : FaceCoordinates K) (T : StarCharts D A)
    (L : Fin 8 → FormalCell.Series K)
    (hlocal : CornerLocality D A T L) (hcorner : CornerEquations D A T L)
    (hdescent : SquareChartDescent D A T)
    (hbase : ∀ q : Fin 8 → TriplePoly K,
      UniversalSymbol.Supported FormalCell.faceSet 2 q → UniversalSymbol.ClosedOn 1 q →
      ∀ i j, octExterior q i j = 0) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, A.embed f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (A.embed f (D.equation f)) ^ 2 * A.embed f (g f) := by
  exact formalBKP_miwa_corner_no_go D A T L hlocal hcorner
    (separationLift_of_squareChartDescent D A T hdescent L) (inverseChainRule D) hbase

end

end IntegrableSystems.Variational.VBKP
