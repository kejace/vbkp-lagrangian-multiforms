module

public import IntegrableSystems.Variational.VBKP.ConjH.MaskCharts
public import IntegrableSystems.Variational.VBKP.FormalStraightening
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Restriction to the actual mask-ordered face hypersurface

The pullback is the committed `MaskCharts.rhoPull`, rather than a linearized
chart. Straightening the single solved variable identifies its kernel with
the principal ideal of the translated BKP quadric. No rank hypothesis enters
this local assertion.

The filtered version gives a polynomial multiplier of degree at most two
whenever the actual restriction vanishes through degree three. The multiplier
includes its constant term. All remainders are measured by total order in the
ordinary multivariate formal power series ring.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JetRestriction

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The first seven mask-ordered slots; the omitted slot is precisely `7`. -/
def lowerEmbedding : Fin 7 ↪ Fin 8 := ⟨Fin.castSucc, Fin.castSucc_injective 7⟩

/-- The actual translated face equation in eight centered ambient variables. -/
def translatedQuadric (f : Fin 8) : MvPowerSeries (Fin 8) K :=
  MaskCharts.quadric (fun i ↦ C (MaskCharts.point (MaskCharts.faceMask f i)) + X i)

omit [CharZero K] in
/-- Centering at the rational witness removes the constant term. -/
theorem translatedQuadric_constant (f : Fin 8) :
    constantCoeff (translatedQuadric (K := K) f) = 0 := by
  simpa [translatedQuadric, MaskCharts.quadric] using
    MaskCharts.point_solution (K := K) f

omit [CharZero K] in
/-- The coefficient of the solved variable is the nonzero local mask-zero value. -/
theorem translatedQuadric_top_coeff (f : Fin 8) :
    coeff (Finsupp.single 7 1) (translatedQuadric (K := K) f) =
      MaskCharts.point (MaskCharts.faceMask f 0) := by
  have h : constantCoeff (pderiv 7 (translatedQuadric (K := K) f)) =
      MaskCharts.point (MaskCharts.faceMask f 0) := by
    simp [translatedQuadric, MaskCharts.quadric, Derivation.leibniz,
      smul_eq_mul]
  simpa [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] using h

/-- The single solved direction is formally regular on every face. -/
theorem translatedQuadric_top_unit (f : Fin 8) :
    IsUnit (coeff (Finsupp.single 7 1) (translatedQuadric (K := K) f)) := by
  rw [translatedQuadric_top_coeff]
  exact isUnit_iff_ne_zero.mpr (MaskCharts.point_ne_zero _)

/-- The committed nonlinear parametrization annihilates the translated equation. -/
theorem rhoPull_quadric (f : Fin 8) :
    MaskCharts.rhoPull (K := K) f (translatedQuadric f) = 0 := by
  have hC (a : K) : MaskCharts.rhoPull f (C a) = C a :=
    (MaskCharts.rhoPull f).commutes a
  simpa [translatedQuadric, MaskCharts.quadric, MaskCharts.rhoPull_X,
    hC] using MaskCharts.rho_solution (K := K) f

section ContinuousExt

variable {R σ τ : Type*} [CommRing R] [UniformSpace R] [DiscreteUniformity R]

/-- Continuous algebra homomorphisms on formal series are determined by variables.
Polynomial density supplies the passage from polynomials to arbitrary series. -/
theorem continuous_hom_ext
    (φ ψ : MvPowerSeries σ R →ₐ[R] MvPowerSeries τ R)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hX : ∀ i, φ (X i) = ψ (X i)) (F : MvPowerSeries σ R) : φ F = ψ F := by
  apply WithPiTopology.denseRange_toMvPowerSeries.induction_on
    (p := fun F ↦ φ F = ψ F) F
  · exact isClosed_eq hφ hψ
  · intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.coe_C, ← c_eq_algebraMap] using
        (φ.commutes a).trans (ψ.commutes a).symm
    | add P Q hP hQ => simp only [MvPolynomial.coe_add, map_add, hP, hQ]
    | mul_X P i hP => simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X,
        map_mul, hP, hX]

omit [DiscreteUniformity R] in
/-- Forgetting variables is continuous in the coefficient topology. -/
theorem continuous_killCompl (e : σ ↪ τ) :
    Continuous (killCompl (R := R) e) := by
  apply continuous_pi
  intro d
  change Continuous (fun F ↦ coeff d (killCompl e F))
  simp_rw [coeff_killCompl]
  exact WithPiTopology.continuous_coeff R (Finsupp.embDomain e d)

end ContinuousExt

/-- Straightening only the solved top variable, with the other seven fixed. -/
def straighten (f : Fin 8) :
    MvPowerSeries (Fin 8) K ≃ₐ[K] MvPowerSeries (Fin 8) K :=
  formalStraightening 7 (translatedQuadric f)
    (translatedQuadric_constant f) (translatedQuadric_top_unit f)

/-- Pulling back the straightened series sets exactly its transverse variable to zero. -/
theorem rhoPull_straighten (f : Fin 8) (F : MvPowerSeries (Fin 8) K) :
    MaskCharts.rhoPull f (straighten f F) = killCompl lowerEmbedding F := by
  let : UniformSpace K := ⊥
  apply continuous_hom_ext
    ((MaskCharts.rhoPull f).comp (straighten f).toAlgHom)
    (killCompl lowerEmbedding)
  · simpa only [MaskCharts.rhoPull, coe_substAlgHom, AlgHom.coe_comp,
      AlgEquiv.coe_toAlgHom, straighten] using
      (continuous_subst (R := K) (MaskCharts.rho_hasSubst (K := K) f)).comp
      (formalStraightening_continuous 7 (translatedQuadric f)
        (translatedQuadric_constant f) (translatedQuadric_top_unit f)).1
  · exact continuous_killCompl lowerEmbedding
  · intro i
    change MaskCharts.rhoPull f (straighten f (X i)) = killCompl lowerEmbedding (X i)
    by_cases hi : i = 7
    · subst i
      rw [straighten, formalStraightening_X, rhoPull_quadric,
        killCompl_X_eq_zero]
      rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      rw [straighten, formalStraightening_X_of_ne _ _ _ _ _ hi,
        MaskCharts.rhoPull_X, MaskCharts.rho_free]
      exact (killCompl_X (e := lowerEmbedding) j).symm

omit [CharZero K] in
/-- Vanishing after forgetting the top variable is precisely divisibility by it. -/
theorem killCompl_eq_zero_iff (F : MvPowerSeries (Fin 8) K) :
    killCompl lowerEmbedding F = 0 ↔ (X 7 : MvPowerSeries (Fin 8) K) ∣ F := by
  constructor
  · intro h
    apply X_dvd_iff.mpr
    intro d hd
    have hr : d ∈ Set.range (Finsupp.embDomain lowerEmbedding) := by
      apply (Finsupp.mem_range_embDomain_iff lowerEmbedding d).mpr
      intro i hi
      have hit : i ≠ 7 := by
        intro he
        subst i
        exact (Finsupp.mem_support_iff.mp hi) hd
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hit
      exact ⟨j, rfl⟩
    obtain ⟨e, rfl⟩ := hr
    simpa only [coeff_killCompl, map_zero] using congrArg (coeff e) h
  · rintro ⟨H, rfl⟩
    rw [map_mul, killCompl_X_eq_zero, zero_mul]
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj

/-- The exact local restriction kernel is generated by the actual translated quadric. -/
theorem rhoPull_eq_zero_iff (f : Fin 8) (F : MvPowerSeries (Fin 8) K) :
    MaskCharts.rhoPull f F = 0 ↔ translatedQuadric f ∣ F := by
  constructor
  · intro h
    have hz : killCompl lowerEmbedding ((straighten f).symm F) = 0 := by
      rw [← rhoPull_straighten, AlgEquiv.apply_symm_apply, h]
    obtain ⟨H, hH⟩ := (killCompl_eq_zero_iff _).mp hz
    refine ⟨straighten f H, ?_⟩
    have he := congrArg (straighten f) hH
    simpa only [AlgEquiv.apply_symm_apply, map_mul, straighten,
      formalStraightening_X] using he
  · rintro ⟨H, rfl⟩
    rw [map_mul, rhoPull_quadric, zero_mul]

/-- Principal-ideal formulation of the local kernel identity. -/
theorem ker_rhoPull (f : Fin 8) :
    RingHom.ker (MaskCharts.rhoPull (K := K) f).toRingHom =
      Ideal.span {translatedQuadric f} := by
  ext F
  exact (rhoPull_eq_zero_iff f F).trans Ideal.mem_span_singleton.symm

/-- Extending a seven-variable series by the unchanged first seven coordinates
is a section of the actual local restriction. -/
theorem rhoPull_rename (f : Fin 8) (F : MvPowerSeries (Fin 7) K) :
    MaskCharts.rhoPull f (rename lowerEmbedding F) = F := by
  simp only [MaskCharts.rhoPull, substAlgHom_apply, rename_eq_subst]
  rw [subst_comp_subst_apply (HasSubst.X_comp lowerEmbedding)
    (MaskCharts.rho_hasSubst f)]
  simp only [Function.comp_apply, subst_X (MaskCharts.rho_hasSubst f),
    show (fun i ↦ MaskCharts.rho f (lowerEmbedding i)) = X from
      funext (MaskCharts.rho_free f), subst_self, id_eq]

/-- Exact division after subtracting the tangential restriction remainder. -/
theorem exists_restriction_remainder (f : Fin 8) (F : MvPowerSeries (Fin 8) K) :
    ∃ H, F - translatedQuadric f * H =
      rename lowerEmbedding (MaskCharts.rhoPull f F) := by
  have h : MaskCharts.rhoPull f
      (F - rename lowerEmbedding (MaskCharts.rhoPull f F)) = 0 := by
    rw [map_sub, rhoPull_rename, sub_self]
  obtain ⟨H, hH⟩ := (rhoPull_eq_zero_iff f _).mp h
  exact ⟨H, by linear_combination hH⟩

section Filtration

variable {R σ τ : Type*} [CommRing R]

/-- A centered substitution cannot lower total order. -/
theorem order_le_centered_subst [Finite σ]
    (a : σ → MvPowerSeries τ R) (ha : ∀ i, constantCoeff (a i) = 0)
    (F : MvPowerSeries σ R) : F.order ≤ (subst a F).order := by
  have h : (1 : ℕ∞) ≤ ⨅ i, (a i).order :=
    le_iInf fun i ↦ one_le_order_iff_constCoeff_eq_zero.mpr (ha i)
  calc
    F.order = 1 * F.order := (one_mul _).symm
    _ ≤ (⨅ i, (a i).order) * F.order := by gcongr
    _ ≤ (subst a F).order := le_order_subst (hasSubst_of_constantCoeff_zero ha) F

/-- Renaming a finite family of variables cannot lower order. -/
theorem order_le_rename [Finite σ] (e : σ ↪ τ) (F : MvPowerSeries σ R) :
    F.order ≤ (rename e F).order := by
  rw [rename_eq_subst]
  exact order_le_centered_subst _ (fun _ ↦ constantCoeff_X _) F

/-- Removing the total truncation below `n` leaves a remainder of order at least `n`. -/
theorem order_sub_truncTotal [Finite σ] (n : ℕ) (F : MvPowerSeries σ R) :
    (n : ℕ∞) ≤ (F - (F.truncTotal n : MvPolynomial σ R)).order := by
  apply nat_le_order
  intro d hd
  simp only [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal F hd, sub_self]

/-- Equality of truncations is exactly agreement modulo total order `n`. -/
theorem truncTotal_eq_iff_order_sub [Finite σ] (n : ℕ) (F G : MvPowerSeries σ R) :
    F.truncTotal n = G.truncTotal n ↔ (n : ℕ∞) ≤ (F - G).order := by
  constructor
  · intro h
    apply nat_le_order
    intro d hd
    have hc := congrArg (fun P : MvPolynomial σ R ↦ P.coeff d) h
    simpa only [map_sub, coeff_truncTotal F hd, coeff_truncTotal G hd,
      sub_eq_zero] using hc
  · intro h
    ext d
    by_cases hd : d.degree < n
    · rw [coeff_truncTotal F hd, coeff_truncTotal G hd]
      exact coeff_eq_of_lt_order_sub (lt_of_lt_of_le (by exact_mod_cast hd) h)
    · rw [coeff_truncTotal_eq_zero F (not_lt.mp hd),
        coeff_truncTotal_eq_zero G (not_lt.mp hd)]

end Filtration

/-- Vanishing through degree three on the actual face gives an ambient multiple
modulo order four, with a multiplier of total degree at most two. -/
theorem exists_quadratic_multiplier (f : Fin 8) (F : MvPowerSeries (Fin 8) K)
    (hF : (4 : ℕ∞) ≤ (MaskCharts.rhoPull f F).order) :
    ∃ p : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 ∧
      (4 : ℕ∞) ≤ (F - translatedQuadric f * (p : MvPowerSeries (Fin 8) K)).order := by
  obtain ⟨H, hH⟩ := exists_restriction_remainder f F
  have hrem : (4 : ℕ∞) ≤ (F - translatedQuadric f * H).order := by
    rw [hH]
    exact hF.trans (order_le_rename lowerEmbedding _)
  have hQ : (1 : ℕ∞) ≤ (translatedQuadric (K := K) f).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (translatedQuadric_constant f)
  have htail := order_sub_truncTotal 3 H
  have hprod : (4 : ℕ∞) ≤
      (translatedQuadric f * (H - (H.truncTotal 3 : MvPowerSeries (Fin 8) K))).order := by
    calc
      (4 : ℕ∞) = 1 + 3 := by norm_num
      _ ≤ (translatedQuadric f).order +
          (H - (H.truncTotal 3 : MvPowerSeries (Fin 8) K)).order := add_le_add hQ htail
      _ ≤ _ := le_order_mul
  refine ⟨H.truncTotal 3, ?_, ?_⟩
  · have := totalDegree_truncTotal_lt H (n := 3) (by decide)
    omega
  have he : F - translatedQuadric f * (H.truncTotal 3 : MvPowerSeries (Fin 8) K) =
      (F - translatedQuadric f * H) +
        translatedQuadric f * (H - (H.truncTotal 3 : MvPowerSeries (Fin 8) K)) := by ring
  rw [he]
  exact (le_min hrem hprod).trans min_order_le_add

/-- Polynomial-facing form of local division through degree three. -/
theorem exists_quadratic_multiplier_trunc (f : Fin 8) (P : MvPolynomial (Fin 8) K)
    (hP : P.totalDegree ≤ 3)
    (hres : (4 : ℕ∞) ≤ (MaskCharts.rhoPull f (P : MvPowerSeries (Fin 8) K)).order) :
    ∃ p : MvPolynomial (Fin 8) K, p.totalDegree ≤ 2 ∧
      P = (translatedQuadric f * (p : MvPowerSeries (Fin 8) K)).truncTotal 4 := by
  obtain ⟨p, hp, h⟩ := exists_quadratic_multiplier f _ hres
  refine ⟨p, hp, ?_⟩
  have htr := (truncTotal_eq_iff_order_sub 4 _ _).mpr h
  rw [(truncTotal_coe_eq_self_iff P (by decide)).mpr (by omega)] at htr
  exact htr

/-- The finite coefficient domain of certificate R: eight independent polynomials
of degree at most two, including all eight constant multipliers. -/
abbrev QuadraticMultipliers (K : Type*) [Field K] :=
  Fin 8 → MvPolynomial.restrictTotalDegree (Fin 8) K 2

/-- The semantic finite map W of design §3 R. Each summand keeps degrees one
through three of the actual translated quadric times its local multiplier,
then embeds into the common sixteen ambient variables. Orientations are
absorbed into the eight independently chosen multipliers. -/
def W (p : QuadraticMultipliers K) : MvPolynomial (Fin 16) K :=
  ∑ f, MvPolynomial.rename (MaskCharts.faceMask f)
    ((translatedQuadric f * (p f : MvPowerSeries (Fin 8) K)).truncTotal 4)

omit [CharZero K] in
/-- The semantic certificate map sends the zero multiplier to zero. -/
theorem W_zero : W (0 : QuadraticMultipliers K) = 0 := by
  simp [W]

/-- Signed ambient summation in the common global mask coordinates. -/
def ambientSum (P : Fin 8 → MvPolynomial (Fin 8) K) : MvPolynomial (Fin 16) K :=
  ∑ f, MaskCharts.faceSign (K := K) f • MvPolynomial.rename (MaskCharts.faceMask f) (P f)

/-- The structural implication `restrictionThroughThree` of design §3 R.
The only finite input is injectivity of the actual semantic W map; the local
divisions and the absorption of all eight orientation signs are proved here.
Every ambient boundary satisfies the signed-sum hypothesis. -/
theorem restrictionThroughThree (hW : Function.Injective (W (K := K)))
    (P : Fin 8 → MvPolynomial (Fin 8) K)
    (hdeg : ∀ f, (P f).totalDegree ≤ 3) (hsum : ambientSum P = 0)
    (hres : ∀ f, (4 : ℕ∞) ≤
      (MaskCharts.rhoPull f (P f : MvPowerSeries (Fin 8) K)).order) : P = 0 := by
  choose p hp hP using fun f ↦ exists_quadratic_multiplier_trunc f (P f) (hdeg f) (hres f)
  let q : QuadraticMultipliers K := fun f ↦ MaskCharts.faceSign (K := K) f •
    (⟨p f, (MvPolynomial.mem_restrictTotalDegree (Fin 8) 2 (p f)).mpr (hp f)⟩ :
      MvPolynomial.restrictTotalDegree (Fin 8) K 2)
  have hq : W q = 0 := by
    rw [← hsum]
    unfold W ambientSum
    apply Finset.sum_congr rfl
    intro f _
    change MvPolynomial.rename (MaskCharts.faceMask f)
      ((translatedQuadric f *
        ((MaskCharts.faceSign (K := K) f • p f : MvPolynomial (Fin 8) K) :
          MvPowerSeries (Fin 8) K)).truncTotal 4) = _
    rw [MvPolynomial.coe_smul, mul_smul_comm, map_smul, ← hP f]
    exact map_smul (MvPolynomial.rename (MaskCharts.faceMask f)) _ _
  have hqzero : q = 0 := hW (hq.trans W_zero.symm)
  funext f
  have hf := congrArg (fun q : QuadraticMultipliers K ↦
    (q f : MvPolynomial (Fin 8) K)) hqzero
  change MaskCharts.faceSign (K := K) f • p f = 0 at hf
  have hpzero : p f = 0 := by
    have hh := congrArg (fun a : MvPolynomial (Fin 8) K ↦
      MaskCharts.faceSign (K := K) f • a) hf
    simpa only [smul_smul, MaskCharts.faceSign_sq, one_smul, smul_zero] using hh
  simp only [Pi.zero_apply, hP f, hpzero, MvPolynomial.coe_zero, mul_zero, map_zero]

/-- Ambient tuples through degree three whose signed sum vanishes. Actual
ambient boundaries give such tuples by the square incidence cancellation. -/
def AmbientBoundaryJets (K : Type*) [Field K] :=
  {P : Fin 8 → MvPolynomial (Fin 8) K //
    (∀ f, (P f).totalDegree ≤ 3) ∧ ambientSum P = 0}

/-- The actual local restriction, retaining the coefficients through degree three. -/
def restrictionJet (P : AmbientBoundaryJets K) : Fin 8 → MvPolynomial (Fin 7) K :=
  fun f ↦ (MaskCharts.rhoPull f (P.val f : MvPowerSeries (Fin 8) K)).truncTotal 4

/-- Simultaneous actual restriction through degree three is injective on ambient
boundary jets, conditional only on the finite W injectivity statement. -/
theorem restrictionThroughThree_injective (hW : Function.Injective (W (K := K))) :
    Function.Injective (restrictionJet (K := K)) := by
  intro P Q he
  have hdeg (f : Fin 8) : (P.val f - Q.val f).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (P.property.1 f) (Q.property.1 f))
  have hsum : ambientSum (P.val - Q.val) = 0 := by
    simp only [ambientSum, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
    change ambientSum P.val - ambientSum Q.val = 0
    rw [P.property.2, Q.property.2, sub_self]
  have hres (f : Fin 8) : (4 : ℕ∞) ≤
      (MaskCharts.rhoPull f ((P.val - Q.val) f : MvPowerSeries (Fin 8) K)).order := by
    have hf := (truncTotal_eq_iff_order_sub 4 _ _).mp (congrFun he f)
    have hc : ((P.val - Q.val) f : MvPowerSeries (Fin 8) K) =
        (P.val f : MvPowerSeries (Fin 8) K) - (Q.val f : MvPowerSeries (Fin 8) K) := by
      ext d
      simp
    rw [hc, map_sub]
    exact hf
  exact Subtype.ext (sub_eq_zero.mp (restrictionThroughThree hW _ hdeg hsum hres))

end

end IntegrableSystems.Variational.VBKP.ConjH.JetRestriction
