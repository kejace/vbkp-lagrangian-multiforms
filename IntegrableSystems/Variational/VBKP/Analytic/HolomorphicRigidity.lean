module

public import IntegrableSystems.Variational.VBKP.Analytic.PolydiscSeries
public import IntegrableSystems.Variational.VBKP.FormalBKPCharts
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Holomorphic Miwa cell rigidity and BKP corner rigidity

The formal rigidity theorems of `FormalRigidityUnconditional` and `FormalBKPCharts`
produce formal series by existence statements. This module shows that, for convergent
input data, every output can be chosen convergent, and so lifts both theorems to germs
of holomorphic functions.

* `holomorphic_miwa_cell_rigidity`: a holomorphic one-form whose Taylor series is
  supported on the six squares and closed on a normalized Miwa hypersurface is, near the
  origin, the gradient of a sum of six holomorphic square-face functions.
* `analyticAt_div_sq_of_formal_div`: a germ that is formally divisible by the square of
  a germ with a nonzero first derivative is holomorphically divisible by it. The proof
  straightens the hypersurface with the holomorphic inverse function theorem.
* `holomorphic_bkp_corner_rigidity`: holomorphic face densities near `τ ≡ 1` whose
  Taylor series satisfy the sixteen formal corner equations are, near `τ ≡ 1`, a
  holomorphic square-local horizontal coboundary plus constants plus multiples of the
  squared BKP face equations.

The convergent choices are made as follows. Separated and partitioned series are
re-split monomial by monomial, which does not increase any coefficient. The chart
substitutions converge by the polydisc substitution estimate. Formal potentials
converge because their gradients do. Two-cochain primitives come from holomorphic
stencil exactness. Quotients by squared face equations converge by the division lemma.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.Variational.VBKP.Analytic

open Finset Filter MvPowerSeries
open scoped Topology ContDiff

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### Closure properties of convergent series -/

/-- A convergent series stays convergent under substitution of convergent series
without constant terms. -/
theorem IsConvergentSeries.subst {τ : Type*} [Fintype τ] [DecidableEq τ]
    {P : σ → MvPowerSeries τ ℂ} {G : MvPowerSeries σ ℂ} (h0 : ∀ i, coeff 0 (P i) = 0)
    (hP : ∀ i, IsConvergentSeries (P i)) (hG : IsConvergentSeries G) :
    IsConvergentSeries (MvPowerSeries.subst P G) := by
  obtain ⟨R, hR⟩ := hG
  obtain ⟨ρ, hρ, hPρ⟩ := exists_small_radius h0 hP hR.1
  exact ⟨ρ, (subst_core h0 hR hρ (fun i ↦ (hPρ i).1) fun i ↦ (hPρ i).2).1⟩

/-- Polynomials converge everywhere. -/
theorem isConvergentSeries_coe (P : MvPolynomial σ ℂ) :
    IsConvergentSeries (P : MvPowerSeries σ ℂ) :=
  ⟨1, hasPolydiscRadius_of_finite _ P.support (fun α hα ↦ by
    rw [MvPolynomial.coeff_coe]; exact MvPolynomial.notMem_support_iff.mp hα) one_pos⟩

/-- Renaming variables along an embedding preserves convergence. -/
theorem IsConvergentSeries.rename {τ : Type*} [Fintype τ] [DecidableEq τ] (e : σ ↪ τ)
    {G : MvPowerSeries σ ℂ} (hG : IsConvergentSeries G) :
    IsConvergentSeries (MvPowerSeries.rename e G) := by
  rw [rename_eq_subst]
  refine hG.subst (fun i ↦ ?_) fun i ↦ IsConvergentSeries.X _
  have : (0 : τ →₀ ℕ) ≠ Finsupp.single (e i) 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [coeff_X, this]

/-- Rescaling variables preserves convergence. -/
theorem IsConvergentSeries.rescale (a : σ → ℂ) {G : MvPowerSeries σ ℂ}
    (hG : IsConvergentSeries G) : IsConvergentSeries (MvPowerSeries.rescale a G) := by
  rw [rescale_eq_subst]
  refine hG.subst (fun i ↦ ?_) fun i ↦ ?_
  · have : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_X, this]
  · simpa using (IsConvergentSeries.X i).smul (a i)

theorem multiDeg_embDomain {τ : Type*} [Fintype τ] (e : σ ↪ τ) (d : σ →₀ ℕ) :
    multiDeg (Finsupp.embDomain e d) = multiDeg d := by
  simp [multiDeg, Finsupp.sum_embDomain]

/-- Restricting to a subset of the variables preserves convergence. -/
theorem IsConvergentSeries.killCompl {τ : Type*} [Fintype τ] [DecidableEq τ] (e : σ ↪ τ)
    {G : MvPowerSeries τ ℂ} (hG : IsConvergentSeries G) :
    IsConvergentSeries (MvPowerSeries.killCompl e G) := by
  obtain ⟨R, hR0, hR⟩ := hG
  refine ⟨R, hR0, (hR.comp_injective (Finsupp.embDomain_injective e)).congr fun d ↦ ?_⟩
  simp [coeff_killCompl, multiDeg_embDomain]

/-- Cancelling a monomial factor preserves convergence. -/
theorem IsConvergentSeries.of_monomial_mul (n : σ →₀ ℕ) {G : MvPowerSeries σ ℂ}
    (h : IsConvergentSeries (monomial n (1 : ℂ) * G)) : IsConvergentSeries G := by
  obtain ⟨R, hR0, hR⟩ := h
  refine ⟨R, hR0, ((hR.comp_injective (add_right_injective n)).mul_left
    (R ^ multiDeg n)⁻¹).congr fun d ↦ ?_⟩
  simp only [Function.comp_apply, coeff_add_monomial_mul, one_mul, multiDeg_add, pow_add]
  field_simp

/-- The inverse of a convergent unit converges. -/
theorem IsConvergentSeries.invOfUnit {P : MvPowerSeries σ ℂ} (hP : IsConvergentSeries P)
    (u : ℂˣ) (hu : constantCoeff P = u) : IsConvergentSeries (MvPowerSeries.invOfUnit P u) := by
  obtain ⟨R, hR⟩ := hP
  have hf := evalPolydisc_analyticAt hR 0
  have hf0 : evalPolydisc P 0 0 ≠ 0 := by
    rw [evalPolydisc_self, coeff_zero_eq_constantCoeff_apply, hu]; exact u.ne_zero
  have hg := hf.inv hf0
  have hfg : taylorMvSeries (evalPolydisc P 0 * (evalPolydisc P 0)⁻¹) 0 = 1 := by
    refine (taylorMvSeries_congr ?_).trans (taylorMvSeries_one (σ := σ) 0)
    filter_upwards [hf.continuousAt.eventually_ne hf0] with x hx
    simp [hx]
  rw [taylorMvSeries_mul hf hg, taylorMvSeries_evalPolydisc hR] at hfg
  have hinv := mul_invOfUnit P u hu
  have : MvPowerSeries.invOfUnit P u = taylorMvSeries (evalPolydisc P 0)⁻¹ 0 := by
    calc MvPowerSeries.invOfUnit P u
        = (taylorMvSeries (evalPolydisc P 0)⁻¹ 0 * P) * MvPowerSeries.invOfUnit P u := by
          rw [mul_comm _ P, hfg, one_mul]
      _ = _ := by rw [mul_assoc, hinv, mul_one]
  rw [this]
  exact isConvergentSeries_taylorMvSeries hg

/-! ### Monomial partitions -/

/-- A convergent series whose monomials each use only the variables of one of finitely
many sets splits into convergent pieces with those supports, on the same polydisc. -/
theorem exists_convergent_partition {ι : Type*} [Fintype ι] (s : ι → Finset σ)
    {F : MvPowerSeries σ ℂ} {R : ℝ} (hF : HasPolydiscRadius F R)
    (hcov : ∀ α, coeff α F ≠ 0 → ∃ i, α.support ⊆ s i) :
    ∃ G : ι → MvPowerSeries σ ℂ, F = ∑ i, G i ∧
      ∀ i, HasPolydiscRadius (G i) R ∧ FormalSupported (s i) (G i) := by
  classical
  let sel : (σ →₀ ℕ) → Option ι := fun α ↦
    if h : ∃ i, α.support ⊆ s i then some h.choose else none
  let G : ι → MvPowerSeries σ ℂ := fun i α ↦ if sel α = some i then coeff α F else 0
  have hG : ∀ i α, coeff α (G i) = if sel α = some i then coeff α F else 0 := fun _ _ ↦ rfl
  refine ⟨G, ?_, fun i ↦ ⟨hF.of_norm_le fun α ↦ ?_, fun α hα ↦ ?_⟩⟩
  · ext α
    rw [map_sum]
    simp only [hG]
    cases hs : sel α with
    | none =>
      simp only [reduceCtorEq, ite_false, sum_const_zero]
      by_contra h
      obtain ⟨i, hi⟩ := hcov α h
      have : sel α ≠ none := by simp [sel, show ∃ i, α.support ⊆ s i from ⟨i, hi⟩]
      exact this hs
    | some j => simp
  · rw [hG]; split_ifs <;> simp
  · rw [hG] at hα
    split_ifs at hα with h
    · simp only [sel] at h
      split_ifs at h with h'
      · exact Option.some_injective _ h ▸ h'.choose_spec
    · exact absurd rfl hα

/-- Convergent version of `exists_convergent_partition` for a formal finite sum. -/
theorem exists_convergent_partition_of_sum {ι : Type*} [Fintype ι] (s : ι → Finset σ)
    {F : MvPowerSeries σ ℂ} (hF : IsConvergentSeries F) (g : ι → MvPowerSeries σ ℂ)
    (hsum : F = ∑ i, g i) (hg : ∀ i, FormalSupported (s i) (g i)) :
    ∃ G : ι → MvPowerSeries σ ℂ, F = ∑ i, G i ∧
      ∀ i, IsConvergentSeries (G i) ∧ FormalSupported (s i) (G i) := by
  obtain ⟨R, hR⟩ := hF
  obtain ⟨G, hG, hGi⟩ := exists_convergent_partition s hR fun α hα ↦ by
    rw [hsum, map_sum] at hα
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hα
    exact ⟨i, hg i α hi⟩
  exact ⟨G, hG, fun i ↦ ⟨⟨R, (hGi i).1⟩, (hGi i).2⟩⟩

/-! ### Holomorphic Miwa cell rigidity -/

section Cell

open FormalCell

/-- **Convergent formal Miwa rigidity.** If the formal one-form converges, the six
square-face potentials can be chosen convergent. -/
theorem convergent_miwa_rigidity {F : Series ℂ} {p : Fin 8 → Series ℂ} (k : Fin 4 → ℂ)
    (hk : ∀ i, k i ≠ 0) (hF : Normalized F (tripleMiwaH k)) (hp : FormalCell.Supported p)
    (hc : Closed F p) (hconv : ∀ v, IsConvergentSeries (p v)) :
    ∃ m : Face → Series ℂ, (∀ f, IsConvergentSeries (m f) ∧ OnFace f (m f)) ∧
      ∀ v, MvPowerSeries.pderiv v (∑ f, m f) = p v := by
  obtain ⟨M, ⟨m₀, hM, hm₀⟩, hgrad⟩ := miwa_formal_rigidity_unconditional k hk hF hp hc
  have hMc : IsConvergentSeries M :=
    isConvergentSeries_of_pderiv fun i ↦ (hgrad i).symm ▸ hconv i
  obtain ⟨G, hG, hGi⟩ := exists_convergent_partition_of_sum (fun f : Face ↦ f.val) hMc m₀ hM hm₀
  exact ⟨G, hGi, fun v ↦ hG ▸ hgrad v⟩

theorem analyticAt_fderiv_apply {f : (σ → ℂ) → ℂ} {a : σ → ℂ} (hf : AnalyticAt ℂ f a)
    (v : σ → ℂ) : AnalyticAt ℂ (fun x ↦ fderiv ℂ f x v) a :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

/-- **Holomorphic Miwa cell rigidity** (`thm:miwa-oct`, part 1). Let `F` have a normalized
Miwa Taylor series with nonzero Hessian parameters, and let `p` be a holomorphic one-form
near `0` whose Taylor series is supported on the six squares and closed on `F = 0`. Then
`p` is, near `0`, the gradient of a sum of six holomorphic functions, each depending only
on the variables of its square. -/
theorem holomorphic_miwa_cell_rigidity {F : (Fin 8 → ℂ) → ℂ} {p : Fin 8 → (Fin 8 → ℂ) → ℂ}
    (k : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (hF : Normalized (taylorMvSeries F 0) (tripleMiwaH k)) (hpa : ∀ v, AnalyticAt ℂ (p v) 0)
    (hp : FormalCell.Supported fun v ↦ taylorMvSeries (p v) 0)
    (hc : Closed (taylorMvSeries F 0) fun v ↦ taylorMvSeries (p v) 0) :
    ∃ Mf : Face → (Fin 8 → ℂ) → ℂ, (∀ f, AnalyticAt ℂ (Mf f) 0 ∧ DependsOn (Mf f) (faceSet f)) ∧
      ∀ v, (fun x ↦ fderiv ℂ (∑ f, Mf f) x (Pi.single v 1)) =ᶠ[𝓝 0] p v := by
  obtain ⟨m, hm, hgrad⟩ := convergent_miwa_rigidity k hk hF hp hc
    fun v ↦ isConvergentSeries_taylorMvSeries (hpa v)
  choose R hR using fun f ↦ (hm f).1
  have han : ∀ f, AnalyticAt ℂ (evalPolydisc (m f) 0) 0 := fun f ↦ evalPolydisc_analyticAt (hR f) 0
  refine ⟨fun f ↦ evalPolydisc (m f) 0, fun f ↦ ⟨han f, dependsOn_evalPolydisc
    (fun α hα ↦ Finset.coe_subset.mpr ((hm f).2 α hα)) 0⟩, fun v ↦ ?_⟩
  have hMa : AnalyticAt ℂ (∑ f, evalPolydisc (m f) 0) 0 :=
    Finset.analyticAt_sum _ fun f _ ↦ han f
  refine eventuallyEq_of_taylorMvSeries_eq (analyticAt_fderiv_apply hMa _) (hpa v) ?_
  rw [taylorMvSeries_fderiv_basis hMa, taylorMvSeries_sum _ fun f _ ↦ han f, ← hgrad v]
  simp only [fun f ↦ taylorMvSeries_evalPolydisc (hR f) (0 : Fin 8 → ℂ)]

end Cell

/-! ### Holomorphic division by a squared smooth hypersurface equation -/

/-- The Taylor series of a coordinate function. -/
theorem taylorMvSeries_coord (a : σ → ℂ) (i : σ) :
    taylorMvSeries (fun x ↦ x i) a = C (a i) + X i := by
  refine taylorMvSeries_eq_of_eventuallyEq
    ((hasPolydiscRadius_C (a i) one_pos).add (hasPolydiscRadius_X i one_pos))
    (Eventually.of_forall fun x ↦ ?_)
  have hR : (0 : ℝ) < ‖x - a‖ + 1 := by positivity
  rw [evalPolydisc_add (hasPolydiscRadius_C _ hR) (hasPolydiscRadius_X i hR) (by linarith),
    evalPolydisc_C, evalPolydisc_eq, tsum_eq_single (Finsupp.single i 1) fun α hα ↦ by
      simp [coeff_X, hα]]
  simp [coeff_X, mono, Finsupp.single_apply]

/-- The linear Taylor coefficients are the partial derivatives at the centre. -/
theorem coeff_single_taylorMvSeries {f : (σ → ℂ) → ℂ} {a : σ → ℂ} (hf : AnalyticAt ℂ f a)
    (i : σ) : coeff (Finsupp.single i 1) (taylorMvSeries f a) = fderiv ℂ f a (Pi.single i 1) := by
  have h := coeff_zero_taylorMvSeries (analyticAt_fderiv_apply hf (Pi.single i 1))
  rw [taylorMvSeries_fderiv_basis hf, coeff_pderiv] at h
  simpa using h

/-- **Holomorphic division by a smooth coordinate square.** Let `q` vanish at `a` with a
nonzero partial derivative there. If the Taylor series of `h` is formally divisible by the
square of that of `q`, then the formal quotient converges and is the Taylor series of a
holomorphic germ `g` with `h = q ^ 2 * g` near `a`. -/
theorem analyticAt_div_sq_of_formal_div {h q : (σ → ℂ) → ℂ} {a : σ → ℂ}
    (hh : AnalyticAt ℂ h a) (hq : AnalyticAt ℂ q a) (hqa : q a = 0) {i₀ : σ}
    (hd : fderiv ℂ q a (Pi.single i₀ 1) ≠ 0) {G : MvPowerSeries σ ℂ}
    (hG : taylorMvSeries h a = taylorMvSeries q a ^ 2 * G) :
    IsConvergentSeries G ∧ ∃ g : (σ → ℂ) → ℂ, AnalyticAt ℂ g a ∧ taylorMvSeries g a = G ∧
      h =ᶠ[𝓝 a] fun x ↦ q x ^ 2 * g x := by
  set e : σ → ℂ := Pi.single i₀ 1
  -- the straightening map replaces the coordinate `i₀` by `q + a i₀`
  let Φ : (σ → ℂ) → (σ → ℂ) := fun x ↦ x + (q x - (x i₀ - a i₀)) • e
  have hΦi : ∀ x, Φ x i₀ = q x + a i₀ := fun x ↦ by simp [Φ, e]; ring
  have hΦa : Φ a = a := by simp [Φ, hqa]
  have hproj : AnalyticAt ℂ (fun x : σ → ℂ ↦ x i₀) a :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i₀).analyticAt a
  have hΦan : AnalyticAt ℂ Φ a :=
    analyticAt_id.add ((hq.sub (hproj.sub analyticAt_const)).smul analyticAt_const)
  let D : (σ → ℂ) →L[ℂ] (σ → ℂ) := ContinuousLinearMap.id ℂ _ +
    (fderiv ℂ q a - ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i₀).smulRight e
  have hΦD : HasFDerivAt Φ D a := (hasFDerivAt_id a).add
    ((hq.differentiableAt.hasFDerivAt.sub
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i₀).hasFDerivAt.sub_const
        (a i₀))).smul_const e)
  have hDinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hjz : ∀ j, j ≠ i₀ → v j = 0 := fun j hj ↦ by
      simpa [D, e, hj] using congrFun hv j
    have hv' : v = v i₀ • e := funext fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [e]
      · simp [e, hj, hjz j hj]
    have h0 : fderiv ℂ q a v = 0 := by simpa [D, e] using congrFun hv i₀
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at h0
    rw [hv', h0.resolve_right hd, zero_smul]
  let E : (σ → ℂ) ≃L[ℂ] (σ → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (D : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) hDinj).toContinuousLinearEquiv
  have hE : HasFDerivAt Φ (E : (σ → ℂ) →L[ℂ] (σ → ℂ)) a :=
    hΦD.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hΦc : ContDiffAt ℂ ω Φ a := hΦan.contDiffAt
  have hS := hΦc.hasStrictFDerivAt hE hn
  set Ψ := hΦc.localInverse hE hn with hΨdef
  have hΨa : Ψ a = a := by
    have := hΦc.localInverse_apply_image hE hn; rwa [hΦa] at this
  have hΨan : AnalyticAt ℂ Ψ a := by
    have := (hΦc.to_localInverse hE hn).analyticAt; rwa [hΦa] at this
  have hright : ∀ᶠ y in 𝓝 a, Φ (Ψ y) = y := by
    have := hS.eventually_right_inverse; rwa [hΦa] at this
  have hleft : ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := hS.eventually_left_inverse
  -- the straightened numerator
  have hP0 : ∀ i, constantCoeff (taylorMvSeries (fun z ↦ Ψ z i - a i) a) = 0 := fun i ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_taylorMvSeries (f := fun z ↦ Ψ z i - a i)
      (((analyticAt_pi_iff.mp hΨan) i).sub analyticAt_const), hΨa, sub_self]
  have hsub := hasSubst_of_constantCoeff_zero hP0
  have hcoord : AnalyticAt ℂ (fun y : σ → ℂ ↦ y i₀ - a i₀) a := hproj.sub analyticAt_const
  have hc2 : taylorMvSeries (fun y : σ → ℂ ↦ y i₀ - a i₀) a = X i₀ := by
    rw [show (fun y : σ → ℂ ↦ y i₀ - a i₀) = (fun y ↦ y i₀) - fun _ ↦ a i₀ from rfl,
      taylorMvSeries_sub hproj analyticAt_const, taylorMvSeries_coord, taylorMvSeries_const,
      add_sub_cancel_left]
  have hqΨ : taylorMvSeries (q ∘ Ψ) a = X i₀ := by
    rw [← hc2]
    refine taylorMvSeries_congr ?_
    filter_upwards [hright] with y hy
    have := hΦi (Ψ y); rw [hy] at this
    simp only [Function.comp_apply]; linear_combination -this
  have hhΨ : taylorMvSeries (h ∘ Ψ) a = X i₀ ^ 2 *
      MvPowerSeries.subst (fun i ↦ taylorMvSeries (fun z ↦ Ψ z i - a i) a) G := by
    rw [taylorMvSeries_comp hΨan hΨa hh, hG, ← coe_substAlgHom hsub, map_mul, map_pow,
      coe_substAlgHom, ← taylorMvSeries_comp hΨan hΨa hq, hqΨ]
  set G' := MvPowerSeries.subst (fun i ↦ taylorMvSeries (fun z ↦ Ψ z i - a i) a) G
  have hG'c : IsConvergentSeries G' := by
    refine IsConvergentSeries.of_monomial_mul (Finsupp.single i₀ 2) ?_
    rw [← X_pow_eq, ← hhΨ]
    exact isConvergentSeries_taylorMvSeries (hh.comp_of_eq hΨan hΨa)
  obtain ⟨R, hR⟩ := hG'c
  set g' := evalPolydisc G' a
  have hg'an : AnalyticAt ℂ g' a := evalPolydisc_analyticAt hR a
  have hstr : h ∘ Ψ =ᶠ[𝓝 a] fun y ↦ (y i₀ - a i₀) ^ 2 * g' y := by
    refine eventuallyEq_of_taylorMvSeries_eq (hh.comp_of_eq hΨan hΨa)
      ((hcoord.pow 2).mul hg'an) ?_
    rw [hhΨ, show (fun y : σ → ℂ ↦ (y i₀ - a i₀) ^ 2 * g' y) =
      ((fun y : σ → ℂ ↦ y i₀ - a i₀) * fun y ↦ y i₀ - a i₀) * g' from funext fun y ↦ by
        simp [sq], taylorMvSeries_mul (hcoord.mul hcoord) hg'an,
      taylorMvSeries_mul hcoord hcoord, hc2, taylorMvSeries_evalPolydisc hR, sq]
  have hΦt : Tendsto Φ (𝓝 a) (𝓝 a) := by
    have := hΦan.continuousAt.tendsto; rwa [hΦa] at this
  have hgan : AnalyticAt ℂ (g' ∘ Φ) a := hg'an.comp_of_eq hΦan hΦa
  have heq : h =ᶠ[𝓝 a] fun x ↦ q x ^ 2 * (g' ∘ Φ) x := by
    filter_upwards [hleft, hΦt.eventually hstr] with x hx hx'
    simp only [Function.comp_apply] at hx' ⊢
    rw [hx] at hx'
    rw [hx', hΦi, add_sub_cancel_right]
  have hTg : taylorMvSeries (g' ∘ Φ) a = G := by
    have h1 : taylorMvSeries h a = taylorMvSeries q a ^ 2 * taylorMvSeries (g' ∘ Φ) a := by
      rw [taylorMvSeries_congr heq, show (fun x ↦ q x ^ 2 * (g' ∘ Φ) x) = (q * q) * (g' ∘ Φ)
        from funext fun x ↦ by simp [sq], taylorMvSeries_mul (hq.mul hq) hgan,
        taylorMvSeries_mul hq hq, sq]
    have hq0 : taylorMvSeries q a ≠ 0 := fun h0 ↦ hd (by
      rw [← coeff_single_taylorMvSeries hq, h0, map_zero])
    rw [hG] at h1
    exact (mul_left_cancel₀ (pow_ne_zero 2 hq0) h1).symm
  exact ⟨hTg ▸ isConvergentSeries_taylorMvSeries hgan, g' ∘ Φ, hgan, hTg, heq⟩

/-- Series form of the division lemma: a convergent series which is formally the square of
a convergent series with a nonzero linear coefficient times a quotient has a convergent
quotient. -/
theorem IsConvergentSeries.of_sq_mul {H Q G : MvPowerSeries σ ℂ} (hH : IsConvergentSeries H)
    (hQ : IsConvergentSeries Q) (hQ0 : coeff 0 Q = 0) {i₀ : σ}
    (hQ1 : coeff (Finsupp.single i₀ 1) Q ≠ 0) (h : H = Q ^ 2 * G) : IsConvergentSeries G := by
  obtain ⟨R, hR⟩ := hH
  obtain ⟨R', hR'⟩ := hQ
  have hqan := evalPolydisc_analyticAt hR' 0
  refine (analyticAt_div_sq_of_formal_div (evalPolydisc_analyticAt hR 0) hqan
    (by rw [evalPolydisc_self, hQ0]) (i₀ := i₀) ?_ (G := G) ?_).1
  · rwa [← coeff_single_taylorMvSeries hqan, taylorMvSeries_evalPolydisc hR']
  · rw [taylorMvSeries_evalPolydisc hR, taylorMvSeries_evalPolydisc hR', h]

/-! ### Convergence of the concrete BKP charts at `τ ≡ 1` -/

section BKP

open FormalCorner FormalBKPCharts

theorem isConvergentSeries_embed (f : Fin 8) {R : FormalCell.Series ℂ}
    (hR : IsConvergentSeries R) : IsConvergentSeries (embed f R) := by
  rw [embed_eq_subst]
  refine hR.subst (fun i ↦ ?_) fun i ↦ (IsConvergentSeries.C _).mul (IsConvergentSeries.X _)
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [faceVariables]

theorem isConvergentSeries_retract (f : Fin 8) {R : Ambient ℂ} (hR : IsConvergentSeries R) :
    IsConvergentSeries (retract f R) := by
  simp only [retract, AlgHom.comp_apply, rescaleAlgHom_apply]
  exact (hR.killCompl _).rescale _

theorem isConvergentSeries_completion {x : Fin 11 → FormalCorner.Star ℂ} {u : FormalCorner.Star ℂ}
    (hx : ∀ i, IsConvergentSeries (x i)) (hu : IsConvergentSeries u) (n : Fin 16) :
    IsConvergentSeries (completion x u n) := by
  have h3 : ∀ a b c d e f, IsConvergentSeries ((x a * x b - x c * x d + x e * x f) * u) :=
    fun a b c d e f ↦ ((((hx a).mul (hx b)).sub ((hx c).mul (hx d))).add
      ((hx e).mul (hx f))).mul hu
  unfold completion
  fin_cases n
  exacts [hx 0, hx 1, hx 2, hx 5, hx 3, hx 6, hx 8, h3 1 8 2 6 3 5, hx 4, hx 7, hx 9,
    h3 1 9 2 7 4 5, hx 10, h3 1 10 3 7 4 6, h3 2 10 3 9 4 8, h3 5 10 6 9 7 8]

/-- The completed Pfaffian tau series converge: the only inverse is that of `1 + X 0`. -/
theorem isConvergentSeries_tau (n : Fin 16) : IsConvergentSeries (tau (K := ℂ) n) := by
  have hi : ∀ i, IsConvergentSeries (initial (K := ℂ) i) :=
    fun i ↦ IsConvergentSeries.one.add (IsConvergentSeries.X i)
  exact isConvergentSeries_completion hi ((hi 0).invOfUnit 1 (by simp [initial])) n

theorem isConvergentSeries_pull (v : CubeVertex) {R : Ambient ℂ} (hR : IsConvergentSeries R) :
    IsConvergentSeries (pull v R) := by
  change IsConvergentSeries (substAlgHom _ R)
  rw [substAlgHom_apply]
  refine hR.subst (fun w ↦ ?_) fun w ↦ (isConvergentSeries_tau _).sub IsConvergentSeries.one
  rw [coeff_zero_eq_constantCoeff_apply, chartVariables_constant]

theorem isConvergentSeries_starTerm {L : Fin 8 → FormalCell.Series ℂ}
    (hL : ∀ f, IsConvergentSeries (L f)) (v : CubeVertex) (l : Fin 4) :
    IsConvergentSeries (starTerm data coordinates charts L v l) :=
  ((isConvergentSeries_pull v ((isConvergentSeries_embed _ (hL _)).pderiv v)).smul _).smul _

/-- The BKP equation is a polynomial with zero constant term and nonzero linear term. -/
theorem equation_convergent : IsConvergentSeries (equation (K := ℂ)) :=
  isConvergentSeries_coe _

theorem coeff_zero_equation : coeff 0 (equation (K := ℂ)) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]; exact equation_normalized.constant

theorem coeff_single_equation : coeff (Finsupp.single 0 1) (equation (K := ℂ)) ≠ 0 := by
  have h := (equation_normalized (K := ℂ)).slope 0
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add] at h
  intro h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- **Convergent formal BKP corner rigidity at `τ ≡ 1`.** If the eight local formal
densities converge and satisfy the sixteen formal corner equations, then the square-local
formal two-cochain and the quotients by the squared face equations in
`formalBKP_corner_no_go_concrete` can be chosen convergent. -/
theorem convergent_bkp_corner_rigidity (L : Fin 8 → FormalCell.Series ℂ)
    (hL : ∀ f, IsConvergentSeries (L f))
    (hcorner : CornerEquations data coordinates charts L) :
    ∃ (m : TwoFace → Ambient ℂ) (c : Fin 8 → ℂ) (g : Fin 8 → FormalCell.Series ℂ),
      (∀ q, IsConvergentSeries (m q) ∧
        StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      (∀ f, IsConvergentSeries (g f)) ∧
      ∀ f, embed f (L f) =
        StencilExactnessSeries.boundaryTwo (K := ℂ) m (facet f) + C (c f) +
          (embed f equation) ^ 2 * embed f (g f) := by
  classical
  have hs := corners_separate data coordinates charts L (cornerLocality L) hcorner
  -- convergent Stanley–Reisner separation of every chart corner term
  have hsep : ∀ v l, ∃ G : Fin 3 → FormalCorner.Star ℂ, starTerm data coordinates charts L v l = ∑ j, G j ∧
      ∀ j, IsConvergentSeries (G j) ∧ FormalSupported (formalBKPLowerFace l j) (G j) :=
    fun v l ↦ by
      obtain ⟨g, hg, hgs⟩ := hs v l
      exact exists_convergent_partition_of_sum _ (isConvergentSeries_starTerm hL v l) g hg hgs
  choose G hGsum hG using hsep
  -- convergent square lifts of the separated pieces
  have hlift : ∀ f i (j : Fin 3), ∃ (F : FormalCell.Face) (r : FormalCell.Series ℂ),
      i ∈ F.val ∧ FormalCell.OnFace F r ∧ IsConvergentSeries r ∧
        pull (slot f i) (embed f r) = G (slot f i) (facet f).1 j := fun f i j ↦ by
    obtain ⟨F, hi, hF⟩ := square_geometry f i j
    have hsj : FormalSupported (F.val.image (slot f))
        (rename (free (slot f i)) (G (slot f i) (facet f).1 j)) := by
      rw [hF]; exact rename_supported _ _ _ (hG _ _ j).2
    have hf : StencilExactnessSeries.Supported (threeFaceVertices (facet f))
        (rename (free (slot f i)) (G (slot f i) (facet f).1 j)) := by
      intro d hd w hw
      obtain ⟨k, _, rfl⟩ := mem_image.mp (hsj d hd hw)
      rw [← (slots f).2]
      exact ⟨k, rfl⟩
    exact ⟨F, retract f _, hi, retract_square_supported f F _ hsj,
      isConvergentSeries_retract f ((hG _ _ j).1.rename _),
      (congrArg (pull (slot f i)) (embed_retract f _ hf)).trans (free_identity _ _)⟩
  choose F r hiF hrF hrc hre using hlift
  let sc : Fin 8 → Fin 8 → ℂ := fun f i ↦ derivativeScale (coordinates (K := ℂ)) f i (facet f).1
  let p : Fin 8 → Fin 8 → FormalCell.Series ℂ := fun f i ↦ ∑ j, (sc f i)⁻¹ • r f i j
  have hpc : ∀ f i, IsConvergentSeries (p f i) := fun f i ↦
    IsConvergentSeries.sum _ fun j _ ↦ (hrc f i j).smul _
  have hpsupp : ∀ f, FormalCell.Supported (p f) := fun f ↦
    supported_slot_sum (F f) (fun i j ↦ (sc f i)⁻¹ • r f i j) (fun i j ↦ hiF f i j)
      fun i j ↦ formalSupported_smul (hrF f i j) _
  have hdiv : ∀ f i, equation ∣ pderiv i (L f) - p f i := fun f i ↦ by
    have hl := slot_incident (coordinates (K := ℂ)) f i
    have hc : sc f i ≠ 0 := derivativeScale_ne (coordinates (K := ℂ)) f i (facet f).1
    apply face_restriction_kernel data coordinates charts f i
    change pull (slot f i) (embed f (pderiv i (L f) - p f i)) = 0
    rw [map_sub, map_sub, map_sum, map_sum]
    simp only [map_smul, hre]
    apply sub_eq_zero.mpr
    have hg' : sc f i • pull (slot f i) (embed f (pderiv i (L f))) =
        ∑ j, G (slot f i) (facet f).1 j := by
      rw [← hGsum]; exact (starTerm_slot data coordinates charts L f i _ hl).symm
    have hscaled := congrArg (fun x ↦ (sc f i)⁻¹ • x) hg'
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_sum] using hscaled
  -- convergent Miwa cell potentials on each face
  have hcell : ∀ f, ∃ m : FormalCell.Face → FormalCell.Series ℂ,
      (∀ F, IsConvergentSeries (m F) ∧ FormalCell.OnFace F (m F)) ∧
        ∀ i, pderiv i (∑ F, m F) = p f i := fun f ↦
    convergent_miwa_rigidity kappa ((data (K := ℂ)).kappa_ne f) equation_normalized (hpsupp f)
      (representatives_closed _ _ _ (hdiv f)) (hpc f)
  choose mF hmF hgrad using hcell
  let M : Fin 8 → FormalCell.Series ℂ := fun f ↦ ∑ F, mF f F
  have hMpot : ∀ f, FormalCell.Potential (M f) := fun f ↦ ⟨mF f, rfl, fun F ↦ (hmF f F).2⟩
  have hMc : ∀ f, IsConvergentSeries (M f) := fun f ↦
    IsConvergentSeries.sum _ fun F _ ↦ (hmF f F).1
  have hLM : ∀ f i, (data (K := ℂ)).equation f ∣ pderiv i (L f - M f) := fun f i ↦ by
    rw [map_sub, hgrad]; exact hdiv f i
  obtain ⟨C₀, hC₀⟩ := potential_action_constant data coordinates charts L M hMpot hLM hcorner
  -- a holomorphic primitive of the closed ambient potential cochain
  let f₀ : ThreeFace := (0, false)
  let e : ThreeFace → ℂ := fun f ↦ if f = f₀ then faceSign (K := ℂ) f₀ * C₀ else 0
  let N : ThreeFace → Ambient ℂ := fun f ↦ ambientFaces coordinates M f - C (e f)
  have hNc : ∀ f, IsConvergentSeries (N f) := fun f ↦
    (isConvergentSeries_embed _ (hMc _)).sub (IsConvergentSeries.C _)
  have hNloc : ∀ f, StencilExactnessSeries.Supported (threeFaceVertices f) (N f) := fun f ↦
    StencilExactnessSeries.supported_sub (by
      have := embed_local (K := ℂ) (faceEquiv.symm f) (M (faceEquiv.symm f))
      rw [facet_inverse] at this
      exact this)
      (StencilExactnessSeries.supported_C _ _)
  have hNtop : StencilExactnessSeries.boundaryTop (K := ℂ) N = 0 := by
    have he : ∑ f, faceSign (K := ℂ) f • (C (e f) : Ambient ℂ) = C C₀ := by
      rw [Finset.sum_eq_single f₀ (fun f _ hf ↦ by simp [e, hf]) (by simp)]
      simp only [e, ↓reduceIte, smul_eq_C_mul, ← map_mul, ← mul_assoc, faceSign_sq, one_mul]
    unfold StencilExactnessSeries.boundaryTop at hC₀ ⊢
    simp only [N, smul_sub, sum_sub_distrib, hC₀, he, sub_self]
  choose Rn hRn using hNc
  let Nf : ThreeFace → (CubeVertex → ℂ) → ℂ := fun f ↦ evalPolydisc (N f) 0
  have hNan : ∀ f, AnalyticAt ℂ (Nf f) 0 := fun f ↦ evalPolydisc_analyticAt (hRn f) 0
  have hNT : ∀ f, taylorMvSeries (Nf f) 0 = N f := fun f ↦ taylorMvSeries_evalPolydisc (hRn f) 0
  have hdtop : d_top Nf =ᶠ[𝓝 0] 0 := by
    refine eventuallyEq_of_taylorMvSeries_eq
      (Finset.analyticAt_sum _ fun f _ ↦ (hNan f).const_smul) analyticAt_const ?_
    rw [d_top, taylorMvSeries_sum _ fun f _ ↦ (hNan f).const_smul, taylorMvSeries_zero, ← hNtop,
      StencilExactnessSeries.boundaryTop]
    exact sum_congr rfl fun f _ ↦ by rw [taylorMvSeries_smul _ (hNan f), hNT]
  obtain ⟨mf, hmloc, hman, hdh⟩ := holomorphic_stencil_exactness 0 Nf
    (fun f ↦ dependsOn_evalPolydisc (hNloc f) 0) hNan hdtop
  let ms : TwoFace → Ambient ℂ := fun q ↦ taylorMvSeries (mf q) 0
  have hms : ∀ f, StencilExactnessSeries.boundaryTwo (K := ℂ) ms f = N f := fun f ↦ by
    rw [← taylorMvSeries_d_h hman f, taylorMvSeries_congr (hdh f), hNT]
  -- convergent quotients by the squared face equation
  have hsq : ∀ f, ∃ (c : ℂ) (g : FormalCell.Series ℂ), L f - M f = C c + equation ^ 2 * g :=
    fun f ↦ face_square_division data (inverseChainRule data) f (L f - M f) (hLM f)
  choose c g hcg using hsq
  have hgc : ∀ f, IsConvergentSeries (g f) := fun f ↦
    IsConvergentSeries.of_sq_mul (((hL f).sub (hMc f)).sub (IsConvergentSeries.C (c f)))
      equation_convergent coeff_zero_equation coeff_single_equation (by rw [hcg f]; ring)
  refine ⟨ms, fun f ↦ e (facet f) + c f, g, fun q ↦
    ⟨isConvergentSeries_taylorMvSeries (hman q), supported_taylorMvSeries (hman q) (hmloc q)⟩,
    hgc, fun f ↦ ?_⟩
  have hL' : L f = M f + C (c f) + equation ^ 2 * g f := by linear_combination hcg f
  have hN' : StencilExactnessSeries.boundaryTwo (K := ℂ) ms (facet f) =
      embed f (M f) - C (e (facet f)) := by
    rw [hms]; simp only [N, ambientFaces, inverse_facet]; rfl
  have hconst : embed f (C (c f)) = C (c f) := (embed f).commutes (c f)
  rw [hL', hN']
  simp only [map_add, map_mul, map_pow, hconst]
  ring

/-- Taylor series of the BKP quadric in analytic arguments. -/
theorem taylorMvSeries_quadric {a : σ → ℂ} {u : Fin 8 → (σ → ℂ) → ℂ}
    (hu : ∀ i, AnalyticAt ℂ (u i) a) :
    taylorMvSeries (fun x ↦ quadric fun i ↦ u i x) a = quadric fun i ↦ taylorMvSeries (u i) a := by
  change taylorMvSeries (u 0 * u 7 - u 1 * u 6 + u 2 * u 5 - u 3 * u 4) a = _
  rw [taylorMvSeries_sub ((((hu 0).mul (hu 7)).sub ((hu 1).mul (hu 6))).add ((hu 2).mul (hu 5)))
      ((hu 3).mul (hu 4)),
    taylorMvSeries_add (((hu 0).mul (hu 7)).sub ((hu 1).mul (hu 6))) ((hu 2).mul (hu 5)),
    taylorMvSeries_sub ((hu 0).mul (hu 7)) ((hu 1).mul (hu 6)),
    taylorMvSeries_mul (hu 0) (hu 7), taylorMvSeries_mul (hu 1) (hu 6),
    taylorMvSeries_mul (hu 2) (hu 5), taylorMvSeries_mul (hu 3) (hu 4)]
  rfl

theorem analyticAt_quadric {a : σ → ℂ} {u : Fin 8 → (σ → ℂ) → ℂ}
    (hu : ∀ i, AnalyticAt ℂ (u i) a) : AnalyticAt ℂ (fun x ↦ quadric fun i ↦ u i x) a :=
  ((((hu 0).mul (hu 7)).sub ((hu 1).mul (hu 6))).add ((hu 2).mul (hu 5))).sub
    ((hu 3).mul (hu 4))

/-- **Holomorphic BKP corner rigidity at the constant torus point** (`thm:bkp-nogo` at
`τ ≡ 1`). Let `Λ` be face-local densities holomorphic near `τ ≡ 1`, whose Taylor series,
read in the normalized face coordinates, satisfy the sixteen formal corner equations in
the reflected Pfaffian star charts. Then, near `τ ≡ 1`, every face density is the
horizontal boundary of one holomorphic square-local two-cochain, plus a constant, plus the
squared BKP face equation times a holomorphic face-local function. -/
theorem holomorphic_bkp_corner_rigidity (Λ : ThreeFace → (CubeVertex → ℂ) → ℂ)
    (hΛ : IsThreeCochain Λ) (han : ∀ f, AnalyticAt ℂ (Λ f) 1)
    (hcorner : CornerEquations data coordinates charts
      fun f ↦ retract f (taylorMvSeries (Λ (facet f)) 1)) :
    ∃ m : TwoFace → (CubeVertex → ℂ) → ℂ, IsTwoCochain m ∧ (∀ q, AnalyticAt ℂ (m q) 1) ∧
      ∃ (c : Fin 8 → ℂ) (G : Fin 8 → (CubeVertex → ℂ) → ℂ),
        (∀ f, AnalyticAt ℂ (G f) 1 ∧ DependsOn (G f) (threeFaceVertices (facet f))) ∧
        ∀ f, Λ (facet f) =ᶠ[𝓝 1] fun τ ↦
          d_h m (facet f) τ + c f + (quadric fun i ↦ τ (slot f i)) ^ 2 * G f τ := by
  obtain ⟨ms, c, g, hms, hgc, hid⟩ := convergent_bkp_corner_rigidity _
    (fun f ↦ isConvergentSeries_retract f (isConvergentSeries_taylorMvSeries (han _))) hcorner
  choose Rm hRm using fun q ↦ (hms q).1
  choose Rg hRg using fun f ↦ isConvergentSeries_embed f (hgc f)
  have hman : ∀ q, AnalyticAt ℂ (evalPolydisc (ms q) 1) 1 :=
    fun q ↦ evalPolydisc_analyticAt (hRm q) 1
  have hGan : ∀ f, AnalyticAt ℂ (evalPolydisc (embed f (g f)) 1) 1 :=
    fun f ↦ evalPolydisc_analyticAt (hRg f) 1
  refine ⟨fun q ↦ evalPolydisc (ms q) 1, fun q ↦ dependsOn_evalPolydisc (hms q).2 1, hman, c,
    fun f ↦ evalPolydisc (embed f (g f)) 1,
    fun f ↦ ⟨hGan f, dependsOn_evalPolydisc (embed_local f (g f)) 1⟩, fun f ↦ ?_⟩
  have hcoord : ∀ w : CubeVertex, AnalyticAt ℂ (fun τ : CubeVertex → ℂ ↦ τ w) 1 := fun w ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : CubeVertex ↦ ℂ) w).analyticAt 1
  set Q : (CubeVertex → ℂ) → ℂ := fun τ ↦ quadric fun i ↦ τ (slot f i)
  have hQan : AnalyticAt ℂ Q 1 := analyticAt_quadric fun i ↦ hcoord _
  have hTQ : taylorMvSeries Q 1 = embed f equation := by
    rw [taylorMvSeries_quadric fun i ↦ hcoord _, embed_equation]
    simp only [taylorMvSeries_coord, Pi.one_apply, map_one]
  have hdh := analyticAt_d_h hman (facet f)
  have hrhs : (fun τ ↦ d_h (fun q ↦ evalPolydisc (ms q) 1) (facet f) τ + c f +
      Q τ ^ 2 * evalPolydisc (embed f (g f)) 1 τ) =
      d_h (fun q ↦ evalPolydisc (ms q) 1) (facet f) + (fun _ ↦ c f) +
        (Q * Q) * evalPolydisc (embed f (g f)) 1 := funext fun τ ↦ by simp [sq]
  rw [hrhs]
  refine eventuallyEq_of_taylorMvSeries_eq (han _)
    ((hdh.add analyticAt_const).add ((hQan.mul hQan).mul (hGan f))) ?_
  rw [← embed_retract f _ (supported_taylorMvSeries (han _) (hΛ _)), hid f,
    taylorMvSeries_add (hdh.add analyticAt_const) ((hQan.mul hQan).mul (hGan f)),
    taylorMvSeries_add hdh analyticAt_const, taylorMvSeries_mul (hQan.mul hQan) (hGan f),
    taylorMvSeries_mul hQan hQan, taylorMvSeries_d_h hman, taylorMvSeries_const, hTQ,
    taylorMvSeries_evalPolydisc (hRg f), sq]
  simp only [fun q ↦ taylorMvSeries_evalPolydisc (hRm q) (1 : CubeVertex → ℂ)]

end BKP

end IntegrableSystems.Variational.VBKP.Analytic

