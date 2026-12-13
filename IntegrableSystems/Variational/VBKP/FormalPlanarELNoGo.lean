module

public import IntegrableSystems.Variational.VBKP.FormalSeparation
public import IntegrableSystems.Variational.VBKP.FormalRigidityUnconditional
public import IntegrableSystems.Variational.VBKP.FormalStraightening
public import IntegrableSystems.Variational.VBKP.PlanarDivergenceSeries

/-!
# Formal strictly three-dimensional planar Euler–Lagrange rigidity

One autonomous density is used on all eight cubes, in the physical centred variables.
Diagonal normalization is performed only inside the cell-rigidity argument. The final
differences use the original physical variables and the prescribed four-slot face maps.

The geometric input `FormalPlanar.ChartLaws` concerns a family of 27 formal coordinate
series in the 19 non-corner variables. It fixes the free variables, requires zero constant
terms and cube locality, and solves the eight translates of the same equation. These are
density-independent chart laws; existence of such a family is not proved here. There is
no derivative-extension, closedness, potential, Taylor-division or exactness hypothesis.
All those steps are derived below. No analytic convergence is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace FormalPlanar

open Finset MvPowerSeries Finsupp
open scoped MvPowerSeries.WithPiTopology

noncomputable section

variable {K : Type*} [Field K]

/-- The physical eight-slot density ring. The slot order is `0,1,2,3,12,13,23,123`. -/
abbrev Cell (K : Type*) := MvPowerSeries (Fin 8) K

/-- Formal coordinates on the nineteen-dimensional solution germ. -/
abbrev Free (K : Type*) := MvPowerSeries FormalGrid3 K

/-- Inclusion of the nineteen non-corner sites in the full 27-site grid. -/
def freeEmbedding : FormalGrid3 ↪ Grid3 := ⟨Subtype.val, Subtype.val_injective⟩

/-- The eight physical slots of a translated cube are distinct. -/
def cubeEmbedding (c : CubeIdx) : Fin 8 ↪ Grid3 :=
  ⟨shiftCube c, (by decide : ∀ c, Function.Injective (shiftCube c)) c⟩

/-- The sole eliminated slot of cube `c`, opposite the central grid site. -/
def farSlot (c : CubeIdx) : Fin 8 := tripleAntipode (originSlot c)

/-- Exactly one slot of each cube is an outer grid corner. -/
theorem corner_slot : ∀ c : CubeIdx, ∀ i : Fin 8,
    isCorner (shiftCube c i) = true ↔ i = farSlot c := by decide

/-- Every differential slot of the autonomous density occurs at the grid centre. -/
theorem origin_surjective : Function.Surjective originSlot := by decide

/-- Actual local square corresponding to a reflected central square in the free chart. -/
def centralFace (c : CubeIdx) (j : Fin 3) : FormalCell.Face :=
  FormalCell.SlotTransport.localFace
    (![if c.2.2 = 1 then 4 else 5, if c.2.1 = 1 then 2 else 3,
      if c.1 = 1 then 0 else 1] j)

/-- The three reflected free-coordinate squares are exactly the local squares through
the differentiated slot. This finite identification includes all eight cubes. -/
theorem centralFace_geometry : ∀ c : CubeIdx, ∀ j : Fin 3,
    originSlot c ∈ (centralFace c j).val ∧
      ∀ u : FormalGrid3, u ∈ formalPlanarFace c j ↔
        ∃ i ∈ (centralFace c j).val, shiftCube c i = u.val := by
  decide +kernel

/-- A square containing the centre of a cube contains no outer grid corner. -/
theorem face_no_corner : ∀ c : CubeIdx, ∀ F : FormalCell.Face,
    originSlot c ∈ F.val → ∀ i ∈ F.val, isCorner (shiftCube c i) = false := by
  decide +kernel

private theorem rename_support {σ τ : Type*} (e : σ ↪ τ) (f : MvPowerSeries σ K) :
    ∀ d, coeff d (rename e f) ≠ 0 → (↑d.support : Set τ) ⊆ Set.range e := by
  intro d hd
  apply (mem_range_embDomain_iff e d).mp
  by_contra h
  apply hd
  apply coeff_rename_eq_zero
  rintro ⟨a, ha⟩
  exact h ⟨a, (embDomain_eq_mapDomain e a).trans ha⟩

private theorem rename_supported {σ τ : Type*} [DecidableEq τ]
    (e : σ ↪ τ) (s : Finset σ) (f : MvPowerSeries σ K)
    (hf : FormalSupported s f) : FormalSupported (s.image e) (rename e f) := by
  classical
  intro d hd
  obtain ⟨a, rfl⟩ := (mem_range_embDomain_iff e d).mpr (rename_support e f d hd)
  rw [coeff_embDomain_rename] at hd
  intro w hw
  rw [support_embDomain] at hw
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
  exact mem_image.mpr ⟨i, hf a hd hi, rfl⟩

private theorem derivative_supported {σ : Type*} (s : Finset σ)
    (f : MvPowerSeries σ K) (hf : FormalSupported s f) (v : σ) :
    FormalSupported s (pderiv v f) := by
  intro d hd w hw
  have hc : coeff (d + single v 1) f ≠ 0 := by
    intro hz
    exact hd (by simp [coeff_pderiv, hz])
  exact hf _ hc (support_mono (le_self_add : d ≤ d + single v 1) hw)

private theorem polynomial_chain {σ τ : Type*} [Fintype σ]
    (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (P : MvPolynomial σ K) (i : τ) :
    pderiv i (φ (P : MvPowerSeries σ K)) =
      ∑ j, φ (pderiv j (P : MvPowerSeries σ K)) * pderiv i (φ (X j)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      have hC : φ (C a) = C a := φ.commutes a
      simp [MvPolynomial.coe_C, hC]
  | add P Q hP hQ =>
      simp only [MvPolynomial.coe_add, map_add, hP, hQ, add_mul, sum_add_distrib]
  | mul_X P k hP =>
      have hx (j : σ) : pderiv j (X k : MvPowerSeries σ K) =
          if j = k then 1 else 0 := by
        split_ifs with h
        · subst j; exact pderiv_X_self
        · exact pderiv_X_of_ne (Ne.symm h)
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul,
        Derivation.leibniz, smul_eq_mul, hP, map_add, hx, add_mul, sum_add_distrib]
      simp only [apply_ite φ, map_one, map_zero, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
      rw [Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      ring

private theorem substitution_chain {σ τ : Type*} [Fintype σ]
    (a : σ → MvPowerSeries τ K) (ha : ∀ j, constantCoeff (a j) = 0)
    (f : MvPowerSeries σ K) (i : τ) :
    pderiv i (subst a f) = ∑ j, subst a (pderiv j f) * pderiv i (a j) := by
  let : UniformSpace K := ⊥
  have hs := hasSubst_of_constantCoeff_zero ha
  let φ := substAlgHom (R := K) hs
  have hφ : Continuous φ := by
    change Continuous (substAlgHom (R := K) hs)
    rw [coe_substAlgHom]
    exact continuous_subst hs
  have h : pderiv i (φ f) = ∑ j, φ (pderiv j f) * pderiv i (φ (X j)) := by
    refine WithPiTopology.denseRange_toMvPowerSeries.induction_on
      (p := fun f : MvPowerSeries σ K ↦ pderiv i (φ f) =
        ∑ j, φ (pderiv j f) * pderiv i (φ (X j))) f ?_ ?_
    · apply isClosed_eq ((FormalCorner.continuous_formal_pderiv i).comp hφ)
      exact continuous_finsetSum _ fun j _ ↦
        (hφ.comp (FormalCorner.continuous_formal_pderiv j)).mul continuous_const
    · exact fun P ↦ polynomial_chain φ P i
  simpa only [φ, substAlgHom_apply, subst_X hs] using h

/-- Minimal chart laws for 27 centred coordinates in the nineteen free variables.
Only the eight far-corner series are unknown: `free` fixes the other nineteen.
`cube_local` records dependence on the seven non-corner sites of each cube, for its
eight coordinate series. `solution` imposes the eight translates of the same `R`.
Existence of these density-independent data is an explicit remaining input. -/
structure ChartLaws (R : Cell K) (x : Grid3 → Free K) : Prop where
  centered : ∀ v, constantCoeff (x v) = 0
  free : ∀ u : FormalGrid3, x u.val = X u
  cube_local : ∀ c i, FormalSupported (formalPlanarStencil c) (x (shiftCube c i))
  solution : ∀ c, subst (x ∘ shiftCube c) R = 0

variable {R : Cell K} {x : Grid3 → Free K}

/-- Actual substitution homomorphism defined by the chart coordinate series. -/
def pull (T : ChartLaws R x) : MvPowerSeries Grid3 K →ₐ[K] Free K :=
  substAlgHom (hasSubst_of_constantCoeff_zero T.centered)

/-- Substituting a translated density uses precisely that cube's eight coordinates. -/
theorem pull_cube (T : ChartLaws R x) (c : CubeIdx) (f : Cell K) :
    pull T (rename (shiftCube c) f) = subst (x ∘ shiftCube c) f := by
  simp only [pull, substAlgHom_apply]
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp (shiftCube c))
    (hasSubst_of_constantCoeff_zero T.centered)]
  congr 1
  funext i
  exact subst_X (hasSubst_of_constantCoeff_zero T.centered) _

/-- All eight translated equation series vanish under the chart substitution. -/
theorem pull_solution (T : ChartLaws R x) (c : CubeIdx) :
    pull T (rename (shiftCube c) R) = 0 := by rw [pull_cube, T.solution]

/-- The chart is the identity on arbitrary series in the nineteen free variables. -/
theorem pull_free (T : ChartLaws R x) (f : Free K) :
    pull T (rename freeEmbedding f) = f := by
  simp only [pull, substAlgHom_apply]
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp freeEmbedding)
    (hasSubst_of_constantCoeff_zero T.centered)]
  have h : (fun i : FormalGrid3 ↦
      subst x (X (freeEmbedding i) : MvPowerSeries Grid3 K)) =
      (X : FormalGrid3 → Free K) := by
    funext i
    rw [subst_X (hasSubst_of_constantCoeff_zero T.centered)]
    exact T.free i
  simp only [Function.comp_apply]
  rw [h, subst_self]
  rfl

/-- Every translated local series restricts to its seven-site stencil. The coordinate
locality in `ChartLaws` suffices; locality of density derivatives is not assumed. -/
theorem pull_local [CharZero K] (T : ChartLaws R x) (c : CubeIdx) (f : Cell K) :
    FormalSupported (formalPlanarStencil c) (pull T (rename (shiftCube c) f)) := by
  rw [pull_cube]
  apply (formalSupported_iff_pderiv _ _).mpr
  intro v hv
  rw [substitution_chain (x ∘ shiftCube c) (fun i ↦ T.centered (shiftCube c i)) f v]
  apply sum_eq_zero
  intro i _
  simp only [Function.comp_apply]
  rw [formalSupported_pderiv_eq_zero (T.cube_local c i) hv, mul_zero]

/-- A series in the free-variable image is detected faithfully by the chart. -/
theorem free_descent (T : ChartLaws R x) (f : MvPowerSeries Grid3 K)
    (hf : ∀ d, coeff d f ≠ 0 → (↑d.support : Set Grid3) ⊆ Set.range freeEmbedding)
    (hz : pull T f = 0) : f = 0 := by
  have he := FormalCorner.rename_killCompl_of_support freeEmbedding f hf
  have h := congrArg (pull T) he
  rw [pull_free, hz] at h
  rw [← he, h, map_zero]

private theorem tangential_remainder (R f : Cell K) (a : Fin 8)
    (h0 : constantCoeff R = 0) (h1 : IsUnit (coeff (single a 1) R)) :
    ∃ S : Cell K, pderiv a S = 0 ∧ R ∣ f - S := by
  let : UniformSpace K := ⊥
  let e := formalStraightening a R h0 h1
  let B := formalCoefficientPart (fun d ↦ d a = 0) (e.symm f)
  have hB : pderiv a B = 0 := by
    ext d
    simp [coeff_pderiv, B, coeff_formalCoefficientPart, Finsupp.add_apply]
  have hd : (X a : Cell K) ∣ e.symm f - B := by
    apply X_dvd_iff.mpr
    intro d hd
    simp [B, coeff_formalCoefficientPart, hd]
  refine ⟨e B, ?_, ?_⟩
  · change pderiv a (e.toAlgHom B) = 0
    rw [FormalCorner.continuous_endomorphism_chain_rule e.toAlgHom
      (formalStraightening_continuous a R h0 h1).1 B a]
    apply sum_eq_zero
    intro j _
    by_cases hj : j = a
    · subst j; rw [hB, map_zero, zero_mul]
    · change e (pderiv j B) * pderiv a (e (X j)) = 0
      rw [show e (X j) = X j from formalStraightening_X_of_ne _ _ _ _ j hj,
        pderiv_X_of_ne hj, mul_zero]
  · obtain ⟨b, hb⟩ := hd
    refine ⟨e b, ?_⟩
    simpa only [map_sub, AlgEquiv.apply_symm_apply, map_mul,
      e, formalStraightening_X] using congrArg e hb

/-- The chart kernel on each translated cube is its principal equation ideal. This
is derived from straightening and free-variable faithfulness, not assumed of the chart. -/
theorem restriction_kernel [CharZero K] (T : ChartLaws R x) (h0 : constantCoeff R = 0)
    (hreg : ∀ i, IsUnit (coeff (single i 1) R)) (c : CubeIdx) (f : Cell K)
    (hf : pull T (rename (shiftCube c) f) = 0) : R ∣ f := by
  obtain ⟨S, hS, hd⟩ := tangential_remainder R f (farSlot c) h0 (hreg _)
  have hdiv : pull T (rename (shiftCube c) (f - S)) = 0 := by
    obtain ⟨b, hb⟩ := hd
    rw [hb, map_mul, map_mul, pull_solution, zero_mul]
  have hz : pull T (rename (shiftCube c) S) = 0 := by
    simpa only [map_sub, hf, zero_sub, neg_eq_zero] using hdiv
  have hamb : rename (shiftCube c) S = (0 : MvPowerSeries Grid3 K) := by
    apply free_descent T _ ?_ hz
    intro d hd v hv
    change coeff d (rename (cubeEmbedding c) S) ≠ 0 at hd
    obtain ⟨a, rfl⟩ := (mem_range_embDomain_iff (cubeEmbedding c) d).mpr
      (rename_support (cubeEmbedding c) S d hd)
    rw [support_embDomain] at hv
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    have hcoeff : coeff a S ≠ 0 := by
      simpa only [coeff_embDomain_rename] using hd
    have hia : i ≠ farSlot c := by
      intro he
      have hs := (formalSupported_iff_pderiv (univ.erase (farSlot c)) S).mpr
        (fun v hv ↦ by
          have hva : v = farSlot c := by simpa using hv
          subst v
          exact hS)
      have := hs a hcoeff hi
      simp [he] at this
    have hn : isCorner (shiftCube c i) = false := by
      cases h : isCorner (shiftCube c i)
      · rfl
      · exact (hia ((corner_slot c i).mp h)).elim
    exact ⟨⟨shiftCube c i, hn⟩, rfl⟩
  have hSz : S = 0 := by
    have := congrArg (killCompl (cubeEmbedding c)) hamb
    change killCompl (cubeEmbedding c) (rename (cubeEmbedding c) S) = _ at this
    simpa only [killCompl_rename_app, map_zero] using this
  simpa only [hSz, sub_zero] using hd

/-- A separated square series lifts to the actual local square containing the
differentiated slot. The lift is coefficient restriction, and its equality is proved
using the finite geometric identification, without a square-descent hypothesis. -/
theorem square_lift (T : ChartLaws R x) (c : CubeIdx) (j : Fin 3) (g : Free K)
    (hg : FormalSupported (formalPlanarFace c j) g) :
    ∃ r : Cell K, FormalCell.OnFace (centralFace c j) r ∧
      pull T (rename (shiftCube c) r) = g := by
  let G := rename freeEmbedding g
  have hs := rename_supported freeEmbedding (formalPlanarFace c j) g hg
  have hG : ∀ d, coeff d G ≠ 0 →
      (↑d.support : Set Grid3) ⊆ Set.range (cubeEmbedding c) := by
    intro d hd v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (hs d hd hv)
    obtain ⟨i, _, hi⟩ := (centralFace_geometry c j).2 u |>.mp hu
    exact ⟨i, hi⟩
  let r := killCompl (cubeEmbedding c) G
  have he : rename (shiftCube c) r = G :=
    FormalCorner.rename_killCompl_of_support (cubeEmbedding c) G hG
  refine ⟨r, ?_, ?_⟩
  · intro d hd i hi
    have hc : coeff (embDomain (cubeEmbedding c) d) G ≠ 0 := by
      simpa only [r, coeff_killCompl] using hd
    have hm : cubeEmbedding c i ∈ (embDomain (cubeEmbedding c) d).support := by
      rw [support_embDomain]
      exact mem_map.mpr ⟨i, hi, rfl⟩
    obtain ⟨u, hu, hui⟩ := mem_image.mp (hs _ hc hm)
    obtain ⟨a, ha, hau⟩ := (centralFace_geometry c j).2 u |>.mp hu
    have hai : a = i := (cubeEmbedding c).injective (hau.trans hui)
    exact hai ▸ ha
  · rw [he, pull_free]

/-- On-shell planar Euler vanishing separates all eight translated derivatives into
three central-square series in the free coordinates. The same `L` is used in every term. -/
theorem derivatives_separate [CharZero K] (T : ChartLaws R x) (L : Cell K)
    (hEL : pull T (planarEL3DSeries L) = 0) :
    ∀ c, FormalFaceSum (formalPlanarFace c)
      (pull T (rename (shiftCube c) (pderiv (originSlot c) L))) := by
  apply formalPlanarEL3D_separation
  · exact fun c ↦ pull_local T c _
  · simpa only [planarEL3DSeries, map_sum] using hEL

/-- Separation on the eight cubes gives one supported one-form representing all
eight derivatives of the single autonomous density modulo its equation. Surjectivity
of `originSlot`, the square lifts, and the restriction kernel prove this bridge. -/
theorem derivative_representatives [CharZero K] (T : ChartLaws R x)
    (h0 : constantCoeff R = 0) (hreg : ∀ i, IsUnit (coeff (single i 1) R))
    (L : Cell K) (hEL : pull T (planarEL3DSeries L) = 0) :
    ∃ p : Fin 8 → Cell K, FormalCell.Supported p ∧ ∀ i, R ∣ pderiv i L - p i := by
  classical
  choose c hc using origin_surjective
  have hs := derivatives_separate T L hEL
  choose g hg hgs using fun i ↦ hs (c i)
  have hl (i : Fin 8) (j : Fin 3) := square_lift T (c i) j (g i j) (hgs i j)
  choose r hr he using hl
  refine ⟨fun i ↦ ∑ j, r i j, ?_, ?_⟩
  · exact FormalCorner.supported_slot_sum (fun i j ↦ centralFace (c i) j) r
      (fun i j ↦ by simpa only [hc i] using (centralFace_geometry (c i) j).1) hr
  · intro i
    apply restriction_kernel T h0 hreg (c i)
    simp only [map_sub, map_sum, he]
    have hgi := hg i
    rw [hc i] at hgi
    exact sub_eq_zero.mpr hgi

private theorem rescale_supported (s : Finset (Fin 8)) (a : Fin 8 → K)
    (f : Cell K) (hf : FormalSupported s f) : FormalSupported s (rescale a f) := by
  intro d hd
  apply hf d
  intro hz
  exact hd (by simp [coeff_rescale, hz])

private theorem rescale_derivative (a : Fin 8 → K) (f : Cell K) (i : Fin 8) :
    pderiv i (rescale a f) = a i • rescale a (pderiv i f) := by
  rw [rescale_eq_subst, substitution_chain _ (by intro j; simp)]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.smul_apply', Derivation.map_smul, pderiv_X_self]
    rw [← rescale_eq_subst]
    simp [smul_eq_C_mul, mul_comm]
  · intro j _ hji
    simp [Pi.smul_apply', pderiv_X_of_ne hji]
  · simp

private theorem rescale_inverse (a : Fin 8 → K) (ha : ∀ i, a i ≠ 0) (f : Cell K) :
    rescale (fun i ↦ (a i)⁻¹) (rescale a f) = f := by
  rw [rescale_rescale]
  have h : a * (fun i ↦ (a i)⁻¹) = 1 := by
    funext i
    exact mul_inv_cancel₀ (ha i)
  simp only [h, rescale_one, RingHom.id_apply]

private theorem potential_rescale (a : Fin 8 → K) (M : Cell K)
    (hM : FormalCell.Potential M) : FormalCell.Potential (rescale a M) := by
  obtain ⟨m, rfl, hm⟩ := hM
  exact ⟨fun F ↦ rescale a (m F), map_sum _ _ _,
    fun F ↦ rescale_supported _ a _ (hm F)⟩

/-- Miwa cell rigidity in physical variables. A nonzero diagonal scaling `a`
normalizes `R` to the prescribed Miwa Taylor data. A supported representative of
the gradient of `L` modulo `R` then has a six-square potential modulo `R`.
The normalization is internal; the resulting potential uses the original variables. -/
theorem physical_cell_rigidity [CharZero K] (a : Fin 8 → K) (ha : ∀ i, a i ≠ 0)
    (k : Fin 4 → K) (hk : ∀ i, k i ≠ 0)
    (hR : FormalCell.Normalized (rescale a R) (tripleMiwaH k))
    (L : Cell K) (p : Fin 8 → Cell K) (hp : FormalCell.Supported p)
    (hrep : ∀ i, R ∣ pderiv i L - p i) :
    ∃ M : Cell K, FormalCell.Potential M ∧ ∀ i, R ∣ pderiv i (L - M) := by
  let q := fun i ↦ a i • rescale a (p i)
  have hq : FormalCell.Supported q := by
    obtain ⟨r, hr, hrs⟩ := hp
    refine ⟨fun F i ↦ a i • rescale a (r F i), ?_, ?_⟩
    · intro i
      simp only [q, hr, map_sum, Finset.smul_sum]
    · intro F i
      exact ⟨formalSupported_smul (rescale_supported _ a _ (hrs F i).1) _,
        fun hi ↦ by simp [(hrs F i).2 hi]⟩
  have hmod (i : Fin 8) : rescale a R ∣ pderiv i (rescale a L) - q i := by
    obtain ⟨b, hb⟩ := hrep i
    refine ⟨a i • rescale a b, ?_⟩
    rw [rescale_derivative]
    change a i • rescale a (pderiv i L) - a i • rescale a (p i) = _
    rw [← smul_sub, ← map_sub, hb, map_mul]
    simp
  obtain ⟨N, hN, hgrad⟩ := FormalCell.miwa_formal_rigidity_unconditional k hk hR hq
    (FormalCorner.representatives_closed _ _ _ hmod)
  let b := fun i ↦ (a i)⁻¹
  refine ⟨rescale b N, potential_rescale b N hN, ?_⟩
  intro i
  have hn : ∀ i, rescale a R ∣ pderiv i (rescale a L - N) := by
    intro i
    simpa only [map_sub, hgrad] using hmod i
  obtain ⟨g, hg⟩ := hn i
  have ht := congrArg (rescale b) hg
  have he : rescale b (pderiv i (rescale a L - N)) =
      a i • pderiv i (L - rescale b N) := by
    have hd := rescale_derivative b (rescale a L - N) i
    rw [map_sub, rescale_inverse a ha L] at hd
    have hd' := congrArg (fun z : Cell K ↦ a i • z) hd
    simpa only [smul_smul, b, mul_inv_cancel₀ (ha i), one_smul] using hd'.symm
  rw [he, map_mul, rescale_inverse a ha R] at ht
  refine ⟨b i • rescale b g, ?_⟩
  have ht' := congrArg (fun z : Cell K ↦ b i • z) ht
  simpa only [smul_smul, b, inv_mul_cancel₀ (ha i), one_smul,
    mul_smul_comm] using ht'

/-- Zero constant term and regularity in every physical slot follow from the
normalized equation. No separate regularity assumption is needed in the headline. -/
theorem physical_regularity (a : Fin 8 → K) (k : Fin 4 → K)
    (hR : FormalCell.Normalized (rescale a R) (tripleMiwaH k)) :
    constantCoeff R = 0 ∧ ∀ i, IsUnit (coeff (single i 1) R) := by
  constructor
  · have h := hR.constant
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale] at h
    simpa using h
  · intro i
    have h := FormalCell.normalized_unit hR i
    rw [coeff_rescale] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h.ne_zero)

/-- With all ambient derivatives divisible by the regular equation, the density
is a constant plus an equation square. The inverse chain rule and low-jet vanishing
are proved facts; the quotient comes from formal Taylor division in a constructed chart. -/
theorem gradient_square_division [CharZero K] (h0 : constantCoeff R = 0)
    (hreg : IsUnit (coeff (single (0 : Fin 8) 1) R)) (f : Cell K)
    (hf : ∀ i, R ∣ pderiv i f) : ∃ (c : K) (g : Cell K), f = C c + R ^ 2 * g := by
  let : UniformSpace K := ⊥
  let e := formalStraightening 0 R h0 hreg
  have hX : e.symm R = X 0 := by
    rw [← show e (X 0) = R from formalStraightening_X _ _ _ _,
      AlgEquiv.symm_apply_apply]
  have hd (i : Fin 8) : (X 0 : Cell K) ∣ pderiv i (e.symm f) := by
    change (X 0 : Cell K) ∣ pderiv i (e.symm.toAlgHom f)
    rw [FormalCorner.continuous_endomorphism_chain_rule e.symm.toAlgHom
      (formalStraightening_continuous 0 R h0 hreg).2 f i]
    apply dvd_sum
    intro j _
    obtain ⟨b, hb⟩ := hf j
    change (X 0 : Cell K) ∣ e.symm (pderiv j f) * pderiv i (e.symm (X j))
    rw [hb, map_mul, hX]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  let c := constantCoeff (e.symm f)
  have hC : e.symm (C c) = C c := e.symm.commutes c
  obtain ⟨g, hg⟩ := exists_formal_square_quotient 0 R (f - C c) h0 hreg (by
    change ∀ d, d 0 < 2 → coeff d (e.symm (f - C c)) = 0
    simpa only [map_sub, hC] using FormalCorner.low_jet_zero (e.symm f) hd)
  exact ⟨c, g, (sub_eq_iff_eq_add.mp hg).trans (add_comm _ _)⟩

private theorem supported_sum {σ ι : Type*} [Fintype ι] (s : Finset σ)
    (f : ι → MvPowerSeries σ K) (hf : ∀ i, FormalSupported s (f i)) :
    FormalSupported s (∑ i, f i) := by
  intro d hd v hv
  by_contra hnot
  apply hd
  rw [map_sum]
  apply sum_eq_zero
  intro i _
  by_contra hi
  exact hnot (hf i d hi hv)

/-- For a six-square potential, every Euler summand uses only non-corner grid sites.
Faces not containing the differential slot give zero; faces containing it omit the
opposite far corner. This statement is off shell and involves no chart equations. -/
theorem potential_euler_free (M : Cell K) (hM : FormalCell.Potential M) :
    ∀ d, coeff d (planarEL3DSeries M) ≠ 0 →
      (↑d.support : Set Grid3) ⊆ Set.range freeEmbedding := by
  let s : Finset Grid3 := univ.filter fun v ↦ isCorner v = false
  have hs : FormalSupported s (planarEL3DSeries M) := by
    obtain ⟨m, rfl, hm⟩ := hM
    apply supported_sum
    intro c
    simp only [map_sum]
    apply supported_sum
    intro F
    by_cases hi : originSlot c ∈ F.val
    · have h := rename_supported (cubeEmbedding c) F.val (pderiv (originSlot c) (m F))
        (derivative_supported F.val (m F) (hm F) _)
      intro d hd v hv
      obtain ⟨i, hiF, rfl⟩ := mem_image.mp (h d hd hv)
      exact mem_filter.mpr ⟨mem_univ _, face_no_corner c F hi i hiF⟩
    · rw [formalSupported_pderiv_eq_zero (hm F) hi, map_zero]
      intro d hd
      exact (hd (coeff_zero d)).elim
  intro d hd v hv
  exact ⟨⟨v, (mem_filter.mp (hs d hd hv)).2⟩, rfl⟩

/-- Congruence of all eight density derivatives modulo `R` preserves the on-shell
planar Euler expression. This uses the translated cube equations individually. -/
theorem euler_congr (T : ChartLaws R x) (L M : Cell K)
    (h : ∀ i, R ∣ pderiv i (L - M)) :
    pull T (planarEL3DSeries L) = pull T (planarEL3DSeries M) := by
  simp only [planarEL3DSeries, map_sum]
  apply sum_congr rfl
  intro c _
  apply sub_eq_zero.mp
  obtain ⟨b, hb⟩ := h (originSlot c)
  have hz : pull T (rename (shiftCube c) (pderiv (originSlot c) (L - M))) = 0 := by
    rw [hb, map_mul, map_mul, pull_solution, zero_mul]
  simpa only [map_sub] using hz

/-- The on-shell Euler identity of a six-square potential is an off-shell identity,
because its Euler series lies in the free-variable image where the chart is faithful. -/
theorem potential_euler_off_shell (T : ChartLaws R x) (M : Cell K)
    (hM : FormalCell.Potential M) (hEL : pull T (planarEL3DSeries M) = 0) :
    planarEL3DSeries M = 0 :=
  free_descent T _ (potential_euler_free M hM) hEL

end
end FormalPlanar

open MvPowerSeries FormalPlanar in
/-- **Formal strictly three-dimensional planar Euler–Lagrange no-go.**
Over a characteristic-zero field, `R` is the single cube equation in physical
variables centred at a constant solution. The nonzero diagonal factors `a` put its
Taylor data in normalized Miwa form with all four parameters `k` nonzero. Only its
two-jet is constrained, so in particular the theorem covers Miwa cube quadrics.
`T` is the explicit density-independent 19-variable formal solution-chart interface:
centred coordinates, identity on free sites, cube-local coordinates, and the eight
translated equations. Construction of this chart remains an input.

If the autonomous density `L` has zero planar Euler expression after this chart
substitution, it is the three forward differences of four-variable face series,
a constant, and `R²` times a formal eight-variable series. Separation for all eight
cubes, physical-coordinate gradient representatives, unconditional Miwa rigidity,
square division, off-shell descent and formal divergence exactness are proved links.
No four-dimensional closure, analytic convergence, or lattice extension hypothesis
is used or concluded. The statement applies whenever the displayed normalization
and chart data have been supplied; it does not construct BKP parameter data. -/
theorem formalPlanarEL3D_miwa_no_go {K : Type*} [Field K] [CharZero K]
    (R : FormalPlanar.Cell K) (a : Fin 8 → K) (ha : ∀ i, a i ≠ 0)
    (k : Fin 4 → K) (hk : ∀ i, k i ≠ 0)
    (hR : FormalCell.Normalized (rescale a R) (tripleMiwaH k))
    (x : Grid3 → FormalPlanar.Free K) (T : FormalPlanar.ChartLaws R x)
    (L : FormalPlanar.Cell K) (hEL : FormalPlanar.pull T (planarEL3DSeries L) = 0) :
    ∃ A B D : MvPowerSeries (Fin 4) K, ∃ (c : K) (g : FormalPlanar.Cell K),
      L = div3DSeries A B D + C c + R ^ 2 * g := by
  have hreg := physical_regularity a k hR
  obtain ⟨p, hp, hrep⟩ := derivative_representatives T hreg.1 hreg.2 L hEL
  obtain ⟨M, hM, hLM⟩ := physical_cell_rigidity a ha k hk hR L p hp hrep
  obtain ⟨c, g, hcg⟩ := gradient_square_division hreg.1 (hreg.2 0) (L - M) hLM
  have hEM : planarEL3DSeries M = 0 :=
    potential_euler_off_shell T M hM ((euler_congr T L M hLM).symm.trans hEL)
  obtain ⟨A, B, D, hdiv⟩ := planarEL3DSeries_exact M hEM
  refine ⟨A, B, D, constantCoeff M + c, g, ?_⟩
  rw [map_add]
  linear_combination hcg + hdiv

end IntegrableSystems.Variational.VBKP
