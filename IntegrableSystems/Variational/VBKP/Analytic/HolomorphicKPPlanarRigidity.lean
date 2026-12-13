module

public import IntegrableSystems.Variational.VBKP.Analytic.HolomorphicRigidity
public import IntegrableSystems.Variational.VBKP.FormalPlanarCharts
public import IntegrableSystems.Variational.VBKP.FormalKPPrimitiveIntegration
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Holomorphic strictly three-dimensional planar Euler–Lagrange rigidity

The formal planar no-go theorem `formalBKP_planar_el_no_go_concrete` chooses its face
primitives and its equation-square multiplier by existence statements. This module makes
every choice convergent for convergent input, and so lifts the theorem to holomorphic germs.

* `convergent_planarEL3DSeries_exact`: a convergent density with zero off-shell planar Euler
  series is three forward differences of convergent face series plus its constant term.
  The primitive is the explicit anchored-representative construction, carried out one
  support pattern at a time, so every coefficient is a renamed coefficient of the density.
* `convergent_planar_el_rigidity`: convergent version of the concrete formal no-go theorem.
* `holomorphic_planar_el_rigidity`: a holomorphic density near `τ ≡ 1` whose Taylor series has
  zero planar Euler expression on the nineteen-variable BKP chart is, near `τ ≡ 1`, three
  forward differences of holomorphic four-variable face functions, a constant, and the
  square of the BKP equation times a holomorphic function.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.Variational.VBKP.Analytic

open Finset Filter MvPowerSeries
open scoped Topology

/-! ### Renaming along arbitrary maps -/

theorem IsConvergentSeries.rename_fun {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (f : σ → τ) {G : MvPowerSeries σ ℂ} (hG : IsConvergentSeries G) :
    IsConvergentSeries (MvPowerSeries.rename f G) := by
  rw [rename_eq_subst]
  refine hG.subst (fun i ↦ ?_) fun i ↦ IsConvergentSeries.X _
  have : (0 : τ →₀ ℕ) ≠ Finsupp.single (f i) 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [coeff_X, this]

theorem rename_congr_fun {σ τ R : Type*} [CommRing R] {f g : σ → τ} [TendstoCofinite f]
    [TendstoCofinite g] (h : f = g) (p : MvPowerSeries σ R) :
    MvPowerSeries.rename f p = MvPowerSeries.rename g p := by
  subst h; rfl

theorem exists_of_coeff_rename_ne_zero {σ τ R : Type*} [Finite σ] [CommRing R]
    (f : σ → τ) (p : MvPowerSeries σ R) {e : τ →₀ ℕ}
    (h : coeff e (MvPowerSeries.rename f p) ≠ 0) :
    ∃ d, coeff d p ≠ 0 ∧ d.mapDomain f = e := by
  rw [coeff_rename] at h
  obtain ⟨d, hd, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨d, hne, by simpa using hd⟩

/-! ### Convergent planar divergence exactness -/

namespace PlanarConvergent

/-- The six two-faces of the cube, by normal direction and side. -/
def face (a : Fin 3) (b : Fin 2) : Fin 4 → Fin 8 :=
  ![![faceX0, faceX1], ![faceY0, faceY1], ![faceZ0, faceZ1]] a b

/-- Reflection of the cube slots in one coordinate direction. -/
def flip (a : Fin 3) : Fin 8 → Fin 8 :=
  ![![1, 0, 4, 5, 2, 3, 7, 6], ![2, 4, 0, 6, 1, 7, 3, 5],
    ![3, 5, 6, 0, 7, 1, 2, 4]] a

/-- Slots of the upper face normal to direction `a`. -/
def upper (a : Fin 3) : Finset (Fin 8) := univ.image (face a 1)

/-- Move a support pattern down in direction `a` when it lies in the upper face. -/
def move (a : Fin 3) (S : Finset (Fin 8)) : Fin 8 → Fin 8 :=
  if S ⊆ upper a then flip a else id

/-- Successive downward moves in the three directions. -/
def lowerPath (S : Finset (Fin 8)) : Fin 4 → Fin 8 → Fin 8 :=
  ![id, move 0 S, move 1 S ∘ move 0 S, move 2 S ∘ move 1 S ∘ move 0 S]

/-- Coordinates of a cube index along one direction. -/
def component {n : ℕ} (c : Fin n × Fin n × Fin n) (a : Fin 3) : Fin n :=
  ![c.1, c.2.1, c.2.2] a

/-- Each coordinate minimum of the support is zero. -/
def Anchored (S : Finset (Fin 8)) : Prop :=
  ∀ a : Fin 3, ∃ i ∈ S, component (cubeCoords i) a = 0

theorem face_injective : ∀ a b, Function.Injective (face a b) := by decide

theorem flip_injective : ∀ a, Function.Injective (flip a) := by decide

theorem flip_face : ∀ a, flip a ∘ face a 1 = face a 0 := by decide

theorem move_injective (a : Fin 3) (S : Finset (Fin 8)) : Function.Injective (move a S) := by
  unfold move; split_ifs
  exacts [flip_injective a, Function.injective_id]

theorem lowerPath_injective (S : Finset (Fin 8)) (k : Fin 4) :
    Function.Injective (lowerPath S k) := by
  have h0 := move_injective 0 S
  have h1 := move_injective 1 S
  have h2 := move_injective 2 S
  fin_cases k
  exacts [Function.injective_id, h0, h1.comp h0, (h2.comp h1).comp h0]

theorem lowerPath_step (S : Finset (Fin 8)) (a : Fin 3) :
    lowerPath S a.succ = move a S ∘ lowerPath S a.castSucc := by
  fin_cases a <;> rfl

theorem lowerPath_upper : ∀ S (a : Fin 3), S ⊆ upper a →
    S.image (lowerPath S a.castSucc) ⊆ upper a := by
  decide +kernel

theorem lowerPath_anchored :
    ∀ S : Finset (Fin 8), S.Nonempty → Anchored (S.image (lowerPath S 3)) := by
  unfold Anchored
  decide +kernel

theorem shift_injective : ∀ c, Function.Injective (shiftCube c) := by decide

theorem shift_origin : ∀ c, shiftCube c (originSlot c) = (1, 1, 1) := by decide

theorem anchored_unique (s t : CubeIdx) (S T : Finset (Fin 8))
    (hS : Anchored S) (hT : Anchored T)
    (he : S.image (shiftCube s) = T.image (shiftCube t)) : s = t := by
  have hcoord (c : CubeIdx) (i : Fin 8) (a : Fin 3) :
      (component (shiftCube c i) a).val =
        (component c a).val + (component (cubeCoords i) a).val := by
    fin_cases a <;> rfl
  have lower (c e : CubeIdx) (U V : Finset (Fin 8)) (hU : Anchored U)
      (h : U.image (shiftCube c) = V.image (shiftCube e)) (a : Fin 3) :
      component e a ≤ component c a := by
    obtain ⟨i, hi, hz⟩ := hU a
    obtain ⟨j, _, hj⟩ := mem_image.mp (h ▸ mem_image.mpr ⟨i, hi, rfl⟩)
    have hc := congrArg (fun v ↦ (component v a).val) hj
    rw [hcoord, hcoord, hz] at hc
    exact show (component e a).val ≤ (component c a).val by
      simp only [Fin.val_zero, add_zero] at hc; omega
  have h (a : Fin 3) := le_antisymm (lower _ _ _ _ hT he.symm a) (lower _ _ _ _ hS he a)
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

/-- The coefficients of a series whose exponent has support exactly `S`. -/
def part (S : Finset (Fin 8)) (P : MvPowerSeries (Fin 8) ℂ) : MvPowerSeries (Fin 8) ℂ :=
  formalCoefficientPart (fun d ↦ d.support = S) P

theorem sum_part (P : MvPowerSeries (Fin 8) ℂ) : ∑ S, part S P = P := by
  classical
  ext d
  simp only [part, map_sum, coeff_formalCoefficientPart]
  rw [sum_eq_single d.support (fun S _ hS ↦ by simp [Ne.symm hS]) (by simp)]
  simp

theorem isConvergentSeries_part (S : Finset (Fin 8)) {P : MvPowerSeries (Fin 8) ℂ}
    (hP : IsConvergentSeries P) : IsConvergentSeries (part S P) := by
  classical
  obtain ⟨R, hR⟩ := hP
  refine ⟨R, hR.of_norm_le fun α ↦ ?_⟩
  simp only [part, coeff_formalCoefficientPart]
  split_ifs <;> simp

theorem support_part {S : Finset (Fin 8)} {P : MvPowerSeries (Fin 8) ℂ} {d : Fin 8 →₀ ℕ}
    (h : coeff d (part S P) ≠ 0) : d.support = S := by
  classical
  simp only [part, coeff_formalCoefficientPart] at h
  by_contra hn
  simp [hn] at h

/-- The moved series in step `k` of the downward path. -/
def stage (S : Finset (Fin 8)) (P : MvPowerSeries (Fin 8) ℂ) (k : Fin 4) :
    MvPowerSeries (Fin 8) ℂ :=
  MvPowerSeries.rename (lowerPath S k) (part S P)

theorem support_stage {S : Finset (Fin 8)} {P : MvPowerSeries (Fin 8) ℂ} {k : Fin 4}
    {e : Fin 8 →₀ ℕ} (h : coeff e (stage S P k) ≠ 0) : e.support = S.image (lowerPath S k) := by
  classical
  obtain ⟨d, hd, rfl⟩ := exists_of_coeff_rename_ne_zero _ _ h
  rw [Finsupp.mapDomain_support_of_injective (lowerPath_injective S k), support_part hd]

/-- The face embedding of the upper face in direction `a`. -/
def faceEmb (a : Fin 3) : Fin 4 ↪ Fin 8 := ⟨face a 1, face_injective a 1⟩

/-- The face primitive produced in step `a`. -/
def stepPrimitive (S : Finset (Fin 8)) (P : MvPowerSeries (Fin 8) ℂ) (a : Fin 3) :
    MvPowerSeries (Fin 4) ℂ :=
  if S ⊆ upper a then killCompl (faceEmb a) (stage S P a.castSucc) else 0

/-- One forward difference normal to direction `a`. -/
def dterm (a : Fin 3) (A : MvPowerSeries (Fin 4) ℂ) : MvPowerSeries (Fin 8) ℂ :=
  MvPowerSeries.rename (face a 1) A - MvPowerSeries.rename (face a 0) A

theorem dterm_add (a : Fin 3) (A B : MvPowerSeries (Fin 4) ℂ) :
    dterm a (A + B) = dterm a A + dterm a B := by
  simp only [dterm, map_add]; abel

theorem dterm_sum (a : Fin 3) (A : Finset (Fin 8) → MvPowerSeries (Fin 4) ℂ) :
    dterm a (∑ S, A S) = ∑ S, dterm a (A S) := by
  simp only [dterm, map_sum, sum_sub_distrib]

theorem div3DSeries_eq (A B D : MvPowerSeries (Fin 4) ℂ) :
    div3DSeries A B D = dterm 0 A + dterm 1 B + dterm 2 D := rfl

theorem step_identity (S : Finset (Fin 8)) (P : MvPowerSeries (Fin 8) ℂ) (a : Fin 3) :
    stage S P a.castSucc - stage S P a.succ = dterm a (stepPrimitive S P a) := by
  have hst : stage S P a.succ = MvPowerSeries.rename (move a S) (stage S P a.castSucc) := by
    rw [stage, stage, MvPowerSeries.rename_rename, rename_congr_fun (lowerPath_step S a)]
  rw [hst, stepPrimitive]
  by_cases h : S ⊆ upper a
  · rw [rename_congr_fun (show move a S = flip a by simp [move, h]), ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hsupp : ∀ e, coeff e (stage S P a.castSucc) ≠ 0 →
        (↑e.support : Set (Fin 8)) ⊆ Set.range (faceEmb a) := by
      intro e he v hv
      rw [support_stage he] at hv
      obtain ⟨j, _, hj⟩ := mem_image.mp (lowerPath_upper S a h hv)
      exact ⟨j, hj⟩
    have hre := FormalCorner.rename_killCompl_of_support (faceEmb a) _ hsupp
    have h1 : MvPowerSeries.rename (face a 1) (killCompl (faceEmb a) (stage S P a.castSucc)) =
        stage S P a.castSucc := hre
    rw [dterm, h1, ← rename_congr_fun (flip_face a), ← MvPowerSeries.rename_rename, h1]
  · rw [rename_congr_fun (show move a S = id by simp [move, h]), ite_eq_right_of_eq_false _ _ (eq_false h),
      MvPowerSeries.rename_id_apply, sub_self, dterm, map_zero, map_zero, sub_self]

theorem stage_zero (S : Finset (Fin 8)) (P : MvPowerSeries (Fin 8) ℂ) :
    stage S P 0 = part S P := by
  simp [stage, lowerPath]

theorem part_sub_stage (S : Finset (Fin 8)) (P : MvPowerSeries (Fin 8) ℂ) :
    part S P - stage S P 3 = ∑ a, dterm a (stepPrimitive S P a) := by
  rw [Fin.sum_univ_three, ← step_identity, ← step_identity, ← step_identity, ← stage_zero]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h3 : (2 : Fin 3).succ = 3 := rfl
  have hc1 : (1 : Fin 3).castSucc = 1 := rfl
  have hc2 : (2 : Fin 3).castSucc = 2 := rfl
  rw [h3, hc1, hc2]
  abel

theorem isConvergentSeries_stepPrimitive (S : Finset (Fin 8)) {P : MvPowerSeries (Fin 8) ℂ}
    (hP : IsConvergentSeries P) (a : Fin 3) : IsConvergentSeries (stepPrimitive S P a) := by
  unfold stepPrimitive
  split_ifs
  · exact (((isConvergentSeries_part S hP).rename_fun _)).killCompl _
  · exact IsConvergentSeries.zero

theorem coeff_X_mul_pderiv (P : MvPowerSeries (Fin 8) ℂ) (i : Fin 8) (d : Fin 8 →₀ ℕ) :
    coeff d (X i * pderiv i P) = (d i : ℂ) * coeff d P := by
  classical
  rw [X_def, coeff_monomial_mul, one_mul]
  split_ifs with h
  · rw [coeff_pderiv, tsub_add_cancel_of_le h]
    have : (d - Finsupp.single i 1 : Fin 8 →₀ ℕ) i + 1 = d i := by
      have := Finsupp.single_le_iff.mp h
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [mul_comm]
    congr 1
    exact_mod_cast this
  · have : d i = 0 := by
      by_contra hd
      exact h (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd))
    simp [this]

/-- Anchored series with zero off-shell Euler series are constant. -/
theorem anchored_kernel (P : MvPowerSeries (Fin 8) ℂ)
    (hP : ∀ d, coeff d P ≠ 0 → d ≠ 0 → Anchored d.support)
    (hEL : planarEL3DSeries P = 0) : P = C (constantCoeff P) := by
  classical
  have hweighted : (∑ s : CubeIdx,
      MvPowerSeries.rename (shiftCube s) (X (originSlot s) * pderiv (originSlot s) P)) = 0 := by
    have h := congrArg (X ((1, 1, 1) : Grid3) * ·) hEL
    simp only [planarEL3DSeries, mul_sum, mul_zero] at h
    rw [← h]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, MvPowerSeries.rename_X, shift_origin]
  have hz (d : Fin 8 →₀ ℕ) (hd : d ≠ 0) : coeff d P = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
    obtain ⟨s, hs⟩ := FormalPlanar.origin_surjective i
    let es : Fin 8 ↪ Grid3 := ⟨shiftCube s, shift_injective s⟩
    have hcoeff := congrArg (coeff (Finsupp.embDomain es d)) hweighted
    rw [map_sum, sum_eq_single s] at hcoeff
    · have h1 : coeff (Finsupp.embDomain es d) (MvPowerSeries.rename (shiftCube s)
          (X (originSlot s) * pderiv (originSlot s) P)) =
          coeff d (X (originSlot s) * pderiv (originSlot s) P) :=
        coeff_embDomain_rename es _ d
      rw [h1, coeff_X_mul_pderiv, hs, map_zero] at hcoeff
      rcases mul_eq_zero.mp hcoeff with h | h
      · exact Finsupp.mem_support_iff.mp hi (by exact_mod_cast h)
      · exact hn h
    · intro t _ hts
      rw [coeff_rename]
      apply sum_eq_zero
      intro e he
      have he' : e.mapDomain (shiftCube t) = Finsupp.embDomain es d := by simpa using he
      rw [coeff_X_mul_pderiv]
      by_cases he0 : e = 0
      · simp [he0]
      by_cases heP : coeff e P = 0
      · simp [heP]
      exfalso
      apply hts
      apply anchored_unique t s e.support d.support (hP e heP he0) (hP d hn hd)
      rw [← Finsupp.mapDomain_support_of_injective (shift_injective t),
        ← Finsupp.mapDomain_support_of_injective (shift_injective s), he',
        Finsupp.embDomain_eq_mapDomain]
      rfl
    · simp
  ext d
  by_cases hd : d = 0
  · subst d; simp [coeff_zero_eq_constantCoeff_apply]
  · simp [hz d hd, coeff_C, hd]

theorem planarEL3DSeries_sub (P Q : MvPowerSeries (Fin 8) ℂ) :
    planarEL3DSeries (P - Q) = planarEL3DSeries P - planarEL3DSeries Q := by
  simp [planarEL3DSeries, sum_sub_distrib]

end PlanarConvergent

open PlanarConvergent in
/-- **Convergent off-shell planar Euler exactness.** A convergent eight-slot density with
zero off-shell planar Euler series is three forward differences of convergent face series
plus its constant coefficient. -/
theorem convergent_planarEL3DSeries_exact (M : MvPowerSeries (Fin 8) ℂ)
    (hM : IsConvergentSeries M) (hE : planarEL3DSeries M = 0) :
    ∃ A B D : MvPowerSeries (Fin 4) ℂ,
      (IsConvergentSeries A ∧ IsConvergentSeries B ∧ IsConvergentSeries D) ∧
      M = div3DSeries A B D + C (constantCoeff M) := by
  classical
  let W : Fin 3 → MvPowerSeries (Fin 4) ℂ := fun a ↦ ∑ S, stepPrimitive S M a
  let Q : MvPowerSeries (Fin 8) ℂ := ∑ S, stage S M 3
  have hW : ∀ a, IsConvergentSeries (W a) := fun a ↦
    IsConvergentSeries.sum _ fun S _ ↦ isConvergentSeries_stepPrimitive S hM a
  have hdiv : M - Q = div3DSeries (W 0) (W 1) (W 2) := by
    have h : M - Q = ∑ S, (part S M - stage S M 3) := by
      rw [sum_sub_distrib, sum_part]
    rw [h, div3DSeries_eq]
    simp only [part_sub_stage, Fin.sum_univ_three, sum_add_distrib, W, dterm_sum]
  have hQE : planarEL3DSeries Q = 0 := by
    have h1 := planarEL3DSeries_div3D_add_C (W 0) (W 1) (W 2) (0 : ℂ)
    rw [map_zero, add_zero, ← hdiv, planarEL3DSeries_sub, hE, zero_sub, neg_eq_zero] at h1
    exact h1
  have hQa : ∀ e, coeff e Q ≠ 0 → e ≠ 0 → Anchored e.support := by
    intro e he he0
    rw [map_sum] at he
    obtain ⟨S, -, hS⟩ := exists_ne_zero_of_sum_ne_zero he
    rw [support_stage hS]
    apply lowerPath_anchored
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have := support_stage hS
    rw [hS0, Finset.image_empty, Finsupp.support_eq_empty] at this
    exact he0 this
  have hQc := anchored_kernel Q hQa hQE
  have hc : constantCoeff Q = constantCoeff M := by
    have h := congrArg constantCoeff hdiv
    simp only [map_sub, div3DSeries, map_add, constantCoeff_rename, sub_self, add_zero] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨W 0, W 1, W 2, ⟨hW 0, hW 1, hW 2⟩, ?_⟩
  rw [← hdiv, ← hc, ← hQc]
  abel

/-! ### Convergence of the nineteen-variable BKP chart -/

section Planar

open FormalPlanarCharts

theorem isConvergentSeries_centralInverse :
    IsConvergentSeries (centralInverse (K := ℂ)) :=
  (IsConvergentSeries.one.add (IsConvergentSeries.X _)).invOfUnit 1 (by simp)

theorem isConvergentSeries_chartVariables (v : Grid3) :
    IsConvergentSeries (chartVariables (K := ℂ) v) := by
  have hi : ∀ c i, IsConvergentSeries (initial (K := ℂ) c i) :=
    fun _ _ ↦ IsConvergentSeries.one.add (IsConvergentSeries.X _)
  unfold chartVariables tau
  split_ifs
  · exact (IsConvergentSeries.one.add (IsConvergentSeries.X _)).sub IsConvergentSeries.one
  · refine IsConvergentSeries.sub ?_ IsConvergentSeries.one
    exact (((((hi _ 1).mul (hi _ 6)).sub ((hi _ 2).mul (hi _ 5))).add
      ((hi _ 3).mul (hi _ 4)))).mul isConvergentSeries_centralInverse

theorem isConvergentSeries_planarPull {F : MvPowerSeries Grid3 ℂ} (hF : IsConvergentSeries F) :
    IsConvergentSeries (pull F) := by
  change IsConvergentSeries (substAlgHom _ F)
  rw [substAlgHom_apply]
  exact hF.subst (fun v ↦ by rw [coeff_zero_eq_constantCoeff_apply]; exact chartVariables_constant v)
    isConvergentSeries_chartVariables

/-- The physical equation is the normalized BKP equation after the involutive sign rescaling. -/
theorem equation_eq_rescale :
    equation (K := ℂ) = rescale FormalBKPCharts.slope FormalBKPCharts.equation := by
  rw [← equation_rescale, rescale_rescale]
  have h : FormalBKPCharts.slope (K := ℂ) * FormalBKPCharts.slope = 1 :=
    funext FormalBKPCharts.slope_sq
  rw [h, rescale_one, RingHom.id_apply]

theorem isConvergentSeries_equation : IsConvergentSeries (equation (K := ℂ)) := by
  rw [equation_eq_rescale]; exact equation_convergent.rescale _

theorem coeff_zero_planar_equation : coeff 0 (equation (K := ℂ)) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]; exact equation_constant

theorem coeff_single_planar_equation : coeff (Finsupp.single 0 1) (equation (K := ℂ)) ≠ 0 := by
  rw [equation_eq_rescale, coeff_rescale]
  simpa [FormalBKPCharts.slope] using coeff_single_equation

/-! ### Convergent derivative representatives and Miwa potential -/

open FormalPlanar in
/-- **Convergent derivative representatives.** For a convergent density with zero planar Euler
expression on the chart, the supported representatives of its eight derivatives modulo the
equation can be chosen convergent. -/
theorem convergent_planar_representatives (L : FormalPlanar.Cell ℂ) (hL : IsConvergentSeries L)
    (hEL : FormalPlanarCharts.pull (planarEL3DSeries L) = 0) :
    ∃ p : Fin 8 → FormalPlanar.Cell ℂ, (∀ i, IsConvergentSeries (p i)) ∧ FormalCell.Supported p ∧
      ∀ i, equation ∣ pderiv i L - p i := by
  classical
  let T := chartLaws (K := ℂ)
  have hreg := physical_regularity FormalBKPCharts.slope FormalBKPCharts.kappa
    (equation_normalized (K := ℂ))
  have hs := derivatives_separate T L hEL
  have hsep : ∀ c, ∃ G : Fin 3 → FormalPlanar.Free ℂ,
      FormalPlanar.pull T (MvPowerSeries.rename (shiftCube c) (pderiv (originSlot c) L)) =
        ∑ j, G j ∧ ∀ j, IsConvergentSeries (G j) ∧ FormalSupported (formalPlanarFace c j) (G j) :=
    fun c ↦ by
      obtain ⟨g, hg, hgs⟩ := hs c
      exact exists_convergent_partition_of_sum _
        (isConvergentSeries_planarPull ((hL.pderiv _).rename_fun _)) g hg hgs
  choose G hGsum hG using hsep
  have hlift : ∀ c j, ∃ r : FormalPlanar.Cell ℂ, IsConvergentSeries r ∧
      FormalCell.OnFace (centralFace c j) r ∧
        FormalPlanar.pull T (MvPowerSeries.rename (shiftCube c) r) = G c j := fun c j ↦ by
    let Gr := MvPowerSeries.rename freeEmbedding (G c j)
    have hsupp := FormalBKPCharts.rename_supported freeEmbedding (formalPlanarFace c j) (G c j)
      (hG c j).2
    have hGr : ∀ d, coeff d Gr ≠ 0 →
        (↑d.support : Set Grid3) ⊆ Set.range (cubeEmbedding c) := by
      intro d hd v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp (hsupp d hd hv)
      obtain ⟨i, _, hi⟩ := (centralFace_geometry c j).2 u |>.mp hu
      exact ⟨i, hi⟩
    let r := killCompl (cubeEmbedding c) Gr
    have he : MvPowerSeries.rename (shiftCube c) r = Gr :=
      FormalCorner.rename_killCompl_of_support (cubeEmbedding c) Gr hGr
    refine ⟨r, ((hG c j).1.rename _).killCompl _, ?_, ?_⟩
    · intro d hd i hi
      have hc : coeff (Finsupp.embDomain (cubeEmbedding c) d) Gr ≠ 0 := by
        simpa only [r, coeff_killCompl] using hd
      have hm : cubeEmbedding c i ∈ (Finsupp.embDomain (cubeEmbedding c) d).support := by
        rw [Finsupp.support_embDomain]
        exact mem_map.mpr ⟨i, hi, rfl⟩
      obtain ⟨u, hu, hui⟩ := mem_image.mp (hsupp _ hc hm)
      obtain ⟨a, ha, hau⟩ := (centralFace_geometry c j).2 u |>.mp hu
      have hai : a = i := (cubeEmbedding c).injective (hau.trans hui)
      exact hai ▸ ha
    · rw [he]; exact FormalPlanar.pull_free T _
  choose r hrc hr he using hlift
  choose c hc using FormalPlanar.origin_surjective
  refine ⟨fun i ↦ ∑ j, r (c i) j, fun i ↦ IsConvergentSeries.sum _ fun j _ ↦ hrc _ _, ?_, ?_⟩
  · exact FormalCorner.supported_slot_sum (fun i j ↦ centralFace (c i) j) (fun i j ↦ r (c i) j)
      (fun i j ↦ by simpa only [hc i] using (centralFace_geometry (c i) j).1) fun i j ↦ hr _ _
  · intro i
    apply restriction_kernel T hreg.1 hreg.2 (c i)
    simp only [map_sub, map_sum, he]
    have hgi := hGsum (c i)
    rw [hc i] at hgi
    exact sub_eq_zero.mpr hgi

theorem pderiv_rescale' (a : Fin 8 → ℂ) (f : FormalPlanar.Cell ℂ) (i : Fin 8) :
    pderiv i (rescale a f) = a i • rescale a (pderiv i f) := by
  rw [rescale_eq_subst, FormalBKPCharts.substitution_chain_rule _ (by intro j; simp)]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.smul_apply', Derivation.map_smul, pderiv_X_self]
    rw [← rescale_eq_subst]
    simp [smul_eq_C_mul, mul_comm]
  · intro j _ hji
    simp [Pi.smul_apply', pderiv_X_of_ne hji]
  · simp

theorem rescale_slope_slope (f : FormalPlanar.Cell ℂ) :
    rescale FormalBKPCharts.slope (rescale FormalBKPCharts.slope f) = f := by
  rw [rescale_rescale]
  have h : FormalBKPCharts.slope (K := ℂ) * FormalBKPCharts.slope = 1 :=
    funext FormalBKPCharts.slope_sq
  rw [h, rescale_one, RingHom.id_apply]

theorem onFace_rescale {F : FormalCell.Face} (a : Fin 8 → ℂ) {f : FormalPlanar.Cell ℂ}
    (hf : FormalCell.OnFace F f) : FormalCell.OnFace F (rescale a f) := by
  intro d hd
  exact hf d fun hz ↦ hd (by simp [coeff_rescale, hz])

/-- **Convergent physical Miwa cell rigidity.** Convergent supported derivative
representatives modulo the physical equation have a convergent six-square potential. -/
theorem convergent_planar_cell_rigidity (L : FormalPlanar.Cell ℂ) (p : Fin 8 → FormalPlanar.Cell ℂ)
    (hpc : ∀ i, IsConvergentSeries (p i)) (hp : FormalCell.Supported p)
    (hrep : ∀ i, equation ∣ pderiv i L - p i) :
    ∃ M : FormalPlanar.Cell ℂ, IsConvergentSeries M ∧ FormalCell.Potential M ∧
      ∀ i, equation ∣ pderiv i (L - M) := by
  set a : Fin 8 → ℂ := FormalBKPCharts.slope
  let q := fun i ↦ a i • rescale a (p i)
  have hq : FormalCell.Supported q := by
    obtain ⟨r, hr, hrs⟩ := hp
    refine ⟨fun F i ↦ a i • rescale a (r F i), ?_, ?_⟩
    · intro i
      simp only [q, hr, map_sum, Finset.smul_sum]
    · intro F i
      exact ⟨formalSupported_smul (onFace_rescale a (hrs F i).1) _,
        fun hi ↦ by simp [(hrs F i).2 hi]⟩
  have hmod (i : Fin 8) : rescale a equation ∣ pderiv i (rescale a L) - q i := by
    obtain ⟨b, hb⟩ := hrep i
    refine ⟨a i • rescale a b, ?_⟩
    rw [pderiv_rescale']
    change a i • rescale a (pderiv i L) - a i • rescale a (p i) = _
    rw [← smul_sub, ← map_sub, hb, map_mul]
    simp
  obtain ⟨m, hm, hgrad⟩ := convergent_miwa_rigidity FormalBKPCharts.kappa kappa_ne
    (equation_normalized (K := ℂ)) hq (FormalCorner.representatives_closed _ _ _ hmod)
    fun v ↦ ((hpc v).rescale a).smul _
  set N := ∑ f, m f
  refine ⟨rescale a N, (IsConvergentSeries.sum _ fun f _ ↦ (hm f).1).rescale a,
    ⟨fun F ↦ rescale a (m F), map_sum _ _ _, fun F ↦ onFace_rescale a (hm F).2⟩, fun i ↦ ?_⟩
  have hn : rescale a equation ∣ pderiv i (rescale a L - N) := by
    simpa only [map_sub, hgrad] using hmod i
  obtain ⟨g, hg⟩ := hn
  have ht := congrArg (rescale a) hg
  have he : rescale a (pderiv i (rescale a L - N)) = a i • pderiv i (L - rescale a N) := by
    have hd := pderiv_rescale' a (rescale a L - N) i
    rw [map_sub, rescale_slope_slope] at hd
    have hd' := congrArg (fun z : FormalPlanar.Cell ℂ ↦ a i • z) hd
    simpa only [smul_smul, a, FormalBKPCharts.slope_sq, one_smul] using hd'.symm
  rw [he, map_mul, rescale_slope_slope] at ht
  refine ⟨a i • rescale a g, ?_⟩
  have ht' := congrArg (fun z : FormalPlanar.Cell ℂ ↦ a i • z) ht
  simpa only [smul_smul, a, FormalBKPCharts.slope_sq, one_smul, mul_smul_comm] using ht'

open FormalPlanar in
/-- **Convergent formal planar BKP no-go at `τ ≡ 1`.** For a convergent density, the face
primitives and the equation-square multiplier of `formalBKP_planar_el_no_go_concrete` can be
chosen convergent. -/
theorem convergent_planar_el_rigidity (L : FormalPlanar.Cell ℂ) (hL : IsConvergentSeries L)
    (hEL : FormalPlanarCharts.pull (planarEL3DSeries L) = 0) :
    ∃ A B D : MvPowerSeries (Fin 4) ℂ, ∃ (c : ℂ) (g : FormalPlanar.Cell ℂ),
      (IsConvergentSeries A ∧ IsConvergentSeries B ∧ IsConvergentSeries D) ∧
      IsConvergentSeries g ∧ L = div3DSeries A B D + C c + equation ^ 2 * g := by
  let T := chartLaws (K := ℂ)
  have hreg := physical_regularity FormalBKPCharts.slope FormalBKPCharts.kappa
    (equation_normalized (K := ℂ))
  obtain ⟨p, hpc, hp, hrep⟩ := convergent_planar_representatives L hL hEL
  obtain ⟨M, hMc, hM, hLM⟩ := convergent_planar_cell_rigidity L p hpc hp hrep
  obtain ⟨c, g, hcg⟩ := gradient_square_division hreg.1 (hreg.2 0) (L - M) hLM
  have hgc : IsConvergentSeries g :=
    IsConvergentSeries.of_sq_mul ((hL.sub hMc).sub (IsConvergentSeries.C c))
      isConvergentSeries_equation coeff_zero_planar_equation coeff_single_planar_equation
      (by rw [hcg]; ring)
  have hEM : planarEL3DSeries M = 0 :=
    potential_euler_off_shell T M hM ((euler_congr T L M hLM).symm.trans hEL)
  obtain ⟨A, B, D, hABD, hdiv⟩ := convergent_planarEL3DSeries_exact M hMc hEM
  refine ⟨A, B, D, constantCoeff M + c, g, hABD, hgc, ?_⟩
  rw [map_add]
  linear_combination hcg + hdiv

/-! ### Holomorphic planar rigidity -/

/-- Taylor series of a holomorphic function of a subset of the coordinates. -/
theorem taylorMvSeries_comp_coords {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (e : τ → σ) {g : (τ → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun x : σ → ℂ ↦ g fun k ↦ x (e k)) 0 ∧
      taylorMvSeries (fun x : σ → ℂ ↦ g fun k ↦ x (e k)) 0 =
        MvPowerSeries.rename e (taylorMvSeries g 0) := by
  let φ : (σ → ℂ) → (τ → ℂ) := fun x k ↦ x (e k)
  have hcoord : ∀ k, AnalyticAt ℂ (fun x : σ → ℂ ↦ x (e k)) 0 := fun k ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) (e k)).analyticAt 0
  have hφ : AnalyticAt ℂ φ 0 := analyticAt_pi_iff.mpr hcoord
  have hφ0 : φ 0 = 0 := rfl
  have hcomp := hg.comp_of_eq hφ hφ0
  refine ⟨hcomp, ?_⟩
  change taylorMvSeries (g ∘ φ) 0 = _
  rw [taylorMvSeries_comp hφ hφ0 hg, rename_eq_subst]
  congr 1
  funext k
  rw [show (fun z : σ → ℂ ↦ φ z k - (0 : τ → ℂ) k) = fun z ↦ z (e k) by
    funext z; simp [φ], taylorMvSeries_coord]
  simp

/-- **Holomorphic strictly three-dimensional planar Euler–Lagrange rigidity**
(`thm:planar-el-3d`, at `τ ≡ 1`). Let `L` be a holomorphic density near `0` in the eight
physical deviations from `τ ≡ 1`, slots `0,1,2,3,12,13,23,123`, whose Taylor series has zero
planar Euler expression after the explicit nineteen-variable BKP chart substitution. Then,
near `0`, `L` is three forward differences of holomorphic functions of the four variables of a
face, a constant, and the square of the centred BKP equation times a holomorphic function. -/
theorem holomorphic_planar_el_rigidity {L : (Fin 8 → ℂ) → ℂ} (hL : AnalyticAt ℂ L 0)
    (hEL : FormalPlanarCharts.pull (planarEL3DSeries (taylorMvSeries L 0)) = 0) :
    ∃ A B D : (Fin 4 → ℂ) → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ AnalyticAt ℂ D 0 ∧
      ∃ (c : ℂ) (G : (Fin 8 → ℂ) → ℂ), AnalyticAt ℂ G 0 ∧
        L =ᶠ[𝓝 0] fun x ↦
          ((A fun k ↦ x (faceX1 k)) - A fun k ↦ x (faceX0 k)) +
          ((B fun k ↦ x (faceY1 k)) - B fun k ↦ x (faceY0 k)) +
          ((D fun k ↦ x (faceZ1 k)) - D fun k ↦ x (faceZ0 k)) + c +
          (FormalBKPCharts.quadric fun i ↦ 1 + x i) ^ 2 * G x := by
  obtain ⟨A, B, D, c, g, ⟨⟨RA, hA⟩, ⟨RB, hB⟩, ⟨RD, hD⟩⟩, ⟨Rg, hg⟩, hid⟩ :=
    convergent_planar_el_rigidity _ (isConvergentSeries_taylorMvSeries hL) hEL
  set fA := evalPolydisc A 0
  set fB := evalPolydisc B 0
  set fD := evalPolydisc D 0
  set fG := evalPolydisc g 0
  have hfA : AnalyticAt ℂ fA 0 := evalPolydisc_analyticAt hA 0
  have hfB : AnalyticAt ℂ fB 0 := evalPolydisc_analyticAt hB 0
  have hfD : AnalyticAt ℂ fD 0 := evalPolydisc_analyticAt hD 0
  have hfG : AnalyticAt ℂ fG 0 := evalPolydisc_analyticAt hg 0
  refine ⟨fA, fB, fD, hfA, hfB, hfD, c, fG, hfG, ?_⟩
  obtain ⟨hA1, tA1⟩ := taylorMvSeries_comp_coords (σ := Fin 8) faceX1 hfA
  obtain ⟨hA0, tA0⟩ := taylorMvSeries_comp_coords (σ := Fin 8) faceX0 hfA
  obtain ⟨hB1, tB1⟩ := taylorMvSeries_comp_coords (σ := Fin 8) faceY1 hfB
  obtain ⟨hB0, tB0⟩ := taylorMvSeries_comp_coords (σ := Fin 8) faceY0 hfB
  obtain ⟨hD1, tD1⟩ := taylorMvSeries_comp_coords (σ := Fin 8) faceZ1 hfD
  obtain ⟨hD0, tD0⟩ := taylorMvSeries_comp_coords (σ := Fin 8) faceZ0 hfD
  have hproj : ∀ i : Fin 8, AnalyticAt ℂ (fun x : Fin 8 → ℂ ↦ x i) 0 := fun i ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 8 ↦ ℂ) i).analyticAt 0
  have hu : ∀ i : Fin 8, AnalyticAt ℂ (fun x : Fin 8 → ℂ ↦ 1 + x i) 0 := fun i ↦
    analyticAt_const.add (hproj i)
  have htu : ∀ i : Fin 8, taylorMvSeries (fun x : Fin 8 → ℂ ↦ 1 + x i) 0 = 1 + X i := fun i ↦ by
    rw [show (fun x : Fin 8 → ℂ ↦ 1 + x i) = (fun _ ↦ 1) + fun x ↦ x i from rfl,
      taylorMvSeries_add analyticAt_const (hproj i), taylorMvSeries_const, taylorMvSeries_coord]
    simp
  set Q : (Fin 8 → ℂ) → ℂ := fun x ↦ FormalBKPCharts.quadric fun i ↦ 1 + x i
  have hQ : AnalyticAt ℂ Q 0 := analyticAt_quadric hu
  have hTQ : taylorMvSeries Q 0 = equation := by
    rw [taylorMvSeries_quadric hu]
    simp only [htu]
    rfl
  set dA := (fun x : Fin 8 → ℂ ↦ fA fun k ↦ x (faceX1 k)) - fun x ↦ fA fun k ↦ x (faceX0 k)
  set dB := (fun x : Fin 8 → ℂ ↦ fB fun k ↦ x (faceY1 k)) - fun x ↦ fB fun k ↦ x (faceY0 k)
  set dD := (fun x : Fin 8 → ℂ ↦ fD fun k ↦ x (faceZ1 k)) - fun x ↦ fD fun k ↦ x (faceZ0 k)
  have hrhs : (fun x ↦
      ((fA fun k ↦ x (faceX1 k)) - fA fun k ↦ x (faceX0 k)) +
      ((fB fun k ↦ x (faceY1 k)) - fB fun k ↦ x (faceY0 k)) +
      ((fD fun k ↦ x (faceZ1 k)) - fD fun k ↦ x (faceZ0 k)) + c + Q x ^ 2 * fG x) =
      dA + dB + dD + (fun _ ↦ c) + (Q * Q) * fG := funext fun x ↦ by simp [dA, dB, dD, sq]
  rw [hrhs]
  have hdA : AnalyticAt ℂ dA 0 := hA1.sub hA0
  have hdB : AnalyticAt ℂ dB 0 := hB1.sub hB0
  have hdD : AnalyticAt ℂ dD 0 := hD1.sub hD0
  have hsq : AnalyticAt ℂ ((Q * Q) * fG) 0 := (hQ.mul hQ).mul hfG
  refine eventuallyEq_of_taylorMvSeries_eq hL
    ((((hdA.add hdB).add hdD).add analyticAt_const).add hsq) ?_
  rw [hid, taylorMvSeries_add (((hdA.add hdB).add hdD).add analyticAt_const) hsq,
    taylorMvSeries_add ((hdA.add hdB).add hdD) analyticAt_const,
    taylorMvSeries_add (hdA.add hdB) hdD, taylorMvSeries_add hdA hdB,
    taylorMvSeries_sub hA1 hA0, taylorMvSeries_sub hB1 hB0, taylorMvSeries_sub hD1 hD0,
    tA1, tA0, tB1, tB0, tD1, tD0, taylorMvSeries_const, taylorMvSeries_mul (hQ.mul hQ) hfG,
    taylorMvSeries_mul hQ hQ, hTQ, taylorMvSeries_evalPolydisc hA, taylorMvSeries_evalPolydisc hB,
    taylorMvSeries_evalPolydisc hD, taylorMvSeries_evalPolydisc hg, sq]
  rfl

end Planar

/-! ### Convergence of univariate substitutions -/

/-- A univariate series with coefficients bounded by one converges as a series in one
variable. -/
theorem isConvergentSeries_of_coeff_le_one (f : PowerSeries ℂ)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) :
    IsConvergentSeries (f : MvPowerSeries Unit ℂ) := by
  let e : (Unit →₀ ℕ) ≃ ℕ := Finsupp.equivFunOnFinite.trans (Equiv.funUnique Unit ℕ)
  have hs : Summable fun α : Unit →₀ ℕ ↦ ((1 : ℝ) / 2) ^ e α :=
    (e.summable_iff (f := fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n)).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine ⟨1 / 2, by norm_num, hs.of_nonneg_of_le (fun _ ↦ by positivity) fun α ↦ ?_⟩
  have hα : multiDeg α = e α := by simp [multiDeg_eq, e]
  have hc : coeff α (f : MvPowerSeries Unit ℂ) = PowerSeries.coeff (e α) f := by
    rw [PowerSeries.coeff_def (s := α) (n := e α) rfl]
  rw [hα, hc]
  exact mul_le_of_le_one_left (by positivity) (hf _)

theorem IsConvergentSeries.powerSeriesSubst {τ : Type*} [Fintype τ] [DecidableEq τ]
    (f : PowerSeries ℂ) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) {a : MvPowerSeries τ ℂ}
    (ha : IsConvergentSeries a) (ha0 : constantCoeff a = 0) :
    IsConvergentSeries (f.subst a) :=
  (isConvergentSeries_of_coeff_le_one f hf).subst
    (fun _ ↦ by rw [coeff_zero_eq_constantCoeff_apply]; exact ha0) fun _ ↦ ha

theorem norm_coeff_exp_le (n : ℕ) : ‖PowerSeries.coeff n (PowerSeries.exp ℂ)‖ ≤ 1 := by
  rw [PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, norm_div, norm_one,
    Complex.norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero)
    (by positivity)

theorem norm_coeff_log_le (n : ℕ) : ‖PowerSeries.coeff n (PowerSeries.log ℂ)‖ ≤ 1 := by
  rw [PowerSeries.coeff_log]
  split_ifs with h
  · simp
  · rw [map_div₀, map_pow, map_neg, map_one, map_natCast, norm_div, norm_pow, norm_neg,
      norm_one, one_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) (by positivity)

theorem IsConvergentSeries.kpExp {τ : Type*} [Fintype τ] [DecidableEq τ]
    {a : MvPowerSeries τ ℂ} (ha : IsConvergentSeries a) (ha0 : constantCoeff a = 0) :
    IsConvergentSeries (FormalKPCharts.exp a) :=
  ha.powerSeriesSubst _ norm_coeff_exp_le ha0

theorem IsConvergentSeries.kpLog {τ : Type*} [Fintype τ] [DecidableEq τ]
    {a : MvPowerSeries τ ℂ} (ha : IsConvergentSeries a) (ha1 : constantCoeff a = 1) :
    IsConvergentSeries (FormalKPCharts.log a) :=
  (ha.sub IsConvergentSeries.one).powerSeriesSubst _ norm_coeff_log_le (by simp [ha1])

theorem IsConvergentSeries.inv {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPowerSeries σ ℂ} (hP : IsConvergentSeries P) (h : constantCoeff P ≠ 0) :
    IsConvergentSeries P⁻¹ := by
  rw [← MvPowerSeries.invOfUnit_eq P h]
  exact hP.invOfUnit _ rfl

/-! ### Convergence of the concrete KP charts -/

section KP

open FormalKPCharts FormalKP FormalOctahedron

theorem isConvergentSeries_kpCompletion {R : MvPowerSeries (Fin 9) ℂ → Prop}
    (hmul : ∀ a b, R a → R b → R (a * b)) (hsub : ∀ a b, R a → R b → R (a - b))
    (hone : R 1) (b : Bool) {x : Fin 9 → MvPowerSeries (Fin 9) ℂ} {u t : MvPowerSeries (Fin 9) ℂ}
    (hx : ∀ i, R (x i)) (hu : R u) (ht : R t) (w : Fin 16) :
    R (FormalKPCharts.completion b x u t w) := by
  cases b <;> fin_cases w <;> simp only [FormalKPCharts.completion, Bool.false_eq_true,
    ↓reduceIte, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    repeat' first | exact hone | exact hu | exact ht | exact hx _ | apply hmul | apply hsub

theorem kpInitial_constant_ne (v : Fin 16) (j : Fin 9) :
    constantCoeff (FormalKPCharts.initial (K := ℂ) v j) ≠ 0 := by
  simp only [FormalKPCharts.initial, map_mul, constantCoeff_C,
    exp_constant (X j : FormalKP.Star ℂ) (by simp), mul_one]
  apply mul_ne_zero _ (point_ne _)
  have h := sign_sq (R := ℂ) v (sourceFree (weightTwo v) j)
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

theorem isConvergentSeries_kpTau (v w : Fin 16) :
    IsConvergentSeries (FormalKPCharts.tau (K := ℂ) v w) := by
  have hi : ∀ j, IsConvergentSeries (FormalKPCharts.initial (K := ℂ) v j) := fun j ↦
    (IsConvergentSeries.C _).mul ((IsConvergentSeries.X j).kpExp (by simp))
  unfold FormalKPCharts.tau
  split_ifs
  · exact IsConvergentSeries.one
  · refine IsConvergentSeries.smul _ ?_
    exact isConvergentSeries_kpCompletion (fun _ _ ha hb ↦ ha.mul hb) (fun _ _ ha hb ↦ ha.sub hb)
      IsConvergentSeries.one _ hi ((hi 0).inv (kpInitial_constant_ne v 0))
      ((hi _).inv (kpInitial_constant_ne v _)) _

theorem isConvergentSeries_kpChartVariables (v : Fin 16) (w : CubeVertex) :
    IsConvergentSeries (FormalKPCharts.chartVariables (K := ℂ) v w) :=
  ((IsConvergentSeries.C _).mul (isConvergentSeries_kpTau v _)).kpLog (by
    simp [tau_constant, point_ne])

theorem isConvergentSeries_kpPull (v : Fin 16) {F : FormalKP.Ambient ℂ}
    (hF : IsConvergentSeries F) : IsConvergentSeries (FormalKPCharts.pull v F) := by
  change IsConvergentSeries (substAlgHom _ F)
  rw [substAlgHom_apply]
  exact hF.subst (fun w ↦ by
    rw [coeff_zero_eq_constantCoeff_apply]; exact chartVariables_constant v w)
    (isConvergentSeries_kpChartVariables v)

theorem isConvergentSeries_kpEmbed (f : Fin 8) {P : FormalOctahedron.Series ℂ}
    (hP : IsConvergentSeries P) : IsConvergentSeries (FormalKPCharts.embed f P) := by
  simp only [FormalKPCharts.embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  exact (hP.rescale _).rename _

theorem isConvergentSeries_kpRetract (f : Fin 8) {P : FormalKP.Ambient ℂ}
    (hP : IsConvergentSeries P) : IsConvergentSeries (FormalKPCharts.retract f P) := by
  simp only [FormalKPCharts.retract, AlgHom.comp_apply, rescaleAlgHom_apply]
  exact (hP.killCompl _).rescale _

theorem isConvergentSeries_reference (k : Fin 3 → ℂ) (i : Fin 6) :
    IsConvergentSeries (reference k i) :=
  IsConvergentSeries.sum _ fun _ _ ↦ (IsConvergentSeries.C _).mul (IsConvergentSeries.X _)

theorem isConvergentSeries_kpEquation (f : Fin 8) :
    IsConvergentSeries ((data (K := ℂ)).equation f) := by
  change IsConvergentSeries (logEquation (kappa f))
  refine IsConvergentSeries.sum _ fun i _ ↦ IsConvergentSeries.smul _ ?_
  rw [pairExp, linearExp_eq_exp]
  refine (IsConvergentSeries.sum (σ := Fin 6) _ fun j _ ↦ ?_).kpExp ?_
  · exact (IsConvergentSeries.X (σ := Fin 6) j).smul _
  · rw [map_sum]; refine sum_eq_zero fun j _ ↦ ?_; split_ifs <;> simp

theorem coeff_zero_kpEquation (f : Fin 8) : coeff 0 ((data (K := ℂ)).equation f) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]; exact ((data (K := ℂ)).normalized f).constant

theorem coeff_single_kpEquation (f : Fin 8) :
    coeff (Finsupp.single 0 1) ((data (K := ℂ)).equation f) ≠ 0 :=
  (normalized_unit ((data (K := ℂ)).normalized f) 0).ne_zero

/-! ### Convergent supported extensions -/

/-- Convergent version of the private coefficient partition of a vanishing local sum. -/
theorem convergent_relation_partition (s : Fin 8 → Finset (Fin 9))
    (p : Fin 8 → FormalKP.Star ℂ) (hl : ∀ f, FormalSupported (s f) (p f)) (hc : ∑ f, p f = 0)
    (f : Fin 8) (hpf : IsConvergentSeries (p f)) :
    ∃ r : Fin 8 → FormalKP.Star ℂ, p f = ∑ g, r g ∧ r f = 0 ∧
      ∀ g, IsConvergentSeries (r g) ∧ FormalSupported (s f ∩ s g) (r g) := by
  classical
  let pick (d : Fin 9 →₀ ℕ) : Fin 8 := if h : coeff d (p f) ≠ 0 then
    Classical.choose (formalRelation_support s p hl hc f d h) else f
  have hpick (d : Fin 9 →₀ ℕ) (hd : coeff d (p f) ≠ 0) :
      pick d ≠ f ∧ d.support ⊆ s f ∩ s (pick d) := by
    have h := Classical.choose_spec (formalRelation_support s p hl hc f d hd)
    simp only [pick, dite_eq_left hd]
    exact ⟨h.1, subset_inter (hl f d hd) h.2⟩
  let r : Fin 8 → FormalKP.Star ℂ := fun g ↦ formalCoefficientPart (fun d ↦ pick d = g) (p f)
  obtain ⟨R, hR⟩ := hpf
  refine ⟨r, ?_, ?_, fun g ↦ ⟨⟨R, hR.of_norm_le fun α ↦ ?_⟩, ?_⟩⟩
  · ext d
    simp only [r, map_sum, coeff_formalCoefficientPart]
    rw [sum_eq_single (pick d)]
    · simp
    · intro g _ hg
      simp [Ne.symm hg]
    · simp
  · ext d
    by_cases hd : coeff d (p f) = 0
    · simp [r, hd]
    · simp [r, (hpick d hd).1]
  · simp only [r, coeff_formalCoefficientPart]
    split_ifs <;> simp
  · intro d hd
    by_cases hg : pick d = g
    · have hdf : coeff d (p f) ≠ 0 := by simpa [r, hg] using hd
      simpa only [hg] using (hpick d hdf).2
    · simp [r, hg] at hd

/-- **Convergent supported extensions.** For convergent face densities satisfying the
fourteen active corner equations, the triangle-supported derivative representatives modulo
the face equations can be chosen convergent. -/
theorem convergent_kp_extensions (L : Fin 8 → FormalOctahedron.Series ℂ)
    (hL : ∀ f, IsConvergentSeries (L f))
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → FormalKPCharts.pull v
      (∑ f, (kpFaceEps f : ℂ) • pderiv (vertex v) (FormalKPCharts.embed f (L f))) = 0) :
    ∃ q : Fin 8 → Fin 6 → FormalOctahedron.Series ℂ, (∀ f i, IsConvergentSeries (q f i)) ∧
      (∀ f, FormalOctahedron.Supported (q f)) ∧
      ∀ f i, (data (K := ℂ)).equation f ∣ pderiv i (L f) - q f i := by
  classical
  have hslot (f : Fin 8) (i : Fin 6) :
      ∃ (F : Fin 8 → Face) (r : Fin 8 → FormalOctahedron.Series ℂ),
        (∀ g, i ∈ faceSet (F g) ∧ OnFace (F g) (r g) ∧ IsConvergentSeries (r g)) ∧
        (data (K := ℂ)).equation f ∣ pderiv i (L f) - ∑ g, r g := by
    let v := slot f i
    let p : Fin 8 → FormalKP.Star ℂ := fun g ↦ (kpFaceEps g : ℂ) •
      FormalKPCharts.pull v (pderiv (vertex v) (FormalKPCharts.embed g (L g)))
    have hpc : ∀ g, IsConvergentSeries (p g) := fun g ↦
      (isConvergentSeries_kpPull v ((isConvergentSeries_kpEmbed g (hL g)).pderiv _)).smul _
    have hl : ∀ g, FormalSupported (localStencil v g) (p g) :=
      fun g ↦ formalSupported_smul (density_local L v g) _
    have hsum : ∑ g, p g = 0 := by
      simpa only [p, map_sum, map_smul] using
        hc v (slot_geometry.2.1 f i).1 (slot_geometry.2.1 f i).2
    obtain ⟨P, hp, hPf, hP⟩ := convergent_relation_partition (localStencil v) p hl hsum f (hpc f)
    have hpieces (g : Fin 8) : ∃ (t : Face) (R : FormalOctahedron.Series ℂ),
        i ∈ faceSet t ∧ OnFace t R ∧ IsConvergentSeries R ∧
          FormalKPCharts.pull v (FormalKPCharts.embed f R) = P g := by
      by_cases hg : g = f
      · subst g
        have ht : ∀ i : Fin 6, ∃ t : Face, i ∈ faceSet t := by
          unfold faceSet UniversalSymbol.octFaces
          decide +kernel
        obtain ⟨t, ht⟩ := ht i
        exact ⟨t, 0, ht, fun _ h ↦ (h (map_zero _)).elim, IsConvergentSeries.zero, by simp [hPf]⟩
      · obtain ⟨t, hi, ht⟩ := triangle_geometry f i g hg
        let B := MvPowerSeries.rename (free v) (P g)
        have hb : FormalSupported ((triangle t).image (slotEmbedding f)) B := by
          have hs := FormalBKPCharts.rename_supported (free v) _ (P g) (hP g).2
          intro d hd w hw
          obtain ⟨k, hk, rfl⟩ := mem_image.mp (hs d hd hw)
          obtain ⟨j, hj, he⟩ := ht k hk
          exact mem_image.mpr ⟨j, (mem_triangle t j).mpr hj, congrArg vertex he.symm⟩
        have hface : StencilExactnessSeries.Supported (activeStencil (FormalKP.facet f)) B := by
          intro d hd w hw
          obtain ⟨j, _, rfl⟩ := mem_image.mp (hb d hd hw)
          have heq : FormalKP.faceEquiv.symm (FormalKP.facet f) = f :=
            FormalKP.faceEquiv.symm_apply_apply f
          exact ⟨j, by rw [heq]; rfl⟩
        refine ⟨t, retract f B, hi, retract_triangle f t B hb,
          isConvergentSeries_kpRetract f ((hP g).1.rename _), ?_⟩
        rw [embed_retract f B hface]
        exact free_identity _ _
    choose F r hi hr hrc he using hpieces
    let a : ℂ := (kpFaceEps f : ℂ) * (kappa f (pair i))⁻¹
    have ha : a ≠ 0 := by
      apply mul_ne_zero _ (inv_ne_zero (kappa_ne f (pair i)))
      rw [← orientation]
      intro hz
      have h := faceSign_sq (K := ℂ) (FormalKP.facet f)
      simp [hz] at h
    refine ⟨F, fun g ↦ a⁻¹ • r g, fun g ↦ ⟨hi g, ?_, (hrc g).smul _⟩, ?_⟩
    · intro d hd
      exact hr g d (fun hz ↦ hd (by simp [hz]))
    · apply face_restriction_kernel f i
      rw [map_sub, map_sub, map_sum, map_sum]
      have he' (g : Fin 8) : FormalKPCharts.pull (slot f i) (FormalKPCharts.embed f (r g)) = P g :=
        he g
      simp only [map_smul, he', ← smul_sum]
      apply sub_eq_zero.mpr
      have hsd : pderiv (vertex (slot f i)) (FormalKPCharts.embed f (L f)) =
          (kappa f (pair i))⁻¹ • FormalKPCharts.embed f (pderiv i (L f)) :=
        slot_derivative (data (K := ℂ)) coordinates (L f) f i
      have h : a • FormalKPCharts.pull v (FormalKPCharts.embed f (pderiv i (L f))) = ∑ g, P g := by
        rw [← hp]
        simp only [p, v, hsd, map_smul, smul_smul, a]
      have h' := congrArg (fun R : FormalKP.Star ℂ ↦ a⁻¹ • R) h
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h'
  choose F r hr hd using hslot
  exact ⟨fun f i ↦ ∑ g, r f i g, fun f i ↦ IsConvergentSeries.sum _ fun g _ ↦ (hr f i g).2.2,
    fun f ↦ supported_slot_sums (F f) (r f) (fun i g ↦ (hr f i g).1)
      (fun i g ↦ (hr f i g).2.1), hd⟩

/-! ### Convergent four-cube KP density decomposition -/

/-- **Convergent formal four-cube KP density decomposition.** Let `L` be eight convergent
six-variable face densities satisfying the fourteen active corner equations in the explicit
KP charts, and `ρ` convergent reference densities realizing the LNQ derivative classes.
Then the square-local two-cochain and the equation-square multipliers in the density
decomposition can be chosen convergent. -/
theorem convergent_kp_density_decomposition (L ρ : Fin 8 → FormalOctahedron.Series ℂ)
    (hL : ∀ f, IsConvergentSeries (L f)) (hρ : ∀ f, IsConvergentSeries (ρ f))
    (hzero : ∀ f i, (data (K := ℂ)).equation f ∣ pderiv i (ρ f) - reference (kappa f) i)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → FormalKPCharts.pull v
      (∑ f, (kpFaceEps f : ℂ) • pderiv (vertex v) (FormalKPCharts.embed f (L f))) = 0) :
    ∃ (c : ℂ) (m : TwoFace → FormalKP.Ambient ℂ) (b : Fin 8 → ℂ)
      (g : Fin 8 → FormalOctahedron.Series ℂ),
      (∀ t, IsConvergentSeries (m t) ∧
        StencilExactnessSeries.Supported (twoFaceVertices t) (m t)) ∧
      (∀ f, IsConvergentSeries (g f)) ∧
      (∀ f, FormalKPCharts.embed f (L f) = c • FormalKPCharts.embed f (ρ f) +
        StencilExactnessSeries.boundaryTwo (K := ℂ) m (FormalKP.facet f) + C (b f) +
        (FormalKPCharts.embed f ((data (K := ℂ)).equation f)) ^ 2 *
          FormalKPCharts.embed f (g f)) ∧
      ∃ q : Fin 8 → Fin 6 → FormalOctahedron.Series ℂ, (∀ f, FormalOctahedron.Supported (q f)) ∧
        (∀ f i, (data (K := ℂ)).equation f ∣ pderiv i (L f) - q f i) ∧
        Decomposition data coordinates q c := by
  classical
  obtain ⟨q, hqc, hs, hq⟩ := convergent_kp_extensions L hL hc
  have hclosed (f : Fin 8) := representatives_closed _ (L f) (q f) (hq f)
  have hl := extensions_corner_local data coordinates charts separation q hs
  have hcorner : CornerEquations data coordinates charts q := by
    intro v h0 h15
    have h := hc v h0 h15
    simp only [corner, map_sum, map_smul]
    rw [map_sum] at h
    rw [← h]
    refine sum_congr rfl fun f _ ↦ ?_
    rw [map_smul]
    exact congrArg _ (representative_in_chart data coordinates charts L q pull_solution hq f v).symm
  obtain ⟨c, M, m₀, b₀, hM₀, he, hm₀, hb₀⟩ :=
    formalKP_four_cube_decomposition_of_supported_extensions data coordinates charts q hs
      hclosed hl hcorner
  have hamb := corners_ambient data coordinates charts q hl hcorner
  have hMc : ∀ f, IsConvergentSeries (M f) := fun f ↦ isConvergentSeries_of_pderiv fun i ↦ by
    have h : pderiv i (M f) = q f i - c • reference (kappa f) i := by
      have he' : q f i = c • reference (kappa f) i + pderiv i (M f) := he f i
      rw [he']; abel
    rw [h]
    exact (hqc f i).sub ((isConvergentSeries_reference _ i).smul c)
  obtain ⟨C₀, hC₀⟩ := potential_total_constant data coordinates q c M he hamb
  -- a holomorphic primitive of the closed potential cochain
  let f₀ : ThreeFace := (0, false)
  let e : ThreeFace → ℂ := fun f ↦ if f = f₀ then faceSign (K := ℂ) f₀ * C₀ else 0
  let N : ThreeFace → FormalKP.Ambient ℂ := fun f ↦ potentialFaces data coordinates M f - C (e f)
  have hNc : ∀ f, IsConvergentSeries (N f) := fun f ↦
    (isConvergentSeries_kpEmbed _ (hMc _)).sub (IsConvergentSeries.C _)
  have hNloc : ∀ f, StencilExactnessSeries.Supported (threeFaceVertices f) (N f) := fun f ↦ by
    refine StencilExactnessSeries.supported_sub ?_ (StencilExactnessSeries.supported_C _ _)
    have hf : FormalKP.facet (FormalKP.faceEquiv.symm f) = f :=
      FormalKP.faceEquiv.apply_symm_apply f
    have h := embed_supported (K := ℂ) (FormalKP.faceEquiv.symm f) (M (FormalKP.faceEquiv.symm f))
    rw [hf] at h
    intro d hd
    exact (h d hd).trans (activeStencil_subset f)
  have hNtop : StencilExactnessSeries.boundaryTop (K := ℂ) N = 0 := by
    have hes : ∑ f, faceSign (K := ℂ) f • (C (e f) : FormalKP.Ambient ℂ) = C C₀ := by
      rw [Finset.sum_eq_single f₀ (fun f _ hf ↦ by simp [e, hf]) (by simp)]
      simp only [e, ↓reduceIte, smul_eq_C_mul, ← map_mul, ← mul_assoc, faceSign_sq, one_mul]
    unfold StencilExactnessSeries.boundaryTop at hC₀ ⊢
    simp only [N, smul_sub, sum_sub_distrib, hC₀, hes, sub_self]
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
  let ms : TwoFace → FormalKP.Ambient ℂ := fun t ↦ taylorMvSeries (mf t) 0
  have hms : ∀ f, StencilExactnessSeries.boundaryTwo (K := ℂ) ms f = N f := fun f ↦ by
    rw [← taylorMvSeries_d_h hman f, taylorMvSeries_congr (hdh f), hNT]
  -- convergent quotients by the squared face equations
  have hdiv (f : Fin 8) (i : Fin 6) : (data (K := ℂ)).equation f ∣
      pderiv i (L f - c • ρ f - M f) := by
    obtain ⟨r, hr⟩ := hq f i
    obtain ⟨u, hu⟩ := hzero f i
    refine ⟨r - c • u, ?_⟩
    simp only [map_sub, Derivation.map_smul]
    simp only [Algebra.smul_def]
    have hx := he f i
    simp only [Algebra.smul_def] at hx
    change pderiv i (ρ f) - reference (data.kappa f) i = _ at hu
    linear_combination hr - (algebraMap ℂ (FormalOctahedron.Series ℂ)) c * hu + hx
  have hface (f : Fin 8) := constraint_square_division ((data (K := ℂ)).normalized f)
    (L f - c • ρ f - M f) (hdiv f)
  choose a g hg using hface
  have hgc : ∀ f, IsConvergentSeries (g f) := fun f ↦
    IsConvergentSeries.of_sq_mul
      ((((hL f).sub ((hρ f).smul c)).sub (hMc f)).sub (IsConvergentSeries.C (a f)))
      (isConvergentSeries_kpEquation f) (coeff_zero_kpEquation f) (coeff_single_kpEquation f)
      (by rw [hg f]; ring)
  refine ⟨c, ms, fun f ↦ e (FormalKP.facet f) + a f, g, fun t ↦
    ⟨isConvergentSeries_taylorMvSeries (hman t), supported_taylorMvSeries (hman t) (hmloc t)⟩,
    hgc, fun f ↦ ?_, q, hs, hq, M, m₀, b₀, hM₀, he, hm₀, hb₀⟩
  have hN' : StencilExactnessSeries.boundaryTwo (K := ℂ) ms (FormalKP.facet f) =
      FormalKPCharts.embed f (M f) - C (e (FormalKP.facet f)) := by
    rw [hms]
    simp only [N, potentialFaces]
    have hf : FormalKP.faceEquiv.symm (FormalKP.facet f) = f :=
      FormalKP.faceEquiv.symm_apply_apply f
    rw [hf]
    rfl
  have h := congrArg (FormalKPCharts.embed f) (hg f)
  have hC : ∀ r : ℂ, FormalKPCharts.embed f (C r) = C r := fun r ↦ (FormalKPCharts.embed f).commutes r
  simp only [map_sub, map_smul, map_add, map_mul, map_pow, hC] at h
  rw [hN', map_add]
  linear_combination h

/-! ### Holomorphic four-cube KP uniqueness -/

/-- The six normalized local log coordinates of face `f`, read from the ambient centred
log coordinates: `t_i = u_{slot f i} / κ_{pair i}`. -/
def kpFaceCoords (f : Fin 8) (x : CubeVertex → ℂ) : Fin 6 → ℂ :=
  fun i ↦ (kappa (K := ℂ) f (pair i))⁻¹ * x (vertex (slot f i))

/-- The normalized exponential KP equation of face `f` in its local log coordinates,
`Σ_p κ_p⁻¹ exp(κ_p (t_p + t_{p̄}))`. -/
def kpEquationFun (f : Fin 8) : (Fin 6 → ℂ) → ℂ :=
  ∑ p : Fin 3, (kappa (K := ℂ) f p)⁻¹ • fun y ↦
    Complex.exp (∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) * y v)

theorem taylorMvSeries_kpFaceCoords (f : Fin 8) {g : (Fin 6 → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun x ↦ g (kpFaceCoords f x)) 0 ∧
      taylorMvSeries (fun x ↦ g (kpFaceCoords f x)) 0 =
        FormalKPCharts.embed f (taylorMvSeries g 0) := by
  have hcoord : ∀ w : CubeVertex, AnalyticAt ℂ (fun x : CubeVertex → ℂ ↦ x w) 0 := fun w ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : CubeVertex ↦ ℂ) w).analyticAt 0
  have hφ : AnalyticAt ℂ (kpFaceCoords f) 0 :=
    analyticAt_pi_iff.mpr fun i ↦ analyticAt_const.mul (hcoord _)
  have hφ0 : kpFaceCoords f 0 = 0 := by funext i; simp [kpFaceCoords]
  refine ⟨hg.comp_of_eq hφ hφ0, ?_⟩
  change taylorMvSeries (g ∘ kpFaceCoords f) 0 = _
  rw [taylorMvSeries_comp hφ hφ0 hg, embed_eq_subst]
  congr 1
  funext i
  rw [show (fun z ↦ kpFaceCoords f z i - (0 : Fin 6 → ℂ) i) =
      (kappa (K := ℂ) f (pair i))⁻¹ • fun z ↦ z (vertex (slot f i)) by
    funext z; simp [kpFaceCoords], taylorMvSeries_smul _ (hcoord _), taylorMvSeries_coord]
  simp [faceVariables]

theorem taylorMvSeries_cexp :
    taylorMvSeries (fun y : Unit → ℂ ↦ Complex.exp (y ())) 0 =
      (PowerSeries.exp ℂ : MvPowerSeries Unit ℂ) := by
  obtain ⟨R, hR⟩ := isConvergentSeries_of_coeff_le_one _ norm_coeff_exp_le
  refine taylorMvSeries_eq_of_eventuallyEq hR (Eventually.of_forall fun y ↦ ?_)
  let e : (Unit →₀ ℕ) ≃ ℕ := Finsupp.equivFunOnFinite.trans (Equiv.funUnique Unit ℕ)
  rw [evalPolydisc_eq, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← e.symm.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have h1 : (e.symm n) () = n := e.apply_symm_apply n
  rw [← PowerSeries.coeff_def h1, PowerSeries.coeff_exp]
  simp [mono, h1, div_eq_inv_mul]

theorem taylorMvSeries_cexp_comp {τ : Type*} [Fintype τ] [DecidableEq τ]
    {ℓ : (τ → ℂ) → ℂ} (hℓ : AnalyticAt ℂ ℓ 0) (hℓ0 : ℓ 0 = 0) :
    AnalyticAt ℂ (fun y ↦ Complex.exp (ℓ y)) 0 ∧
      taylorMvSeries (fun y ↦ Complex.exp (ℓ y)) 0 = FormalKPCharts.exp (taylorMvSeries ℓ 0) := by
  let φ : (τ → ℂ) → (Unit → ℂ) := fun y _ ↦ ℓ y
  have hφ : AnalyticAt ℂ φ 0 := analyticAt_pi_iff.mpr fun _ ↦ hℓ
  have hφ0 : φ 0 = 0 := funext fun _ ↦ hℓ0
  have hg : AnalyticAt ℂ (fun z : Unit → ℂ ↦ Complex.exp (z ())) 0 :=
    analyticAt_cexp.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()).analyticAt 0)
  refine ⟨hg.comp_of_eq hφ hφ0, ?_⟩
  change taylorMvSeries ((fun z : Unit → ℂ ↦ Complex.exp (z ())) ∘ φ) 0 = _
  rw [taylorMvSeries_comp hφ hφ0 hg, taylorMvSeries_cexp]
  simp only [φ, Pi.zero_apply, sub_zero]
  rfl

theorem taylorMvSeries_kpEquationFun (f : Fin 8) :
    AnalyticAt ℂ (kpEquationFun f) 0 ∧
      taylorMvSeries (kpEquationFun f) 0 = (data (K := ℂ)).equation f := by
  have hproj : ∀ v : Fin 6, AnalyticAt ℂ (fun y : Fin 6 → ℂ ↦ y v) 0 := fun v ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 ↦ ℂ) v).analyticAt 0
  have hlin : ∀ p : Fin 3, AnalyticAt ℂ
      (fun y : Fin 6 → ℂ ↦ ∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) * y v) 0 ∧
      taylorMvSeries (fun y : Fin 6 → ℂ ↦
        ∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) * y v) 0 =
        ∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) • (X v : FormalOctahedron.Series ℂ) := by
    intro p
    have he : (fun y : Fin 6 → ℂ ↦ ∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) * y v) =
        ∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) • fun y : Fin 6 → ℂ ↦ y v := by
      funext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have han : ∀ v ∈ (univ : Finset (Fin 6)), AnalyticAt ℂ
        ((if pair v = p then kappa (K := ℂ) f p else 0) • fun y : Fin 6 → ℂ ↦ y v) 0 :=
      fun v _ ↦ (hproj v).const_smul
    rw [he]
    refine ⟨Finset.analyticAt_sum _ han, ?_⟩
    rw [taylorMvSeries_sum _ han]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [taylorMvSeries_smul _ (hproj v), taylorMvSeries_coord]
    simp
  have hexp : ∀ p : Fin 3, AnalyticAt ℂ (fun y : Fin 6 → ℂ ↦
      Complex.exp (∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) * y v)) 0 ∧
      taylorMvSeries (fun y : Fin 6 → ℂ ↦
        Complex.exp (∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) * y v)) 0 =
        pairExp (kappa f) p := by
    intro p
    obtain ⟨ha, ht⟩ := taylorMvSeries_cexp_comp (hlin p).1 (by simp)
    refine ⟨ha, ?_⟩
    rw [ht, (hlin p).2, pairExp, linearExp_eq_exp]
  have han : ∀ p ∈ (univ : Finset (Fin 3)), AnalyticAt ℂ ((kappa (K := ℂ) f p)⁻¹ •
      fun y : Fin 6 → ℂ ↦
      Complex.exp (∑ v, (if pair v = p then kappa (K := ℂ) f p else 0) * y v)) 0 :=
    fun p _ ↦ (hexp p).1.const_smul
  refine ⟨Finset.analyticAt_sum _ han, ?_⟩
  rw [kpEquationFun, taylorMvSeries_sum _ han]
  change _ = logEquation (kappa f)
  rw [logEquation]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [taylorMvSeries_smul _ (hexp p).1, (hexp p).2]

/-- **Holomorphic four-cube KP uniqueness** (`thm:kp-4cube`, at the specified rational torus
point). Let `L` be eight face densities holomorphic near `0` in normalized local log
coordinates, whose Taylor series satisfy the fourteen active corner equations in the explicit
KP star charts, and let `ρ` be holomorphic reference densities whose Taylor series realize the
LNQ derivative classes modulo the face equations. Then there is a unique scalar `c` that is the
intrinsic LNQ scalar of the formal theorem `formalKP_four_cube_uniqueness_concrete`, and near
`0` in the ambient log coordinates every density is `c` times its reference density, plus the
horizontal boundary of one holomorphic square-local two-cochain, plus a constant, plus the
square of the exponential KP face equation times a holomorphic face function. -/
theorem holomorphic_kp_4cube_uniqueness (L ρ : Fin 8 → (Fin 6 → ℂ) → ℂ)
    (hL : ∀ f, AnalyticAt ℂ (L f) 0) (hρ : ∀ f, AnalyticAt ℂ (ρ f) 0)
    (hzero : ∀ f i, (data (K := ℂ)).equation f ∣
      pderiv i (taylorMvSeries (ρ f) 0) - reference (kappa f) i)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → FormalKPCharts.pull v
      (∑ f, (kpFaceEps f : ℂ) • pderiv (vertex v)
        (FormalKPCharts.embed f (taylorMvSeries (L f) 0))) = 0) :
    ∃! c : ℂ, (∃ q : Fin 8 → Fin 6 → FormalOctahedron.Series ℂ,
        (∀ f, FormalOctahedron.Supported (q f)) ∧
        (∀ f i, (data (K := ℂ)).equation f ∣ pderiv i (taylorMvSeries (L f) 0) - q f i) ∧
        Decomposition data coordinates q c) ∧
      ∃ m : TwoFace → (CubeVertex → ℂ) → ℂ, IsTwoCochain m ∧ (∀ t, AnalyticAt ℂ (m t) 0) ∧
        ∃ (b : Fin 8 → ℂ) (G : Fin 8 → (Fin 6 → ℂ) → ℂ), (∀ f, AnalyticAt ℂ (G f) 0) ∧
          ∀ f, (fun x ↦ L f (kpFaceCoords f x)) =ᶠ[𝓝 0] fun x ↦
            c * ρ f (kpFaceCoords f x) + d_h m (FormalKP.facet f) x + b f +
              kpEquationFun f (kpFaceCoords f x) ^ 2 * G f (kpFaceCoords f x) := by
  obtain ⟨c, ms, b, g, hms, hgc, hid, hdec⟩ := convergent_kp_density_decomposition
    (fun f ↦ taylorMvSeries (L f) 0) (fun f ↦ taylorMvSeries (ρ f) 0)
    (fun f ↦ isConvergentSeries_taylorMvSeries (hL f))
    (fun f ↦ isConvergentSeries_taylorMvSeries (hρ f)) hzero hc
  refine ⟨c, ⟨hdec, ?_⟩, fun d ⟨hd, _⟩ ↦ ?_⟩
  swap
  · obtain ⟨c', hc', huniq⟩ := formalKP_four_cube_uniqueness_concrete
      (fun f ↦ taylorMvSeries (L f) 0) hc
    exact (huniq d hd).trans (huniq c hdec).symm
  choose Rm hRm using fun t ↦ (hms t).1
  choose Rg hRg using hgc
  have hman : ∀ t, AnalyticAt ℂ (evalPolydisc (ms t) 0) 0 :=
    fun t ↦ evalPolydisc_analyticAt (hRm t) 0
  have hGan : ∀ f, AnalyticAt ℂ (evalPolydisc (g f) 0) 0 :=
    fun f ↦ evalPolydisc_analyticAt (hRg f) 0
  refine ⟨fun t ↦ evalPolydisc (ms t) 0, fun t ↦ dependsOn_evalPolydisc (hms t).2 0, hman, b,
    fun f ↦ evalPolydisc (g f) 0, hGan, fun f ↦ ?_⟩
  obtain ⟨hLφ, tLφ⟩ := taylorMvSeries_kpFaceCoords f (hL f)
  obtain ⟨hρφ, tρφ⟩ := taylorMvSeries_kpFaceCoords f (hρ f)
  obtain ⟨hEφ, tEφ⟩ := taylorMvSeries_kpFaceCoords f (taylorMvSeries_kpEquationFun f).1
  obtain ⟨hGφ, tGφ⟩ := taylorMvSeries_kpFaceCoords f (hGan f)
  have hdh := analyticAt_d_h hman (FormalKP.facet f)
  set Lφ := fun x ↦ L f (kpFaceCoords f x)
  set ρφ := fun x ↦ ρ f (kpFaceCoords f x)
  set Eφ := fun x ↦ kpEquationFun f (kpFaceCoords f x)
  set Gφ := fun x ↦ evalPolydisc (g f) 0 (kpFaceCoords f x)
  have hrhs : (fun x ↦ c * ρφ x + d_h (fun t ↦ evalPolydisc (ms t) 0) (FormalKP.facet f) x +
      b f + Eφ x ^ 2 * Gφ x) = c • ρφ + d_h (fun t ↦ evalPolydisc (ms t) 0) (FormalKP.facet f) +
        (fun _ ↦ b f) + (Eφ * Eφ) * Gφ := funext fun x ↦ by simp [sq]
  rw [hrhs]
  refine eventuallyEq_of_taylorMvSeries_eq hLφ
    (((hρφ.const_smul.add hdh).add analyticAt_const).add ((hEφ.mul hEφ).mul hGφ)) ?_
  rw [tLφ, hid f, taylorMvSeries_add ((hρφ.const_smul.add hdh).add analyticAt_const)
      ((hEφ.mul hEφ).mul hGφ), taylorMvSeries_add (hρφ.const_smul.add hdh) analyticAt_const,
    taylorMvSeries_add hρφ.const_smul hdh, taylorMvSeries_smul _ hρφ, tρφ,
    taylorMvSeries_d_h hman, taylorMvSeries_const, taylorMvSeries_mul (hEφ.mul hEφ) hGφ,
    taylorMvSeries_mul hEφ hEφ, tEφ, (taylorMvSeries_kpEquationFun f).2, tGφ,
    taylorMvSeries_evalPolydisc (hRg f), sq]
  simp only [fun t ↦ taylorMvSeries_evalPolydisc (hRm t) (0 : CubeVertex → ℂ)]

end KP

end IntegrableSystems.Variational.VBKP.Analytic
