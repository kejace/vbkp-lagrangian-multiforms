module

public import IntegrableSystems.Variational.VBKP.ConjH.JetRestriction
public import IntegrableSystems.Variational.VBKP.ConjH.HomogeneousJets
public import IntegrableSystems.Variational.VBKP.ConjH.NormalPowers
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite

/-!
# From actual cubic restriction to all-degree ambient injectivity

The finite input is injectivity of the semantic map `JetRestriction.W`.
The geometric input is surjectivity of the common linear star onto the
actual face tangent hyperplanes. The slope matrix is arbitrary subject to
an explicit identification with the linear jets of `MaskCharts.x`.

Reconstruction by `piPull_rhoPull` identifies the leading jet of a local
restriction with its global pullback. Surjectivity onto the seven free
coordinates makes the linear pullback injective. Thus a vanishing global
cubic restriction has actual local order at least four, which is exactly
the hypothesis of `restrictionThroughThree_injective`. No finite rank or
tangent surjectivity certificate is asserted here.

All face slots use increasing local masks. The free seven exclude local
mask seven. Ambient embeddings and signs are the committed mask tables.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.CubicRestriction

open MvPolynomial Finset
open NormalPowers HomogeneousJets

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Ordinary slopes of the translated BKP quadric, in local mask order. -/
def faceNormal (f : Fin 8) : Fin 8 → K :=
  let a : Fin 8 → K := fun i ↦ MaskCharts.point (MaskCharts.faceMask f i)
  ![a 7, -a 6, a 5, -a 4, -a 3, a 2, -a 1, a 0]

omit [CharZero K] in
/-- These coefficients are the actual ordinary first partials at the center. -/
theorem faceNormal_eq_partial (f : Fin 8) (i : Fin 8) :
    faceNormal (K := K) f i = MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv i (JetRestriction.translatedQuadric f)) := by
  fin_cases i <;> simp [faceNormal, JetRestriction.translatedQuadric,
    MaskCharts.quadric, Derivation.leibniz, smul_eq_mul]

/-- Every slope is nonzero at the committed rational witness. -/
theorem faceNormal_ne_zero (f : Fin 8) (i : Fin 8) :
    faceNormal (K := K) f i ≠ 0 := by
  fin_cases i <;> simp [faceNormal, MaskCharts.point_ne_zero]

/-- The seven free linear coordinates of a face in the global star. -/
def freeLinear (dx : Fin 11 → Fin 16 → K) (f : Fin 8) (i : Fin 7) :
    MvPolynomial (Fin 11) K :=
  linearCoordinates (fun a j ↦ dx a (MaskCharts.faceMask f j.castSucc)) i

/-- The corresponding map on directions uses ordinary, undivided slopes. -/
def freeDirection (dx : Fin 11 → Fin 16 → K) (f : Fin 8)
    (s : Fin 11 → K) : Fin 7 → K :=
  fun i ↦ projectDirection dx s (MaskCharts.faceMask f i.castSucc)

/-- Linear component identification required of the arbitrary slope matrix. -/
def LinearIdentification (dx : Fin 11 → Fin 16 → K) : Prop :=
  ∀ v, jet 1 (MaskCharts.x (K := K) v) = linearCoordinates dx v

/-- Tangent surjectivity for the actual mask embeddings and actual normals. -/
def TangentSurjective (dx : Fin 11 → Fin 16 → K) : Prop :=
  ∀ f t, Tangent (faceNormal f) t → ∃ s : Fin 11 → K,
    ∀ i, projectDirection dx s (MaskCharts.faceMask f i) = t i

/-- Deleting the solved coordinate of a surjective tangent projection leaves
seven independent free coordinates. No chart inverse is assumed. -/
theorem freeDirection_surjective (dx : Fin 11 → Fin 16 → K)
    (hsurj : TangentSurjective dx) (f : Fin 8) :
    Function.Surjective (freeDirection dx f) := by
  intro y
  let n := faceNormal (K := K) f
  let a : K := -(∑ i : Fin 7, y i * n i.castSucc) / n 7
  let t : Fin 8 → K := (Fin.last 7).insertNth a y
  have hf (i : Fin 7) : t i.castSucc = y i := by
    simpa only [t, Fin.succAbove_last] using
      Fin.insertNth_apply_succAbove (α := fun _ ↦ K) (Fin.last 7) a y i
  have htop : t 7 = a :=
    Fin.insertNth_apply_same (α := fun _ ↦ K) (Fin.last 7) a y
  have ht : Tangent n t := by
    rw [Tangent, Fin.sum_univ_castSucc]
    change (∑ i : Fin 7, t i.castSucc * n i.castSucc) + t 7 * n 7 = 0
    simp only [hf, htop]
    dsimp [a]
    field_simp [show n 7 ≠ 0 from faceNormal_ne_zero f 7]
    ring
  obtain ⟨s, hs⟩ := hsurj f t ht
  refine ⟨s, ?_⟩
  funext i
  change projectDirection dx s (MaskCharts.faceMask f i.castSucc) = y i
  rw [hs]
  exact hf i

omit [CharZero K] in
/-- Evaluating a linear coordinate on a direction is matrix multiplication. -/
theorem eval_linearCoordinates {σ τ : Type*} [Fintype τ]
    (L : τ → σ → K) (s : τ → K) (i : σ) :
    eval s (linearCoordinates L i) = projectDirection L s i := by
  simp only [linearCoordinates, projectDirection, map_sum, map_mul, eval_C, eval_X]
  apply sum_congr rfl
  intro a _
  exact mul_comm _ _

/-- Surjectivity of a linear coordinate map makes polynomial pullback injective.
This uses equality of polynomial functions over the characteristic-zero field. -/
theorem linearPullback_injective {σ τ : Type*} [Fintype τ]
    (L : τ → σ → K) (hs : Function.Surjective (projectDirection L)) :
    Function.Injective (aeval (R := K) (linearCoordinates L)) := by
  intro P Q h
  apply MvPolynomial.funext
  intro y
  obtain ⟨s, rfl⟩ := hs y
  have he := congrArg (eval s) h
  have hp (R : MvPolynomial σ K) :
      eval s (aeval (linearCoordinates L) R) = eval (projectDirection L s) R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add R S hR hS => simp only [map_add, hR, hS]
    | mul_X R i hR => simp only [map_mul, aeval_X, hR, eval_X,
        eval_linearCoordinates]
  simpa only [hp] using he

omit [CharZero K] in
/-- The free-seven substitution is the linear jet of the actual `pi` chart. -/
theorem jet_pi_eq_freeLinear (dx : Fin 11 → Fin 16 → K)
    (hdx : LinearIdentification dx) (f : Fin 8) (i : Fin 7) :
    jet 1 (MaskCharts.pi (K := K) f i) = freeLinear dx f i :=
  hdx (MaskCharts.faceMask f i.castSucc)

/-- The pullback of the local linear reconstruction is the full linear face.
This is obtained from actual nonlinear reconstruction, not a matrix hypothesis. -/
theorem linear_reconstruction (dx : Fin 11 → Fin 16 → K)
    (hdx : LinearIdentification dx) (f : Fin 8) (i : Fin 8) :
    aeval (freeLinear dx f) (jet 1 (MaskCharts.rho (K := K) f i)) =
      linearCoordinates dx (MaskCharts.faceMask f i) := by
  have h := congrArg (jet 1) (MaskCharts.rho_comp_pi (K := K) f i)
  have ho : (1 : ℕ∞) ≤ (MaskCharts.rho (K := K) f i).order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (MaskCharts.rho_constant f i)
  rw [MaskCharts.piPull, MvPowerSeries.substAlgHom_apply,
    jet_subst_leading _ (MaskCharts.pi_constant f) _ ho] at h
  change ∀ v, jet 1 (MaskCharts.x (K := K) v) = linearCoordinates dx v at hdx
  simpa only [jet_pi_eq_freeLinear dx hdx, hdx] using h

/-- The leading local restriction, pulled to the star, is the given global
homogeneous restriction. The input may have any homogeneous degree. -/
theorem leading_rhoPull_reconstruction (dx : Fin 11 → Fin 16 → K)
    (hdx : LinearIdentification dx) (f : Fin 8)
    {P : MvPolynomial (Fin 8) K} {d : ℕ} (hP : P.IsHomogeneous d) :
    aeval (freeLinear dx f)
      (jet d (MaskCharts.rhoPull f (P : MvPowerSeries (Fin 8) K))) =
      aeval (linearCoordinates (fun a i ↦ dx a (MaskCharts.faceMask f i))) P := by
  have ho : (d : ℕ∞) ≤
      (MaskCharts.rhoPull f (P : MvPowerSeries (Fin 8) K)).order := by
    simpa only [MaskCharts.rhoPull, MvPowerSeries.substAlgHom_apply] using
      (order_coe hP).trans (order_subst _ (MaskCharts.rho_constant f) _)
  have h := congrArg (jet d) (MaskCharts.piPull_rhoPull f
    (P : MvPowerSeries (Fin 8) K))
  rw [MaskCharts.piPull, MvPowerSeries.substAlgHom_apply,
    jet_subst_leading _ (MaskCharts.pi_constant f) _ ho,
    MaskCharts.facePull, MvPowerSeries.substAlgHom_apply,
    jet_subst_homogeneous _ (fun i ↦ MaskCharts.x_constant _) hP] at h
  change ∀ v, jet 1 (MaskCharts.x (K := K) v) = linearCoordinates dx v at hdx
  have he : (fun i ↦ linearCoordinates dx (MaskCharts.faceMask f i)) =
      linearCoordinates (fun a i ↦ dx a (MaskCharts.faceMask f i)) := by
    funext i
    rfl
  simpa only [jet_pi_eq_freeLinear dx hdx, hdx, he] using h

/-- Global linear vanishing forces the corresponding local leading jet to
vanish, using only surjectivity of the seven free coordinates. -/
theorem jet_rhoPull_eq_zero (dx : Fin 11 → Fin 16 → K)
    (hdx : LinearIdentification dx) (hsurj : TangentSurjective dx) (f : Fin 8)
    {P : MvPolynomial (Fin 8) K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hr : aeval (linearCoordinates (fun a i ↦ dx a (MaskCharts.faceMask f i))) P = 0) :
    jet d (MaskCharts.rhoPull f (P : MvPowerSeries (Fin 8) K)) = 0 := by
  have hi := linearPullback_injective
    (fun a (i : Fin 7) ↦ dx a (MaskCharts.faceMask f i.castSucc))
    (freeDirection_surjective dx hsurj f)
  apply hi
  rw [map_zero]
  exact (leading_rhoPull_reconstruction dx hdx f hP).trans hr

/-- Equivalently, the homogeneous polynomial vanishes on the local linear
parts of `rho`; these are extracted from the actual formal chart. -/
theorem local_linear_restriction_eq_zero (dx : Fin 11 → Fin 16 → K)
    (hdx : LinearIdentification dx) (hsurj : TangentSurjective dx) (f : Fin 8)
    {P : MvPolynomial (Fin 8) K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hr : aeval (linearCoordinates (fun a i ↦ dx a (MaskCharts.faceMask f i))) P = 0) :
    aeval (fun i ↦ jet 1 (MaskCharts.rho (K := K) f i)) P = 0 := by
  rw [← jet_subst_homogeneous _ (MaskCharts.rho_constant f) hP]
  simpa only [MaskCharts.rhoPull, MvPowerSeries.substAlgHom_apply] using
    jet_rhoPull_eq_zero dx hdx hsurj f hP hr

omit [CharZero K] in
/-- A vanishing leading jet raises an established total-order bound by one. -/
theorem order_succ_of_jet_eq_zero {σ : Type*} [Finite σ]
    {F : MvPowerSeries σ K} {d : ℕ} (ho : (d : ℕ∞) ≤ F.order)
    (hj : jet d F = 0) : ((d + 1 : ℕ) : ℕ∞) ≤ F.order := by
  apply MvPowerSeries.nat_le_order
  intro e he
  by_cases hed : e.degree < d
  · exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hed) ho)
  · have hed : e.degree = d := by omega
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff e) hj
    simpa [coeff_jet, hed] using hc

/-- Actual local restriction gains one order when the global homogeneous
restriction vanishes. In degree three the resulting bound is four. -/
theorem order_rhoPull_of_linear_zero (dx : Fin 11 → Fin 16 → K)
    (hdx : LinearIdentification dx) (hsurj : TangentSurjective dx) (f : Fin 8)
    {P : MvPolynomial (Fin 8) K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hr : aeval (linearCoordinates (fun a i ↦ dx a (MaskCharts.faceMask f i))) P = 0) :
    ((d + 1 : ℕ) : ℕ∞) ≤
      (MaskCharts.rhoPull f (P : MvPowerSeries (Fin 8) K)).order := by
  apply order_succ_of_jet_eq_zero _ (jet_rhoPull_eq_zero dx hdx hsurj f hP hr)
  simpa only [MaskCharts.rhoPull, MvPowerSeries.substAlgHom_apply] using
    (order_coe hP).trans (order_subst _ (MaskCharts.rho_constant f) _)

omit [CharZero K] in
/-- Concrete signed ambient cycles satisfy the committed signed-sum predicate. -/
theorem ambientSum_eq_zero {d : ℕ} {P : Fin 8 → MvPolynomial (Fin 8) K}
    (hP : AmbientCycle MaskCharts.faceMask (MaskCharts.faceSign (K := K)) d P) :
    JetRestriction.ambientSum P = 0 := by
  simpa only [JetRestriction.ambientSum, smul_eq_C_mul] using hP.2.2

/-- Every homogeneous signed ambient cubic cycle is detected on the linear
star. Square support is not needed for this finite-degree assertion. -/
theorem cubic_restriction_injective (hW : Function.Injective (JetRestriction.W (K := K)))
    (dx : Fin 11 → Fin 16 → K) (hdx : LinearIdentification dx)
    (hsurj : TangentSurjective dx) (P : Fin 8 → MvPolynomial (Fin 8) K)
    (hP : ∀ f, (P f).IsHomogeneous 3) (hsum : JetRestriction.ambientSum P = 0)
    (hr : ∀ f, ambientRestriction MaskCharts.faceMask dx P f = 0) : P = 0 := by
  let p : JetRestriction.AmbientBoundaryJets K :=
    ⟨P, (fun f ↦ (hP f).totalDegree_le), hsum⟩
  let z : JetRestriction.AmbientBoundaryJets K :=
    ⟨0, (fun _ ↦ by simp), by simp [JetRestriction.ambientSum]⟩
  have he : JetRestriction.restrictionJet p = JetRestriction.restrictionJet z := by
    funext f
    change (MaskCharts.rhoPull f (P f : MvPowerSeries (Fin 8) K)).truncTotal 4 = _
    have ho := order_rhoPull_of_linear_zero dx hdx hsurj f (hP f) (hr f)
    have hz := (JetRestriction.truncTotal_eq_iff_order_sub 4
      (MaskCharts.rhoPull f (P f : MvPowerSeries (Fin 8) K)) 0).mpr
      (by simpa using ho)
    simpa [JetRestriction.restrictionJet, z] using hz
  exact congrArg Subtype.val (JetRestriction.restrictionThroughThree_injective hW he)

/-- W injectivity supplies the cubic base required by the ambient induction.
Both local division and free-seven injectivity have already been discharged. -/
theorem cubic_base (hW : Function.Injective (JetRestriction.W (K := K)))
    (dx : Fin 11 → Fin 16 → K) (hdx : LinearIdentification dx)
    (hsurj : TangentSurjective dx) (P : Fin 8 → MvPolynomial (Fin 8) K)
    (hP : AmbientCycle MaskCharts.faceMask (MaskCharts.faceSign (K := K)) 3 P)
    (hr : ∀ f, ambientRestriction MaskCharts.faceMask dx P f = 0) : P = 0 :=
  cubic_restriction_injective hW dx hdx hsurj P hP.1 (ambientSum_eq_zero hP) hr

/-- All-degree injectivity for the actual mask embeddings and face signs,
conditional only on W and the stated linear-star geometric hypotheses. -/
theorem ambientInjectiveTail (hW : Function.Injective (JetRestriction.W (K := K)))
    (dx : Fin 11 → Fin 16 → K) (hdx : LinearIdentification dx)
    (hsurj : TangentSurjective dx) {d : ℕ} (hd : 3 ≤ d)
    {P : Fin 8 → MvPolynomial (Fin 8) K}
    (hP : AmbientCycle MaskCharts.faceMask (MaskCharts.faceSign (K := K)) d P)
    (hr : ∀ f, ambientRestriction MaskCharts.faceMask dx P f = 0) : P = 0 :=
  NormalPowers.ambientInjectiveTail MaskCharts.faceMask MaskCharts.faceSign dx
    faceNormal faceNormal_ne_zero hsurj (cubic_base hW dx hdx hsurj) hd hP hr

end

end IntegrableSystems.Variational.VBKP.ConjH.CubicRestriction
