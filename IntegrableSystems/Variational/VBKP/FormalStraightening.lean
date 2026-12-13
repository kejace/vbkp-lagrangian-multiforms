module

public import IntegrableSystems.Variational.VBKP.FormalTaylorDivision
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.Logic.Equiv.Option

/-!
# Formal straightening of a regular hypersurface

The coefficient ring is an arbitrary commutative ring. A series with zero constant
coefficient and a unit coefficient in one distinguished linear direction is a formal
coordinate, with all other coordinates fixed. No assertion of analytic convergence
is made. Continuity refers to the coefficient topology over a discrete base ring.

The construction uses Mathlib's recursively constructed univariate compositional
inverse, with the tangential power series as coefficient ring. Subtracting the
constant term in the distinguished variable permits this inverse; a tangential
shear then restores that term. Thus tangential terms, including linear ones, are
allowed. The final division theorem tests the coefficients of the inverse pullback
in distinguished degrees zero and one, with arbitrary tangential exponents.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open MvPowerSeries Finsupp
open scoped MvPowerSeries.WithPiTopology

noncomputable section

namespace FormalStraightening

variable {K τ : Type*} [CommRing K]

local instance : Filter.TendstoCofinite (Option.some : τ → Option τ) :=
  Filter.tendstoCofinite_of_injective (Option.some_injective τ)

/-- Univariate substitution is an algebra equivalence when the constant coefficient
is zero and the linear coefficient is a unit. Its inverse is Mathlib's recursive
compositional inverse, over the same commutative coefficient ring. -/
def univariateEquiv (P : PowerSeries K) (h0 : P.constantCoeff = 0)
    (h1 : IsUnit (P.coeff 1)) : PowerSeries K ≃ₐ[K] PowerSeries K :=
  AlgEquiv.ofAlgHom
    (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0))
    (PowerSeries.substAlgHom (PowerSeries.HasSubst.substInvOfIsUnit P h1))
    (by
      apply AlgHom.ext
      intro f
      simp only [AlgHom.comp_apply, PowerSeries.coe_substAlgHom, AlgHom.id_apply]
      rw [PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.substInvOfIsUnit P h1)
        (PowerSeries.HasSubst.of_constantCoeff_zero' h0),
        PowerSeries.subst_substInvOfIsUnit_left P h0 h1, PowerSeries.X_subst])
    (by
      apply AlgHom.ext
      intro f
      simp only [AlgHom.comp_apply, PowerSeries.coe_substAlgHom, AlgHom.id_apply]
      rw [PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero' h0)
        (PowerSeries.HasSubst.substInvOfIsUnit P h1),
        PowerSeries.subst_substInvOfIsUnit_right P h0 h1, PowerSeries.X_subst])

/-- The forward map of the univariate equivalence is substitution by `P`. -/
theorem univariateEquiv_apply (P : PowerSeries K) (h0 : P.constantCoeff = 0)
    (h1 : IsUnit (P.coeff 1)) (f : PowerSeries K) :
    univariateEquiv P h0 h1 f = f.subst P := by
  change PowerSeries.substAlgHom
    (PowerSeries.HasSubst.of_constantCoeff_zero' h0) f = _
  rw [PowerSeries.coe_substAlgHom]

/-- The inverse map is substitution by the recursively defined inverse series. -/
theorem univariateEquiv_symm_apply (P : PowerSeries K) (h0 : P.constantCoeff = 0)
    (h1 : IsUnit (P.coeff 1)) (f : PowerSeries K) :
    (univariateEquiv P h0 h1).symm f = f.subst (P.substInvOfIsUnit h1) := by
  change PowerSeries.substAlgHom (PowerSeries.HasSubst.substInvOfIsUnit P h1) f = _
  rw [PowerSeries.coe_substAlgHom]

/-- The univariate change sends the formal variable to `P`. -/
@[simp] theorem univariateEquiv_X (P : PowerSeries K) (h0 : P.constantCoeff = 0)
    (h1 : IsUnit (P.coeff 1)) : univariateEquiv P h0 h1 PowerSeries.X = P := by
  rw [univariateEquiv_apply, PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]

/-- With zero constant term, each output coefficient of substitution is a finite
sum of input coefficients. This formula holds over any commutative ring. -/
theorem coeff_univariate_subst (P f : PowerSeries K) (h0 : P.constantCoeff = 0) (n : ℕ) :
    PowerSeries.coeff n (f.subst P) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff n (P ^ i) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hnot
  have hni : n < i := by
    have : ¬ i < n + 1 := by simpa only [Finset.mem_coe, Finset.mem_range] using hnot
    omega
  obtain ⟨H, hH⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hz : PowerSeries.coeff n (P ^ i) = 0 := by
    rw [hH, mul_pow, PowerSeries.coeff_X_pow_mul']
    simp [not_le.mpr hni]
  exact hi (by simp [hz])

/-- Univariate substitution with zero constant term is continuous for the
coefficient topology over every topological commutative ring. -/
theorem continuous_univariate_subst [TopologicalSpace K] [IsTopologicalRing K]
    (P : PowerSeries K) (h0 : P.constantCoeff = 0) :
    Continuous (fun f : PowerSeries K ↦ f.subst P) := by
  apply continuous_pi
  intro d
  have hd : d = single () (d ()) := by
    apply Finsupp.ext
    intro u
    cases u
    simp
  rw [hd]
  change Continuous (fun f : PowerSeries K ↦ PowerSeries.coeff (d ()) (f.subst P))
  simp_rw [coeff_univariate_subst P _ h0]
  exact continuous_finsetSum _ fun i _ ↦
    (MvPowerSeries.WithPiTopology.continuous_coeff K (single () i)).mul continuous_const

/-- Regrouping by the exponent of `none` is continuous in the coefficient topology. -/
theorem continuous_optionEquiv [TopologicalSpace K] :
    Continuous (optionEquivLeft τ K) := by
  apply continuous_pi
  intro d
  apply continuous_pi
  intro a
  have hd : d = single () (d ()) := by
    apply Finsupp.ext
    intro u
    cases u
    simp
  conv => arg 1; ext f; rw [hd]
  change Continuous (fun f : MvPowerSeries (Option τ) K ↦
    coeff a (PowerSeries.coeff (d ()) (optionEquivLeft τ K f)))
  simp_rw [coeff_coeff_optionEquivLeft]
  exact MvPowerSeries.WithPiTopology.continuous_coeff K _

/-- Undoing the regrouping is also continuous in the coefficient topology. -/
theorem continuous_optionEquiv_symm [TopologicalSpace K] :
    Continuous (optionEquivLeft τ K).symm := by
  apply continuous_pi
  intro d
  have hd : d.some.optionElim (d none) = d := by ext u; cases u <;> simp
  change Continuous (fun f ↦ coeff d ((optionEquivLeft τ K).symm f))
  conv => arg 1; ext f; rw [← hd, ← coeff_coeff_optionEquivLeft]
  simp only [AlgEquiv.apply_symm_apply]
  exact (MvPowerSeries.WithPiTopology.continuous_coeff K d.some).comp
    (MvPowerSeries.WithPiTopology.continuous_coeff (MvPowerSeries τ K)
      (single () (d none)))

/-- Inclusion of tangential series agrees with the constant series under regrouping. -/
theorem optionEquiv_rename_some (b : MvPowerSeries τ K) :
    optionEquivLeft τ K (rename Option.some b) = PowerSeries.C b := by
  ext n a
  rw [coeff_coeff_optionEquivLeft, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst n
    have ha : a.optionElim 0 = a.embDomain Function.Embedding.some := by
      ext u; cases u <;> simp
    simpa only [ha, Function.Embedding.some_apply, ite_true] using
      coeff_embDomain_rename (Function.Embedding.some : τ ↪ Option τ) b a
  · rw [ite_eq_right hn, coeff_zero]
    apply coeff_rename_eq_zero
    rintro ⟨d, hd⟩
    have := congrArg (fun e : Option τ →₀ ℕ ↦ e none) hd
    have hz : (mapDomain Option.some d) none = 0 := by
      have hm : mapDomain Option.some d = embDomain Function.Embedding.some d := by
        simpa only [Function.Embedding.some_apply] using
          (embDomain_eq_mapDomain Function.Embedding.some d).symm
      rw [hm]
      simp
    exact hn (by simpa [hz] using this.symm)

/-- A substitution fixing each tangential variable fixes every tangential series. -/
theorem subst_rename_some {a : Option τ → MvPowerSeries (Option τ) K}
    (ha : HasSubst a) (hfix : ∀ i, a (some i) = X (some i)) (b : MvPowerSeries τ K) :
    subst a (rename Option.some b) = rename Option.some b := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp Option.some) ha]
  simp only [Function.comp_apply, subst_X ha, hfix]
  rfl

/-- A shear adds a tangential series to the distinguished variable. -/
def shearVars (b : MvPowerSeries τ K) : Option τ → MvPowerSeries (Option τ) K
  | none => X none + rename Option.some b
  | Option.some i => X (Option.some i)

/-- A zero tangential constant term makes the shear a valid substitution. -/
theorem hasSubst_shearVars [Finite τ] (b : MvPowerSeries τ K)
    (hb : constantCoeff b = 0) : HasSubst (shearVars b) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  cases i <;> simp [shearVars, hb]

/-- The shears with increments `b` and `-b` compose to the identity. -/
theorem shear_cancel [Finite τ] (b : MvPowerSeries τ K) (hb : constantCoeff b = 0)
    (f : MvPowerSeries (Option τ) K) :
    subst (shearVars (-b)) (subst (shearVars b) f) = f := by
  have hp := hasSubst_shearVars b hb
  have hm := hasSubst_shearVars (-b) (by simp [hb])
  rw [subst_comp_subst_apply hp hm]
  have he : (fun i ↦ subst (shearVars (-b)) (shearVars b i)) = X := by
    funext i
    cases i with
    | none =>
      rw [shearVars, subst_add hm, subst_X hm,
        subst_rename_some hm (fun _ ↦ rfl)]
      simp [shearVars]
    | some i => simp [shearVars, subst_X hm]
  rw [he, subst_self]
  rfl

/-- The tangential shear is an actual algebra automorphism, with inverse shear `-b`. -/
def shearEquiv [Finite τ] (b : MvPowerSeries τ K) (hb : constantCoeff b = 0) :
    MvPowerSeries (Option τ) K ≃ₐ[K] MvPowerSeries (Option τ) K :=
  AlgEquiv.ofAlgHom (substAlgHom (hasSubst_shearVars b hb))
    (substAlgHom (hasSubst_shearVars (-b) (by simp [hb])))
    (by
      apply AlgHom.ext
      intro f
      simpa using shear_cancel (-b) (by simp [hb]) f)
    (by
      apply AlgHom.ext
      intro f
      simpa only [AlgHom.comp_apply, substAlgHom_apply, AlgHom.id_apply] using
        shear_cancel b hb f)

/-- The forward shear sends variables to the specified family. -/
@[simp] theorem shearEquiv_X [Finite τ] (b : MvPowerSeries τ K)
    (hb : constantCoeff b = 0) (i : Option τ) :
    shearEquiv b hb (X i) = shearVars b i := substAlgHom_X (hasSubst_shearVars b hb) i

/-- Separate the term independent of the distinguished variable. -/
def centered (Q : MvPowerSeries (Option τ) K) : PowerSeries (MvPowerSeries τ K) :=
  optionEquivLeft τ K Q - PowerSeries.C (PowerSeries.constantCoeff (optionEquivLeft τ K Q))

/-- The centered series has zero constant term as a univariate series. -/
@[simp] theorem constantCoeff_centered (Q : MvPowerSeries (Option τ) K) :
    (centered Q).constantCoeff = 0 := by simp [centered]

/-- The constant term of its linear coefficient is the original distinguished
linear coefficient, so that coefficient is a unit in the tangential series ring. -/
theorem isUnit_coeff_centered (Q : MvPowerSeries (Option τ) K)
    (h1 : IsUnit (coeff (single none 1) Q)) : IsUnit ((centered Q).coeff 1) := by
  rw [isUnit_iff_constantCoeff]
  simpa [centered, ← coeff_zero_eq_constantCoeff_apply,
    coeff_coeff_optionEquivLeft, optionElim_zero] using h1

/-- The constant term of the tangential increment is the original constant term. -/
theorem constantCoeff_tangential (Q : MvPowerSeries (Option τ) K) :
    constantCoeff (PowerSeries.constantCoeff (optionEquivLeft τ K Q)) = constantCoeff Q := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_optionEquivLeft]
  simp [coeff_zero_eq_constantCoeff_apply]

/-- Straighten the centered series using the recursively constructed univariate inverse. -/
def centeredEquiv (Q : MvPowerSeries (Option τ) K)
    (h1 : IsUnit (coeff (single none 1) Q)) :
    MvPowerSeries (Option τ) K ≃ₐ[K] MvPowerSeries (Option τ) K :=
  (optionEquivLeft τ K).trans
    (((univariateEquiv (centered Q) (constantCoeff_centered Q)
      (isUnit_coeff_centered Q h1)).restrictScalars K).trans (optionEquivLeft τ K).symm)

/-- The centered change has the expected distinguished coordinate. -/
theorem centeredEquiv_X_none (Q : MvPowerSeries (Option τ) K)
    (h1 : IsUnit (coeff (single none 1) Q)) :
    centeredEquiv Q h1 (X none) = (optionEquivLeft τ K).symm (centered Q) := by
  simp [centeredEquiv]

/-- Every tangential series is fixed by the centered change, including infinite series. -/
theorem centeredEquiv_rename_some (Q : MvPowerSeries (Option τ) K)
    (h1 : IsUnit (coeff (single none 1) Q)) (b : MvPowerSeries τ K) :
    centeredEquiv Q h1 (rename Option.some b) = rename Option.some b := by
  apply (optionEquivLeft τ K).injective
  simp only [centeredEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    AlgEquiv.restrictScalars_apply, optionEquiv_rename_some, univariateEquiv_apply,
    PowerSeries.subst_C]
  rfl

/-- The centered change is continuous for the coefficient topology over every
 topological commutative base ring. -/
theorem continuous_centeredEquiv [TopologicalSpace K] [IsTopologicalRing K]
    (Q : MvPowerSeries (Option τ) K) (h1 : IsUnit (coeff (single none 1) Q)) :
    Continuous (centeredEquiv Q h1) := by
  have h := continuous_optionEquiv_symm.comp
    ((continuous_univariate_subst (centered Q) (constantCoeff_centered Q)).comp
      (continuous_optionEquiv (τ := τ) (K := K)))
  change Continuous (fun x ↦ centeredEquiv Q h1 x)
  simp only [centeredEquiv, AlgEquiv.trans_apply,
    AlgEquiv.restrictScalars_apply, univariateEquiv_apply]
  exact h

/-- The inverse centered change is continuous in the same coefficient topology. -/
theorem continuous_centeredEquiv_symm [TopologicalSpace K] [IsTopologicalRing K]
    (Q : MvPowerSeries (Option τ) K) (h1 : IsUnit (coeff (single none 1) Q)) :
    Continuous (centeredEquiv Q h1).symm := by
  have h := continuous_optionEquiv_symm.comp
    ((continuous_univariate_subst
      ((centered Q).substInvOfIsUnit (isUnit_coeff_centered Q h1))
      (PowerSeries.constantCoeff_substInvOfIsUnit _ _)).comp
        (continuous_optionEquiv (τ := τ) (K := K)))
  change Continuous (fun x ↦ (centeredEquiv Q h1).symm x)
  simp only [centeredEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply,
    univariateEquiv_symm_apply]
  exact h

/-- The full coordinate change, with the tangential constant term restored by a
shear. The hypotheses are exactly zero constant term and a unit distinguished
linear coefficient; no restriction is imposed on the other linear coefficients. -/
def optionStraightening [Finite τ] (Q : MvPowerSeries (Option τ) K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single none 1) Q)) :
    MvPowerSeries (Option τ) K ≃ₐ[K] MvPowerSeries (Option τ) K :=
  (shearEquiv (PowerSeries.constantCoeff (optionEquivLeft τ K Q))
    ((constantCoeff_tangential Q).trans h0)).trans (centeredEquiv Q h1)

/-- The constructed automorphism sends the distinguished variable to `Q`. -/
@[simp] theorem optionStraightening_X_none [Finite τ] (Q : MvPowerSeries (Option τ) K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single none 1) Q)) :
    optionStraightening Q h0 h1 (X none) = Q := by
  simp only [optionStraightening, AlgEquiv.trans_apply, shearEquiv_X, shearVars, map_add,
    centeredEquiv_X_none, centeredEquiv_rename_some]
  apply (optionEquivLeft τ K).injective
  simp [centered, optionEquiv_rename_some]

/-- The constructed automorphism fixes every other variable. -/
@[simp] theorem optionStraightening_X_some [Finite τ] (Q : MvPowerSeries (Option τ) K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single none 1) Q)) (i : τ) :
    optionStraightening Q h0 h1 (X (some i)) = X (some i) := by
  change centeredEquiv Q h1 (shearEquiv _
    ((constantCoeff_tangential Q).trans h0) (X (some i))) = _
  rw [shearEquiv_X, shearVars, ← rename_X Option.some i, centeredEquiv_rename_some]

/-- Both directions of the formal coordinate change are continuous. The base ring
has the discrete uniformity and the series have the induced coefficient topology. -/
theorem continuous_optionStraightening [Finite τ] [UniformSpace K] [DiscreteUniformity K]
    (Q : MvPowerSeries (Option τ) K) (h0 : constantCoeff Q = 0)
    (h1 : IsUnit (coeff (single none 1) Q)) :
    Continuous (optionStraightening Q h0 h1) ∧ Continuous (optionStraightening Q h0 h1).symm := by
  let b := PowerSeries.constantCoeff (optionEquivLeft τ K Q)
  have hb : constantCoeff b = 0 := (constantCoeff_tangential Q).trans h0
  constructor
  · have h := (continuous_centeredEquiv Q h1).comp
      (continuous_subst (R := K) (hasSubst_shearVars b hb))
    change Continuous (fun x ↦ optionStraightening Q h0 h1 x)
    simp only [optionStraightening, AlgEquiv.trans_apply,
      shearEquiv, AlgEquiv.ofAlgHom_apply, substAlgHom_apply]
    exact h
  · have h := (continuous_subst (R := K) (hasSubst_shearVars (-b) (by simp [hb]))).comp
      (continuous_centeredEquiv_symm Q h1)
    change Continuous (fun x ↦ (optionStraightening Q h0 h1).symm x)
    simp only [optionStraightening, AlgEquiv.symm_trans_apply,
      shearEquiv, AlgEquiv.ofAlgHom_symm_apply, substAlgHom_apply]
    exact h

/-- A relabelling of variables is continuous over a discrete base ring. -/
theorem continuous_renameEquiv {σ : Type*} [UniformSpace K] [DiscreteUniformity K]
    (e : σ ≃ τ) : Continuous (renameEquiv K e) := by
  have h : (renameEquiv K e : MvPowerSeries _ K → MvPowerSeries _ K) =
      subst (X ∘ e) := by
    funext f
    simp only [renameEquiv_apply, RingHom.toFun_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe]
    exact rename_eq_subst e f
  rw [h]
  exact continuous_subst (HasSubst.X_comp e)

/-- Relabelling preserves the coefficient of the correspondingly relabelled variable. -/
theorem coeff_renameEquiv_single {σ : Type*} (e : σ ≃ τ) (f : MvPowerSeries σ K) (v : σ) :
    coeff (single (e v) 1) (renameEquiv K e f) = coeff (single v 1) f := by
  simpa only [embDomain_single, Equiv.coe_toEmbedding, renameEquiv_apply,
    RingHom.toFun_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    coeff_embDomain_rename e.toEmbedding f (single v 1)

end FormalStraightening

open FormalStraightening

variable {K σ : Type*} [CommRing K] [Finite σ] [DecidableEq σ]

omit [Finite σ] in
/-- The distinguished coefficient remains a unit after separating the other variables. -/
theorem formalStraightening_relabel_unit (v0 : σ) (Q : MvPowerSeries σ K)
    (h1 : IsUnit (coeff (single v0 1) Q)) :
    IsUnit (coeff (single none 1)
      ((renameEquiv K (Equiv.optionSubtypeNe v0)).symm Q)) := by
  have h := coeff_renameEquiv_single (Equiv.optionSubtypeNe v0).symm Q v0
  rw [Equiv.optionSubtypeNe_symm_self] at h
  rw [renameEquiv_symm, h]
  exact h1

/-- The formal inverse function theorem in one distinguished direction. Over an
arbitrary commutative ring and a finite variable type, zero constant coefficient
and a unit coefficient of `X v0` construct a K-algebra automorphism. Other linear
coefficients and all higher terms are unrestricted. Its continuity is proved below. -/
def formalStraightening (v0 : σ) (Q : MvPowerSeries σ K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single v0 1) Q)) :
    MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K :=
  let r := renameEquiv K (Equiv.optionSubtypeNe v0)
  r.symm.trans ((optionStraightening (r.symm Q)
    (by simpa only [r, renameEquiv_symm, renameEquiv_apply, RingHom.toFun_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, constantCoeff_rename] using h0)
    (formalStraightening_relabel_unit v0 Q h1)).trans r)

/-- The constructed automorphism sends `X v0` to the prescribed equation `Q`. -/
@[simp] theorem formalStraightening_X (v0 : σ) (Q : MvPowerSeries σ K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single v0 1) Q)) :
    formalStraightening v0 Q h0 h1 (X v0) = Q := by
  simp [formalStraightening]

/-- All variables other than the distinguished one are fixed. -/
theorem formalStraightening_X_of_ne (v0 : σ) (Q : MvPowerSeries σ K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single v0 1) Q))
    (w : σ) (hw : w ≠ v0) : formalStraightening v0 Q h0 h1 (X w) = X w := by
  simp [formalStraightening, Equiv.optionSubtypeNe_symm_of_ne hw]

/-- Both the constructed coordinate change and its inverse are continuous in
the coefficient topology over the discrete coefficient ring. -/
theorem formalStraightening_continuous [UniformSpace K] [DiscreteUniformity K]
    (v0 : σ) (Q : MvPowerSeries σ K) (h0 : constantCoeff Q = 0)
    (h1 : IsUnit (coeff (single v0 1) Q)) :
    Continuous (formalStraightening v0 Q h0 h1) ∧
      Continuous (formalStraightening v0 Q h0 h1).symm := by
  let r := renameEquiv K (Equiv.optionSubtypeNe v0)
  have hr := continuous_renameEquiv (K := K) (Equiv.optionSubtypeNe v0)
  have hrs := continuous_renameEquiv (K := K) (Equiv.optionSubtypeNe v0).symm
  have he := continuous_optionStraightening (r.symm Q)
    (show constantCoeff (r.symm Q) = 0 by simpa [r, RingHom.toFun_eq_coe] using h0)
    (formalStraightening_relabel_unit v0 Q h1)
  exact ⟨hr.comp (he.1.comp hrs), hr.comp (he.2.comp hrs)⟩

/-- Package the automorphism and continuity in both directions as a homeomorphism,
using the coefficient topology over a discrete coefficient ring. The underlying
map remains the K-algebra equivalence `formalStraightening`. -/
def formalStraighteningHomeomorph [UniformSpace K] [DiscreteUniformity K]
    (v0 : σ) (Q : MvPowerSeries σ K) (h0 : constantCoeff Q = 0)
    (h1 : IsUnit (coeff (single v0 1) Q)) : MvPowerSeries σ K ≃ₜ MvPowerSeries σ K where
  toEquiv := (formalStraightening v0 Q h0 h1).toEquiv
  continuous_toFun := (formalStraightening_continuous v0 Q h0 h1).1
  continuous_invFun := (formalStraightening_continuous v0 Q h0 h1).2

/-- Explicit coefficient-shift quotient for division by the distinguished variable squared. -/
def formalDistinguishedQuotient (v0 : σ) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d ↦ coeff (d + single v0 2) f

omit [Finite σ] [DecidableEq σ] in
/-- The quotient shifts only the distinguished exponent by two. -/
theorem coeff_formalDistinguishedQuotient (v0 : σ) (f : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (formalDistinguishedQuotient v0 f) = coeff (d + single v0 2) f := rfl

omit [Finite σ] [DecidableEq σ] in
/-- Vanishing in distinguished degrees zero and one gives division by `X v0` squared.
All tangential exponents are arbitrary, and no characteristic assumption is needed. -/
theorem formal_distinguished_taylor_division (v0 : σ) (f : MvPowerSeries σ K)
    (hf : ∀ d, d v0 < 2 → coeff d f = 0) :
    f = (X v0 : MvPowerSeries σ K) ^ 2 * formalDistinguishedQuotient v0 f := by
  ext d
  rw [X_pow_eq, coeff_monomial_mul]
  by_cases h : single v0 2 ≤ d
  · simp only [ite_eq_left h, one_mul]
    rw [coeff_formalDistinguishedQuotient, tsub_add_cancel_of_le h]
  · rw [ite_eq_right h]
    exact hf d (by simpa only [single_le_iff, not_le] using h)

/-- Formal hypersurface Taylor division with a constructed chart. The precise
vanishing hypothesis is: every coefficient of the inverse pullback with exponent
zero or one in the new variable `v0` vanishes, for every tangential exponent.
Under zero constant term and a unit distinguished linear coefficient of `Q`, this
proves `f = Q²g` over any commutative ring, with the displayed explicit quotient. -/
theorem formal_taylor_division_of_unit_linear (v0 : σ) (Q f : MvPowerSeries σ K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single v0 1) Q))
    (hf : ∀ d, d v0 < 2 → coeff d ((formalStraightening v0 Q h0 h1).symm f) = 0) :
    f = Q ^ 2 * formalStraightening v0 Q h0 h1
      (formalDistinguishedQuotient v0 ((formalStraightening v0 Q h0 h1).symm f)) := by
  have h := congrArg (formalStraightening v0 Q h0 h1)
    (formal_distinguished_taylor_division v0 ((formalStraightening v0 Q h0 h1).symm f) hf)
  simpa only [AlgEquiv.apply_symm_apply, map_mul, map_pow, formalStraightening_X] using h

/-- Existential form of formal hypersurface division, with exactly the coefficient
vanishing hypothesis of `formal_taylor_division_of_unit_linear`. -/
theorem exists_formal_square_quotient (v0 : σ) (Q f : MvPowerSeries σ K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single v0 1) Q))
    (hf : ∀ d, d v0 < 2 → coeff d ((formalStraightening v0 Q h0 h1).symm f) = 0) :
    ∃ g : MvPowerSeries σ K, f = Q ^ 2 * g :=
  ⟨_, formal_taylor_division_of_unit_linear v0 Q f h0 h1 hf⟩

/-- Direct application of `FormalTaylorDivision` in its tangential/transverse
coordinates, now with the coordinate equivalence constructed from the unit linear
coefficient. Vanishing means every coefficient of transverse degree below two
in the inverse pullback is zero. -/
theorem formal_transverse_division_in_constructed_chart {τ : Type*}
    [Finite τ] [DecidableEq τ] (Q f : MvPowerSeries (τ ⊕ Unit) K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single (.inr ()) 1) Q))
    (hf : ∀ d, formalTransverseDegree d < 2 →
      coeff d ((formalStraightening (.inr ()) Q h0 h1).symm f) = 0) :
    f = Q ^ 2 * formalStraightening (.inr ()) Q h0 h1
      (formalTransverseQuotient ((formalStraightening (.inr ()) Q h0 h1).symm f)) := by
  have h := congrArg (formalStraightening (.inr ()) Q h0 h1)
    (formal_single_transverse_taylor_division
      ((formalStraightening (.inr ()) Q h0 h1).symm f) hf)
  simpa only [AlgEquiv.apply_symm_apply, map_mul, map_pow, formalStraightening_X] using h

/-- Equivalent restriction-and-first-derivative hypothesis in the constructed
chart: restrict the inverse pullback and its derivative in the new transverse
variable to that variable equal to zero. These two zero series imply `Q²` division
in every characteristic. The derivatives are taken after the coordinate change. -/
theorem formal_transverse_division_in_constructed_chart_of_restriction {τ : Type*}
    [Finite τ] [DecidableEq τ] (Q f : MvPowerSeries (τ ⊕ Unit) K)
    (h0 : constantCoeff Q = 0) (h1 : IsUnit (coeff (single (.inr ()) 1) Q))
    (hf0 : formalTransverseZero ((formalStraightening (.inr ()) Q h0 h1).symm f) = 0)
    (hf1 : formalTransverseZero
      (pderiv (.inr ()) ((formalStraightening (.inr ()) Q h0 h1).symm f)) = 0) :
    f = Q ^ 2 * formalStraightening (.inr ()) Q h0 h1
      (formalTransverseQuotient ((formalStraightening (.inr ()) Q h0 h1).symm f)) := by
  apply formal_transverse_division_in_constructed_chart Q f h0 h1
  exact (formal_transverse_jet_iff _).mpr ⟨hf0, fun j ↦ by cases j; exact hf1⟩

end

end IntegrableSystems.Variational.VBKP
