module

public import IntegrableSystems.Variational.VBKP.FormalCornerBridges
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Centered formal fractional linear coordinates

A matrix with unit determinant acts wherever its affine denominator is a unit.
The adjugate gives the inverse action. At a field valued point away from the
pole, the centered action and its centered inverse give algebra equivalences
of formal power series rings. The Jacobian is diagonal with unit entries.
All substitutions are centered; no substitution of a nonzero constant into
an arbitrary formal series is used. There is no analytic convergence claim.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalMobiusCoordinates

/-- Matrix coefficients representing a fractional linear transformation. -/
structure Fractional (R : Type*) where
  a : R
  b : R
  c : R
  d : R

namespace Fractional

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Determinant of the representing matrix. -/
def det (g : Fractional R) : R := g.a * g.d - g.b * g.c

/-- Affine numerator. -/
def num (g : Fractional R) (x : R) : R := g.a * x + g.b

/-- Affine denominator; its invertibility specifies the regular domain. -/
def den (g : Fractional R) (x : R) : R := g.c * x + g.d

/-- Fractional action, interpreted on the unit-denominator domain. -/
def act (g : Fractional R) (x : R) : R := g.num x * Ring.inverse (g.den x)

/-- Adjugate matrix representing the inverse projective transformation. -/
def adj (g : Fractional R) : Fractional R := ⟨g.d, -g.b, -g.c, g.a⟩

/-- Scalar extension of a fractional transformation. -/
def map (g : Fractional R) (f : R →+* S) : Fractional S :=
  ⟨f g.a, f g.b, f g.c, f g.d⟩

@[simp] theorem det_adj (g : Fractional R) : g.adj.det = g.det := by
  simp only [det, adj]; ring

@[simp] theorem adj_adj (g : Fractional R) : g.adj.adj = g := by
  cases g; simp [adj]

@[simp] theorem det_map (g : Fractional R) (f : R →+* S) :
    (g.map f).det = f g.det := by simp [det, map]

@[simp] theorem den_map (g : Fractional R) (f : R →+* S) (x : R) :
    (g.map f).den (f x) = f (g.den x) := by simp [den, map]

/-- Scalar extension commutes with the regular action. -/
theorem act_map (g : Fractional R) (f : R →+* S) (x : R)
    (hx : IsUnit (g.den x)) : (g.map f).act (f x) = f (g.act x) := by
  rw [act, den_map, ← hx.map_ringInverse f]
  rw [act, map_mul]
  simp only [num, den, map, map_mul, map_add]

/-- Clearing the denominator of the action is valid on the regular domain. -/
theorem act_mul_den (g : Fractional R) (x : R) (hx : IsUnit (g.den x)) :
    g.act x * g.den x = g.num x := by
  rw [act, mul_assoc, Ring.inverse_mul_cancel _ hx, mul_one]

/-- The inverse denominator times the forward denominator is the determinant. -/
theorem adj_den_mul (g : Fractional R) (x : R) (hx : IsUnit (g.den x)) :
    g.adj.den (g.act x) * g.den x = g.det := by
  have h := g.act_mul_den x hx
  dsimp [den, num, adj, det] at *
  linear_combination -g.c * h

/-- The inverse action is regular at the image of every regular point. -/
theorem regular_adj (g : Fractional R) (hg : IsUnit g.det) (x : R)
    (hx : IsUnit (g.den x)) : IsUnit (g.adj.den (g.act x)) := by
  have h : IsUnit (g.adj.den (g.act x) * g.den x) := by
    rw [g.adj_den_mul x hx]; exact hg
  exact isUnit_of_mul_isUnit_left h

/-- The adjugate action is a left inverse on the regular domain. -/
theorem adj_act_act (g : Fractional R) (hg : IsUnit g.det) (x : R)
    (hx : IsUnit (g.den x)) : g.adj.act (g.act x) = x := by
  have hi := g.regular_adj hg x hx
  have h₁ := g.act_mul_den x hx
  have h₂ := g.adj.act_mul_den (g.act x) hi
  apply (hi.mul hx).mul_right_cancel
  dsimp [den, num, adj] at h₂ ⊢
  dsimp [num, den] at h₁
  linear_combination (g.c * x + g.d) * h₂ + (g.c * x + g.d) * h₁

/-- Differences transform by determinant and two invertible denominators. -/
theorem difference (g : Fractional R) (x y : R)
    (hx : IsUnit (g.den x)) (hy : IsUnit (g.den y)) :
    (g.act x - g.act y) * (g.den x * g.den y) = g.det * (x - y) := by
  have h₁ := g.act_mul_den x hx
  have h₂ := g.act_mul_den y hy
  dsimp [num, den, det] at *
  linear_combination (g.c * y + g.d) * h₁ - (g.c * x + g.d) * h₂

end Fractional

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

variable {K σ τ : Type*} [Field K]

/-- Extend the matrix to the formal series coefficient ring. -/
def lift (g : Fractional K) : Fractional (MvPowerSeries σ K) := g.map C

/-- Centered coordinate image: the base point in the source is `g(a)`. -/
def vars (g : σ → Fractional K) (a : σ → K) (i : σ) : MvPowerSeries σ K :=
  (lift (g i)).act (C (a i) + X i) - C ((g i).act (a i))

/-- Nonvanishing affine denominator is exactly the required formal unit. -/
theorem regular_lift (g : Fractional K) (a : K) (h : g.den a ≠ 0) (i : σ) :
    IsUnit ((lift g).den (C a + X i)) := by
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  simpa [lift, Fractional.den, Fractional.map] using h

/-- The coordinate family has zero constant coefficients. -/
@[simp] theorem constantCoeff_vars (g : σ → Fractional K) (a : σ → K)
    (ha : ∀ i, (g i).den (a i) ≠ 0) (i : σ) : constantCoeff (vars g a i) = 0 := by
  have hu := regular_lift (g i) (a i) (ha i) i
  have hm := (lift (g i)).act_map constantCoeff (C (a i) + X i) hu
  simpa [vars, lift, Fractional.map, Fractional.act, Fractional.num,
    Fractional.den, hu.map_ringInverse constantCoeff] using sub_eq_zero.mpr hm.symm

variable [Fintype σ]

/-- Every centered fractional family admits formal substitution. -/
theorem hasSubst_vars (g : σ → Fractional K) (a : σ → K)
    (ha : ∀ i, (g i).den (a i) ≠ 0) : HasSubst (vars g a) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_vars g a ha)

omit [Fintype σ] in
/-- Regularity of the inverse coordinate family at the transformed base point. -/
theorem regular_inverse (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0) (i : σ) :
    (g i).adj.den ((g i).act (a i)) ≠ 0 :=
  isUnit_iff_ne_zero.mp ((g i).regular_adj (isUnit_iff_ne_zero.mpr (hg i))
    (a i) (isUnit_iff_ne_zero.mpr (ha i)))

omit [Fintype σ] in
/-- Algebra homomorphisms commute with regular fractional action. -/
theorem hom_act (g : Fractional K) (f : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (x : MvPowerSeries σ K) (hx : IsUnit ((lift g).den x)) :
    f ((lift g).act x) = (lift g).act (f x) := by
  have hc (k : K) : f (C k) = C k := f.commutes k
  simp only [Fractional.act, map_mul]
  rw [hx.map_ringInverse f]
  congr 1 <;> simp only [Fractional.num, Fractional.den, lift, Fractional.map,
    map_mul, map_add, hc]

/-- Substituting the forward centered coordinates into an inverse coordinate
recovers the corresponding original centered variable. -/
theorem subst_inverse (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0) (i : σ) :
    subst (vars g a) (vars (fun i ↦ (g i).adj) (fun i ↦ (g i).act (a i)) i) = X i := by
  let F : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K :=
    substAlgHom (hasSubst_vars g a ha)
  have hi := regular_inverse g a hg ha i
  rw [← coe_substAlgHom (hasSubst_vars g a ha)]
  change F _ = _
  have hc (k : K) : F (C k) = C k := F.commutes k
  have hX : F (X i) = vars g a i := by
    dsimp only [F]
    rw [substAlgHom_apply, subst_X (hasSubst_vars g a ha)]
  rw [vars, map_sub, hc, hom_act _ F _
    (regular_lift (g i).adj _ hi i), map_add, hc, hX]
  change (lift (g i).adj).act (C ((g i).act (a i)) + vars g a i) - _ = _
  rw [vars, add_sub_cancel]
  have he : lift (g i).adj = (lift (g i) : Fractional (MvPowerSeries σ K)).adj := by
    simp [lift, Fractional.map, Fractional.adj]
  rw [he, Fractional.adj_act_act _ (by simpa [lift] using
    (isUnit_iff_ne_zero.mpr (hg i)).map (C (σ := σ))) _ (regular_lift _ _ (ha i) i),
    Fractional.adj_act_act _ (isUnit_iff_ne_zero.mpr (hg i)) _
      (isUnit_iff_ne_zero.mpr (ha i))]
  exact add_sub_cancel_left _ _

/-- Formal coordinate equivalence about every point away from the poles. -/
def coordinates (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0) :
    MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K :=
  AlgEquiv.ofAlgHom (substAlgHom (hasSubst_vars g a ha))
    (substAlgHom (hasSubst_vars (fun i ↦ (g i).adj) (fun i ↦ (g i).act (a i))
      (regular_inverse g a hg ha)))
    (by
      ext f : 1
      simp only [AlgHom.comp_apply, substAlgHom_apply, AlgHom.id_apply]
      rw [subst_comp_subst_apply (hasSubst_vars _ _ (regular_inverse g a hg ha))
        (hasSubst_vars g a ha)]
      simp only [subst_inverse g a hg ha, subst_self, id_eq])
    (by
      ext f : 1
      simp only [AlgHom.comp_apply, substAlgHom_apply, AlgHom.id_apply]
      rw [subst_comp_subst_apply (hasSubst_vars g a ha)
        (hasSubst_vars _ _ (regular_inverse g a hg ha))]
      have hh := subst_inverse (fun i ↦ (g i).adj) (fun i ↦ (g i).act (a i))
        (by simpa using hg) (regular_inverse g a hg ha)
      simp only [Fractional.adj_adj, Fractional.adj_act_act _
        (isUnit_iff_ne_zero.mpr (hg _)) _ (isUnit_iff_ne_zero.mpr (ha _))] at hh
      simp only [hh, subst_self, id_eq])

/-- The equivalence is precisely substitution of the centered fractions. -/
theorem coordinates_apply (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0)
    (f : MvPowerSeries σ K) : coordinates g a hg ha f = subst (vars g a) f :=
  substAlgHom_apply (hasSubst_vars g a ha) f

/-- Formal pullback preserves every ideal power, in particular squares. -/
theorem coordinates_ideal_pow (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0)
    (I : Ideal (MvPowerSeries σ K)) (n : ℕ) :
    Ideal.map (coordinates g a hg ha).toRingHom (I ^ n) =
      Ideal.map (coordinates g a hg ha).toRingHom I ^ n := Ideal.map_pow _ _ _

omit [Fintype σ] in
/-- Differentiate the denominator-cleared fractional identity. The denominator
square isolates the determinant as the coordinate derivative factor. -/
theorem pderiv_act_mul_den_sq [DecidableEq σ] (g : Fractional K)
    (x : MvPowerSeries σ K) (hx : IsUnit ((lift g).den x)) (i : σ) :
    pderiv i ((lift g).act x) * ((lift g).den x) ^ 2 = C g.det * pderiv i x := by
  have h := (lift g).act_mul_den x hx
  have hd := congrArg (pderiv i) h
  simp only [Fractional.num, Fractional.den, lift, Fractional.map,
    Derivation.leibniz, map_add, pderiv_C, add_zero,
    smul_eq_mul] at hd
  simp only [Fractional.num, Fractional.den, lift, Fractional.map] at h
  simp only [Fractional.den, lift, Fractional.map, Fractional.det, map_sub, map_mul]
  linear_combination (C g.c * x + C g.d) * hd - C g.c * pderiv i x * h

omit [Fintype σ] in
/-- Off-diagonal partial derivatives of the centered coordinate map vanish. -/
theorem pderiv_vars_offDiagonal [DecidableEq σ] (g : σ → Fractional K) (a : σ → K)
    (ha : ∀ i, (g i).den (a i) ≠ 0) (i j : σ) (hij : i ≠ j) :
    pderiv i (vars g a j) = 0 := by
  have hu := regular_lift (g j) (a j) (ha j) j
  have h := pderiv_act_mul_den_sq (g j) (C (a j) + X j) hu i
  simp only [map_add, pderiv_C, zero_add, pderiv_X, Pi.single_eq_of_ne (Ne.symm hij),
    mul_zero] at h
  apply (hu.pow 2).mul_right_cancel
  simpa only [vars, map_sub, pderiv_C, sub_zero, zero_mul] using h

omit [Fintype σ] in
/-- Each diagonal coordinate Jacobian entry is a unit. -/
theorem isUnit_jacobian [DecidableEq σ] (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0) (i : σ) :
    IsUnit (pderiv i (vars g a i)) := by
  have hu := regular_lift (g i) (a i) (ha i) i
  have h := pderiv_act_mul_den_sq (g i) (C (a i) + X i) hu i
  simp only [map_add, pderiv_C, zero_add, pderiv_X_self, mul_one] at h
  have hh : IsUnit (pderiv i ((lift (g i)).act (C (a i) + X i))) :=
    isUnit_of_mul_isUnit_left (h.symm ▸ (isUnit_iff_ne_zero.mpr (hg i)).map C)
  simpa only [vars, map_sub, pderiv_C, sub_zero] using hh

/-- The chain rule for arbitrary formal series has a diagonal unit Jacobian. -/
theorem coordinates_chain_rule [DecidableEq σ] (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0)
    (f : MvPowerSeries σ K) (i : σ) :
    pderiv i (coordinates g a hg ha f) =
      pderiv i (vars g a i) * coordinates g a hg ha (pderiv i f) := by
  classical
  let : UniformSpace K := ⊥
  rw [coordinates_apply, FormalCorner.zero_constant_substitution_chain_rule _
    (constantCoeff_vars g a ha)]
  rw [Finset.sum_eq_single i]
  · rw [coordinates_apply, mul_comm]
  · intro j _ hji
    rw [pderiv_vars_offDiagonal g a ha i j (Ne.symm hji), mul_zero]
  · simp

/-- A ring equivalence transports membership in the actual mapped ideal. -/
theorem mem_map_coordinates (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0)
    (I : Ideal (MvPowerSeries σ K)) (f : MvPowerSeries σ K) :
    coordinates g a hg ha f ∈ Ideal.map (coordinates g a hg ha).toRingHom I ↔ f ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective (coordinates g a hg ha).toRingHom
    (coordinates g a hg ha).surjective]
  constructor
  · rintro ⟨z, hz, he⟩
    exact (coordinates g a hg ha).injective he ▸ hz
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- The uncentered affine variable at the image base point has the expected
fractional pullback. -/
theorem coordinates_variable (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0) (i : σ) :
    coordinates g a hg ha (C ((g i).act (a i)) + X i) =
      (lift (g i)).act (C (a i) + X i) := by
  have hc (k : K) : coordinates g a hg ha (C k) = C k :=
    (coordinates g a hg ha).commutes k
  rw [map_add, hc, coordinates_apply, subst_X (hasSubst_vars g a ha), vars,
    add_sub_cancel]

/-- Centered coordinates commute with finite vertex embeddings. -/
theorem rename_vars [Fintype τ] (e : σ → τ) (g : τ → Fractional K) (a : τ → K)
    (ha : ∀ i, (g i).den (a i) ≠ 0) (i : σ) :
    rename e (vars (g ∘ e) (a ∘ e) i) = vars g a (e i) := by
  simp only [vars, Function.comp_apply]
  rw [map_sub, rename_C, hom_act _ (rename e) _
    (regular_lift _ _ (ha (e i)) i), map_add, rename_C, rename_X]

/-- Pullback commutes with restriction to every face or other vertex subset. -/
theorem coordinates_rename [Fintype τ] (e : σ → τ) (g : τ → Fractional K) (a : τ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0)
    (f : MvPowerSeries σ K) :
    coordinates g a hg ha (rename e f) =
      rename e (coordinates (g ∘ e) (a ∘ e) (fun i ↦ hg (e i)) (fun i ↦ ha (e i)) f) := by
  rw [coordinates_apply, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp e) (hasSubst_vars g a ha)]
  rw [coordinates_apply, rename_eq_subst,
    subst_comp_subst_apply (hasSubst_vars (g ∘ e) (a ∘ e) (fun i ↦ ha (e i)))
      (HasSubst.X_comp e)]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [subst_X (hasSubst_vars g a ha), ← rename_eq_subst, rename_vars e g a ha i]

/-- The inverse pullback commutes with the same vertex embeddings. -/
theorem inverse_rename [Fintype τ] (e : σ → τ) (g : τ → Fractional K) (a : τ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0)
    (f : MvPowerSeries σ K) :
    (coordinates g a hg ha).symm (rename e f) =
      rename e ((coordinates (g ∘ e) (a ∘ e) (fun i ↦ hg (e i))
        (fun i ↦ ha (e i))).symm f) := by
  apply (coordinates g a hg ha).injective
  rw [AlgEquiv.apply_symm_apply, coordinates_rename, AlgEquiv.apply_symm_apply]

/-- Every vertex support, hence every geometric two-face support, is preserved. -/
theorem coordinates_supported (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0)
    (s : Set σ) (f : MvPowerSeries σ K) (hf : StencilExactnessSeries.Supported s f) :
    StencilExactnessSeries.Supported s (coordinates g a hg ha f) := by
  classical
  let e : s ↪ σ := Function.Embedding.subtype _
  have he : rename e (killCompl e f) = f :=
    FormalCorner.rename_killCompl_of_support e f
      (by simpa [e, StencilExactnessSeries.Supported] using hf)
  rw [← he, coordinates_rename]
  intro d hd i hi
  by_contra hn
  have hr : d ∉ Set.range (Finsupp.mapDomain e) := by
    rintro ⟨b, rfl⟩
    exact (Finsupp.mem_support_iff.mp hi)
      (Finsupp.mapDomain_of_notMem_range b i (by simpa [e] using hn))
  exact hd (coeff_rename_eq_zero e _ hr)

/-- Vertex support is also preserved by inverse formal substitution. -/
theorem inverse_supported (g : σ → Fractional K) (a : σ → K)
    (hg : ∀ i, (g i).det ≠ 0) (ha : ∀ i, (g i).den (a i) ≠ 0)
    (s : Set σ) (f : MvPowerSeries σ K) (hf : StencilExactnessSeries.Supported s f) :
    StencilExactnessSeries.Supported s ((coordinates g a hg ha).symm f) := by
  classical
  let e : s ↪ σ := Function.Embedding.subtype _
  have he : rename e (killCompl e f) = f :=
    FormalCorner.rename_killCompl_of_support e f
      (by simpa [e, StencilExactnessSeries.Supported] using hf)
  rw [← he, inverse_rename]
  intro d hd i hi
  by_contra hn
  have hr : d ∉ Set.range (Finsupp.mapDomain e) := by
    rintro ⟨b, rfl⟩
    exact (Finsupp.mem_support_iff.mp hi)
      (Finsupp.mapDomain_of_notMem_range b i (by simpa [e] using hn))
  exact hd (coeff_rename_eq_zero e _ hr)

end IntegrableSystems.Variational.VBKP.FormalMobiusCoordinates
