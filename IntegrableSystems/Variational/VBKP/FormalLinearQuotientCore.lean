module

public import IntegrableSystems.Variational.VBKP.FormalLinearInjectivity
public import IntegrableSystems.Variational.VBKP.FormalLinearDescent

/-!
# Actual linear stationary densities and their trivial subspace

All eight densities use the original local coordinates. Their embeddings are
plain slot renamings, and stationarity is tested on the concrete linear star
charts. Triviality means one common supported two-cochain, face constants and
local residual-square multiples. No classification hypothesis enters here.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalLinearQuotient

open Finset MvPowerSeries FormalCorner
open StencilExactnessSeries (Supported boundaryTwo pairValue)
open FormalLinearMultiplier (residual faceDensity)

variable {K : Type*} [Field K]

/-- The eight local densities in their original, unscaled variables. -/
abbrev Densities (K : Type*) := Fin 8 → FormalCell.Series K

/-- Plain geometric embedding, without slope normalization. -/
def embed : Densities K →ₗ[K] (Fin 8 → Ambient K) where
  toFun L f := rename (FormalBKPCharts.slot f) (L f)
  map_add' L M := by ext f; simp
  map_smul' a L := by ext f; simp

/-- The actual signed action of the eight embedded local densities. -/
def action : Densities K →ₗ[K] Ambient K where
  toFun L := ∑ f, faceSign (K := K) (facet f) • embed L f
  map_add' L M := by simp [smul_add, sum_add_distrib]
  map_smul' a L := by
    simp only [map_smul, Pi.smul_apply, smul_sum, smul_smul, RingHom.id_apply]
    simp [mul_comm]

/-- All sixteen corner expressions, pulled to their respective star charts. -/
def cornerMap (p q r : K) : Densities K →ₗ[K] (CubeVertex → FormalCorner.Star K) where
  toFun L v := FormalLinearCharts.pull p q r v (pderiv v (action L))
  map_add' L M := by ext v; simp
  map_smul' a L := by ext v; simp

/-- The solution space is the kernel of the actual chart corner operator. -/
def solution (p q r : K) : Submodule K (Densities K) :=
  (cornerMap p q r).ker

/-- Membership states exactly the original-coordinate corner equations. -/
theorem mem_solution (p q r : K) (L : Densities K) :
    L ∈ solution p q r ↔ ∀ v, FormalLinearCharts.pull p q r v
      (pderiv v (∑ f, faceSign (K := K) (facet f) •
        rename (FormalBKPCharts.slot f) (L f))) = 0 := by
  change cornerMap p q r L = 0 ↔ _
  exact funext_iff

/-- A common two-cochain must have the actual geometric square supports. -/
def SupportedTwo (m : TwoFace → Ambient K) : Prop :=
  ∀ t, Supported (twoFaceVertices t) (m t)

/-- Triviality with local residual-square multipliers, in original coordinates. -/
def Trivial (p q r : K) (L : Densities K) : Prop :=
  ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Densities K),
    SupportedTwo m ∧ ∀ f, rename (FormalBKPCharts.slot f) (L f) =
      boundaryTwo (K := K) m (facet f) + C (c f) +
        rename (FormalBKPCharts.slot f) (residual p q r f ^ 2 * g f)

private theorem support_zero (s : Set CubeVertex) : Supported s (0 : Ambient K) := by
  intro d hd
  exact (hd (map_zero _)).elim

private theorem support_add {s : Set CubeVertex} {A B : Ambient K}
    (hA : Supported s A) (hB : Supported s B) : Supported s (A + B) := by
  intro d hd
  by_cases ha : coeff d A = 0
  · apply hB d
    simpa [ha] using hd
  · exact hA d ha

private theorem support_smul {s : Set CubeVertex} {A : Ambient K}
    (hA : Supported s A) (a : K) : Supported s (a • A) := by
  intro d hd
  apply hA d
  intro hz
  apply hd
  simp [hz]

/-- Addition commutes with the common horizontal boundary. -/
theorem boundary_add (m n : TwoFace → Ambient K) (f : ThreeFace) :
    boundaryTwo (K := K) (m + n) f = boundaryTwo (K := K) m f + boundaryTwo (K := K) n f := by
  have hp (g) : pairValue (m + n) f g = pairValue m f g + pairValue n f g := by
    unfold pairValue
    split_ifs <;> simp [add_comm]
  simp only [boundaryTwo, hp, sum_add_distrib, smul_add]

/-- Scalar multiplication commutes with the common horizontal boundary. -/
theorem boundary_smul (a : K) (m : TwoFace → Ambient K) (f : ThreeFace) :
    boundaryTwo (K := K) (a • m) f = a • boundaryTwo (K := K) m f := by
  have hp (g) : pairValue (a • m) f g = a • pairValue m f g := by
    unfold pairValue
    split_ifs <;> simp
  simp only [boundaryTwo, hp, ← smul_sum, smul_smul, mul_comm]

/-- The zero density is actually trivial. -/
theorem trivial_zero (p q r : K) : Trivial p q r (0 : Densities K) := by
  refine ⟨0, 0, 0, fun t ↦ support_zero _, ?_⟩
  intro f
  simp [boundaryTwo, pairValue]

/-- Actual trivial densities are closed under addition. -/
theorem trivial_add (p q r : K) {L M : Densities K}
    (hL : Trivial p q r L) (hM : Trivial p q r M) : Trivial p q r (L + M) := by
  obtain ⟨m, c, g, hm, he⟩ := hL
  obtain ⟨n, d, h, hn, hf⟩ := hM
  refine ⟨m + n, c + d, g + h, fun t ↦ support_add (hm t) (hn t), ?_⟩
  intro f
  simp only [Pi.add_apply, map_add, he, hf, boundary_add, mul_add]
  abel

/-- Actual trivial densities are closed under scalar multiplication. -/
theorem trivial_smul (p q r a : K) {L : Densities K}
    (hL : Trivial p q r L) : Trivial p q r (a • L) := by
  obtain ⟨m, c, g, hm, he⟩ := hL
  refine ⟨a • m, a • c, a • g, fun t ↦ support_smul (hm t) a, ?_⟩
  intro f
  rw [Pi.smul_apply, map_smul, he, boundary_smul]
  simp only [smul_add, Pi.smul_apply, map_mul,
    smul_eq_mul, MvPowerSeries.smul_eq_C_mul]
  simp
  ring

/-- The trivial submodule uses the actual decomposition, rather than an abstract span. -/
def trivial (p q r : K) : Submodule K (Densities K) where
  carrier := {L | Trivial p q r L}
  zero_mem' := trivial_zero p q r
  add_mem' := trivial_add p q r
  smul_mem' := trivial_smul p q r

/-- Unfold the concrete trivial submodule without changing coordinates. -/
theorem mem_trivial (p q r : K) (L : Densities K) :
    L ∈ trivial p q r ↔ Trivial p q r L := Iff.rfl

/-- Our local square remainders give the ambient triviality used by the jet extractor. -/
theorem trivial_ambient (p q r : K) {L : Densities K} (hL : Trivial p q r L) :
    FormalLinearInjectivity.Trivial p q r (embed L) := by
  obtain ⟨m, c, g, hm, he⟩ := hL
  refine ⟨m, c, embed g, hm, ?_⟩
  intro f
  simpa only [embed, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow] using he f

/-- Skew incidence values cancel in the full signed boundary sum. -/
theorem boundary_sum_zero (m : TwoFace → Ambient K) :
    (∑ f : Fin 8, faceSign (K := K) (facet f) • boundaryTwo (K := K) m (facet f)) = 0 := by
  rw [show (∑ f : Fin 8, faceSign (K := K) (facet f) • boundaryTwo (K := K) m (facet f)) =
    ∑ f : ThreeFace, faceSign (K := K) f • boundaryTwo (K := K) m f from
      faceEquiv.sum_comp (fun f ↦ faceSign (K := K) f • boundaryTwo (K := K) m f)]
  simp only [boundaryTwo, smul_smul, faceSign_sq, one_smul]
  have hsk (f g : ThreeFace) : pairValue m f g = -pairValue m g f := by
    rcases lt_trichotomy f.1 g.1 with h | h | h
    · simp [pairValue, h, not_lt_of_gt h]
    · simp [pairValue, h]
    · simp [pairValue, h, not_lt_of_gt h]
  rw [← Fintype.sum_prod_type (fun t : ThreeFace × ThreeFace ↦ pairValue m t.1 t.2)]
  refine sum_involution (fun t _ ↦ t.swap) ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  · intro t _
    exact add_eq_zero_iff_eq_neg.mpr (hsk t.1 t.2)
  · intro t _ ht he
    have h : t.2 = t.1 := congrArg Prod.fst he
    exact ht (by simp [h, pairValue])

/-- Each concrete chart kills the original local linear residual. -/
theorem pull_residual (p q r : K) (hpqr : p * q * r ≠ 0)
    (v : CubeVertex) (f : Fin 8) :
    FormalLinearCharts.pull p q r v
      (rename (FormalBKPCharts.slot f) (residual p q r f)) = 0 := by
  have he : rename (FormalBKPCharts.slot f) (residual p q r f) =
      FormalLinearCharts.embed p q r f FormalLinearCharts.equation := by
    rw [FormalLinearMultiplier.residual_eq_ell, FormalLinearCharts.embed_equation]
    simp [O2CensusGluing.ell]
  rw [he]
  exact FormalLinearCharts.pull_solution p q r hpqr v f

/-- A derivative of a local residual-square multiple vanishes on every chart. -/
theorem pull_square_derivative (p q r : K) (hpqr : p * q * r ≠ 0)
    (v : CubeVertex) (f : Fin 8) (g : FormalCell.Series K) :
    FormalLinearCharts.pull p q r v (pderiv v
      (rename (FormalBKPCharts.slot f) (residual p q r f ^ 2 * g))) = 0 := by
  simp only [map_mul, pow_two, Derivation.leibniz, smul_eq_mul,
    map_add, pull_residual p q r hpqr, mul_zero, zero_mul, add_zero]

/-- Every actual trivial density satisfies all sixteen original-coordinate corners. -/
theorem trivial_le_solution (p q r : K) (hpqr : p * q * r ≠ 0) :
    trivial p q r ≤ solution p q r := by
  intro L hL
  obtain ⟨m, c, g, _, he⟩ := hL
  apply (mem_solution p q r L).mpr
  intro v
  simp only [he, smul_add, sum_add_distrib, boundary_sum_zero, zero_add,
    map_add, map_sum]
  simp only [Derivation.map_smul, map_smul, pderiv_C, map_zero, smul_zero,
    sum_const_zero, zero_add, pull_square_derivative p q r hpqr]

end IntegrableSystems.Variational.VBKP.FormalLinearQuotient
