module

public import IntegrableSystems.Variational.VBKP.FormalLinearGluing

/-!
# Linear multipliers are injective modulo actual trivial densities

All densities below live in the original ambient deviation coordinates. The
embedding is the plain renaming `FormalBKPCharts.slot`, with no normalization
of the variables and no solution chart. An antipodal mixed second derivative
kills every square-supported horizontal boundary. After division by the two
nonzero slopes, the same derivative of a residual-square multiple is constant
on each facet. The nonconstant pair characters remove that constant and recover
all twenty-four coefficients of the canonical linear multiplier.

The remainder multiplying a residual square may even be an arbitrary ambient
series. Thus the injectivity statement applies in particular to the usual
face-supported remainders. No corner equations or census-kernel hypothesis are
needed for this half of the classification.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalLinearInjectivity

open Finset MvPowerSeries FormalLinearMultiplier
open FormalCensusLinear (Col character other)
open FormalCorner (Ambient facet)

variable {K : Type*} [Field K]

/-- Eight densities embedded in their original ambient coordinate ring. -/
abbrev Densities (K : Type*) := Fin 8 → Ambient K

/-- Plain facet renaming of the canonical multiplier densities. -/
def embedded (p q r : K) (h : Col → K) : Densities K :=
  fun f ↦ rename (FormalBKPCharts.slot f) (faceDensity p q r h f)

/-- The constant antipodal mixed second derivative, before slope division. -/
def oppositeJet (L : Ambient K) (f i : Fin 8) : K :=
  constantCoeff (pderiv (FormalBKPCharts.slot f (tripleAntipode i))
    (pderiv (FormalBKPCharts.slot f i) L))

/-- Renaming a facet commutes with differentiation in any of its local slots. -/
theorem derivative_slots (f i : Fin 8) (L : FormalCell.Series K) :
    pderiv (FormalBKPCharts.slot f i) (rename (FormalBKPCharts.slot f) L) =
      rename (FormalBKPCharts.slot f) (pderiv i L) := by
  rw [rename_eq_subst, FormalBKPCharts.substitution_chain_rule _ (by simp)]
  simp only [Function.comp_apply, pderiv_X, Pi.single_apply,
    (FormalBKPCharts.slots f).1.eq_iff]
  simp [mul_ite, eq_comm, ← rename_eq_subst]

/-- The ambient mixed jet is exactly the local mixed jet under plain renaming. -/
theorem oppositeJet_rename (f i : Fin 8) (L : FormalCell.Series K) :
    oppositeJet (rename (FormalBKPCharts.slot f) L) f i =
      constantCoeff (pderiv (tripleAntipode i) (pderiv i L)) := by
  simp only [oppositeJet, derivative_slots, constantCoeff_rename]

@[simp] theorem oppositeJet_add (L M : Ambient K) (f i : Fin 8) :
    oppositeJet (L + M) f i = oppositeJet L f i + oppositeJet M f i := by
  simp [oppositeJet]

@[simp] theorem oppositeJet_smul (a : K) (L : Ambient K) (f i : Fin 8) :
    oppositeJet (a • L) f i = a * oppositeJet L f i := by
  simp [oppositeJet, Derivation.map_smul]

@[simp] theorem oppositeJet_C (a : K) (f i : Fin 8) :
    oppositeJet (C a) f i = 0 := by simp [oppositeJet]

/-- Set-valued coefficient support forces a zero derivative outside the set. -/
theorem supported_derivative_zero {s : Set CubeVertex} {L : Ambient K}
    (hL : StencilExactnessSeries.Supported s L) {v : CubeVertex} (hv : v ∉ s) :
    pderiv v L = 0 := by
  classical
  ext d
  rw [coeff_pderiv, map_zero]
  have hz : coeff (d + Finsupp.single v 1) L = 0 := by
    by_contra h
    apply hv
    apply hL _ h
    simp [Finsupp.mem_support_iff]
  rw [hz, zero_mul]

/-- Differentiation preserves the set of allowed formal variables. -/
theorem supported_derivative {s : Set CubeVertex} {L : Ambient K}
    (hL : StencilExactnessSeries.Supported s L) (v : CubeVertex) :
    StencilExactnessSeries.Supported s (pderiv v L) := by
  intro d hd w hw
  have hc : coeff (d + Finsupp.single v 1) L ≠ 0 := by
    intro hz
    exact hd (by simp [coeff_pderiv, hz])
  exact hL _ hc (Finsupp.support_mono le_self_add hw)

/-- A supported series has zero mixed derivative if its support omits either slot. -/
theorem supported_mixed_zero {s : Set CubeVertex} {L : Ambient K}
    (hL : StencilExactnessSeries.Supported s L) (v w : CubeVertex)
    (hvw : ¬(v ∈ s ∧ w ∈ s)) : pderiv w (pderiv v L) = 0 := by
  by_cases hv : v ∈ s
  · have hw : w ∉ s := fun hw ↦ hvw ⟨hv, hw⟩
    exact supported_derivative_zero (supported_derivative hL v) hw
  · rw [supported_derivative_zero hL hv, map_zero]

/-- No geometric square contains both antipodal slots of any three-face. -/
theorem opposite_not_square : ∀ (f i : Fin 8) (q : TwoFace),
    ¬(FormalBKPCharts.slot f i ∈ twoFaceVertices q ∧
      FormalBKPCharts.slot f (tripleAntipode i) ∈ twoFaceVertices q) := by
  unfold FormalBKPCharts.slot FormalBKPCharts.vertex FormalBKPCharts.binarySlot
    FormalCorner.facet sm tripleAntipode twoFaceVertices threeFaceVertices
  decide +kernel

/-- The antipodal jet annihilates each individual square-supported series. -/
theorem oppositeJet_square_supported (f i : Fin 8) (q : TwoFace) (L : Ambient K)
    (hL : StencilExactnessSeries.Supported (twoFaceVertices q) L) :
    oppositeJet L f i = 0 := by
  rw [oppositeJet, supported_mixed_zero hL _ _ (opposite_not_square f i q), map_zero]

/-- Consequently it annihilates the actual common horizontal boundary. -/
theorem oppositeJet_boundary (m : TwoFace → Ambient K)
    (hm : ∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q))
    (f i : Fin 8) :
    oppositeJet (StencilExactnessSeries.boundaryTwo (K := K) m (facet f)) f i = 0 := by
  have hp (a b : ThreeFace) :
      oppositeJet (StencilExactnessSeries.pairValue m a b) f i = 0 := by
    unfold StencilExactnessSeries.pairValue
    split_ifs
    · exact oppositeJet_square_supported f i _ _ (hm _)
    · simp only [oppositeJet, map_neg]
      rw [supported_mixed_zero (hm _) _ _ (opposite_not_square f i _)]
      simp
    · simp [oppositeJet]
  simp only [StencilExactnessSeries.boundaryTwo, oppositeJet_smul]
  have hs : oppositeJet (∑ b, StencilExactnessSeries.pairValue m (facet f) b) f i = 0 := by
    simp only [oppositeJet, map_sum]
    exact sum_eq_zero (fun b _ ↦ hp (facet f) b)
  rw [hs, mul_zero]

variable [CharZero K]

/-- The quadratic density's full second derivative, before using pair constancy. -/
theorem second_density (n rho : Fin 8 → K) (i j : Fin 8) :
    pderiv j (pderiv i (density n rho)) =
      C (-(2 : K)⁻¹ * n i * n j * (rho i + rho j)) := by
  rw [derivative_density]
  simp only [map_sub, skew, pderiv_linear, Derivation.leibniz, pderiv_C,
    smul_eq_mul, mul_zero, add_zero]
  rw [← map_mul, ← map_sub]
  congr 1
  field_simp
  ring

/-- The antipodal Hessian of a multiplier reads precisely its pair value. -/
theorem oppositeJet_embedded (p q r : K) (h : Col → K) (f i : Fin 8) :
    oppositeJet (embedded p q r h f) f i =
      -(slopes p q r f i * slopes p q r f (tripleAntipode i)) * localRho h f i := by
  rw [embedded, oppositeJet_rename, faceDensity, second_density, constantCoeff_C,
    localRho_antipode]
  field_simp
  ring

omit [CharZero K] in
/-- A residual-square remainder has the same normalized jet at every local slot. -/
theorem oppositeJet_residual_square (p q r : K) (f i : Fin 8) (g : Ambient K) :
    oppositeJet ((rename (FormalBKPCharts.slot f) (residual p q r f)) ^ 2 * g) f i =
      2 * slopes p q r f i * slopes p q r f (tripleAntipode i) * constantCoeff g := by
  simp [oppositeJet, pow_two, Derivation.leibniz, derivative_slots, FormalLinearMultiplier.residual]
  ring

/-- Normalize by the actual two ambient slopes, with the multiplier sign. -/
def normalizedJet (p q r : K) (L : Densities K) (f i : Fin 8) : K :=
  -oppositeJet (L f) f i /
    (slopes p q r f i * slopes p q r f (tripleAntipode i))

/-- Character extraction of all twenty-four original multiplier coefficients. -/
def extract (p q r : K) (L : Densities K) (c : Col) : K :=
  (8 : K)⁻¹ * ∑ i : Fin 8, normalizedJet p q r L (columnFace c) i *
    character (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i)

/-- Extraction is a linear map on arbitrary ambient formal density tuples. -/
def extractor (p q r : K) : Densities K →ₗ[K] (Col → K) where
  toFun := extract p q r
  map_add' L M := by
    funext c
    simp [extract, normalizedJet, add_div, add_mul, sum_add_distrib, mul_add]
    ring
  map_smul' a L := by
    funext c
    change extract p q r (a • L) c = a * extract p q r L c
    have hj (f i : Fin 8) : normalizedJet p q r (a • L) f i =
        a * normalizedJet p q r L f i := by
      simp only [normalizedJet, Pi.smul_apply, oppositeJet_smul]
      ring
    simp only [extract, hj, mul_assoc, ← mul_sum]
    ring

/-- Each nonconstant pair character has zero average on its own facet. -/
theorem character_sum_zero (c : Col) :
    (∑ i : Fin 8, character (other c.1 c.2.1) c.1
      (maskSlot (columnFace c) i) : K) = 0 := by
  have hc : ∀ c : Col, ∑ i : Fin 8,
      character (K := ℚ) (other c.1 c.2.1) c.1 (maskSlot (columnFace c) i) = 0 := by
    decide +kernel
  have he := congrArg (fun x : ℚ ↦ (x : K)) (hc c)
  simpa only [Rat.cast_sum, Rat.cast_zero, character_cast] using he

/-- The normalized antipodal jet is the original pair value of the multiplier. -/
theorem normalizedJet_embedded (p q r : K) (hpqr : p * q * r ≠ 0)
    (h : Col → K) (f i : Fin 8) :
    normalizedJet p q r (embedded p q r h) f i = localRho h f i := by
  rw [normalizedJet, oppositeJet_embedded, neg_mul, neg_neg]
  exact mul_div_cancel_left₀ _ (mul_ne_zero
    (slopes_ne p q r hpqr f i) (slopes_ne p q r hpqr f (tripleAntipode i)))

/-- The extractor is a left inverse on all coefficient vectors, before gluing. -/
theorem extractor_embedded (p q r : K) (hpqr : p * q * r ≠ 0) (h : Col → K) :
    extractor p q r (embedded p q r h) = h := by
  funext c
  change extract p q r (embedded p q r h) c = h c
  simp only [extract, normalizedJet_embedded p q r hpqr, rho_fourier]
  field_simp

/-- Actual trivial densities: one square-supported two-cochain, face constants,
and residual squares. The square multipliers may be arbitrary ambient series. -/
def Trivial (p q r : K) (L : Densities K) : Prop :=
  ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Densities K),
    (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
    ∀ f, L f = StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
      (rename (FormalBKPCharts.slot f) (residual p q r f)) ^ 2 * g f

/-- The linear coefficient extractor annihilates the actual trivial densities. -/
theorem extractor_trivial (p q r : K) (hpqr : p * q * r ≠ 0)
    (L : Densities K) (hL : Trivial p q r L) : extractor p q r L = 0 := by
  obtain ⟨m, c, g, hm, he⟩ := hL
  have hj (f i : Fin 8) : normalizedJet p q r L f i = -2 * constantCoeff (g f) := by
    simp only [normalizedJet, he, oppositeJet_add, oppositeJet_boundary m hm,
      oppositeJet_C, zero_add, oppositeJet_residual_square]
    field_simp [slopes_ne p q r hpqr f i,
      slopes_ne p q r hpqr f (tripleAntipode i)]
  funext d
  change extract p q r L d = 0
  simp only [extract, hj, ← mul_sum, character_sum_zero, mul_zero]

/-- Equality modulo the full actual trivial-density space forces equality of
all twenty-four coefficients. This does not assume that either vector glues. -/
theorem injective_mod_trivial (p q r : K) (hpqr : p * q * r ≠ 0)
    (h k : Col → K) (he : Trivial p q r (embedded p q r h - embedded p q r k)) :
    h = k := by
  have hz := extractor_trivial p q r hpqr _ he
  rw [map_sub, extractor_embedded p q r hpqr, extractor_embedded p q r hpqr] at hz
  exact sub_eq_zero.mp hz

/-- The usual face-supported remainder formulation, explicitly in original
ambient coordinates with the single common horizontal boundary. -/
theorem faceDensity_injective (p q r : K) (hpqr : p * q * r ≠ 0)
    (h k : Col → K) (m : TwoFace → Ambient K)
    (hm : ∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q))
    (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K)
    (he : ∀ f, rename (FormalBKPCharts.slot f)
      (faceDensity p q r h f - faceDensity p q r k f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          rename (FormalBKPCharts.slot f) (residual p q r f ^ 2 * g f)) : h = k := by
  apply injective_mod_trivial p q r hpqr h k
  refine ⟨m, c, fun f ↦ rename (FormalBKPCharts.slot f) (g f), hm, ?_⟩
  intro f
  simpa only [Pi.sub_apply, embedded, map_sub, map_mul, map_pow] using he f

end IntegrableSystems.Variational.VBKP.FormalLinearInjectivity
