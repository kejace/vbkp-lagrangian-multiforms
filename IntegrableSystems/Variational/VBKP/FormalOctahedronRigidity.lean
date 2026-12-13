module

public import IntegrableSystems.Variational.VBKP.SymbolBaseBridge
public import IntegrableSystems.Variational.VBKP.FormalCornerBridges
public import IntegrableSystems.Variational.VBKP.ObstructionMatrix
import all IntegrableSystems.Variational.VBKP.ObstructionMatrix
public import IntegrableSystems.Variational.VBKP.KPCurlGluing
import all IntegrableSystems.Variational.VBKP.KPCurlGluing
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Formal six-triangle octahedron rigidity

The local variables use binary masks `1,…,6`; `orderedSlot` changes to the
paper's order `(i,j,k,ij,ik,jk)`. Every support assertion includes the
one-form's differential slot. All identities are identities of formal series.
The higher-degree symbol base is the unconditional six-triangle theorem.
No convergence is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace FormalOctahedron

open Finset
open Finsupp (single)

noncomputable section

variable {K : Type*} [Field K]

/-- Six centred, diagonally normalized log coordinates, in binary mask order. -/
abbrev Series (K : Type*) := MvPowerSeries (Fin 6) K

/-- Polynomial jets in the same six variables. -/
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 6) K

/-- The six allowed triangles of the octahedron. -/
abbrev Face := Fin 6

/-- Triangle support, using precisely the certified symbol's ordering. -/
def faceSet : Face → Set (Fin 6) := UniversalSymbol.octFaces

/-- Coefficient support on a triangle. -/
def OnFace (f : Face) (a : Series K) : Prop :=
  ∀ d, MvPowerSeries.coeff d a ≠ 0 → (↑d.support : Set (Fin 6)) ⊆ faceSet f

/-- A triangle-supported one-form, with its differential slots supported too. -/
def Supported (p : Fin 6 → Series K) : Prop :=
  ∃ q : Face → Fin 6 → Series K,
    (∀ v, p v = ∑ f, q f v) ∧
    ∀ f v, OnFace f (q f v) ∧ (v ∉ faceSet f → q f v = 0)

/-- Ambient formal curl. -/
def curl (p : Fin 6 → Series K) (i j : Fin 6) : Series K :=
  MvPowerSeries.pderiv i (p j) - MvPowerSeries.pderiv j (p i)

/-- Ideal formulation of closedness on the formal hypersurface `F=0`. -/
def Closed (F : Series K) (p : Fin 6 → Series K) : Prop :=
  ∃ (a : Fin 6 → Series K) (b : Fin 6 → Fin 6 → Series K),
    ∀ i j, curl p i j = MvPowerSeries.pderiv i F * a j -
      MvPowerSeries.pderiv j F * a i + F * b i j

/-- The finite polynomial consisting of exactly degree `d` of a formal series. -/
def jet (d : ℕ) : Series K →ₗ[K] Poly K :=
  MvPowerSeries.truncFinset K (Finsupp.finite_of_degree_eq d).toFinset

/-- Jet extraction keeps exactly the coefficients in its named degree. -/
theorem coeff_jet (n : ℕ) (a : Series K) (d : Fin 6 →₀ ℕ) :
    (jet n a).coeff d = if d.degree = n then MvPowerSeries.coeff d a else 0 := by
  classical
  simp [jet, MvPowerSeries.coeff_truncFinset]

/-- Extracted jets are homogeneous polynomials, including the zero polynomial. -/
theorem jet_homogeneous (n : ℕ) (a : Series K) : (jet n a).IsHomogeneous n := by
  intro d hd
  change (Finsupp.weight (fun _ ↦ (1 : ℕ))) d = n
  rw [← Finsupp.degree_eq_weight_one]
  by_contra h
  have hz : (jet n a).coeff d = 0 := by simp [coeff_jet, h]
  exact hd hz

/-- Taking homogeneous jets commutes with differentiation, with its degree shift. -/
theorem jet_pderiv (n : ℕ) (i : Fin 6) (a : Series K) :
    MvPolynomial.pderiv i (jet (n + 1) a) = jet n (MvPowerSeries.pderiv i a) := by
  ext d
  simp [MvPolynomial.coeff_pderiv, coeff_jet, MvPowerSeries.coeff_pderiv,
    map_add, Finsupp.degree_single, ite_mul]

/-- The zeroth jet is the constant coefficient. -/
theorem jet_zero (a : Series K) :
    jet 0 a = MvPolynomial.C (MvPowerSeries.constantCoeff a) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d; simp [coeff_jet, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [coeff_jet, MvPolynomial.coeff_C, Ne.symm hd,
      (Finsupp.degree_eq_zero_iff d).not.mpr hd]

/-- The linear jet reads the constant terms of the eight first derivatives. -/
theorem jet_one (a : Series K) :
    jet 1 a = ∑ i, MvPolynomial.X i *
      MvPolynomial.C (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i a)) := by
  have h := UniversalSymbol.linear_expansion (jet_homogeneous 1 a)
  simpa only [jet_pderiv 0, jet_zero, MvPolynomial.coeff_C, ite_true] using h.symm

/-- First-order product rule for actual formal series; no truncation is assumed. -/
theorem jet_one_mul (a b : Series K) :
    jet 1 (a * b) = MvPolynomial.C (MvPowerSeries.constantCoeff a) * jet 1 b +
      jet 1 a * MvPolynomial.C (MvPowerSeries.constantCoeff b) := by
  simp only [jet_one, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

/-- Normalization of the formal hypersurface: zero constant and unit slopes.
No restriction on its quadratic or higher coefficients is implicit here. -/
structure Normalized (F : Series K) : Prop where
  constant : MvPowerSeries.constantCoeff F = 0
  slope : ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i F) = 1

/-- The linear jet of a normalized equation is the uniform normal. -/
theorem normalized_linear {F : Series K} (hF : Normalized F) :
    jet 1 F = octNormal (1 : Fin 6 → K) := by
  simp [jet_one, hF.slope, octNormal]

/-- Coefficient face support passes to every polynomial jet as variable support. -/
theorem jet_vars {f : Face} {a : Series K} (ha : OnFace f a) (n : ℕ) :
    (↑(jet n a).vars : Set (Fin 6)) ⊆ faceSet f := by
  intro i hi
  obtain ⟨d, hd, hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  have hc : MvPowerSeries.coeff d a ≠ 0 := by
    intro h
    exact (MvPolynomial.mem_support_iff.mp hd) (by simp [coeff_jet, h])
  exact ha d hc hi

/-- Each homogeneous jet has precisely the face decomposition required by the
universal polynomial symbol lemma, in the present local vertex order. -/
theorem supported_jet {p : Fin 6 → Series K} (hp : Supported p) (n : ℕ) :
    UniversalSymbol.Supported faceSet n (fun v ↦ jet n (p v)) := by
  obtain ⟨q, hq, hs⟩ := hp
  refine ⟨fun f v ↦ jet n (q f v), fun v ↦ by
    dsimp only; rw [hq v, map_sum], ?_⟩
  intro f v
  refine ⟨jet_homogeneous _ _, fun hv ↦ by simp [(hs f v).2 hv], ?_⟩
  intro j hj
  exact MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun h ↦ hj (jet_vars (hs f v).1 n h))

/-- Antipodal pairs in binary order. -/
def pair : Fin 6 → Fin 3 := UniversalSymbol.octPair

private theorem incidence :
    (∀ f v, v ∈ faceSet f → UniversalSymbol.octBar v ∉ faceSet f) ∧
    (∀ v, UniversalSymbol.octBar (UniversalSymbol.octBar v) = v) := by
  unfold faceSet UniversalSymbol.octFaces UniversalSymbol.octBar
  decide +kernel

/-- First-order closedness extracts an antipodal pair vector from the actual
formal wedge witness. No polynomial-jet hypothesis is assumed. -/
theorem first_pair {F : Series K} {p a : Fin 6 → Series K}
    {b : Fin 6 → Fin 6 → Series K} (hF : Normalized F) (hp : Supported p)
    (hab : ∀ i j, curl p i j = MvPowerSeries.pderiv i F * a j -
      MvPowerSeries.pderiv j F * a i + F * b i j) :
    ∃ rho : Fin 3 → K,
      (∀ v, MvPowerSeries.constantCoeff (a v) = rho (pair v)) ∧
      ∀ i j, octExterior (fun v ↦ jet 1 (p v)) i j =
        MvPolynomial.C (rho (pair j) - rho (pair i)) := by
  let c := fun v ↦ MvPowerSeries.constantCoeff (a v)
  have hlin (i j : Fin 6) : octExterior (fun v ↦ jet 1 (p v)) i j =
      MvPolynomial.C (c j - c i) := by
    have h := congrArg (jet 0) (hab i j)
    simp only [curl, map_sub, ← jet_pderiv] at h
    simpa [jet_zero, hF.slope, hF.constant, c, octExterior] using h
  have hpair (v : Fin 6) : c (UniversalSymbol.octBar v) = c v := by
    have hz := UniversalSymbol.supported_antipode UniversalSymbol.octBar incidence.1
      (supported_jet hp 1)
    have hz' : MvPolynomial.pderiv v (jet 1 (p (UniversalSymbol.octBar v))) = 0 := by
      simpa only [incidence.2 v] using hz (UniversalSymbol.octBar v)
    have h := hlin v (UniversalSymbol.octBar v)
    rw [octExterior, hz', hz v, sub_self] at h
    exact sub_eq_zero.mp (MvPolynomial.C_eq_zero.mp h.symm)
  let rho : Fin 3 → K := fun i ↦ c ⟨i.val, by omega⟩
  have heq (v : Fin 6) : c v = rho (pair v) := by
    fin_cases v <;> simp [rho, pair, UniversalSymbol.octPair]
    · simpa [UniversalSymbol.octBar] using hpair 2
    · simpa [UniversalSymbol.octBar] using hpair 1
    · simpa [UniversalSymbol.octBar] using hpair 0
  exact ⟨rho, heq, fun i j ↦ by rw [hlin, heq, heq]⟩

/-- Difference of two coordinate derivatives, a tangent direction at unit normal. -/
def direction (a b : Fin 6) : Series K →ₗ[K] Series K :=
  (MvPowerSeries.pderiv a).toLinearMap - (MvPowerSeries.pderiv b).toLinearMap

/-- Exterior derivative on two coordinate-difference tangent vectors. -/
def exterior (p : Fin 6 → Series K) (a b c d : Fin 6) : Series K :=
  direction a b (p c - p d) - direction c d (p a - p b)

private theorem direction_comm (a b c d : Fin 6) (P : Series K) :
    direction a b (direction c d P) = direction c d (direction a b P) := by
  simp only [direction, LinearMap.sub_apply, Derivation.coeFn_coe, map_sub]
  simp only [formalPderiv_comm a, formalPderiv_comm b]
  ring

private theorem direction_zero {f : Face} {P : Series K} (hP : OnFace f P)
    (a b : Fin 6) (ha : a ∉ faceSet f) (hb : b ∉ faceSet f) :
    direction a b P = 0 := by
  have hz (i : Fin 6) (hi : i ∉ faceSet f) : MvPowerSeries.pderiv i P = 0 := by
    ext d
    rw [MvPowerSeries.coeff_pderiv, map_zero]
    have hc : MvPowerSeries.coeff (d + single i 1) P = 0 := by
      by_contra hn
      exact hi (hP _ hn (by simp [Finsupp.mem_support_iff]))
    rw [hc, zero_mul]
  simp [direction, hz a ha, hz b hb]

/-- A separated triple of tangent differences kills every supported formal form,
before taking any jets. This is the six-triangle obstruction mechanism. -/
theorem separated_test_zero {p : Fin 6 → Series K} (hp : Supported p)
    (a b c d e f : Fin 6)
    (hs : ∀ t, (a ∉ faceSet t ∧ b ∉ faceSet t) ∨
      (c ∉ faceSet t ∧ d ∉ faceSet t) ∨ (e ∉ faceSet t ∧ f ∉ faceSet t)) :
    direction a b (exterior p c d e f) = 0 := by
  obtain ⟨q, hq, hsupport⟩ := hp
  have he : exterior p c d e f = ∑ t, exterior (q t) c d e f := by
    simp only [exterior, hq, ← sum_sub_distrib, map_sum]
  rw [he, map_sum]
  apply sum_eq_zero
  intro t _
  simp only [exterior, map_sub]
  rcases hs t with h | h | h
  · simp only [direction_comm a b]
    simp only [ direction_zero (hsupport t e).1 a b h.1 h.2,
      direction_zero (hsupport t f).1 a b h.1 h.2,
      direction_zero (hsupport t c).1 a b h.1 h.2,
      direction_zero (hsupport t d).1 a b h.1 h.2, sub_self, map_zero]
  · simp only [(hsupport t c).2 h.1, (hsupport t d).2 h.2, sub_self, map_zero,
       direction_zero (hsupport t e).1 c d h.1 h.2,
      direction_zero (hsupport t f).1 c d h.1 h.2]
  · simp only [(hsupport t e).2 h.1, (hsupport t f).2 h.2, sub_self, map_zero,
       direction_zero (hsupport t c).1 e f h.1 h.2,
      direction_zero (hsupport t d).1 e f h.1 h.2]

/-- The log KP Hessian after unit-normal scaling: diagonal and antipodal
entries coincide, rather than only the antipodal entries being nonzero. -/
def logHessian (k : Fin 3 → K) (i j : Fin 6) : K :=
  if pair i = pair j then k (pair i) else 0

/-- The two necessary obstruction rows extracted from actual formal closedness.
`hH` includes the diagonal log-coordinate Hessian entries explicitly. -/
theorem first_obstruction_rows [CharZero K] {F : Series K} {p a : Fin 6 → Series K}
    {b : Fin 6 → Fin 6 → Series K} (k rho : Fin 3 → K)
    (hF : Normalized F) (hp : Supported p)
    (hH : ∀ i j, MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j F)) = logHessian k i j)
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = rho (pair i))
    (hab : ∀ i j, curl p i j = MvPowerSeries.pderiv i F * a j -
      MvPowerSeries.pderiv j F * a i + F * b i j) :
    (octOb (k 0) (k 1) (k 2)).mulVec ![rho 0 - rho 2, rho 0 - rho 1] = 0 := by
  have ht (c d e f : Fin 6) :
      exterior p c d e f =
        direction c d F * (a e - a f) - direction e f F * (a c - a d) +
        F * (b c e - b c f - b d e + b d f) := by
    have hc : exterior p c d e f =
        curl p c e - curl p c f - curl p d e + curl p d f := by
      simp only [exterior, direction, LinearMap.sub_apply, Derivation.coeFn_coe, map_sub, curl]; ring
    rw [hc, hab, hab, hab, hab]
    simp only [direction, LinearMap.sub_apply, Derivation.coeFn_coe]
    ring
  have he (a' b' c d e f : Fin 6)
      (hz : direction a' b' (exterior p c d e f) = 0) :
      (logHessian k a' c - logHessian k a' d - logHessian k b' c + logHessian k b' d) *
        (rho (pair e) - rho (pair f)) =
      (logHessian k a' e - logHessian k a' f - logHessian k b' e + logHessian k b' f) *
        (rho (pair c) - rho (pair d)) := by
    have h := congrArg MvPowerSeries.constantCoeff hz
    rw [ht] at h
    simp only [direction, LinearMap.sub_apply, Derivation.coeFn_coe, map_add, map_sub,
      Derivation.leibniz, smul_eq_mul, map_mul, hF.constant, hF.slope,
      hH, ha, zero_mul, sub_self, add_zero, map_zero] at h
    linear_combination h
  have hs : ∀ t : Face, (3 ∉ faceSet t ∧ 4 ∉ faceSet t) ∨
      (2 ∉ faceSet t ∧ 0 ∉ faceSet t) ∨ (5 ∉ faceSet t ∧ 1 ∉ faceSet t) := by
    unfold faceSet UniversalSymbol.octFaces
    decide +kernel
  have h₁ := he 3 4 2 0 5 1 (separated_test_zero hp 3 4 2 0 5 1 hs)
  have hs' : ∀ t : Face, (2 ∉ faceSet t ∧ 0 ∉ faceSet t) ∨
      (3 ∉ faceSet t ∧ 4 ∉ faceSet t) ∨ (5 ∉ faceSet t ∧ 1 ∉ faceSet t) :=
    fun t ↦ (hs t).elim (fun h ↦ Or.inr (Or.inl h))
      (fun h ↦ h.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
  have h₂ := he 2 0 3 4 5 1 (separated_test_zero hp 2 0 3 4 5 1 hs')
  simp [logHessian, pair, UniversalSymbol.octPair] at h₁ h₂
  ext i
  fin_cases i <;> simp [octOb, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination -h₁
  · linear_combination h₂

/-- A normalized equation has a unit linear coefficient in any chosen transverse
variable. Thus the constructed formal straightening is available at every slot. -/
theorem normalized_unit {F : Series K}
    (hF : Normalized F) (v : Fin 6) :
    IsUnit (MvPowerSeries.coeff (single v 1) F) := by
  have h := hF.slope v
  simp only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply,
    Nat.cast_zero, zero_add, mul_one] at h
  rw [h]
  exact isUnit_one

/-- Polynomial inclusion identifies a jet with the formal homogeneous component. -/
theorem coe_jet (n : ℕ) (a : Series K) :
    (jet n a : Series K) = MvPowerSeries.homogeneousComponent n a := by
  ext d
  simp [coeff_jet, MvPowerSeries.coeff_homogeneousComponent]

/-- At the sum of lower order bounds, the jet of a product is the product of
the two leading jets. These are orders of actual formal series. -/
theorem jet_mul_of_orders (a b : Series K) (r s : ℕ)
    (ha : r ≤ a.order) (hb : s ≤ b.order) :
    jet (r + s) (a * b) = jet r a * jet s b := by
  apply MvPolynomial.coe_injective (Fin 6) K
  simpa only [MvPolynomial.coe_mul, coe_jet] using
    MvPowerSeries.homogeneousComponent_mul_of_le_order ha hb

/-- A multiplier acts on a leading jet by its constant coefficient. -/
theorem jet_mul_leading (a b : Series K) (n : ℕ) (hb : n ≤ b.order) :
    jet n (a * b) = MvPolynomial.C (MvPowerSeries.constantCoeff a) * jet n b := by
  simpa only [zero_add, jet_zero] using jet_mul_of_orders a b 0 n (by simp) hb

/-- Normalization gives order exactly one, a fact needed to divide order bounds
by the defining equation without assuming anything about its higher terms. -/
theorem normalized_order {F : Series K}
    (hF : Normalized F) : F.order = 1 := by
  apply le_antisymm
  · have h := MvPowerSeries.order_le (normalized_unit hF 0).ne_zero
    simpa only [Finsupp.degree_single, Nat.cast_one] using h
  · exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hF.constant

/-- Leading-symbol extraction from actual formal closedness. If the curls of
all lower jets vanish, the degree-`d` jet is closed on the tangent hyperplane.
The proof cancels the `dF` wedge witnesses using slot zero, then divides the
resulting order bound by `F`, whose order is one. No quadratic symbol base or
ambient exactness is assumed in this extraction theorem. -/
theorem leading_jet_closed {F : Series K}
    {p : Fin 6 → Series K} (hF : Normalized F) (hc : Closed F p)
    (d : ℕ) (hd : 2 ≤ d)
    (hlower : ∀ e, e < d → ∀ i j, octExterior (fun v ↦ jet e (p v)) i j = 0) :
    UniversalSymbol.ClosedOn 1 (fun v ↦ jet d (p v)) := by
  obtain ⟨a, b, hab⟩ := hc
  have ho (i j : Fin 6) : (d - 1 : ℕ) ≤ (curl p i j).order := by
    apply MvPowerSeries.nat_le_order
    intro e he
    have hz : jet e.degree (curl p i j) = 0 := by
      simpa only [curl, map_sub, ← jet_pderiv, octExterior] using
        hlower (e.degree + 1) (by omega) i j
    have h := congrArg (fun P : Poly K ↦ P.coeff e) hz
    simpa [coeff_jet] using h
  have hcurl (i j : Fin 6) : jet (d - 1) (curl p i j) =
      octExterior (fun v ↦ jet d (p v)) i j := by
    simp only [curl, map_sub, ← jet_pderiv, Nat.sub_add_cancel (by omega : 1 ≤ d),
      octExterior]
  let B (i j : Fin 6) : Series K := MvPowerSeries.pderiv 0 F * b i j -
    MvPowerSeries.pderiv i F * b 0 j + MvPowerSeries.pderiv j F * b 0 i
  have hid (i j : Fin 6) : MvPowerSeries.pderiv 0 F * curl p i j -
      MvPowerSeries.pderiv i F * curl p 0 j +
      MvPowerSeries.pderiv j F * curl p 0 i = F * B i j := by
    rw [hab, hab, hab]
    dsimp [B]
    ring
  have hprod (g : Series K) (i j : Fin 6) :
      (d - 1 : ℕ) ≤ (g * curl p i j).order :=
    (ho i j).trans ((le_add_self).trans MvPowerSeries.le_order_mul)
  have hb (i j : Fin 6) : (d - 2 : ℕ) ≤ (B i j).order := by
    have hfb : (d - 1 : ℕ) ≤ (F * B i j).order := by
      rw [← hid]
      apply MvPowerSeries.nat_le_order
      intro e he
      have hz (g : Series K) (i j : Fin 6) :
          MvPowerSeries.coeff e (g * curl p i j) = 0 :=
        MvPowerSeries.coeff_of_lt_order
          ((show (e.degree : ℕ∞) < (d - 1 : ℕ) by exact_mod_cast he).trans_le
            (hprod g i j))
      simp only [map_add, map_sub, hz, sub_self, add_zero]
    rw [MvPowerSeries.order_mul, normalized_order hF] at hfb
    by_cases ht : (B i j).order = ⊤
    · simp [ht]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
    rw [← hn] at hfb ⊢
    have hnat : d - 1 ≤ 1 + n := by exact_mod_cast hfb
    exact_mod_cast (show d - 2 ≤ n by omega)
  refine ⟨fun j ↦ octExterior (fun v ↦ jet d (p v)) 0 j,
    fun i j ↦ jet (d - 2) (B i j), ?_⟩
  intro i j
  have h := congrArg (jet (d - 1)) (hid i j)
  simp only [map_add, map_sub, jet_mul_leading _ _ _ (ho _ _), hF.slope,
    map_one, one_mul, hcurl] at h
  have hmul := jet_mul_of_orders F (B i j) 1 (d - 2)
    (by simp only [normalized_order hF, Nat.cast_one, le_refl]) (hb i j)
  rw [show 1 + (d - 2) = d - 1 by omega, normalized_linear hF] at hmul
  rw [hmul] at h
  simp only [ Pi.one_apply, map_one, one_mul] at h ⊢
  linear_combination h

/-- A potential is an actual finite sum of formal series whose nonzero
coefficients use only the variables of their respective triangle faces. -/
def Potential (M : Series K) : Prop :=
  ∃ m : Face → Series K, M = ∑ f, m f ∧ ∀ f, OnFace f (m f)

/-- Polynomial derivative independence implies coefficient face support in
characteristic zero. This supplies the support condition after formal assembly. -/
theorem polynomial_face_coeff [CharZero K] {f : Face} {P : Poly K}
    (hP : UniversalSymbol.OnFace (faceSet f) P) (d : Fin 6 →₀ ℕ)
    (hd : P.coeff d ≠ 0) : (↑d.support : Set (Fin 6)) ⊆ faceSet f := by
  intro i hi
  by_contra hif
  have hi0 : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hle : single i 1 ≤ d := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr hi0)
  have h := congrArg (fun Q : Poly K ↦ Q.coeff (d - single i 1)) (hP i hif)
  rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le hle] at h
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  let e : Fin 6 →₀ ℕ := d - single i (1 : ℕ)
  have hn : (e i : K) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (e i))
  exact hd ((mul_eq_zero.mp h).resolve_right hn)

/-- Assemble one polynomial coefficient from its own degree. The shift indexes
a degree-`n+1` potential by the degree `n` of its gradient. -/
def assemble (M : ℕ → Poly K) : Series K :=
  fun d ↦ (M (d.degree - 1)).coeff d

/-- Formal differentiation of the assembly reads exactly the matching gradient
block. This identity needs no convergence or infinite sum in the coefficient field. -/
theorem coeff_pderiv_assemble (M : ℕ → Poly K) (i : Fin 6)
    (d : Fin 6 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.pderiv i (assemble M)) =
      (MvPolynomial.pderiv i (M d.degree)).coeff d := by
  rw [MvPowerSeries.coeff_pderiv, MvPolynomial.coeff_pderiv]
  change (M ((d + single i 1).degree - 1)).coeff (d + single i 1) * _ = _
  simp only [map_add, Finsupp.degree_single, Nat.add_sub_cancel]

/-- If each homogeneous jet is an ambient face gradient, coefficientwise
assembly gives one ambient formal face potential for the entire form. The
polynomial primitives need not have been chosen compatibly across degrees. -/
theorem integrate_jets [CharZero K] (p : Fin 6 → Series K)
    (h : ∀ n, UniversalSymbol.Trivial faceSet (fun v ↦ jet n (p v))) :
    ∃ M : Series K, Potential M ∧ ∀ v, MvPowerSeries.pderiv v M = p v := by
  classical
  choose M hM hgrad using h
  choose m hsum hface using hM
  let A : Face → Series K := fun f ↦ assemble (fun n ↦ m n f)
  refine ⟨∑ f, A f, ⟨A, rfl, ?_⟩, ?_⟩
  · intro f d hd
    exact polynomial_face_coeff (hface (d.degree - 1) f) d hd
  · intro v
    ext d
    simp only [map_sum]
    have hd := congrArg (fun P : Poly K ↦ P.coeff d) (hgrad d.degree v)
    rw [hsum, map_sum] at hd
    simp only [MvPolynomial.coeff_sum] at hd
    simpa only [A, coeff_pderiv_assemble, coeff_jet, ite_true] using hd

/-- Constant supported jets are ambient face gradients by Euler's homotopy.
This accounts for degree zero in formal assembly rather than discarding constants. -/
theorem zeroth_jet_trivial [CharZero K] {p : Fin 6 → Series K} (hp : Supported p) :
    UniversalSymbol.Trivial faceSet (fun v ↦ jet 0 (p v)) := by
  refine ⟨octEulerPrimitive 0 _, UniversalSymbol.euler_facePotential (supported_jet hp 0), ?_⟩
  apply oct_euler_homotopy 0 _ (fun v ↦ jet_homogeneous 0 (p v))
  intro i j
  simp [octExterior, jet_zero]

/-- A supported formal solution with vanishing degree-one curl is an ambient
triangle gradient. Higher-degree exactness follows internally from the certified
universal octahedron symbol theorem; no polynomial-base input is required. -/
theorem rigidity_of_first_curl [CharZero K] {F : Series K} {p : Fin 6 → Series K}
    (hF : Normalized F) (hp : Supported p) (hc : Closed F p)
    (hfirst : ∀ i j, octExterior (fun v ↦ jet 1 (p v)) i j = 0) :
    ∃ M : Series K, Potential M ∧ ∀ v, MvPowerSeries.pderiv v M = p v := by
  apply integrate_jets p
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst d; exact zeroth_jet_trivial hp
    by_cases hd1 : d = 1
    · subst d
      exact ⟨octEulerPrimitive 1 _, UniversalSymbol.euler_facePotential (supported_jet hp 1),
        oct_euler_homotopy 1 _ (fun v ↦ jet_homogeneous 1 (p v)) hfirst⟩
    have hd : 2 ≤ d := by omega
    apply (UniversalSymbol.SymbolBaseBridge.oct_universal_symbol
      (1 : Fin 6 → K) (fun _ ↦ one_ne_zero)).1 d hd _ (supported_jet hp d) |>.mp
    exact leading_jet_closed hF hc d hd (fun e he i j ↦ by
      obtain ⟨M, _, hm⟩ := ih e he
      rw [show (fun v ↦ jet e (p v)) = (fun v ↦ MvPolynomial.pderiv v M) by
        funext v; exact (hm v).symm]
      exact UniversalSymbol.exterior_gradient M i j)

/-- Binary-to-ordered-slot permutation; it exchanges the middle two slots. -/
def orderedSlot : Fin 6 ≃ Fin 6 := Equiv.swap 2 3

/-- The pair-covector of the normalized LNQ curl. Its additive constant is fixed
by setting the first pair to zero. -/
def lnqPair (k : Fin 3 → K) : Fin 3 → K := ![0, -k 0 * k 1, k 0 * k 2]

/-- The explicit linear LNQ log-gradient after the diagonal normalization
`t_v=u_v/κ_pair(v)`. Constants arising from the chosen log centre are absorbed
by linear triangle potentials. -/
def reference (k : Fin 3 → K) (v : Fin 6) : Series K :=
  ∑ w, MvPowerSeries.C (k (pair v) * k (pair w) *
    (lnqGradMat (orderedSlot v) (orderedSlot w) : K)) * MvPowerSeries.X w

/-- The reciprocal-sum condition is the homogeneous torus relation in normalized
pair parameters. It implies the quadratic determinant relation. -/
theorem homogeneous_relation (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = 0) :
    k 0 * k 1 + k 0 * k 2 + k 1 * k 2 = 0 := by
  have h := hc
  field_simp [hk 0, hk 1, hk 2] at h
  linear_combination h

/-- Exact curl of the explicit normalized linear LNQ representative. -/
theorem reference_curl (k : Fin 3 → K)
    (hh : k 0 * k 1 + k 0 * k 2 + k 1 * k 2 = 0) (i j : Fin 6) :
    curl (reference k) i j = MvPowerSeries.C (lnqPair k (pair j) - lnqPair k (pair i)) := by
  have hd (v i : Fin 6) : MvPowerSeries.pderiv i (reference k v) =
      MvPowerSeries.C (k (pair v) * k (pair i) *
        (lnqGradMat (orderedSlot v) (orderedSlot i) : K)) := by
    simp [reference, Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_X, Pi.single_apply]
  simp only [curl, hd, ← map_sub]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [lnqPair, pair, UniversalSymbol.octPair, orderedSlot, Equiv.swap_apply_def,
      lnqGradMat] <;> first | ring1 | linear_combination hh | linear_combination -hh

/-- The explicit LNQ representative is triangle-supported in characteristic
zero. This uses the certified incidence criterion for linear one-forms. -/
theorem reference_supported [CharZero K] (k : Fin 3 → K) : Supported (reference k) := by
  classical
  let P : Fin 6 → Poly K := fun v ↦ ∑ w, MvPolynomial.C (k (pair v) * k (pair w) *
    (lnqGradMat (orderedSlot v) (orderedSlot w) : K)) * MvPolynomial.X w
  have hinc : ∀ v w : Fin 6, w ≠ UniversalSymbol.octBar v →
      ∃ f, v ∈ faceSet f ∧ w ∈ faceSet f := by
    unfold faceSet UniversalSymbol.octFaces UniversalSymbol.octBar
    decide +kernel
  have hhom (v : Fin 6) : (P v).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro w _
    exact (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K w)
  have hanti (v : Fin 6) : MvPolynomial.pderiv (UniversalSymbol.octBar v) (P v) = 0 := by
    simp only [P, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    fin_cases v <;> simp [pair, UniversalSymbol.octPair, UniversalSymbol.octBar,
      orderedSlot, Equiv.swap_apply_def, lnqGradMat]
  obtain ⟨q, hq, hs⟩ := UniversalSymbol.supported_linear_of_antipode
    faceSet UniversalSymbol.octBar hinc P hhom hanti
  refine ⟨fun f v ↦ (q f v : Series K), ?_, ?_⟩
  · intro v
    have he := congrArg (fun Q : Poly K ↦ (Q : Series K)) (hq v)
    change MvPolynomial.coeToMvPowerSeries.ringHom (P v) =
      MvPolynomial.coeToMvPowerSeries.ringHom (∑ f, q f v) at he
    simpa only [P, reference, map_sum, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_C, MvPolynomial.coe_X] using he
  · intro f v
    exact ⟨fun d hd ↦ polynomial_face_coeff (hs f v).2.2 d hd,
      fun hv ↦ by change (q f v : Series K) = 0; rw [(hs f v).2.1 hv]; rfl⟩

/-- The formal exponential of a linear form, defined coefficientwise. This is
an actual formal series over any field; its derivative formula uses characteristic zero. -/
def linearExp (a : Fin 6 → K) : Series K :=
  fun d ↦ ∏ i, a i ^ d i / ((d i).factorial : K)

/-- Formal exponentials have unit constant term. -/
theorem linearExp_constant (a : Fin 6 → K) :
    MvPowerSeries.constantCoeff (linearExp a) = 1 := by
  change (∏ i : Fin 6, a i ^ (0 : Fin 6 →₀ ℕ) i / (((0 : Fin 6 →₀ ℕ) i).factorial : K)) = 1
  simp

/-- The formal derivative of the exponential of a linear form, proved from its
factorial coefficients. No analytic exponential function is used. -/
theorem linearExp_pderiv [CharZero K] (a : Fin 6 → K) (j : Fin 6) :
    MvPowerSeries.pderiv j (linearExp a) = a j • linearExp a := by
  classical
  ext d
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_smul]
  change (∏ i, a i ^ (d + single j 1 : Fin 6 →₀ ℕ) i / (((d + single j 1 : Fin 6 →₀ ℕ) i).factorial : K)) *
      ((d j : K) + 1) = a j * ∏ i, a i ^ d i / ((d i).factorial : K)
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j)]
  have hrest : (∏ i ∈ univ.erase j,
      a i ^ (d + single j 1 : Fin 6 →₀ ℕ) i / (((d + single j 1 : Fin 6 →₀ ℕ) i).factorial : K)) =
      ∏ i ∈ univ.erase j, a i ^ d i / ((d i).factorial : K) := by
    apply prod_congr rfl
    intro i hi
    simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (mem_erase.mp hi).1]
  rw [hrest]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, pow_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : ((d j).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d j)
  have hn : (d j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  field_simp

/-- The exponential on the sum of one antipodal pair of normalized log variables. -/
def pairExp (k : Fin 3 → K) (i : Fin 3) : Series K :=
  linearExp (fun v ↦ if pair v = i then k i else 0)

/-- The normalized homogeneous KP equation in centred log coordinates:
`Σ κ_i⁻¹ exp(κ_i (t_i+t_bar(i)))`. -/
def logEquation (k : Fin 3 → K) : Series K := ∑ i, (k i)⁻¹ • pairExp k i

/-- Each derivative of the normalized log equation is precisely its pair exponential. -/
theorem logEquation_pderiv [CharZero K] (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (v : Fin 6) : MvPowerSeries.pderiv v (logEquation k) = pairExp k (pair v) := by
  classical
  simp only [logEquation, map_sum, Derivation.map_smul, pairExp, linearExp_pderiv]
  rw [sum_eq_single (pair v)]
  · simp [smul_smul, hk]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- Homogeneous nonzero pair parameters give a regular unit-normal log equation. -/
theorem logEquation_normalized [CharZero K] (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = 0) : Normalized (logEquation k) := by
  constructor
  · simpa [logEquation, pairExp, MvPowerSeries.constantCoeff_smul, linearExp_constant,
      Fin.sum_univ_succ, smul_eq_mul, add_assoc] using hc
  · intro v
    rw [logEquation_pderiv k hk]
    exact linearExp_constant _

/-- The actual formal log equation has the diagonal-and-antipodal KP Hessian. -/
theorem logEquation_hessian [CharZero K] (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (i j : Fin 6) : MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j (logEquation k))) = logHessian k i j := by
  rw [logEquation_pderiv k hk]
  simp only [pairExp, linearExp_pderiv, MvPowerSeries.constantCoeff_smul, linearExp_constant,
    smul_eq_mul, mul_one, logHessian]
  split_ifs with h
  · rw [h]
  · rfl

/-- The actual log equation satisfies the cleared exponential Euler identity. -/
theorem logEquation_euler [CharZero K] (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0) :
    MvPowerSeries.C (k 0 * k 1 * k 2) * logEquation k =
      MvPowerSeries.C (k 1 * k 2) * MvPowerSeries.pderiv 0 (logEquation k) +
      MvPowerSeries.C (k 0 * k 2) * MvPowerSeries.pderiv 1 (logEquation k) +
      MvPowerSeries.C (k 0 * k 1) * MvPowerSeries.pderiv 2 (logEquation k) := by
  simp only [logEquation_pderiv k hk]
  ext d
  simp only [logEquation, MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_smul,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [pair, UniversalSymbol.octPair]
  field_simp [hk 0, hk 1, hk 2]
  ring

/-- The explicit LNQ form is closed for a formal log-KP equation satisfying
pairwise equality of its log derivatives and the cleared homogeneous exponential
Euler identity. This is a direct formal ring calculation, with no reference
density, dilogarithm, or reference-closedness hypothesis. -/
theorem reference_closed_of_log_equation (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = 0)
    {F : Series K} (hF : Normalized F)
    (hpair : ∀ v, MvPowerSeries.pderiv v F =
      MvPowerSeries.pderiv (⟨(pair v).val, by omega⟩ : Fin 6) F)
    (hEuler : MvPowerSeries.C (k 0 * k 1 * k 2) * F =
      MvPowerSeries.C (k 1 * k 2) * MvPowerSeries.pderiv 0 F +
      MvPowerSeries.C (k 0 * k 2) * MvPowerSeries.pderiv 1 F +
      MvPowerSeries.C (k 0 * k 1) * MvPowerSeries.pderiv 2 F) :
    Closed F (reference k) := by
  have hu : IsUnit (MvPowerSeries.pderiv 0 F) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hF.slope]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hu
  let z : Series K := ↑u⁻¹
  have hz : MvPowerSeries.pderiv 0 F * z = 1 := by
    rw [← hu]
    exact u.mul_inv
  have hh := homogeneous_relation k hk hc
  have hcast := congrArg (MvPowerSeries.C : K → Series K) hh
  simp only [map_add, map_mul, map_zero] at hcast
  have hE := congrArg (fun R : Series K ↦ R * z) hEuler
  simp only [map_mul] at hE
  have hcz (a b : Fin 3) :
      MvPowerSeries.C (lnqPair k b - lnqPair k a) =
      MvPowerSeries.pderiv (⟨a.val, by omega⟩ : Fin 6) F *
        (z * MvPowerSeries.C (lnqPair k b)) -
      MvPowerSeries.pderiv (⟨b.val, by omega⟩ : Fin 6) F *
        (z * MvPowerSeries.C (lnqPair k a)) +
      F * (if a = 1 ∧ b = 2 then -MvPowerSeries.C (k 0 * k 1 * k 2) * z
        else if a = 2 ∧ b = 1 then MvPowerSeries.C (k 0 * k 1 * k 2) * z else 0) := by
    fin_cases a <;> fin_cases b <;>
      simp [lnqPair, map_add, map_mul, map_neg] <;>
      first | linear_combination (MvPowerSeries.C (k 0) * MvPowerSeries.C (k 1)) * hz |
        linear_combination -(MvPowerSeries.C (k 0) * MvPowerSeries.C (k 1)) * hz |
        linear_combination (MvPowerSeries.C (k 0) * MvPowerSeries.C (k 2)) * hz |
        linear_combination -(MvPowerSeries.C (k 0) * MvPowerSeries.C (k 2)) * hz |
        linear_combination hE + hcast + (MvPowerSeries.C (k 1) * MvPowerSeries.C (k 2)) * hz |
        linear_combination -hE - hcast - (MvPowerSeries.C (k 1) * MvPowerSeries.C (k 2)) * hz
  refine ⟨fun v ↦ z * MvPowerSeries.C (lnqPair k (pair v)),
    fun i j ↦ if pair i = 1 ∧ pair j = 2 then -MvPowerSeries.C (k 0 * k 1 * k 2) * z
      else if pair i = 2 ∧ pair j = 1 then MvPowerSeries.C (k 0 * k 1 * k 2) * z else 0, ?_⟩
  intro i j
  rw [reference_curl k hh, hpair i, hpair j]
  exact hcz (pair i) (pair j)

/-- The explicit linear LNQ representative is closed on the actual formal
exponential KP equation. Reference compatibility is a theorem, not a hypothesis. -/
theorem logEquation_reference_closed [CharZero K] (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = 0) :
    Closed (logEquation k) (reference k) := by
  apply reference_closed_of_log_equation k hk hc (logEquation_normalized k hk hc)
  · intro v
    simp only [logEquation_pderiv k hk]
    congr 1
    fin_cases v <;> decide
  · exact logEquation_euler k hk

/-- Supported one-forms are closed under subtraction of scalar multiples. -/
theorem supported_sub_smul {p r : Fin 6 → Series K} (hp : Supported p)
    (hr : Supported r) (c : K) : Supported (p - c • r) := by
  obtain ⟨a, ha, hsa⟩ := hp
  obtain ⟨b, hb, hsb⟩ := hr
  refine ⟨fun f i ↦ a f i - c • b f i, ?_, ?_⟩
  · intro i
    simp only [Pi.sub_apply, Pi.smul_apply, ha, hb, sum_sub_distrib, smul_sum]
  · intro f i
    refine ⟨?_, fun hi ↦ by simp [(hsa f i).2 hi, (hsb f i).2 hi]⟩
    intro d hd
    by_cases hz : MvPowerSeries.coeff d (a f i) = 0
    · exact (hsb f i).1 d (fun hb ↦ hd (by simp [hz, hb]))
    · exact (hsa f i).1 d hz

/-- Hypersurface closedness is closed under subtraction of scalar multiples. -/
theorem closed_sub_smul {F : Series K} {p r : Fin 6 → Series K}
    (hp : Closed F p) (hr : Closed F r) (c : K) : Closed F (p - c • r) := by
  obtain ⟨a, b, hab⟩ := hp
  obtain ⟨a', b', hab'⟩ := hr
  refine ⟨fun i ↦ a i - c • a' i, fun i j ↦ b i j - c • b' i j, ?_⟩
  intro i j
  have he : curl (p - c • r) i j = curl p i j - c • curl r i j := by
    simp only [curl, Pi.sub_apply, Pi.smul_apply, map_sub, Derivation.map_smul, smul_sub]
    abel
  rw [he, hab, hab']
  simp only [Algebra.smul_def]
  ring

/-- The first jet of a supported formal log-KP solution differs from one LNQ
multiple by zero ambient curl. This extracts the scalar from the actual formal
wedge witnesses and the two necessary obstruction rows. -/
theorem first_curl_mod_lnq [CharZero K] {F : Series K} {p : Fin 6 → Series K}
    (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = 0)
    (hF : Normalized F) (hp : Supported p) (hclosed : Closed F p)
    (hH : ∀ i j, MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j F)) = logHessian k i j) :
    ∃ c : K, ∀ i j,
      octExterior (fun v ↦ jet 1 ((p - c • reference k) v)) i j = 0 := by
  obtain ⟨a, b, hab⟩ := hclosed
  obtain ⟨rho, ha, hr⟩ := first_pair hF hp hab
  have hrows := first_obstruction_rows k rho hF hp hH ha hab
  have hhom := homogeneous_relation k hk hc
  have hdet : (octOb (k 0) (k 1) (k 2)).det = 0 := by
    rw [det_octOb, hhom, neg_zero]
  obtain ⟨t, ht⟩ := (octOb_kernel_param _ _ _ (hk 1) hdet _).mp hrows
  have h₁ := congrFun ht 1
  have h₂ := congrFun ht 0
  simp [octKernelVector] at h₁ h₂
  let c := t / k 0
  have hpairs (i : Fin 3) : rho i = rho 0 + c * lnqPair k i := by
    fin_cases i
    · simp [lnqPair]
    · simp only [lnqPair]
      dsimp [c]
      field_simp [hk 0]
      linear_combination -h₁
    · simp only [lnqPair]
      dsimp [c]
      field_simp [hk 0]
      linear_combination -h₂
  refine ⟨c, fun i j ↦ ?_⟩
  have href := congrArg (jet 0) (reference_curl k hhom i j)
  simp only [curl, map_sub, ← jet_pderiv] at href
  simp only [jet_zero, MvPowerSeries.constantCoeff_C, ← map_sub] at href
  simp only [octExterior, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, Derivation.map_smul,
    ← smul_sub, sub_sub_sub_comm]
  change octExterior (fun v ↦ jet 1 (p v)) i j -
    c • octExterior (fun v ↦ jet 1 (reference k v)) i j = 0
  change octExterior (fun v ↦ jet 1 (reference k v)) i j = _ at href
  have hdiff (i j : Fin 3) : rho j - rho i = c * (lnqPair k j - lnqPair k i) := by
    rw [hpairs j, hpairs i]
    ring
  rw [hr, href, hdiff]
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Formal log-coordinate cell rigidity modulo the explicit LNQ line. Assume
unit-normal log-KP Hessian data, homogeneous nonzero pair parameters, supported
closed input, and supported closedness of the specified LNQ representative on
this same formal equation. Then the entire formal one-form is one scalar LNQ
block plus an ambient triangle gradient. The reference closedness assumption is
explicit; it is not implied by prescribing only two jets of an arbitrary equation. -/
theorem formal_cell_rigidity_mod_lnq [CharZero K] {F : Series K}
    {p : Fin 6 → Series K} (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = 0)
    (hF : Normalized F) (hp : Supported p) (hclosed : Closed F p)
    (hH : ∀ i j, MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j F)) = logHessian k i j)
    (hrefSupport : Supported (reference k)) (hrefClosed : Closed F (reference k)) :
    ∃ (c : K) (M : Series K), Potential M ∧
      ∀ v, p v = c • reference k v + MvPowerSeries.pderiv v M := by
  obtain ⟨c, hfirst⟩ := first_curl_mod_lnq k hk hc hF hp hclosed hH
  obtain ⟨M, hM, hgrad⟩ := rigidity_of_first_curl hF
    (supported_sub_smul hp hrefSupport c) (closed_sub_smul hclosed hrefClosed c) hfirst
  exact ⟨c, M, hM, fun v ↦ by simpa only [Pi.sub_apply, Pi.smul_apply, add_comm] using
    (eq_sub_iff_add_eq.mp (hgrad v)).symm⟩

/-- The LNQ coefficient in a cell decomposition is unique because its explicit
ambient curl is nonzero. Potentials need only be actual formal gradients. -/
theorem lnq_scalar_unique [CharZero K] (k : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = 0)
    {p : Fin 6 → Series K} {c d : K} {M N : Series K}
    (hM : ∀ i, p i = c • reference k i + MvPowerSeries.pderiv i M)
    (hN : ∀ i, p i = d • reference k i + MvPowerSeries.pderiv i N) : c = d := by
  have he (a : K) (P : Series K)
      (h : ∀ i, p i = a • reference k i + MvPowerSeries.pderiv i P) :
      curl p 0 3 = a • curl (reference k) 0 3 := by
    simp only [curl, h, map_add, Derivation.map_smul]
    rw [formalPderiv_comm 0 3 P]
    module
  have h := (he c M hM).symm.trans (he d N hN)
  rw [reference_curl k (homogeneous_relation k hk hc)] at h
  have h' := congrArg MvPowerSeries.constantCoeff h
  simp only [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_C, smul_eq_mul] at h'
  have hval : lnqPair k (pair 3) - lnqPair k (pair 0) = k 0 * k 2 := by
    simp [lnqPair, pair, UniversalSymbol.octPair]
  rw [hval] at h'
  exact mul_right_cancel₀ (mul_ne_zero (hk 0) (hk 2)) h'

open MvPowerSeries in
/-- In characteristic zero, if all first derivatives are divisible by one coordinate,
subtracting the constant term kills every coefficient of transverse degree below two. -/
theorem transverse_low_jet_zero [CharZero K] (R : Series K)
    (h : ∀ i, (X 0 : Series K) ∣ pderiv i R) :
    ∀ d, d 0 < 2 → coeff d (R - C (constantCoeff R)) = 0 := by
  intro d hd
  by_cases hd0 : d = 0
  · subst d
    simp
  have hcoeff : coeff d R = 0 := by
    obtain ⟨i, hi, htrans⟩ :
        ∃ i : Fin 6, d i ≠ 0 ∧ (d - single i 1 : Fin 6 →₀ ℕ) 0 = 0 := by
      by_cases ht : d 0 = 0
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd0
        change d i ≠ 0 at hi
        exact ⟨i, hi, by simp [ht]⟩
      · have ht1 : d 0 = 1 := by omega
        exact ⟨0, by omega, by simp [ht1]⟩
    have hle : single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hz := X_dvd_iff.mp (h i) (d - single i 1) htrans
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hz
    let e : Fin 6 →₀ ℕ := d - single i 1
    have hn : (e i : K) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (e i)
    exact (mul_eq_zero.mp hz).resolve_right hn
  simp [map_sub, hcoeff, coeff_C_of_ne_zero hd0]

/-- Derivative representatives modulo the equation are formally closed on its
hypersurface. The wedge and equation-multiple witnesses are extracted directly. -/
theorem representatives_closed (F L : Series K) (p : Fin 6 → Series K)
    (h : ∀ i, F ∣ MvPowerSeries.pderiv i L - p i) : Closed F p := by
  choose a ha using h
  have hp (i : Fin 6) : p i = MvPowerSeries.pderiv i L - F * a i := by
    linear_combination -(ha i)
  refine ⟨fun i ↦ -a i, fun i j ↦ MvPowerSeries.pderiv j (a i) -
    MvPowerSeries.pderiv i (a j), ?_⟩
  intro i j
  simp only [curl, hp, map_sub, Derivation.leibniz, smul_eq_mul]
  rw [formalPderiv_comm i j L]
  ring

/-- Divisibility of every log derivative by a regular normalized equation
implies a constant plus an equation square. The inverse chain rule is proved
for the constructed formal straightening; no transverse-jet assumption is added. -/
theorem constraint_square_division [CharZero K] {F : Series K} (hF : Normalized F)
    (R : Series K) (hR : ∀ i, F ∣ MvPowerSeries.pderiv i R) :
    ∃ (c : K) (g : Series K), R = MvPowerSeries.C c + F ^ 2 * g := by
  let : UniformSpace K := ⊥
  let e := formalStraightening 0 F hF.constant (normalized_unit hF 0)
  have hX : e.symm F = MvPowerSeries.X 0 := by
    apply e.injective
    simp [e]
  have hd (i : Fin 6) : (MvPowerSeries.X 0 : Series K) ∣
      MvPowerSeries.pderiv i (e.symm R) := by
    have hchain := FormalCorner.continuous_endomorphism_chain_rule e.symm.toAlgHom
      (formalStraightening_continuous 0 F hF.constant (normalized_unit hF 0)).2 R i
    change MvPowerSeries.pderiv i (e.symm R) = ∑ j,
      e.symm (MvPowerSeries.pderiv j R) *
        MvPowerSeries.pderiv i (e.symm (MvPowerSeries.X j)) at hchain
    rw [hchain]
    apply dvd_sum
    intro j _
    obtain ⟨b, hb⟩ := hR j
    rw [hb, map_mul, hX]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  let c := MvPowerSeries.constantCoeff (e.symm R)
  have hlow := transverse_low_jet_zero _ hd
  have hC : e.symm (MvPowerSeries.C c) = MvPowerSeries.C c := e.symm.commutes c
  obtain ⟨g, hg⟩ := exists_formal_square_quotient 0 F (R - MvPowerSeries.C c)
    hF.constant (normalized_unit hF 0) (by
      change ∀ d, d 0 < 2 → MvPowerSeries.coeff d (e.symm (R - MvPowerSeries.C c)) = 0
      simpa only [map_sub, hC] using hlow)
  exact ⟨c, g, (sub_eq_iff_eq_add.mp hg).trans (add_comm _ _)⟩

end
end FormalOctahedron
end IntegrableSystems.Variational.VBKP
