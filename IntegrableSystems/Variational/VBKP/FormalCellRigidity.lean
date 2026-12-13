module

public import IntegrableSystems.Variational.VBKP.UniversalSymbolLemma
public import IntegrableSystems.Variational.VBKP.TripleTestObstruction
public import IntegrableSystems.Variational.VBKP.FormalStraightening
public import IntegrableSystems.Variational.VBKP.FormalTaylorDivision
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Formal cell jets and Miwa rigidity

The vertex order is the local slot order of `TripleTestObstruction`, including
the interchange of binary labels 3 and 4. Closedness is expressed by the actual
formal identity `dp = dF ∧ α + F β`. In particular it is not a hypothesis about
polynomial jets. Normalization specifies precisely the constant, linear and
quadratic coefficients of `F`, leaving all higher coefficients unrestricted.

The first-order conclusions below have no symbol-base hypothesis. The final
formal integration statement exposes the polynomial quadratic base `hbase`;
the filtered extraction and formal assembly are proved here. No analytic convergence is claimed.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace FormalCell

open Finset
open Finsupp (single)

noncomputable section

variable {K : Type*} [Field K]

/-- Eight-slot formal series, in the local order of the triple tests. -/
abbrev Series (K : Type*) := MvPowerSeries (Fin 8) K

/-- Exactly the six allowed square faces, with no repeated summands. -/
abbrev Face := ↥tripleCubeFaces

/-- The variable set of an allowed square in local slot order. -/
def faceSet (f : Face) : Set (Fin 8) := ↑f.val

/-- A series uses only variables from the indicated face, coefficient by coefficient. -/
def OnFace (f : Face) (a : Series K) : Prop :=
  ∀ d, MvPowerSeries.coeff d a ≠ 0 → d.support ⊆ f.val

/-- A form is a sum of face forms, including its differential-slot support. -/
def Supported (p : Fin 8 → Series K) : Prop :=
  ∃ q : Face → Fin 8 → Series K,
    (∀ v, p v = ∑ f, q f v) ∧
    ∀ f v, OnFace f (q f v) ∧ (v ∉ f.val → q f v = 0)

/-- Ambient curl of a formal one-form. -/
def curl (p : Fin 8 → Series K) (i j : Fin 8) : Series K :=
  MvPowerSeries.pderiv i (p j) - MvPowerSeries.pderiv j (p i)

/-- Formal hypersurface closedness, with witnesses in the ambient series ring.
This is the ideal formulation of restriction of the exterior derivative to `F=0`. -/
def Closed (F : Series K) (p : Fin 8 → Series K) : Prop :=
  ∃ (a : Fin 8 → Series K) (b : Fin 8 → Fin 8 → Series K),
    ∀ i j, curl p i j = MvPowerSeries.pderiv i F * a j -
      MvPowerSeries.pderiv j F * a i + F * b i j

/-- The finite polynomial consisting of exactly degree `d` of a formal series. -/
def jet (d : ℕ) : Series K →ₗ[K] TriplePoly K :=
  MvPowerSeries.truncFinset K (Finsupp.finite_of_degree_eq d).toFinset

/-- Jet extraction keeps exactly the coefficients in its named degree. -/
theorem coeff_jet (n : ℕ) (a : Series K) (d : Fin 8 →₀ ℕ) :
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
theorem jet_pderiv (n : ℕ) (i : Fin 8) (a : Series K) :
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

/-- Normalized Taylor data: `F=s+½tᵀHt+O(t³)`, expressed as exact jet equalities. -/
structure Normalized (F : Series K) (H : Fin 8 → Fin 8 → K) : Prop where
  constant : MvPowerSeries.constantCoeff F = 0
  slope : ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i F) = 1
  quadratic : jet 2 F = tripleQuadratic H

/-- Normalization makes the linear jet the uniform-normal equation. -/
theorem normalized_linear {F : Series K} {H : Fin 8 → Fin 8 → K}
    (hF : Normalized F H) : jet 1 F = tripleLinear (fun _ ↦ 1) := by
  simp [jet_one, hF.slope, tripleLinear]

/-- Coefficient face support passes to every polynomial jet as variable support. -/
theorem jet_vars {f : Face} {a : Series K} (ha : OnFace f a) (n : ℕ) :
    (jet n a).vars ⊆ f.val := by
  intro i hi
  obtain ⟨d, hd, hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  have hc : MvPowerSeries.coeff d a ≠ 0 := by
    intro h
    exact (MvPolynomial.mem_support_iff.mp hd) (by simp [coeff_jet, h])
  exact ha d hc hi

/-- Each homogeneous jet has precisely the face decomposition required by the
universal polynomial symbol lemma, in the present local vertex order. -/
theorem supported_jet {p : Fin 8 → Series K} (hp : Supported p) (n : ℕ) :
    UniversalSymbol.Supported faceSet n (fun v ↦ jet n (p v)) := by
  obtain ⟨q, hq, hs⟩ := hp
  refine ⟨fun f v ↦ jet n (q f v), fun v ↦ by
    dsimp only; rw [hq v, map_sum], ?_⟩
  intro f v
  refine ⟨jet_homogeneous _ _, fun hv ↦ by simp [(hs f v).2 hv], ?_⟩
  intro j hj
  exact MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun h ↦ hj (jet_vars (hs f v).1 n h))

/-- The same jet decomposition also supplies the finite-face support used by
`TripleTestObstruction`, without relabelling its vertices. -/
theorem triple_supported_jet {p : Fin 8 → Series K} (hp : Supported p) (n : ℕ) :
    TripleSupported tripleCubeFaces (fun v ↦ jet n (p v)) := by
  classical
  obtain ⟨q, hq, hs⟩ := hp
  let r (F : Finset (Fin 8)) (v : Fin 8) : TriplePoly K :=
    if h : F ∈ tripleCubeFaces then jet n (q ⟨F, h⟩ v) else 0
  refine ⟨r, ?_, ?_⟩
  · intro v
    dsimp only
    rw [hq v, map_sum, ← Finset.sum_coe_sort tripleCubeFaces (fun F ↦ r F v)]
    apply sum_congr rfl
    intro f _
    dsimp only [r]
    rw [dite_eq_left f.property]
  · intro F hF v
    simp only [r, dite_eq_left hF]
    exact ⟨jet_vars (hs ⟨F, hF⟩ v).1 n,
      fun hv ↦ by simp [(hs ⟨F, hF⟩ v).2 hv]⟩

private theorem incidence :
    (∀ f v, v ∈ faceSet f → tripleAntipode v ∉ faceSet f) ∧
    (∀ v w, w ≠ tripleAntipode v → ∃ f, v ∈ faceSet f ∧ w ∈ faceSet f) ∧
    (∀ v, tripleAntipode (tripleAntipode v) = v) := by
  unfold faceSet tripleCubeFaces tripleAntipode
  decide +kernel

/-- Constant terms of formal closedness already put the degree-one jet in the
uniform hyperplane symbol space. The witnesses are extracted, not assumed. -/
theorem first_jet_closed {F : Series K} {H : Fin 8 → Fin 8 → K}
    {p : Fin 8 → Series K} (hF : Normalized F H) (hc : Closed F p) :
    UniversalSymbol.ClosedOn 1 (fun v ↦ jet 1 (p v)) := by
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨fun v ↦ MvPolynomial.C (MvPowerSeries.constantCoeff (a v)), 0, ?_⟩
  intro i j
  have h := congrArg (jet 0) (hab i j)
  simp only [curl, map_sub, ← jet_pderiv, jet_zero, map_add, map_sub, map_mul,
    hF.slope, hF.constant, one_mul, zero_mul] at h
  simpa [octExterior] using h

/-- The linear curl equation extracted from formal closedness. Its quadratic
Taylor contribution is exactly the Hessian term in the obstruction equation. -/
theorem second_jet_curl {F : Series K} {H : Fin 8 → Fin 8 → K}
    {p a : Fin 8 → Series K} {b : Fin 8 → Fin 8 → Series K}
    (hF : Normalized F H)
    (hab : ∀ i j, curl p i j = MvPowerSeries.pderiv i F * a j -
      MvPowerSeries.pderiv j F * a i + F * b i j) (i j : Fin 8) :
    octExterior (fun v ↦ jet 2 (p v)) i j =
      MvPolynomial.pderiv i (tripleQuadratic H) *
        MvPolynomial.C (MvPowerSeries.constantCoeff (a j)) -
      MvPolynomial.pderiv j (tripleQuadratic H) *
        MvPolynomial.C (MvPowerSeries.constantCoeff (a i)) +
      (jet 1 (a j) - jet 1 (a i)) +
      tripleLinear (fun _ ↦ 1) * MvPolynomial.C (MvPowerSeries.constantCoeff (b i j)) := by
  have h := congrArg (jet 1) (hab i j)
  simp only [curl, map_sub, map_add, jet_one_mul, hF.slope, hF.constant,
    map_one, map_zero, one_mul, zero_mul, zero_add, normalized_linear hF,
    ← jet_pderiv, hF.quadratic] at h
  dsimp [octExterior]
  rw [h]
  ring

/-- A coordinate curl identity implies the tangent-argument polynomial
obstruction. Tangency cancels the linear witness terms exactly. -/
theorem obstruction_of_curl (q : Fin 8 → TriplePoly K) (H : Fin 8 → Fin 8 → K)
    (c : Fin 8 → K) (a : Fin 8 → TriplePoly K) (b : Fin 8 → Fin 8 → TriplePoly K)
    (he : ∀ i j, octExterior q i j =
      MvPolynomial.pderiv i (tripleQuadratic H) * MvPolynomial.C (c j) -
      MvPolynomial.pderiv j (tripleQuadratic H) * MvPolynomial.C (c i) +
      (a j - a i) + tripleLinear (fun _ ↦ 1) * b i j) :
    TripleObstruction q H c := by
  intro v w hv hw
  refine ⟨∑ i, ∑ j, MvPolynomial.C (v i) * MvPolynomial.C (w j) * b i j, ?_⟩
  have hex : tripleExterior q v w = ∑ i, ∑ j,
      MvPolynomial.C (v i) * MvPolynomial.C (w j) * octExterior q i j := by
    unfold tripleExterior tripleD octExterior
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;>
      apply sum_congr rfl <;> intro j _ <;> ring
  have wedge (A B : Fin 8 → TriplePoly K) :
      (∑ i, ∑ j, MvPolynomial.C (v i) * MvPolynomial.C (w j) *
        (A i * B j - A j * B i)) =
      (∑ i, MvPolynomial.C (v i) * A i) * (∑ j, MvPolynomial.C (w j) * B j) -
      (∑ i, MvPolynomial.C (w i) * A i) * (∑ j, MvPolynomial.C (v j) * B j) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum, sum_mul]
    congr 1
    · rw [sum_comm]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring
    · apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring
  have hv' : (∑ i, MvPolynomial.C (v i) : TriplePoly K) = 0 := by
    rw [← map_sum, hv, map_zero]
  have hw' : (∑ i, MvPolynomial.C (w i) : TriplePoly K) = 0 := by
    rw [← map_sum, hw, map_zero]
  have hnormal := wedge (fun _ ↦ 1) a
  simp only [one_mul, mul_one, hv', hw', zero_mul, sub_self] at hnormal
  have hpair (u : Fin 8 → K) :
      (∑ i, MvPolynomial.C (u i) * MvPolynomial.C (c i) : TriplePoly K) =
        MvPolynomial.C (triplePair c u) := by
    simp only [triplePair, map_sum, map_mul]
    apply sum_congr rfl
    intro i _
    ring
  have hsplit : tripleExterior q v w =
      (∑ i, ∑ j, MvPolynomial.C (v i) * MvPolynomial.C (w j) *
        (MvPolynomial.pderiv i (tripleQuadratic H) * MvPolynomial.C (c j) -
          MvPolynomial.pderiv j (tripleQuadratic H) * MvPolynomial.C (c i))) +
      (∑ i, ∑ j, MvPolynomial.C (v i) * MvPolynomial.C (w j) * (a j - a i)) +
      tripleLinear (fun _ ↦ 1) *
        ∑ i, ∑ j, MvPolynomial.C (v i) * MvPolynomial.C (w j) * b i j := by
    rw [hex]
    simp only [he, mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hsplit, wedge, hnormal, hpair, hpair]
  unfold tripleD
  ring

/-- For any actual supported formal solution with normalized Taylor data, there
is a pair vector whose exceptional form represents the linear jet modulo an
ambient face gradient, and whose quadratic jet satisfies the obstruction equation.
No hypothesis about a polynomial jet or about a quadratic symbol base is used. -/
theorem first_order_obstruction [CharZero K] {F : Series K} {H : Fin 8 → Fin 8 → K}
    {p : Fin 8 → Series K} (hF : Normalized F H) (hp : Supported p) (hc : Closed F p) :
    ∃ rho : Fin 4 → K,
      UniversalSymbol.Trivial faceSet
        ((fun v ↦ jet 1 (p v)) - UniversalSymbol.exceptional (rho ∘ triplePairIndex)) ∧
      TripleObstruction (fun v ↦ jet 2 (p v)) H (rho ∘ triplePairIndex) := by
  obtain ⟨a, b, hab⟩ := hc
  let c := fun v ↦ MvPowerSeries.constantCoeff (a v)
  have hlin (i j : Fin 8) : octExterior (fun v ↦ jet 1 (p v)) i j =
      MvPolynomial.C (c j - c i) := by
    have h := congrArg (jet 0) (hab i j)
    simp only [curl, map_sub, ← jet_pderiv] at h
    simpa [jet_zero, hF.slope, hF.constant, c, octExterior] using h
  have hpair (v : Fin 8) : c (tripleAntipode v) = c v := by
    have hz := UniversalSymbol.supported_antipode tripleAntipode incidence.1
      (supported_jet hp 1)
    have hz' : MvPolynomial.pderiv v (jet 1 (p (tripleAntipode v))) = 0 := by
      simpa only [incidence.2.2 v] using hz (tripleAntipode v)
    have h := hlin v (tripleAntipode v)
    rw [octExterior, hz', hz v, sub_self] at h
    exact sub_eq_zero.mp (MvPolynomial.C_eq_zero.mp h.symm)
  let rho : Fin 4 → K := fun i ↦ c ⟨i.val, by omega⟩
  have heq : c = rho ∘ triplePairIndex := by
    funext v
    fin_cases v <;> simp [rho, triplePairIndex]
    · simpa [tripleAntipode] using (hpair 3)
    · simpa [tripleAntipode] using (hpair 2)
    · simpa [tripleAntipode] using (hpair 1)
    · simpa [tripleAntipode] using (hpair 0)
  have hs := UniversalSymbol.supported_linear_of_antipode faceSet tripleAntipode
    incidence.2.1 (UniversalSymbol.exceptional c)
    (UniversalSymbol.exceptional_homogeneous c)
    (UniversalSymbol.exceptional_antipode tripleAntipode c hpair)
  have hres : UniversalSymbol.Supported faceSet 1
      ((fun v ↦ jet 1 (p v)) - UniversalSymbol.exceptional c) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      UniversalSymbol.supported_add (supported_jet hp 1)
        (UniversalSymbol.supported_smul (-1) hs)
  refine ⟨rho, ?_, ?_⟩
  · rw [← heq]
    refine ⟨octEulerPrimitive 1 _, UniversalSymbol.euler_facePotential hres, ?_⟩
    apply oct_euler_homotopy 1 _ (UniversalSymbol.supported_homogeneous hres)
    intro i j
    have hx := UniversalSymbol.exceptional_exterior c i j
    simp only [octExterior, Pi.sub_apply, map_sub] at hx ⊢
    have hy := hlin i j
    unfold octExterior at hy
    rw [← sub_sub_sub_comm, hy, hx, map_sub, sub_self]
  · rw [← heq]
    exact obstruction_of_curl _ H c (fun v ↦ jet 1 (a v))
      (fun i j ↦ MvPolynomial.C (MvPowerSeries.constantCoeff (b i j)))
      (second_jet_curl hF hab)

/-- Triple-test equations for actual formal solutions. For a symmetric Hessian,
the extracted pair vector satisfies the cyclic equalities on every separated
triple of tangent vectors, with its linear jet represented modulo face gradients. -/
theorem formal_triple_test [CharZero K] {F : Series K}
    {H : Fin 8 → Fin 8 → K} {p : Fin 8 → Series K}
    (hH : ∀ i j, H i j = H j i) (hF : Normalized F H)
    (hp : Supported p) (hc : Closed F p) :
    ∃ rho : Fin 4 → K,
      UniversalSymbol.Trivial faceSet
        ((fun v ↦ jet 1 (p v)) - UniversalSymbol.exceptional (rho ∘ triplePairIndex)) ∧
      ∀ u v w, TripleTangent u → TripleTangent v → TripleTangent w →
        TripleSeparated tripleCubeFaces u v w →
        tripleBilinear H u v * triplePair (rho ∘ triplePairIndex) w =
          tripleBilinear H u w * triplePair (rho ∘ triplePairIndex) v ∧
        tripleBilinear H u w * triplePair (rho ∘ triplePairIndex) v =
          tripleBilinear H v w * triplePair (rho ∘ triplePairIndex) u := by
  obtain ⟨rho, hg, hob⟩ := first_order_obstruction hF hp hc
  exact ⟨rho, hg, fun u v w hu hv hw hs ↦ triple_test _ _ H _
    (triple_supported_jet hp 2) hH hob u v w hu hv hw hs⟩

/-- The obstruction pair vector of an actual supported formal Miwa solution is
constant when every pair Hessian parameter is nonzero. This gives both its
polynomial obstruction witness and its representative modulo face gradients. -/
theorem miwa_first_order_pair [CharZero K] {F : Series K} {p : Fin 8 → Series K}
    (k : Fin 4 → K) (hk : ∀ i, k i ≠ 0) (hF : Normalized F (tripleMiwaH k))
    (hp : Supported p) (hc : Closed F p) :
    ∃ rho : Fin 4 → K, (∀ i, rho i = rho 0) ∧
      UniversalSymbol.Trivial faceSet
        ((fun v ↦ jet 1 (p v)) - UniversalSymbol.exceptional (rho ∘ triplePairIndex)) ∧
      TripleObstruction (fun v ↦ jet 2 (p v)) (tripleMiwaH k) (rho ∘ triplePairIndex) := by
  obtain ⟨rho, hg, hob⟩ := first_order_obstruction hF hp hc
  exact ⟨rho, triple_miwa_rigidity _ k rho hk (triple_supported_jet hp 2) hob, hg, hob⟩

/-- Every actual supported formal Miwa solution with nonzero pair Hessian entries
has an ambient face-supported gradient as its degree-one jet. All terms of degree
at least three in its equation are arbitrary; no symbol-base assumption is needed. -/
theorem miwa_first_jet [CharZero K] {F : Series K} {p : Fin 8 → Series K} (k : Fin 4 → K)
    (hk : ∀ i, k i ≠ 0) (hF : Normalized F (tripleMiwaH k))
    (hp : Supported p) (hc : Closed F p) :
    UniversalSymbol.Trivial faceSet (fun v ↦ jet 1 (p v)) := by
  obtain ⟨rho, hr, hgrad, _⟩ := miwa_first_order_pair k hk hF hp hc
  have hz : UniversalSymbol.exceptional (rho ∘ triplePairIndex) =
      (0 : Fin 8 → TriplePoly K) := by
    funext v
    simp [UniversalSymbol.exceptional, octNormal, hr, sum_mul, mul_comm]
  simpa only [hz, sub_zero] using hgrad

/-- A normalized equation has a unit linear coefficient in any chosen transverse
variable. Thus the constructed formal straightening is available at every slot. -/
theorem normalized_unit {F : Series K} {H : Fin 8 → Fin 8 → K}
    (hF : Normalized F H) (v : Fin 8) :
    IsUnit (MvPowerSeries.coeff (single v 1) F) := by
  have h := hF.slope v
  simp only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply,
    Nat.cast_zero, zero_add, mul_one] at h
  rw [h]
  exact isUnit_one

/-- The ideal formulation of closedness has the expected meaning in the
constructed straightening: after removing its `dF` wedge term, every curl
component restricts to zero on the new transverse coordinate equal to zero.
This uses the actual automorphism constructed from the normalized slopes. -/
theorem closed_remainder_in_chart {F : Series K} {H : Fin 8 → Fin 8 → K}
    {p : Fin 8 → Series K} (hF : Normalized F H) (hc : Closed F p) (v0 : Fin 8) :
    ∃ a : Fin 8 → Series K, ∀ i j d, d v0 = 0 →
      MvPowerSeries.coeff d ((formalStraightening v0 F hF.constant
        (normalized_unit hF v0)).symm
        (curl p i j - MvPowerSeries.pderiv i F * a j +
          MvPowerSeries.pderiv j F * a i)) = 0 := by
  obtain ⟨a, b, hab⟩ := hc
  let e := formalStraightening v0 F hF.constant (normalized_unit hF v0)
  have he : e.symm F = MvPowerSeries.X v0 := by
    apply e.injective
    simp [e]
  refine ⟨a, ?_⟩
  intro i j d hd
  have hr : curl p i j - MvPowerSeries.pderiv i F * a j +
      MvPowerSeries.pderiv j F * a i = F * b i j := by rw [hab]; ring
  change MvPowerSeries.coeff d (e.symm _) = 0
  rw [hr, map_mul, he, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  simp [Finsupp.single_le_iff, hd]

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
  apply MvPolynomial.coe_injective (Fin 8) K
  simpa only [MvPolynomial.coe_mul, coe_jet] using
    MvPowerSeries.homogeneousComponent_mul_of_le_order ha hb

/-- A multiplier acts on a leading jet by its constant coefficient. -/
theorem jet_mul_leading (a b : Series K) (n : ℕ) (hb : n ≤ b.order) :
    jet n (a * b) = MvPolynomial.C (MvPowerSeries.constantCoeff a) * jet n b := by
  simpa only [zero_add, jet_zero] using jet_mul_of_orders a b 0 n (by simp) hb

/-- Normalization gives order exactly one, a fact needed to divide order bounds
by the defining equation without assuming anything about its higher terms. -/
theorem normalized_order {F : Series K} {H : Fin 8 → Fin 8 → K}
    (hF : Normalized F H) : F.order = 1 := by
  apply le_antisymm
  · have h := MvPowerSeries.order_le (normalized_unit hF 0).ne_zero
    simpa only [Finsupp.degree_single, Nat.cast_one] using h
  · exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hF.constant

/-- Leading-symbol extraction from actual formal closedness. If the curls of
all lower jets vanish, the degree-`d` jet is closed on the tangent hyperplane.
The proof cancels the `dF` wedge witnesses using slot zero, then divides the
resulting order bound by `F`, whose order is one. No quadratic symbol base or
ambient exactness is assumed in this extraction theorem. -/
theorem leading_jet_closed {F : Series K} {H : Fin 8 → Fin 8 → K}
    {p : Fin 8 → Series K} (hF : Normalized F H) (hc : Closed F p)
    (d : ℕ) (hd : 2 ≤ d)
    (hlower : ∀ e, e < d → ∀ i j, octExterior (fun v ↦ jet e (p v)) i j = 0) :
    UniversalSymbol.ClosedOn 1 (fun v ↦ jet d (p v)) := by
  obtain ⟨a, b, hab⟩ := hc
  have ho (i j : Fin 8) : (d - 1 : ℕ) ≤ (curl p i j).order := by
    apply MvPowerSeries.nat_le_order
    intro e he
    have hz : jet e.degree (curl p i j) = 0 := by
      simpa only [curl, map_sub, ← jet_pderiv, octExterior] using
        hlower (e.degree + 1) (by omega) i j
    have h := congrArg (fun P : TriplePoly K ↦ P.coeff e) hz
    simpa [coeff_jet] using h
  have hcurl (i j : Fin 8) : jet (d - 1) (curl p i j) =
      octExterior (fun v ↦ jet d (p v)) i j := by
    simp only [curl, map_sub, ← jet_pderiv, Nat.sub_add_cancel (by omega : 1 ≤ d),
      octExterior]
  let B (i j : Fin 8) : Series K := MvPowerSeries.pderiv 0 F * b i j -
    MvPowerSeries.pderiv i F * b 0 j + MvPowerSeries.pderiv j F * b 0 i
  have hid (i j : Fin 8) : MvPowerSeries.pderiv 0 F * curl p i j -
      MvPowerSeries.pderiv i F * curl p 0 j +
      MvPowerSeries.pderiv j F * curl p 0 i = F * B i j := by
    rw [hab, hab, hab]
    dsimp [B]
    ring
  have hprod (g : Series K) (i j : Fin 8) :
      (d - 1 : ℕ) ≤ (g * curl p i j).order :=
    (ho i j).trans ((le_add_self).trans MvPowerSeries.le_order_mul)
  have hb (i j : Fin 8) : (d - 2 : ℕ) ≤ (B i j).order := by
    have hfb : (d - 1 : ℕ) ≤ (F * B i j).order := by
      rw [← hid]
      apply MvPowerSeries.nat_le_order
      intro e he
      have hz (g : Series K) (i j : Fin 8) :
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
  have hn : tripleLinear (fun _ ↦ (1 : K)) = octNormal (1 : Fin 8 → K) := rfl
  simp only [hn, Pi.one_apply, map_one, one_mul] at h ⊢
  linear_combination h

/-- A potential is an actual finite sum of formal series whose nonzero
coefficients use only the variables of their respective square faces. -/
def Potential (M : Series K) : Prop :=
  ∃ m : Face → Series K, M = ∑ f, m f ∧ ∀ f, OnFace f (m f)

/-- Polynomial derivative independence implies coefficient face support in
characteristic zero. This supplies the support condition after formal assembly. -/
theorem polynomial_face_coeff [CharZero K] {f : Face} {P : TriplePoly K}
    (hP : UniversalSymbol.OnFace (faceSet f) P) (d : Fin 8 →₀ ℕ)
    (hd : P.coeff d ≠ 0) : d.support ⊆ f.val := by
  intro i hi
  by_contra hif
  have hi0 : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hle : single i 1 ≤ d := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr hi0)
  have h := congrArg (fun Q : TriplePoly K ↦ Q.coeff (d - single i 1)) (hP i hif)
  rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le hle] at h
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  let e : Fin 8 →₀ ℕ := d - single i (1 : ℕ)
  have hn : (e i : K) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (e i))
  exact hd ((mul_eq_zero.mp h).resolve_right hn)

/-- Assemble one polynomial coefficient from its own degree. The shift indexes
a degree-`n+1` potential by the degree `n` of its gradient. -/
def assemble (M : ℕ → TriplePoly K) : Series K :=
  fun d ↦ (M (d.degree - 1)).coeff d

/-- Formal differentiation of the assembly reads exactly the matching gradient
block. This identity needs no convergence or infinite sum in the coefficient field. -/
theorem coeff_pderiv_assemble (M : ℕ → TriplePoly K) (i : Fin 8)
    (d : Fin 8 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.pderiv i (assemble M)) =
      (MvPolynomial.pderiv i (M d.degree)).coeff d := by
  rw [MvPowerSeries.coeff_pderiv, MvPolynomial.coeff_pderiv]
  change (M ((d + single i 1).degree - 1)).coeff (d + single i 1) * _ = _
  simp only [map_add, Finsupp.degree_single, Nat.add_sub_cancel]

/-- If each homogeneous jet is an ambient face gradient, coefficientwise
assembly gives one ambient formal face potential for the entire form. The
polynomial primitives need not have been chosen compatibly across degrees. -/
theorem integrate_jets [CharZero K] (p : Fin 8 → Series K)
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
    have hd := congrArg (fun P : TriplePoly K ↦ P.coeff d) (hgrad d.degree v)
    rw [hsum, map_sum] at hd
    simp only [MvPolynomial.coeff_sum] at hd
    simpa only [A, coeff_pderiv_assemble, coeff_jet, ite_true] using hd

/-- Constant supported jets are ambient face gradients by Euler's homotopy.
This accounts for degree zero in formal assembly rather than discarding constants. -/
theorem zeroth_jet_trivial [CharZero K] {p : Fin 8 → Series K} (hp : Supported p) :
    UniversalSymbol.Trivial faceSet (fun v ↦ jet 0 (p v)) := by
  refine ⟨octEulerPrimitive 0 _, UniversalSymbol.euler_facePotential (supported_jet hp 0), ?_⟩
  apply oct_euler_homotopy 0 _ (fun v ↦ jet_homogeneous 0 (p v))
  intro i j
  simp [octExterior, jet_zero]

/-- Formal Miwa rigidity conditional only on the polynomial quadratic base
`hbase` of `UniversalSymbol.exact_of_quadratic_base`, in local slot order.
An actual supported formal solution, normalized Taylor data, and nonzero Miwa
Hessian parameters give an ambient formal potential on the six square faces.
Leading-symbol extraction, induction, and formal integration are proved here;
the polynomial quadratic base is the sole additional mathematical hypothesis. -/
theorem miwa_formal_rigidity [CharZero K] {F : Series K} {p : Fin 8 → Series K}
    (k : Fin 4 → K)
    (hk : ∀ i, k i ≠ 0) (hF : Normalized F (tripleMiwaH k))
    (hp : Supported p) (hc : Closed F p)
    (hbase : ∀ q : Fin 8 → TriplePoly K,
      UniversalSymbol.Supported faceSet 2 q → UniversalSymbol.ClosedOn 1 q →
      ∀ i j, octExterior q i j = 0) :
    ∃ M : Series K, Potential M ∧ ∀ v, MvPowerSeries.pderiv v M = p v := by
  apply integrate_jets p
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst d; exact zeroth_jet_trivial hp
    by_cases hd1 : d = 1
    · subst d; exact miwa_first_jet k hk hF hp hc
    have hd : 2 ≤ d := by omega
    have he := UniversalSymbol.exact_of_quadratic_base tripleAntipode incidence.1
      (1 : Fin 8 → K) (fun _ ↦ one_ne_zero) hbase d hd (fun v ↦ jet d (p v))
      (supported_jet hp d) (leading_jet_closed hF hc d hd (fun e he i j ↦ by
        obtain ⟨M, _, hm⟩ := ih e he
        rw [show (fun v ↦ jet e (p v)) = (fun v ↦ MvPolynomial.pderiv v M) by
          funext v; exact (hm v).symm]
        exact UniversalSymbol.exterior_gradient M i j))
    exact ⟨octEulerPrimitive d _, he⟩

end
end FormalCell
end IntegrableSystems.Variational.VBKP
