module

public import IntegrableSystems.Variational.VBKP.ConjH.FacePrimitiveSupport
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Tangent invariance and pure normal powers

All eight face coordinates use increasing decimal mask order. The normal and
directional derivative are those of `FacePrimitiveSupport`, with ordinary
partial derivatives. A homogeneous polynomial killed by every tangent
direction is a scalar normal power. Square support then forces it to vanish
in degrees at least two.

The support-correction theorem at the end derives the pair and triple inputs
of the committed face-support theorem from actual tangent support. Thus no
pure-normal mixed derivative classification is an input to that theorem.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.NormalPowers

open MvPolynomial Finset
open FacePrimitiveSupport

variable {K : Type*} [Field K]

/-- Being tangent means annihilation by the original coefficient covector. -/
def Tangent (n t : Vertex → K) : Prop := ∑ i, t i * n i = 0

/-- A polynomial has zero derivative along the entire normal hyperplane. -/
def TangentInvariant (n : Vertex → K) (P : MvPolynomial Vertex K) : Prop :=
  ∀ t, Tangent n t → directional t P = 0

/-- A constant-coefficient directional derivative commutes with each partial. -/
theorem directional_pderiv (t : Vertex → K) (P : MvPolynomial Vertex K)
    (j : Vertex) : directional t (pderiv j P) = pderiv j (directional t P) := by
  simp only [directional, map_sum, pderiv_C_mul]
  exact sum_congr rfl fun i _ ↦ congrArg (C (t i) * ·) (pderiv_comm i j P)

/-- Tangent invariance is inherited by ordinary partial derivatives. -/
theorem TangentInvariant.pderiv {n : Vertex → K} {P : MvPolynomial Vertex K}
    (h : TangentInvariant n P) (i : Vertex) : TangentInvariant n (pderiv i P) := by
  intro t ht
  rw [directional_pderiv, h t ht, map_zero]

/-- A sparse tangent vector compares any two components of the gradient. -/
theorem gradient_proportional {n : Vertex → K} {P : MvPolynomial Vertex K}
    (h : TangentInvariant n P) (i j : Vertex) :
    C (n j) * pderiv i P = C (n i) * pderiv j P := by
  let t : Vertex → K := Pi.single i (n j) - Pi.single j (n i)
  have ht : Tangent n t := by
    simp only [Tangent, t, Pi.sub_apply, sub_mul, sum_sub_distrib]
    simp [Pi.single_apply, mul_comm]
  have hz := h t ht
  simp only [directional, t, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib] at hz
  have hi : (∑ k : Vertex, C (Pi.single (M := fun _ : Vertex ↦ K) i (n j) k) * pderiv k P) =
      C (n j) * pderiv i P := by simp [Pi.single_apply, apply_ite, ite_mul]
  have hj : (∑ k : Vertex, C (Pi.single (M := fun _ : Vertex ↦ K) j (n i) k) * pderiv k P) =
      C (n i) * pderiv j P := by simp [Pi.single_apply, apply_ite, ite_mul]
  rw [hi, hj] at hz
  exact sub_eq_zero.mp hz

/-- Euler's identity as multiplication by an embedded scalar. -/
theorem homogeneous_euler {P : MvPolynomial Vertex K} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    ∑ i, X i * pderiv i P = C (d : K) * P := by
  simpa only [nsmul_eq_mul, map_natCast] using hP.sum_X_mul_pderiv

variable [CharZero K]

/-- Tangent-invariant homogeneous polynomials are precisely pure normal powers.
Only one nonzero slope is needed for the classification. -/
theorem exists_normal_power {n : Vertex → K} (hn : n 0 ≠ 0)
    {P : MvPolynomial Vertex K} {d : ℕ} (hP : P.IsHomogeneous d)
    (ht : TangentInvariant n P) : ∃ c : K, P = C c * normal n ^ d := by
  induction d generalizing P with
  | zero =>
    have hc := (totalDegree_zero_iff_isHomogeneous Vertex).mpr hP
    rw [totalDegree_eq_zero_iff_eq_C] at hc
    exact ⟨P.coeff 0, by simpa using hc⟩
  | succ d ih =>
    have hd : (pderiv (0 : Vertex) P).IsHomogeneous d := by
      simpa only [Nat.add_sub_cancel] using hP.pderiv (i := (0 : Vertex))
    obtain ⟨a, ha⟩ := ih hd (ht.pderiv 0)
    have he : C (n 0 * ((d + 1 : ℕ) : K)) * P = C a * normal n ^ (d + 1) := by
      calc
        _ = C (n 0) * ∑ i, X i * pderiv i P := by
          rw [homogeneous_euler hP, map_mul, mul_assoc]
        _ = ∑ i, X i * (C (n 0) * pderiv i P) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i, X i * (C (n i) * pderiv 0 P) := by
          simp_rw [gradient_proportional ht _ 0]
        _ = C a * normal n ^ (d + 1) := by
          rw [ha, pow_succ]
          simp only [normal, mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring
    have hs : n 0 * ((d + 1 : ℕ) : K) ≠ 0 :=
      mul_ne_zero hn (Nat.cast_ne_zero.mpr (by omega))
    refine ⟨a / (n 0 * ((d + 1 : ℕ) : K)), ?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr hs)
    rw [he, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hs]

/-- The classification with the regular-face hypothesis used by Conjecture H. -/
theorem exists_normal_power_of_regular {n : Vertex → K} (hn : ∀ i, n i ≠ 0)
    {P : MvPolynomial Vertex K} {d : ℕ} (hP : P.IsHomogeneous d)
    (ht : ∀ t : Vertex → K, (∑ i, t i * n i = 0) →
      (∑ i, C (t i) * pderiv i P) = 0) :
    ∃ c : K, P = C c * normal n ^ d :=
  exists_normal_power (hn 0) hP ht

/-- A square-supported pure normal power of degree at least two is zero. -/
theorem scalar_eq_zero_of_squareSupported_normal_power {n : Vertex → K}
    (hn : ∀ i, n i ≠ 0) {d : ℕ} (hd : 2 ≤ d) {c : K}
    (hs : SquareSupported (C c * normal n ^ d)) : c = 0 := by
  have hp := (squareSupported_iff _).mp hs |>.1 (0 : Vertex)
  have he : pderiv (antipode 0)
      (C (c * ((d : K) * n 0)) * normal n ^ (d - 1)) = 0 := by
    simpa only [pderiv_C_mul, pderiv_normal_pow, ← mul_assoc, ← map_mul] using hp
  have hz := normal_power_zero_of_partial hn (by omega : 0 < d - 1) (antipode 0) he
  exact (mul_eq_zero.mp hz).resolve_right
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hn 0))

/-- The local vanishing argument needed for ambient injectivity and for the
factorization of the boundary lift through the face tangent projection. -/
theorem eq_zero_of_squareSupported_tangentInvariant {n : Vertex → K}
    (hn : ∀ i, n i ≠ 0) {P : MvPolynomial Vertex K} {d : ℕ} (hd : 2 ≤ d)
    (hP : P.IsHomogeneous d) (hs : SquareSupported P)
    (ht : TangentInvariant n P) : P = 0 := by
  obtain ⟨c, hc⟩ := exists_normal_power (hn 0) hP ht
  rw [hc] at hs ⊢
  rw [scalar_eq_zero_of_squareSupported_normal_power hn hd hs]
  simp

omit [CharZero K] in
/-- A directional derivative commutes with the ordered mixed partial operator. -/
theorem directional_partials (t : Vertex → K) (l : List Vertex)
    (P : MvPolynomial Vertex K) :
    directional t (partials l P) = partials l (directional t P) := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih =>
    simp only [partials, ih, directional_pderiv]

omit [CharZero K] in
/-- The degree of a mixed ordinary derivative is its original degree minus
the number of differentiations, including derivatives that are zero. -/
theorem homogeneous_partials {P : MvPolynomial Vertex K} {d : ℕ}
    (hP : P.IsHomogeneous d) (l : List Vertex) :
    (partials l P).IsHomogeneous (d - l.length) := by
  induction l generalizing P d with
  | nil => simpa [partials] using hP
  | cons i l ih =>
    simpa [partials, Nat.sub_sub, Nat.add_comm] using ih hP.pderiv

omit [CharZero K] in
/-- Any support obstruction makes its mixed derivative tangent invariant when
every tangent derivative of the original polynomial is square-supported. -/
theorem tangentInvariant_partials_of_tangent_support {n : Vertex → K}
    {P : MvPolynomial Vertex K}
    (hs : ∀ t, Tangent n t → SquareSupported (directional t P))
    (l : List Vertex) (hl : ¬ InSquare l.toFinset) :
    TangentInvariant n (partials l P) := by
  intro t ht
  rw [directional_partials]
  exact partials_zero_of_squareSupported (hs t ht) l hl

/-- Unsupported mixed derivatives are actual pure normal powers, derived from
tangent support and homogeneity rather than imposed as hypotheses. -/
theorem exists_normal_power_partials {n : Vertex → K} (hn : ∀ i, n i ≠ 0)
    {P : MvPolynomial Vertex K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hs : ∀ t, Tangent n t → SquareSupported (directional t P))
    (l : List Vertex) (hl : ¬ InSquare l.toFinset) :
    ∃ c : K, partials l P = C c * normal n ^ (d - l.length) :=
  exists_normal_power (hn 0) (homogeneous_partials hP l)
    (tangentInvariant_partials_of_tangent_support hs l hl)

/-- Tangent support supplies all antipodal-pair pure normal derivatives. -/
theorem antipodal_partials_normal {n : Vertex → K} (hn : ∀ i, n i ≠ 0)
    {P : MvPolynomial Vertex K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hs : ∀ t, Tangent n t → SquareSupported (directional t P)) (i : Vertex) :
    ∃ c : K, pderiv (antipode i) (pderiv i P) = C c * normal n ^ (d - 2) := by
  simpa [partials] using exists_normal_power_partials hn hP hs
    [i, antipode i] (by simpa using antipodes_not_in_square i)

/-- Tangent support supplies all spanning-triple pure normal derivatives. -/
theorem spanning_partials_normal {n : Vertex → K} (hn : ∀ i, n i ≠ 0)
    {P : MvPolynomial Vertex K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hs : ∀ t, Tangent n t → SquareSupported (directional t P))
    (i j k : Vertex) (hijk : SpanningTriple i j k) :
    ∃ c : K, pderiv k (pderiv j (pderiv i P)) = C c * normal n ^ (d - 3) := by
  simpa [partials] using exists_normal_power_partials hn hP hs
    [i, j, k] (by simpa using hijk.2.2.2)

/-- Actual tangent support yields a homogeneous square-supported primitive
after subtracting one normal power, in the degrees used in design §5.2. -/
theorem exists_squareSupported_correction_of_tangent_support {n : Vertex → K}
    (hn : ∀ i, n i ≠ 0) {P : MvPolynomial Vertex K} {d : ℕ} (hd : 5 ≤ d)
    (hP : P.IsHomogeneous d)
    (hs : ∀ t, Tangent n t → SquareSupported (directional t P)) :
    ∃ c : K, (P - C c * normal n ^ d).IsHomogeneous d ∧
      SquareSupported (P - C c * normal n ^ d) :=
  exists_homogeneous_squareSupported_correction hn hd hP
    (antipodal_partials_normal hn hP hs) (spanning_partials_normal hn hP hs)

section AmbientTail

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- A bundled constant-coefficient derivative on any finite ambient space. -/
def derivative (t : σ → K) :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  mkDerivation K (fun i ↦ C (t i))

omit [CharZero K] in
/-- The bundled derivative has the ordinary partial-derivative formula. -/
theorem derivative_apply (t : σ → K) (P : MvPolynomial σ K) :
    derivative t P = ∑ i, C (t i) * pderiv i P := by
  classical
  have he : derivative t = ∑ i, t i • pderiv (R := K) i := by
    apply derivation_ext
    intro j
    simp [derivative, pderiv_X, Pi.single_apply, smul_ite, smul_eq_C_mul]
  rw [he]
  simp [smul_eq_C_mul]

omit [CharZero K] [Fintype σ] in
/-- A coordinate derivative is its prescribed constant slope. -/
@[simp] theorem derivative_X (t : σ → K) (i : σ) :
    derivative t (X i) = C (t i) := mkDerivation_X _ _ _

omit [CharZero K] [Fintype σ] in
/-- Embedded scalar factors are constant under differentiation. -/
theorem derivative_C_mul (t : σ → K) (c : K) (P : MvPolynomial σ K) :
    derivative t (C c * P) = C c * derivative t P := by
  rw [Derivation.leibniz, derivation_C]
  simp only [smul_eq_mul, mul_zero, add_zero]

omit [CharZero K] in
/-- The two derivative interfaces agree on the original eight coordinates. -/
theorem derivative_face (t : Vertex → K) (P : MvPolynomial Vertex K) :
    derivative t P = directional t P := derivative_apply t P

omit [CharZero K] [Fintype σ] [Fintype τ] in
/-- Chain rule for polynomial substitution when the coordinate derivatives
are specified constants. This also applies to ambient coordinate embeddings. -/
theorem derivative_aeval (u : τ → K) (t : σ → K)
    (L : σ → MvPolynomial τ K) (hL : ∀ i, derivative u (L i) = C (t i))
    (P : MvPolynomial σ K) :
    derivative u (aeval L P) = aeval L (derivative t P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [derivative, derivation_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add]
    rw [hP, hL, derivative_X, aeval_C, algebraMap_eq]

omit [CharZero K] [Fintype σ] [Fintype τ] in
/-- Common ambient differentiation respects every face embedding. -/
theorem derivative_rename (u : τ → K) (e : σ → τ) (P : MvPolynomial σ K) :
    derivative u (rename e P) = rename e (derivative (u ∘ e) P) := by
  simp only [rename_eq_aeval]
  exact derivative_aeval u (u ∘ e) (X ∘ e)
    (fun i ↦ derivative_X u (e i)) P

omit [CharZero K] in
/-- Linear substitution from its matrix of slopes, in ordinary star variables. -/
def linearCoordinates (L : τ → σ → K) (i : σ) : MvPolynomial τ K :=
  ∑ a, C (L a i) * X a

omit [CharZero K] in
/-- A direction in the common star projects to the specified face direction. -/
def projectDirection (L : τ → σ → K) (t : τ → K) (i : σ) : K :=
  ∑ a, t a * L a i

omit [CharZero K] [Fintype σ] in
/-- Differentiating linear pullback is pullback of the projected derivative. -/
theorem derivative_linear_pullback (L : τ → σ → K) (t : τ → K)
    (P : MvPolynomial σ K) :
    derivative t (aeval (linearCoordinates L) P) =
      aeval (linearCoordinates L) (derivative (projectDirection L t) P) := by
  apply derivative_aeval
  intro i
  rw [linearCoordinates, map_sum]
  simp only [derivative_C_mul, derivative_X]
  rw [projectDirection, map_sum]
  apply sum_congr rfl
  intro a _
  rw [map_mul]
  ring

omit [CharZero K] in
/-- Homogeneity is lowered by a constant-coefficient derivative. -/
theorem homogeneous_derivative {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) (t : σ → K) :
    (derivative t P).IsHomogeneous (d - 1) := by
  rw [derivative_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ hP.pderiv.C_mul (t i)

/-- Square support is preserved by arbitrary ordinary directional derivatives. -/
theorem squareSupported_derivative {P : MvPolynomial Vertex K}
    (hP : SquareSupported P) (t : Vertex → K) : SquareSupported (derivative t P) := by
  obtain ⟨hp, ht⟩ := (squareSupported_iff _).mp hP
  apply (squareSupported_iff _).mpr
  rw [derivative_face]
  constructor
  · intro i
    rw [← directional_pderiv, ← directional_pderiv, hp i]
    simp [directional]
  · intro i j k hijk
    rw [← directional_pderiv, ← directional_pderiv, ← directional_pderiv, ht i j k hijk]
    simp [directional]

/-- Concrete square-supported ambient cycles. The last equality is in a single
ambient polynomial ring; every face uses the same global coordinates. -/
def AmbientCycle (e : Fin 8 → Vertex → Fin 16) (ε : Fin 8 → K)
    (d : ℕ) (P : Fin 8 → MvPolynomial Vertex K) : Prop :=
  (∀ f, (P f).IsHomogeneous d) ∧ (∀ f, SquareSupported (P f)) ∧
    ∑ f, C (ε f) * rename (e f) (P f) = 0

/-- Componentwise restriction to the common linear star chart. -/
def ambientRestriction (e : Fin 8 → Vertex → Fin 16)
    (dx : Fin 11 → Fin 16 → K) (P : Fin 8 → MvPolynomial Vertex K)
    (f : Fin 8) : MvPolynomial (Fin 11) K :=
  aeval (linearCoordinates (fun a i ↦ dx a (e f i))) (P f)

/-- The ambient tuple differentiated along one common star direction. -/
def ambientDirectional (e : Fin 8 → Vertex → Fin 16)
    (dx : Fin 11 → Fin 16 → K) (t : Fin 11 → K)
    (P : Fin 8 → MvPolynomial Vertex K) (f : Fin 8) : MvPolynomial Vertex K :=
  derivative (fun i ↦ projectDirection dx t (e f i)) (P f)

/-- One common ambient derivative preserves signed ambient cycles. -/
theorem AmbientCycle.directional {e : Fin 8 → Vertex → Fin 16} {ε : Fin 8 → K}
    {d : ℕ} {P : Fin 8 → MvPolynomial Vertex K} (hP : AmbientCycle e ε d P)
    (dx : Fin 11 → Fin 16 → K) (t : Fin 11 → K) :
    AmbientCycle e ε (d - 1) (ambientDirectional e dx t P) := by
  refine ⟨fun f ↦ homogeneous_derivative (hP.1 f) _,
    fun f ↦ squareSupported_derivative (hP.2.1 f) _, ?_⟩
  have hz := congrArg (derivative (projectDirection dx t)) hP.2.2
  simpa only [map_sum, derivative_C_mul, derivative_rename, map_zero,
    ambientDirectional, Function.comp_def] using hz

omit [CharZero K] in
/-- A zero restricted tuple has zero restricted common directional derivative.
This is proved from linear substitution, rather than supplied as a commutation
hypothesis to the injectivity induction. -/
theorem ambientRestriction_directional_zero {e : Fin 8 → Vertex → Fin 16}
    {dx : Fin 11 → Fin 16 → K} {P : Fin 8 → MvPolynomial Vertex K}
    (hP : ∀ f, ambientRestriction e dx P f = 0) (t : Fin 11 → K) :
    ∀ f, ambientRestriction e dx (ambientDirectional e dx t P) f = 0 := by
  intro f
  have hz := congrArg (derivative t) (hP f)
  rw [ambientRestriction, derivative_linear_pullback, map_zero] at hz
  exact hz

/-- The all-degree ambient injectivity induction of design §3. Its finite input
is injectivity in degree three. Its geometric input is surjectivity of the
common star projection onto each face tangent hyperplane. The derivative
stability and restriction commutation are proved above for the concrete cycles.

The face embeddings, signs and slope matrix can be instantiated by the BKP
chart data. No base certificate or projection-surjectivity result is asserted
by this generic theorem. -/
theorem ambientInjectiveTail (e : Fin 8 → Vertex → Fin 16) (ε : Fin 8 → K)
    (dx : Fin 11 → Fin 16 → K) (n : Fin 8 → Vertex → K)
    (hn : ∀ f i, n f i ≠ 0)
    (hsurj : ∀ f t, Tangent (n f) t → ∃ s : Fin 11 → K,
      ∀ i, projectDirection dx s (e f i) = t i)
    (hbase : ∀ P : Fin 8 → MvPolynomial Vertex K,
      AmbientCycle e ε 3 P → (∀ f, ambientRestriction e dx P f = 0) → P = 0)
    {d : ℕ} (hd : 3 ≤ d) {P : Fin 8 → MvPolynomial Vertex K}
    (hP : AmbientCycle e ε d P) (hr : ∀ f, ambientRestriction e dx P f = 0) :
    P = 0 := by
  induction d, hd using Nat.le_induction generalizing P with
  | base => exact hbase P hP hr
  | succ d hd ih =>
    have hz : ∀ s : Fin 11 → K, ambientDirectional e dx s P = 0 := by
      intro s
      apply ih
      · simpa only [Nat.add_sub_cancel] using hP.directional dx s
      · exact ambientRestriction_directional_zero hr s
    funext f
    apply eq_zero_of_squareSupported_tangentInvariant (hn f) (by omega)
      (hP.1 f) (hP.2.1 f)
    intro t ht
    obtain ⟨s, hs⟩ := hsurj f t ht
    have he : (fun i ↦ projectDirection dx s (e f i)) = t := funext hs
    have h := congrFun (hz s) f
    simpa only [ambientDirectional, he, derivative_face, Pi.zero_apply] using h

end AmbientTail

end IntegrableSystems.Variational.VBKP.ConjH.NormalPowers
