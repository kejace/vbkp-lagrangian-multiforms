module

public import IntegrableSystems.Variational.VBKP.CubeSymbolCert
public import IntegrableSystems.Variational.VBKP.OctahedronSymbolCert
public import IntegrableSystems.Variational.VBKP.O2CensusGluing

/-!
# Supported homogeneous cell symbols

The support in this file is a sum of forms on the specified faces, with an ambient
coefficient for each vertex. Closedness on a hyperplane is an algebraic polynomial
identity, rather than a test at field-valued points. All fields have characteristic zero.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP

open MvPolynomial Finset

namespace UniversalSymbol

variable {K σ ι : Type*} [Field K] [CharZero K] [Fintype σ] [Fintype ι]

/-- The polynomial substitution `t_v ↦ a_v t_v`, for an arbitrary vertex type. -/
def diagonal (a : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun v ↦ C (a v) * X v)

omit [CharZero K] [Fintype σ] in
@[simp] theorem diagonal_C (a : σ → K) (c : K) : diagonal a (C c) = C c := by
  simp [diagonal]

omit [CharZero K] [Fintype σ] in
@[simp] theorem diagonal_X (a : σ → K) (v : σ) :
    diagonal a (X v) = C (a v) * X v := by simp [diagonal]

omit [CharZero K] [Fintype σ] in
/-- Composition of diagonal substitutions is pointwise multiplication. -/
theorem diagonal_comp (a b : σ → K) (P : MvPolynomial σ K) :
    diagonal a (diagonal b P) = diagonal (a * b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P v hP => simp [hP, mul_assoc, mul_left_comm]

omit [CharZero K] [Fintype σ] in
@[simp] theorem diagonal_one (P : MvPolynomial σ K) : diagonal 1 P = P := by
  simp [diagonal]

omit [CharZero K] [Fintype σ] in
/-- The diagonal chain rule includes the covector factor. -/
theorem pderiv_diagonal (a : σ → K) (P : MvPolynomial σ K) (v : σ) :
    pderiv v (diagonal a P) = C (a v) * diagonal a (pderiv v P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ, mul_add]
  | mul_X P w hP =>
    simp only [map_mul, pderiv_mul, diagonal_X, pderiv_X,
      Pi.single_apply, map_add, hP]
    split_ifs with h
    · subst w; simp; ring
    · simp; ring

omit [CharZero K] [Fintype σ] in
/-- Diagonal substitution preserves homogeneous degree, even with zero factors. -/
theorem diagonal_homogeneous (a : σ → K) {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) : (diagonal a P).IsHomogeneous d := by
  simpa [diagonal] using h.aeval (fun v ↦ C (a v) * X v)
    (fun v ↦ (isHomogeneous_X K v).C_mul (a v))

/-- A polynomial is supported on `S` when every derivative outside `S` vanishes.
In characteristic zero this expresses independence of the omitted variables. -/
def OnFace (S : Set σ) (P : MvPolynomial σ K) : Prop :=
  ∀ j, j ∉ S → pderiv j P = 0

/-- A supported form is a sum of homogeneous face forms; each face form has
zero covector coefficients outside that face and uses only its variables. -/
def Supported (faces : ι → Set σ) (d : ℕ) (p : σ → MvPolynomial σ K) : Prop :=
  ∃ q : ι → σ → MvPolynomial σ K,
    (∀ v, p v = ∑ f, q f v) ∧
    ∀ f v, (q f v).IsHomogeneous d ∧
      (v ∉ faces f → q f v = 0) ∧ OnFace (faces f) (q f v)

/-- The potential is a sum of polynomials on the allowed faces. -/
def FacePotential (faces : ι → Set σ) (M : MvPolynomial σ K) : Prop :=
  ∃ m : ι → MvPolynomial σ K, M = ∑ f, m f ∧ ∀ f, OnFace (faces f) (m f)

/-- Triviality means an ambient gradient of a face-supported potential. -/
def Trivial (faces : ι → Set σ) (p : σ → MvPolynomial σ K) : Prop :=
  ∃ M, FacePotential faces M ∧ ∀ v, pderiv v M = p v

/-- Algebraic hyperplane closedness: the curl is in `dn ∧ Ω¹ + (n·t) Ω²`.
This is the same identity used by `O2CensusGluing.symbolSpace`. -/
def ClosedOn (n : σ → K) (p : σ → MvPolynomial σ K) : Prop :=
  ∃ (α : σ → MvPolynomial σ K) (β : σ → σ → MvPolynomial σ K),
    ∀ i j, octExterior p i j =
      C (n i) * α j - C (n j) * α i + octNormal n * β i j

/-- Pullback transforms both coefficients and differentials. -/
def pull (a : σ → K) (p : σ → MvPolynomial σ K) : σ → MvPolynomial σ K :=
  fun v ↦ C (a v) * diagonal a (p v)

omit [CharZero K] [Fintype σ] in
@[simp] theorem pull_one (p : σ → MvPolynomial σ K) : pull 1 p = p := by
  ext v; simp [pull]

omit [CharZero K] [Fintype σ] in
/-- The composition law for pullbacks. -/
theorem pull_comp (a b : σ → K) (p : σ → MvPolynomial σ K) :
    pull a (pull b p) = pull (a * b) p := by
  ext v; simp [pull, diagonal_comp, mul_assoc]

omit [CharZero K] [Fintype σ] in
/-- Diagonal pullback preserves each face and homogeneous degree. -/
theorem supported_pull (a : σ → K) {faces : ι → Set σ} {d : ℕ}
    {p : σ → MvPolynomial σ K} (h : Supported faces d p) :
    Supported faces d (pull a p) := by
  obtain ⟨q, he, hq⟩ := h
  refine ⟨fun f v ↦ C (a v) * diagonal a (q f v), ?_, ?_⟩
  · intro v; simp [pull, he v, map_sum, mul_sum]
  · intro f v
    refine ⟨(diagonal_homogeneous a (hq f v).1).C_mul _, ?_, ?_⟩
    · intro hv; simp [(hq f v).2.1 hv]
    · intro j hj
      simp [pderiv_diagonal, (hq f v).2.2 j hj]

omit [CharZero K] in
/-- The hyperplane equation transforms with its normal covector. -/
theorem diagonal_normal (a n : σ → K) :
    diagonal a (octNormal n) = octNormal (a * n) := by
  simp [octNormal, mul_assoc, mul_left_comm]

omit [CharZero K] [Fintype σ] in
/-- Curl commutes with pullback, including both covector factors. -/
theorem exterior_pull (a : σ → K) (p : σ → MvPolynomial σ K) (i j : σ) :
    octExterior (pull a p) i j =
      C (a i) * C (a j) * diagonal a (octExterior p i j) := by
  simp [octExterior, pull, pderiv_diagonal]
  ring

omit [CharZero K] in
/-- Pullback carries hyperplane closedness to the transformed normal. -/
theorem closedOn_pull (a n : σ → K) {p : σ → MvPolynomial σ K}
    (h : ClosedOn n p) : ClosedOn (a * n) (pull a p) := by
  obtain ⟨α, β, he⟩ := h
  refine ⟨fun j ↦ C (a j) * diagonal a (α j),
    fun i j ↦ C (a i) * C (a j) * diagonal a (β i j), ?_⟩
  intro i j
  rw [exterior_pull, he]
  simp only [map_add, map_sub, map_mul, diagonal_C, diagonal_normal, Pi.mul_apply]
  ring

omit [CharZero K] [Fintype σ] in
/-- Diagonal substitution preserves sums of face potentials. -/
theorem facePotential_diagonal (a : σ → K) {faces : ι → Set σ}
    {M : MvPolynomial σ K} (h : FacePotential faces M) :
    FacePotential faces (diagonal a M) := by
  obtain ⟨m, rfl, hm⟩ := h
  refine ⟨fun f ↦ diagonal a (m f), by simp, ?_⟩
  intro f j hj
  simp [pderiv_diagonal, hm f j hj]

omit [CharZero K] [Fintype σ] in
/-- Pullback preserves ambient face gradients. -/
theorem trivial_pull (a : σ → K) {faces : ι → Set σ}
    {p : σ → MvPolynomial σ K} (h : Trivial faces p) : Trivial faces (pull a p) := by
  obtain ⟨M, hm, he⟩ := h
  exact ⟨diagonal a M, facePotential_diagonal a hm,
    fun v ↦ by rw [pderiv_diagonal, he v]; rfl⟩

/-- A supported solution of the homogeneous hyperplane symbol problem. -/
def Solution (faces : ι → Set σ) (d : ℕ) (n : σ → K) :=
  {p : σ → MvPolynomial σ K // Supported faces d p ∧ ClosedOn n p}

/-- For every degree, every regular diagonal normal gives a bijection with the
uniform-normal supported solutions. The forward map is
`p_v ↦ n_v⁻¹ p_v(D_n⁻¹ s)`; its inverse is pullback by `D_n`. -/
def scaling (faces : ι → Set σ) (d : ℕ) (n : σ → K) (hn : ∀ v, n v ≠ 0) :
    Solution faces d n ≃ Solution faces d (1 : σ → K) where
  toFun p := ⟨pull (fun v ↦ (n v)⁻¹) p.val, supported_pull _ p.property.1, by
    have h : (fun v ↦ (n v)⁻¹) * n = 1 := by ext v; exact inv_mul_cancel₀ (hn v)
    simpa only [h] using closedOn_pull (fun v ↦ (n v)⁻¹) n p.property.2⟩
  invFun p := ⟨pull n p.val, supported_pull _ p.property.1, by
    simpa only [mul_one] using closedOn_pull n 1 p.property.2⟩
  left_inv p := by
    apply Subtype.ext
    change pull n (pull (fun v ↦ (n v)⁻¹) p.val) = p.val
    rw [pull_comp, show n * (fun v ↦ (n v)⁻¹) = 1 by
      ext v; exact mul_inv_cancel₀ (hn v), pull_one]
  right_inv p := by
    apply Subtype.ext
    change pull (fun v ↦ (n v)⁻¹) (pull n p.val) = p.val
    rw [pull_comp, show (fun v ↦ (n v)⁻¹) * n = 1 by
      ext v; exact inv_mul_cancel₀ (hn v), pull_one]

omit [CharZero K] in
/-- The regular scaling bijection preserves triviality in both directions. -/
theorem scaling_trivial_iff (faces : ι → Set σ) (d : ℕ) (n : σ → K)
    (hn : ∀ v, n v ≠ 0) (p : Solution faces d n) :
    Trivial faces (scaling faces d n hn p).val ↔ Trivial faces p.val := by
  constructor
  · intro h
    have h' := trivial_pull n h
    change Trivial faces (pull n (pull (fun v ↦ (n v)⁻¹) p.val)) at h'
    simpa only [pull_comp, show n * (fun v ↦ (n v)⁻¹) = 1 by
      ext v; exact mul_inv_cancel₀ (hn v), pull_one] using h'
  · exact trivial_pull _

omit [CharZero K] in
/-- Face support is stable under every constant directional derivative. -/
theorem onFace_directional (u : σ → K) {S : Set σ} {P : MvPolynomial σ K}
    (h : OnFace S P) : OnFace S (octDirectional u P) := by
  intro j hj
  simp only [octDirectional, map_sum, pderiv_C_mul, pderiv_comm j]
  simp [h j hj]

omit [CharZero K] in
/-- Tangent differentiation lowers degree and preserves the entire face decomposition. -/
theorem supported_directional (u : σ → K) {faces : ι → Set σ} {d : ℕ}
    {p : σ → MvPolynomial σ K} (h : Supported faces d p) :
    Supported faces (d-1) (fun v ↦ octDirectional u (p v)) := by
  obtain ⟨q, he, hq⟩ := h
  refine ⟨fun f v ↦ octDirectional u (q f v), ?_, ?_⟩
  · intro v
    simp only [he v, octDirectional, map_sum, mul_sum]
    rw [sum_comm]
  · intro f v
    exact ⟨oct_tangent_homogeneous u (hq f v).1,
      fun hv ↦ by simp [octDirectional, (hq f v).2.1 hv],
      onFace_directional u (hq f v).2.2⟩

omit [CharZero K] in
/-- A tangent derivative of a hyperplane-closed form is again hyperplane closed.
This proves the hypothesis needed when applying an induction hypothesis to it. -/
theorem closedOn_directional (n u : σ → K) (hu : ∑ i, n i * u i = 0)
    {p : σ → MvPolynomial σ K} (h : ClosedOn n p) :
    ClosedOn n (fun v ↦ octDirectional u (p v)) := by
  obtain ⟨α, β, he⟩ := h
  refine ⟨fun v ↦ octDirectional u (α v),
    fun i j ↦ octDirectional u (β i j), ?_⟩
  intro i j
  rw [oct_tangent_exterior, he]
  have hnormal : octDirectional u (octNormal n) = 0 := by
    simp only [octDirectional, octNormal_pderiv, ← map_mul, ← map_sum]
    simpa only [mul_comm, map_zero] using congrArg (C : K → MvPolynomial σ K) hu
  have hmul (P Q : MvPolynomial σ K) :
      octDirectional u (P * Q) = octDirectional u P * Q + P * octDirectional u Q := by
    simp only [octDirectional, pderiv_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro k hk <;> ring
  have hadd (P Q : MvPolynomial σ K) :
      octDirectional u (P + Q) = octDirectional u P + octDirectional u Q := by
    simp [octDirectional, mul_add, sum_add_distrib]
  have hsub (P Q : MvPolynomial σ K) :
      octDirectional u (P - Q) = octDirectional u P - octDirectional u Q := by
    simp [octDirectional, mul_sub, sum_sub_distrib]
  rw [hadd, hsub, hmul (octNormal n) (β i j), hnormal, zero_mul, zero_add]
  have hc (c : K) (P : MvPolynomial σ K) :
      octDirectional u (C c * P) = C c * octDirectional u P := by
    simp only [octDirectional, pderiv_C_mul, mul_sum]
    apply sum_congr rfl
    intro k _; ring
  rw [hc, hc]

omit [CharZero K] [Fintype σ] in
/-- The homogeneous degree of a supported form is part of its support data. -/
theorem supported_homogeneous {faces : ι → Set σ} {d : ℕ}
    {p : σ → MvPolynomial σ K} (h : Supported faces d p) (v : σ) :
    (p v).IsHomogeneous d := by
  obtain ⟨q, he, hq⟩ := h
  rw [he v]
  exact IsHomogeneous.sum _ _ _ (fun f _ ↦ (hq f v).1)

omit [CharZero K] [Fintype σ] in
/-- If no allowed face contains a vertex together with its antipode, every
supported coefficient is independent of that antipode. -/
theorem supported_antipode {faces : ι → Set σ} (bar : σ → σ)
    (hb : ∀ f v, v ∈ faces f → bar v ∉ faces f) {d : ℕ}
    {p : σ → MvPolynomial σ K} (h : Supported faces d p) (v : σ) :
    pderiv (bar v) (p v) = 0 := by
  obtain ⟨q, he, hq⟩ := h
  rw [he v, map_sum]
  apply sum_eq_zero
  intro f _
  by_cases hv : v ∈ faces f
  · exact (hq f v).2.2 _ (hb f v hv)
  · simp [(hq f v).2.1 hv]

omit [CharZero K] in
/-- Euler's primitive is a sum of potentials on the original faces. -/
theorem euler_facePotential {faces : ι → Set σ} {d : ℕ}
    {p : σ → MvPolynomial σ K} (h : Supported faces d p) :
    FacePotential faces (octEulerPrimitive d p) := by
  obtain ⟨q, he, hq⟩ := h
  refine ⟨fun f ↦ octEulerPrimitive d (q f), ?_, ?_⟩
  · conv_lhs => rw [show p = fun v ↦ ∑ f, q f v by funext v; exact he v]
    exact oct_euler_face_sum d q
  · intro f j hj
    exact oct_euler_face_support d (q f) (faces f)
      (fun v hv ↦ (hq f v).2.1 hv) (fun k hk v ↦ (hq f v).2.2 k hk) j hj

/-- Once all tangent derivatives have ambient zero curl, antipode independence
and the existing Euler homotopy yield a face-supported ambient primitive.
The antecedent is strictly stronger than hyperplane closedness. -/
theorem higher_exact_of_tangent_exact {faces : ι → Set σ} (bar : σ → σ)
    (hb : ∀ f v, v ∈ faces f → bar v ∉ faces f) (d : ℕ) (hd : 3 ≤ d)
    (n : σ → K) (hn : ∀ v, n v ≠ 0) (p : σ → MvPolynomial σ K)
    (hp : Supported faces d p)
    (ht : ∀ u : σ → K, (∑ i, n i * u i) = 0 →
      ∀ i j, octExterior (fun v ↦ octDirectional u (p v)) i j = 0) :
    Trivial faces p := by
  exact ⟨octEulerPrimitive d p, euler_facePotential hp,
    oct_higher_degree_exact d hd p (supported_homogeneous hp) n hn bar
      (supported_antipode bar hb hp) ht⟩

omit [CharZero K] [Fintype σ] in
/-- An ambient gradient has zero curl, without any support hypotheses. -/
theorem exterior_gradient (M : MvPolynomial σ K) (i j : σ) :
    octExterior (fun v ↦ pderiv v M) i j = 0 := by
  simp [octExterior, pderiv_comm i j]

/-- The full higher-degree induction, with its degree-two base explicitly exposed.
If supported hyperplane-closed quadratics have ambient zero curl, the same holds
in every degree at least two, with the displayed Euler primitive on the same faces. -/
theorem exact_of_quadratic_base {faces : ι → Set σ} (bar : σ → σ)
    (hb : ∀ f v, v ∈ faces f → bar v ∉ faces f)
    (n : σ → K) (hn : ∀ v, n v ≠ 0)
    (hbase : ∀ p : σ → MvPolynomial σ K, Supported faces 2 p → ClosedOn n p →
      ∀ i j, octExterior p i j = 0)
    (d : ℕ) (hd : 2 ≤ d) (p : σ → MvPolynomial σ K)
    (hp : Supported faces d p) (hc : ClosedOn n p) :
    FacePotential faces (octEulerPrimitive d p) ∧
      ∀ i, pderiv i (octEulerPrimitive d p) = p i := by
  have hcurl : ∀ d, 2 ≤ d → ∀ p : σ → MvPolynomial σ K,
      Supported faces d p → ClosedOn n p → ∀ i j, octExterior p i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd p hp hc
      by_cases hd2 : d = 2
      · subst d; exact hbase p hp hc
      have hgrad := oct_higher_degree_exact d (by omega) p (supported_homogeneous hp)
        n hn bar (supported_antipode bar hb hp) (fun u hu ↦
          ih (d-1) (by omega) (by omega) _ (supported_directional u hp)
            (closedOn_directional n u hu hc))
      intro i j
      rw [octExterior, ← hgrad j, ← hgrad i, pderiv_comm i j, sub_self]
  exact ⟨euler_facePotential hp, oct_euler_homotopy d p
    (supported_homogeneous hp) (hcurl d hd p hp hc)⟩

omit [CharZero K] [Fintype σ] in
/-- Face decompositions can be added componentwise. -/
theorem supported_add {faces : ι → Set σ} {d : ℕ}
    {p r : σ → MvPolynomial σ K} (hp : Supported faces d p)
    (hr : Supported faces d r) : Supported faces d (p + r) := by
  obtain ⟨q, he, hq⟩ := hp
  obtain ⟨s, hf, hs⟩ := hr
  refine ⟨q + s, fun v ↦ by simp [he, hf, sum_add_distrib], ?_⟩
  intro f v
  exact ⟨(hq f v).1.add (hs f v).1,
    fun hv ↦ by simp [(hq f v).2.1 hv, (hs f v).2.1 hv],
    fun j hj ↦ by simp [(hq f v).2.2 j hj, (hs f v).2.2 j hj]⟩

omit [CharZero K] [Fintype σ] in
/-- Scalar multiplication preserves a face decomposition. -/
theorem supported_smul (c : K) {faces : ι → Set σ} {d : ℕ}
    {p : σ → MvPolynomial σ K} (hp : Supported faces d p) :
    Supported faces d (c • p) := by
  obtain ⟨q, he, hq⟩ := hp
  refine ⟨c • q, fun v ↦ by simp [he, Finset.smul_sum], ?_⟩
  intro f v
  change (c • q f v).IsHomogeneous d ∧ _
  refine ⟨(by simpa only [MvPolynomial.C_mul'] using (hq f v).1.C_mul c), ?_, ?_⟩
  · intro hv; simp [(hq f v).2.1 hv]
  · intro j hj; simp [(hq f v).2.2 j hj]

omit [CharZero K] [Fintype σ] in
/-- The zero form has a face decomposition, including for an empty face family. -/
theorem supported_zero (faces : ι → Set σ) (d : ℕ) :
    Supported faces d (0 : σ → MvPolynomial σ K) := by
  exact ⟨0, by simp, fun _ _ ↦ ⟨isHomogeneous_zero σ K _, by simp, by simp [OnFace]⟩⟩

omit [CharZero K] [Fintype σ] in
/-- Finite sums preserve support. -/
theorem supported_sum {κ : Type*} (s : Finset κ) {faces : ι → Set σ} {d : ℕ}
    (p : κ → σ → MvPolynomial σ K) (hp : ∀ k ∈ s, Supported faces d (p k)) :
    Supported faces d (∑ k ∈ s, p k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supported_zero faces d
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact supported_add (hp a (mem_insert_self a s))
      (ih (fun k hk ↦ hp k (mem_insert_of_mem hk)))

omit [CharZero K] [Fintype σ] in
/-- Homogeneous degree zero polynomials are their constant coefficients. -/
theorem homogeneous_zero {P : MvPolynomial σ K} (h : P.IsHomogeneous 0) :
    P = C (P.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous σ).mpr h)

omit [CharZero K] [Fintype σ] in
/-- Every derivative of a homogeneous linear polynomial is constant. -/
theorem linear_pderiv {P : MvPolynomial σ K} (h : P.IsHomogeneous 1) (i : σ) :
    pderiv i P = C ((pderiv i P).coeff 0) := homogeneous_zero h.pderiv

omit [CharZero K] in
/-- A linear polynomial consists of its first derivatives times the variables. -/
theorem linear_expansion {P : MvPolynomial σ K} (h : P.IsHomogeneous 1) :
    (∑ i, X i * C ((pderiv i P).coeff 0)) = P := by
  simp only [← linear_pderiv h]
  simpa using h.sum_X_mul_pderiv

omit [CharZero K] [Fintype σ] in
/-- A linear monomial covector supported at one vertex and one other vertex
belongs to the supported space whenever those vertices share an allowed face. -/
theorem supported_single [DecidableEq σ] (faces : ι → Set σ) (f : ι) (v w : σ) (c : K)
    (hv : v ∈ faces f) (hw : w ∈ faces f) :
    Supported faces 1 (fun u ↦ if u = v then X w * C c else 0) := by
  classical
  refine ⟨fun g u ↦ if g = f then (if u = v then X w * C c else 0) else 0,
    fun u ↦ by simp, ?_⟩
  intro g u
  by_cases hg : g = f
  · subst g
    by_cases hu : u = v
    · subst u
      simp only [ite_true]
      refine ⟨(isHomogeneous_X K w).mul (isHomogeneous_C σ c), ?_, ?_⟩
      · exact fun h ↦ (h hv).elim
      · intro j hj
        have hwj : w ≠ j := by rintro rfl; exact hj hw
        simp [hwj]
    · simp only [hu, ite_false, ite_true]
      exact ⟨isHomogeneous_zero σ K _, by simp, by simp [OnFace]⟩
  · simp only [hg, ite_false]
    exact ⟨isHomogeneous_zero σ K _, by simp, by simp [OnFace]⟩

omit [CharZero K] in
/-- For degree one the face support condition is exactly antipode independence,
provided every non-antipodal pair shares an allowed face. This lemma only uses
the covering implication; the converse follows from `supported_antipode`. -/
theorem supported_linear_of_antipode (faces : ι → Set σ) (bar : σ → σ)
    (hcover : ∀ v w, w ≠ bar v → ∃ f, v ∈ faces f ∧ w ∈ faces f)
    (p : σ → MvPolynomial σ K) (hh : ∀ v, (p v).IsHomogeneous 1)
    (hp : ∀ v, pderiv (bar v) (p v) = 0) : Supported faces 1 p := by
  classical
  have he : p = ∑ v, ∑ w, (fun u ↦
      if u = v then X w * C ((pderiv w (p v)).coeff 0) else 0) := by
    funext u
    simp only [Finset.sum_apply]
    rw [sum_eq_single u]
    · simpa using (linear_expansion (hh u)).symm
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  rw [he]
  apply supported_sum
  intro v _
  apply supported_sum
  intro w _
  by_cases hw : w = bar v
  · subst w
    have hz : (fun u ↦ if u = v then
        X (bar v) * C ((pderiv (bar v) (p v)).coeff 0) else 0) =
        (0 : σ → MvPolynomial σ K) := by
      funext u
      simp [hp]
    rw [hz]
    exact supported_zero faces 1
  · obtain ⟨f, hv, hw⟩ := hcover v w hw
    exact supported_single faces f v w _ hv hw

/-- Canonical degree-one representative: one half of `s dγ - γ ds`, where
`s = ∑ t_v` and `γ = ∑ c_v t_v`. Pair constancy is imposed separately. -/
def exceptional (c : σ → K) (v : σ) : MvPolynomial σ K :=
  C (1 / 2 : K) * (octNormal (1 : σ → K) * C (c v) - octNormal c)

omit [CharZero K] in
/-- The coefficients of the canonical representative have degree one. -/
theorem exceptional_homogeneous (c : σ → K) (v : σ) :
    (exceptional c v).IsHomogeneous 1 := by
  have hn (a : σ → K) : (octNormal a).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X K i).C_mul _)
  exact ((hn 1).mul (isHomogeneous_C σ (c v)) |>.sub (hn c)).C_mul _

/-- The canonical representative has constant curl `ds ∧ dγ` in coordinates. -/
theorem exceptional_exterior (c : σ → K) (i j : σ) :
    octExterior (exceptional c) i j = C (c j - c i) := by
  simp only [exceptional, octExterior, map_sub, pderiv_mul, pderiv_C,
    octNormal_pderiv, Pi.one_apply, map_one, mul_zero, zero_mul, one_mul, add_zero, zero_add]
  simp only [← map_mul, ← map_sub]
  congr 1
  ring

/-- Every canonical representative is closed on the uniform-normal hyperplane. -/
theorem exceptional_closedOn (c : σ → K) : ClosedOn 1 (exceptional c) := by
  refine ⟨fun v ↦ C (c v), 0, ?_⟩
  intro i j
  simp [exceptional_exterior]

omit [CharZero K] in
/-- Pair constancy makes the canonical representative independent of antipodes. -/
theorem exceptional_antipode (bar : σ → σ) (c : σ → K)
    (hc : ∀ v, c (bar v) = c v) (v : σ) :
    pderiv (bar v) (exceptional c v) = 0 := by
  simp [exceptional, octNormal_pderiv, hc]

omit [CharZero K] in
/-- In degree one, hyperplane closedness makes the ambient curl a normal wedge
with a constant covector. The coefficients `c` are explicit constant terms of
the polynomial witness for hyperplane closedness. -/
theorem linear_closedOn_curl (p : σ → MvPolynomial σ K)
    (hh : ∀ v, (p v).IsHomogeneous 1) (hc : ClosedOn 1 p) :
    ∃ c : σ → K, ∀ i j, octExterior p i j = C (c j - c i) := by
  obtain ⟨α, β, he⟩ := hc
  refine ⟨fun v ↦ constantCoeff (α v), ?_⟩
  intro i j
  have hconst : octExterior p i j = C ((octExterior p i j).coeff 0) :=
    homogeneous_zero ((hh j).pderiv.sub (hh i).pderiv)
  have h := congrArg constantCoeff (he i j)
  simp [octNormal] at h
  rw [hconst]
  simpa [constantCoeff] using congrArg (C : K → MvPolynomial σ K) h

/-- Degree-one solutions split as a face-supported ambient gradient and the
canonical pair-constant representative, for any face system with the stated
antipodal incidence. This is a classification modulo actual ambient gradients. -/
theorem linear_classification (faces : ι → Set σ) (bar : σ → σ)
    (hb : ∀ f v, v ∈ faces f → bar v ∉ faces f)
    (hcover : ∀ v w, w ≠ bar v → ∃ f, v ∈ faces f ∧ w ∈ faces f)
    (hinv : ∀ v, bar (bar v) = v) (p : σ → MvPolynomial σ K)
    (hp : Supported faces 1 p) (hc : ClosedOn 1 p) :
    ∃ c : σ → K, (∀ v, c (bar v) = c v) ∧
      Supported faces 1 (exceptional c) ∧ Trivial faces (p - exceptional c) := by
  have hh := supported_homogeneous hp
  obtain ⟨c, he⟩ := linear_closedOn_curl p hh hc
  have hpair (v : σ) : c (bar v) = c v := by
    have hz := supported_antipode bar hb hp
    have hz' : pderiv v (p (bar v)) = 0 := by simpa [hinv] using hz (bar v)
    have h := he v (bar v)
    rw [octExterior, hz', hz v, sub_self] at h
    exact sub_eq_zero.mp (C_eq_zero.mp h.symm)
  have hs := supported_linear_of_antipode faces bar hcover (exceptional c)
    (exceptional_homogeneous c) (exceptional_antipode bar c hpair)
  have hres : Supported faces 1 (p - exceptional c) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using supported_add hp (supported_smul (-1) hs)
  refine ⟨c, hpair, hs, octEulerPrimitive 1 (p - exceptional c),
    euler_facePotential hres, ?_⟩
  apply oct_euler_homotopy 1 _ (supported_homogeneous hres)
  intro i j
  simp only [octExterior, Pi.sub_apply, map_sub]
  have h := exceptional_exterior c i j
  unfold octExterior at he h
  rw [← sub_sub_sub_comm, he, h, sub_self]

/-- Supported homogeneous solutions as a vector space. -/
def space (faces : ι → Set σ) (d : ℕ) (n : σ → K) :
    Submodule K (σ → MvPolynomial σ K) where
  carrier := {p | Supported faces d p ∧ ClosedOn n p}
  zero_mem' := ⟨supported_zero faces d, 0, 0, by simp [octExterior]⟩
  add_mem' := by
    rintro p q ⟨hp, α, β, he⟩ ⟨hq, γ, δ, hf⟩
    refine ⟨supported_add hp hq, α + γ, β + δ, ?_⟩
    intro i j
    have h : octExterior (p + q) i j = octExterior p i j + octExterior q i j := by
      simp [octExterior]; ring
    rw [h, he, hf]
    simp only [Pi.add_apply]; ring
  smul_mem' := by
    rintro c p ⟨hp, α, β, he⟩
    refine ⟨supported_smul c hp, c • α, c • β, ?_⟩
    intro i j
    have h : octExterior (c • p) i j = c • octExterior p i j := by
      simp [octExterior, smul_sub]
    rw [h, he]
    simp only [Pi.smul_apply, Algebra.smul_def]
    ring

/-- First-order obstruction coordinates: curls from the first pair representative
to the remaining representatives. -/
def firstMap (faces : ι → Set σ) {r : ℕ} (rep : Fin (r+1) → σ) :
    space (K := K) faces 1 1 →ₗ[K] (Fin r → K) where
  toFun p i := constantCoeff (octExterior p.val (rep 0) (rep i.succ))
  map_add' p q := by
    ext i
    simp only [octExterior, AddMemClass.coe_add, Pi.add_apply, map_add, map_sub]
    ring
  map_smul' c p := by
    ext i
    simp [octExterior, mul_sub]

/-- The regular coordinate change is a linear equivalence of solution spaces. -/
def scalingLinear (faces : ι → Set σ) (d : ℕ) (n : σ → K) (hn : ∀ v, n v ≠ 0) :
    space (K := K) faces d n ≃ₗ[K] space (K := K) faces d 1 where
  toEquiv := scaling faces d n hn
  map_add' p q := by
    apply Subtype.ext
    funext v
    change C ((n v)⁻¹) * diagonal (fun v ↦ (n v)⁻¹) (p.val v + q.val v) =
      C ((n v)⁻¹) * diagonal (fun v ↦ (n v)⁻¹) (p.val v) +
      C ((n v)⁻¹) * diagonal (fun v ↦ (n v)⁻¹) (q.val v)
    rw [map_add, mul_add]
  map_smul' c p := by
    apply Subtype.ext
    funext v
    change C ((n v)⁻¹) * diagonal (fun v ↦ (n v)⁻¹) (c • p.val v) =
      c • (C ((n v)⁻¹) * diagonal (fun v ↦ (n v)⁻¹) (p.val v))
    simp only [← MvPolynomial.C_mul', map_mul, diagonal_C]
    ring

/-- First-order coordinates at an arbitrary regular normal are the uniform
coordinates after the prescribed inverse diagonal pullback. -/
def firstMapAt (faces : ι → Set σ) {r : ℕ} (rep : Fin (r+1) → σ)
    (n : σ → K) (hn : ∀ v, n v ≠ 0) : space (K := K) faces 1 n →ₗ[K] (Fin r → K) :=
  (firstMap faces rep).comp (scalingLinear faces 1 n hn).toLinearMap

/-- The kernel of the first-order obstruction map consists precisely of actual
ambient face gradients. The hypotheses give a complete enumeration of antipodal
pairs by `pair`, with `rep` selecting one end of each pair. -/
theorem firstMap_kernel (faces : ι → Set σ) (bar : σ → σ)
    (hb : ∀ f v, v ∈ faces f → bar v ∉ faces f)
    (hinv : ∀ v, bar (bar v) = v) {r : ℕ}
    (pair : σ → Fin (r+1)) (rep : Fin (r+1) → σ)
    (hcomplete : ∀ v, v = rep (pair v) ∨ v = bar (rep (pair v)))
    (p : space (K := K) faces 1 1) :
    p ∈ LinearMap.ker (firstMap (K := K) faces rep) ↔ Trivial faces p.val := by
  constructor
  · intro hz
    obtain ⟨c, he⟩ := linear_closedOn_curl p.val
      (supported_homogeneous p.property.1) p.property.2
    have hpair (v : σ) : c (bar v) = c v := by
      have h := he v (bar v)
      have hanti := supported_antipode bar hb p.property.1
      have hz : pderiv v (p.val (bar v)) = 0 := by
        simpa [hinv] using hanti (bar v)
      rw [octExterior, hz, hanti v, sub_self] at h
      exact sub_eq_zero.mp (C_eq_zero.mp h.symm)
    have hrep (i : Fin (r+1)) : c (rep i) = c (rep 0) := by
      refine Fin.cases rfl (fun k ↦ ?_) i
      have h := congrFun hz k
      change constantCoeff (octExterior p.val (rep 0) (rep k.succ)) = 0 at h
      rw [he] at h
      exact sub_eq_zero.mp (by simpa using h)
    have hconst (v : σ) : c v = c (rep 0) := by
      rcases hcomplete v with h | h
      · rw [h, hrep]
      · rw [h, hpair, hrep]
    refine ⟨octEulerPrimitive 1 p.val, euler_facePotential p.property.1, ?_⟩
    apply oct_euler_homotopy 1 _ (supported_homogeneous p.property.1)
    intro i j
    simp [he, hconst]
  · rintro ⟨M, _, he⟩
    apply funext
    intro i
    change constantCoeff (octExterior p.val (rep 0) (rep i.succ)) = 0
    rw [show p.val = fun v ↦ pderiv v M by funext v; exact (he v).symm,
      exterior_gradient, map_zero]

/-- Every obstruction vector is realized by the canonical pair-constant form. -/
theorem firstMap_surjective (faces : ι → Set σ) (bar : σ → σ)
    (hcover : ∀ v w, w ≠ bar v → ∃ f, v ∈ faces f ∧ w ∈ faces f) {r : ℕ}
    (pair : σ → Fin (r+1)) (rep : Fin (r+1) → σ)
    (hpair : ∀ v, pair (bar v) = pair v) (hrep : ∀ i, pair (rep i) = i) :
    Function.Surjective (firstMap (K := K) faces rep) := by
  intro x
  let c : σ → K := fun v ↦ Fin.cases 0 x (pair v)
  have hc (v : σ) : c (bar v) = c v := by simp [c, hpair]
  refine ⟨⟨exceptional c, supported_linear_of_antipode faces bar hcover _
    (exceptional_homogeneous c) (exceptional_antipode bar c hc),
    exceptional_closedOn c⟩, ?_⟩
  ext i
  change constantCoeff (octExterior (exceptional c) (rep 0) (rep i.succ)) = x i
  simp [exceptional_exterior, c, hrep]

/-- The quotient by the kernel has dimension one less than the number of
antipodal pairs. `firstMap_kernel` identifies that kernel with face gradients. -/
theorem first_quotient_finrank (faces : ι → Set σ) (bar : σ → σ)
    (hcover : ∀ v w, w ≠ bar v → ∃ f, v ∈ faces f ∧ w ∈ faces f) {r : ℕ}
    (pair : σ → Fin (r+1)) (rep : Fin (r+1) → σ)
    (hpair : ∀ v, pair (bar v) = pair v) (hrep : ∀ i, pair (rep i) = i) :
    Module.finrank K (space (K := K) faces 1 1 ⧸
      LinearMap.ker (firstMap (K := K) faces rep)) = r := by
  let e := (firstMap (K := K) faces rep).quotKerEquivOfSurjective
    (firstMap_surjective faces bar hcover pair rep hpair hrep)
  simpa using e.finrank_eq

/-- The dimension and the identification of the kernel with ambient face
gradients hold at every regular normal, by the linear scaling equivalence. -/
theorem first_quotient_at (faces : ι → Set σ) (bar : σ → σ)
    (hb : ∀ f v, v ∈ faces f → bar v ∉ faces f)
    (hcover : ∀ v w, w ≠ bar v → ∃ f, v ∈ faces f ∧ w ∈ faces f)
    (hinv : ∀ v, bar (bar v) = v) {r : ℕ}
    (pair : σ → Fin (r+1)) (rep : Fin (r+1) → σ)
    (hcomplete : ∀ v, v = rep (pair v) ∨ v = bar (rep (pair v)))
    (hpair : ∀ v, pair (bar v) = pair v) (hrep : ∀ i, pair (rep i) = i)
    (n : σ → K) (hn : ∀ v, n v ≠ 0) :
    Module.finrank K (space (K := K) faces 1 n ⧸
      LinearMap.ker (firstMapAt faces rep n hn)) = r ∧
    ∀ p : space (K := K) faces 1 n,
      p ∈ LinearMap.ker (firstMapAt faces rep n hn) ↔ Trivial faces p.val := by
  have hs : Function.Surjective (firstMapAt faces rep n hn) :=
    (firstMap_surjective faces bar hcover pair rep hpair hrep).comp
      (scalingLinear faces 1 n hn).surjective
  refine ⟨?_, ?_⟩
  · simpa using ((firstMapAt faces rep n hn).quotKerEquivOfSurjective hs).finrank_eq
  · intro p
    change scalingLinear faces 1 n hn p ∈ LinearMap.ker (firstMap (K := K) faces rep) ↔ _
    rw [firstMap_kernel faces bar hb hinv pair rep hcomplete]
    exact scaling_trivial_iff faces 1 n hn p

/-- The six square faces in binary cube labels. -/
def cubeFaces (f : Fin 6) : Set (Fin 8) :=
  {v | cubeBit v.val (f.val / 2) = f.val % 2}

/-- The six triangles obtained by deleting cube vertices 0 and 7. -/
def octFaces (f : Fin 6) : Set (Fin 6) :=
  {v | octBit v.val (f.val / 2) = f.val % 2}

/-- Cube antipodal involution in binary labels. -/
def cubeBar (v : Fin 8) : Fin 8 := ⟨7 - v.val, by omega⟩

/-- Octahedron antipodal involution in local labels 0 through 5. -/
def octBar (v : Fin 6) : Fin 6 := ⟨5 - v.val, by omega⟩

/-- Cube pair labels, chosen by the smaller endpoint. -/
def cubePair (v : Fin 8) : Fin 4 := ⟨min v.val (7-v.val), by omega⟩

/-- Octahedron pair labels, chosen by the smaller endpoint. -/
def octPair (v : Fin 6) : Fin 3 := ⟨min v.val (5-v.val), by omega⟩

/-- One representative of each cube pair. -/
def cubeRep (v : Fin 4) : Fin 8 := ⟨v.val, by omega⟩

/-- One representative of each octahedron pair. -/
def octRep (v : Fin 3) : Fin 6 := ⟨v.val, by omega⟩

private theorem cube_incidence :
    (∀ f v, v ∈ cubeFaces f → cubeBar v ∉ cubeFaces f) ∧
    (∀ v w, w ≠ cubeBar v → ∃ f, v ∈ cubeFaces f ∧ w ∈ cubeFaces f) ∧
    (∀ v, cubeBar (cubeBar v) = v) ∧
    (∀ v, v = cubeRep (cubePair v) ∨ v = cubeBar (cubeRep (cubePair v))) ∧
    (∀ v, cubePair (cubeBar v) = cubePair v) ∧
    (∀ i, cubePair (cubeRep i) = i) := by
  unfold cubeFaces
  decide +kernel

private theorem oct_incidence :
    (∀ f v, v ∈ octFaces f → octBar v ∉ octFaces f) ∧
    (∀ v w, w ≠ octBar v → ∃ f, v ∈ octFaces f ∧ w ∈ octFaces f) ∧
    (∀ v, octBar (octBar v) = v) ∧
    (∀ v, v = octRep (octPair v) ∨ v = octBar (octRep (octPair v))) ∧
    (∀ v, octPair (octBar v) = octPair v) ∧
    (∀ i, octPair (octRep i) = i) := by
  unfold octFaces
  decide +kernel

/-- The degree-one cube quotient by actual face-supported ambient gradients
has dimension exactly three, at uniform normal, over every characteristic-zero field. -/
theorem cube_first_quotient :
    Module.finrank K (space (K := K) cubeFaces 1 1 ⧸
      LinearMap.ker (firstMap (K := K) cubeFaces cubeRep)) = 3 ∧
    ∀ p : space (K := K) cubeFaces 1 1,
      p ∈ LinearMap.ker (firstMap (K := K) cubeFaces cubeRep) ↔ Trivial cubeFaces p.val := by
  exact ⟨first_quotient_finrank cubeFaces cubeBar cube_incidence.2.1
    cubePair cubeRep cube_incidence.2.2.2.2.1 cube_incidence.2.2.2.2.2,
    firstMap_kernel cubeFaces cubeBar cube_incidence.1 cube_incidence.2.2.1
      cubePair cubeRep cube_incidence.2.2.2.1⟩

/-- The degree-one six-triangle quotient by actual ambient face gradients
has dimension exactly two, at uniform normal, over every characteristic-zero field. -/
theorem oct_first_quotient :
    Module.finrank K (space (K := K) octFaces 1 1 ⧸
      LinearMap.ker (firstMap (K := K) octFaces octRep)) = 2 ∧
    ∀ p : space (K := K) octFaces 1 1,
      p ∈ LinearMap.ker (firstMap (K := K) octFaces octRep) ↔ Trivial octFaces p.val := by
  exact ⟨first_quotient_finrank octFaces octBar oct_incidence.2.1
    octPair octRep oct_incidence.2.2.2.2.1 oct_incidence.2.2.2.2.2,
    firstMap_kernel octFaces octBar oct_incidence.1 oct_incidence.2.2.1
      octPair octRep oct_incidence.2.2.2.1⟩

/-- Gradients of the 80 face-supported cube cubic monomials, expressed in
the existing 176-column quadratic coefficient basis. Repeated factors count
with their ordinary differentiation multiplicities. -/
def cubeGradientMat : Matrix (Fin 176) (Fin 80) ℤ := fun r c ↦
  let (v,a,b) := cubeColumns[r.val]?.getD (0,0,0)
  let (x,y,z) := cubeCubicColumns[c.val]?.getD (0,0,0)
  (if v=x ∧ a=y ∧ b=z then 1 else 0) +
    (if v=y ∧ a=x ∧ b=z then 1 else 0) + (if v=z ∧ a=x ∧ b=y then 1 else 0)

private def cubeGradientRows (i : Fin 80) : Fin 176 :=
  ⟨cubeColumns.idxOf (cubeCubicColumns[i.val]?.getD (0,0,0)) % 176,
    Nat.mod_lt _ (by decide)⟩

private theorem cube_gradient_diagonal : ∀ i j,
    cubeGradientMat (cubeGradientRows i) j =
      if i=j then cubeGradientMat (cubeGradientRows i) i else 0 := by decide +kernel

private theorem cube_gradient_nonzero : ∀ i,
    cubeGradientMat (cubeGradientRows i) i ≠ 0 := by decide +kernel

/-- The supported cubic cube gradient matrix has rank 80 over the rationals. -/
theorem cube_gradient_rank : (cubeGradientMat.map (Int.cast : ℤ → ℚ)).rank = 80 := by
  let G := cubeGradientMat.map (Int.cast : ℤ → ℚ)
  have hg : G.submatrix cubeGradientRows id =
      Matrix.diagonal (fun i ↦ (cubeGradientMat (cubeGradientRows i) i : ℚ)) := by
    ext i j
    simp only [G, Matrix.submatrix_apply, id_eq, Matrix.map_apply, Matrix.diagonal_apply]
    rw [cube_gradient_diagonal i j]
    split_ifs <;> simp_all
  have hd : (G.submatrix cubeGradientRows id).det ≠ 0 := by
    rw [hg, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast cube_gradient_nonzero i
  apply le_antisymm (Matrix.rank_le_width G)
  have h := Matrix.rank_submatrix_le G cubeGradientRows id
  rw [Matrix.rank_of_det_ne_zero hd] at h
  exact h

private def cubeGradientIndex (k : Fin 3) (c : Fin 80) : Fin 176 :=
  let (x,y,z) := cubeCubicColumns[c.val]?.getD (0,0,0)
  ⟨cubeColumns.idxOf (![ (x,y,z), (y,x,z), (z,x,y) ] k) % 176,
    Nat.mod_lt _ (by decide)⟩

private theorem cube_gradient_sparse : ∀ (r : Fin 176) (c : Fin 80), cubeGradientMat r c =
    (if r = cubeGradientIndex 0 c then 1 else 0) +
    (if r = cubeGradientIndex 1 c then 1 else 0) +
    (if r = cubeGradientIndex 2 c then 1 else 0) := by
  unfold cubeGradientMat cubeGradientIndex
  decide +kernel

private theorem cube_gradient_three : ∀ i c,
    cubeSymbolMat i (cubeGradientIndex 0 c) + cubeSymbolMat i (cubeGradientIndex 1 c) +
      cubeSymbolMat i (cubeGradientIndex 2 c) = 0 := by decide +kernel

private theorem cube_gradient_closed : cubeSymbolMat * cubeGradientMat = 0 := by
  classical
  ext i c
  simp only [Matrix.mul_apply, cube_gradient_sparse, mul_add, mul_ite,
    mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
    Matrix.zero_apply]
  exact cube_gradient_three i c

/-- The certified rational quadratic cube matrix kernel is exactly the range
of the supported cubic gradient matrix, strengthening equality of dimensions.
This statement concerns the coefficient matrices; identifying arbitrary supported
polynomial forms with their columns is a separate obligation. -/
theorem cube_kernel_eq_gradient : LinearMap.ker cubeSymbolRat.mulVecLin =
    LinearMap.range (cubeGradientMat.map (Int.cast : ℤ → ℚ)).mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    obtain ⟨w, rfl⟩ := hv
    change (cubeSymbolRat.mulVecLin.comp (cubeGradientMat.map Int.cast).mulVecLin) w = 0
    rw [← Matrix.mulVecLin_mul]
    have h : cubeSymbolRat * cubeGradientMat.map (Int.cast : ℤ → ℚ) = 0 := by
      rw [cubeSymbolRat, ← Matrix.map_mul_intCast, cube_gradient_closed]
      simp
    rw [h, Matrix.mulVecLin_zero]
    rfl
  · change (cubeGradientMat.map (Int.cast : ℤ → ℚ)).rank = _
    rw [cube_gradient_rank, cubeSymbolMat_nullity]

/-- Cube symbol components proved here: regular scaling preserves actual face
gradients; the rational quadratic coefficient kernel is the cubic gradient range;
the degree-one quotient has dimension three at every regular normal; and a
polynomial quadratic base implies exact Euler homotopy in every higher degree.
The polynomial-to-matrix identification and its extension to arbitrary fields
are not asserted by the rational matrix clause: they remain the explicit `hbase`
antecedent of the final clause. This is a reduction, not the full universal lemma. -/
theorem cube_symbol_reduction (n : Fin 8 → K) (hn : ∀ v, n v ≠ 0) :
    (∀ d, ∀ p : Solution cubeFaces d n,
      Trivial cubeFaces (scaling cubeFaces d n hn p).val ↔ Trivial cubeFaces p.val) ∧
    (cubeSymbolRat.rank = 96 ∧ LinearMap.ker cubeSymbolRat.mulVecLin =
      LinearMap.range (cubeGradientMat.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧
    (Module.finrank K (space (K := K) cubeFaces 1 n ⧸
      LinearMap.ker (firstMapAt cubeFaces cubeRep n hn)) = 3 ∧
      ∀ p : space (K := K) cubeFaces 1 n,
        p ∈ LinearMap.ker (firstMapAt cubeFaces cubeRep n hn) ↔ Trivial cubeFaces p.val) ∧
    ((∀ p : Fin 8 → MvPolynomial (Fin 8) K,
      Supported cubeFaces 2 p → ClosedOn n p → ∀ i j, octExterior p i j = 0) →
      ∀ d, 2 ≤ d → ∀ p : Fin 8 → MvPolynomial (Fin 8) K,
        Supported cubeFaces d p → ClosedOn n p →
        FacePotential cubeFaces (octEulerPrimitive d p) ∧
          ∀ i, pderiv i (octEulerPrimitive d p) = p i) := by
  refine ⟨fun d p ↦ scaling_trivial_iff cubeFaces d n hn p,
    ⟨cubeSymbolMat_rank, cube_kernel_eq_gradient⟩, ?_, ?_⟩
  · exact first_quotient_at cubeFaces cubeBar cube_incidence.1 cube_incidence.2.1
      cube_incidence.2.2.1 cubePair cubeRep cube_incidence.2.2.2.1
      cube_incidence.2.2.2.2.1 cube_incidence.2.2.2.2.2 n hn
  · exact fun hbase ↦ exact_of_quadratic_base cubeBar cube_incidence.1 n hn hbase

/-- Six-triangle octahedron symbol components, with the same exact verification
boundary as `cube_symbol_reduction`: regular scaling, rational quadratic kernel
equals cubic gradients, degree-one quotient dimension two at every regular normal,
and the higher-degree Euler induction conditional on a polynomial quadratic base.
The rational matrix certificate alone is not claimed to discharge that base. -/
theorem oct_symbol_reduction (n : Fin 6 → K) (hn : ∀ v, n v ≠ 0) :
    (∀ d, ∀ p : Solution octFaces d n,
      Trivial octFaces (scaling octFaces d n hn p).val ↔ Trivial octFaces p.val) ∧
    (octSymbolRat.rank = 36 ∧ LinearMap.ker octSymbolRat.mulVecLin =
      LinearMap.range (octTrivialMat.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧
    (Module.finrank K (space (K := K) octFaces 1 n ⧸
      LinearMap.ker (firstMapAt octFaces octRep n hn)) = 2 ∧
      ∀ p : space (K := K) octFaces 1 n,
        p ∈ LinearMap.ker (firstMapAt octFaces octRep n hn) ↔ Trivial octFaces p.val) ∧
    ((∀ p : Fin 6 → MvPolynomial (Fin 6) K,
      Supported octFaces 2 p → ClosedOn n p → ∀ i j, octExterior p i j = 0) →
      ∀ d, 2 ≤ d → ∀ p : Fin 6 → MvPolynomial (Fin 6) K,
        Supported octFaces d p → ClosedOn n p →
        FacePotential octFaces (octEulerPrimitive d p) ∧
          ∀ i, pderiv i (octEulerPrimitive d p) = p i) := by
  refine ⟨fun d p ↦ scaling_trivial_iff octFaces d n hn p,
    ⟨octSymbolMat_rank, oct_kernel_eq_trivial⟩, ?_, ?_⟩
  · exact first_quotient_at octFaces octBar oct_incidence.1 oct_incidence.2.1
      oct_incidence.2.2.1 octPair octRep oct_incidence.2.2.2.1
      oct_incidence.2.2.2.2.1 oct_incidence.2.2.2.2.2 n hn
  · exact fun hbase ↦ exact_of_quadratic_base octBar oct_incidence.1 n hn hbase

end UniversalSymbol
end IntegrableSystems.Variational.VBKP
