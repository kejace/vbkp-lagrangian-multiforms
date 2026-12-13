module

public import IntegrableSystems.Variational.VBKP.ConjH.WebSymbols
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Ordinary apolar evaluation for the J tests

The directions are lists, so repeated directions and repeated coordinate
indices are retained. The operator uses ordinary partials. Its monomial
weight is the product of the multiplicity factorials, rather than the
factorial of total degree. Everything is generic in the number of star
coordinates until the final specialization to the actual eight-face symbol.

The final annihilation theorem uses actual `WebSymbols.linearPart` and the
actual signed symbol `WebSymbols.s`. Its sole geometric input is that each
face has a direction in the list killing its seven linear forms. It does
not validate any concrete matching or any numerical matrix entry.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.JApolarity

open MvPolynomial Finset

variable {K : Type*} [Field K] {r : ℕ}

/-- Ordinary differentiation along a constant vector. -/
def directional (v : Fin r → K) :
    MvPolynomial (Fin r) K →ₗ[K] MvPolynomial (Fin r) K :=
  ∑ i, v i • (pderiv i).toLinearMap

/-- The coordinate formula for the directional operator. -/
theorem directional_apply (v : Fin r → K) (p : MvPolynomial (Fin r) K) :
    directional v p = ∑ i, C (v i) * pderiv i p := by
  simp [directional, C_mul']

/-- The ordinary product rule. -/
theorem directional_mul (v : Fin r → K) (p q : MvPolynomial (Fin r) K) :
    directional v (p * q) = directional v p * q + p * directional v q := by
  simp only [directional_apply, pderiv_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
  congr 1 <;> exact sum_congr rfl (fun i _ => by ring)

/-- Constants have zero directional derivative. -/
@[simp] theorem directional_C (v : Fin r → K) (a : K) :
    directional v (C a) = 0 := by simp [directional_apply]

/-- Directional derivatives commute with coordinate partials. -/
theorem directional_pderiv (v : Fin r → K) (i : Fin r)
    (p : MvPolynomial (Fin r) K) :
    directional v (pderiv i p) = pderiv i (directional v p) := by
  simp only [directional_apply, map_sum, pderiv_C_mul]
  exact sum_congr rfl fun j _ => congrArg (C (v j) * ·) (pderiv_comm j i p)

/-- Constant-coefficient directions commute, including repeated directions. -/
theorem directional_comm (v w : Fin r → K) (p : MvPolynomial (Fin r) K) :
    directional v (directional w p) = directional w (directional v p) := by
  simp only [directional, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change w j • v i • pderiv i (pderiv j p) = v i • w j • pderiv j (pderiv i p)
  rw [pderiv_comm i j p, smul_comm]

/-- Iterated ordinary differentiation; the head direction is applied last. -/
def iterated : List (Fin r → K) →
    MvPolynomial (Fin r) K →ₗ[K] MvPolynomial (Fin r) K
  | [] => LinearMap.id
  | v :: vs => (directional v).comp (iterated vs)

@[simp] theorem iterated_nil (p : MvPolynomial (Fin r) K) : iterated [] p = p := rfl

@[simp] theorem iterated_cons (v : Fin r → K) (vs : List (Fin r → K))
    (p : MvPolynomial (Fin r) K) :
    iterated (v :: vs) p = directional v (iterated vs p) := rfl

/-- A direction can be moved through the whole iterated operator. -/
theorem iterated_directional (vs : List (Fin r → K)) (v : Fin r → K)
    (p : MvPolynomial (Fin r) K) :
    iterated vs (directional v p) = directional v (iterated vs p) := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    simp only [iterated_cons, ih, directional_comm w v]

/-- If a listed direction kills a polynomial, the complete operator kills it. -/
theorem iterated_eq_zero_of_mem (vs : List (Fin r → K)) (v : Fin r → K)
    (hv : v ∈ vs) (p : MvPolynomial (Fin r) K) (hp : directional v p = 0) :
    iterated vs p = 0 := by
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst w
      rw [iterated_cons, ← iterated_directional, hp, map_zero]
    · rw [iterated_cons, ih h, map_zero]

/-- The scalar apolar functional is evaluation at zero after differentiation. -/
def apolar (vs : List (Fin r → K)) : MvPolynomial (Fin r) K →ₗ[K] K :=
  (lcoeff K 0).comp (iterated vs)

/-- This fixes the constant-coefficient normalization of the functional. -/
theorem apolar_apply (vs : List (Fin r → K)) (p : MvPolynomial (Fin r) K) :
    apolar vs p = (iterated vs p).coeff 0 := rfl

/-- The ordinary factorial weight of a multi-index. -/
def factorialWeight (α : Fin r →₀ ℕ) : K := ∏ i, (Nat.factorial (α i) : K)

/-- Adding one occurrence multiplies the weight by the new multiplicity. -/
theorem factorialWeight_add_single (α : Fin r →₀ ℕ) (i : Fin r) :
    factorialWeight (K := K) (α + Finsupp.single i 1) =
      factorialWeight (K := K) α * (α i + 1) := by
  classical
  unfold factorialWeight
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, (Nat.factorial ((α + Finsupp.single i 1 : Fin r →₀ ℕ) j) : K)) =
      ∏ j ∈ univ.erase i, (Nat.factorial (α j) : K) := by
    apply prod_congr rfl
    intro j hj
    simp [Finsupp.single_eq_of_ne (ne_of_mem_erase hj)]
  rw [he]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- The coefficient pairing with ordinary factorial weights. -/
def pairing (q p : MvPolynomial (Fin r) K) : K :=
  q.coeff.sum fun α a => factorialWeight α * a * p.coeff α

/-- Pairing is additive in its first argument. -/
theorem pairing_add_left (q q' p : MvPolynomial (Fin r) K) :
    pairing (q + q') p = pairing q p + pairing q' p := by
  classical
  unfold pairing
  exact Finsupp.sum_add_index' (by intros; simp) (by intros; ring)

/-- Pairing is additive in its second argument. -/
theorem pairing_add_right (q p p' : MvPolynomial (Fin r) K) :
    pairing q (p + p') = pairing q p + pairing q p' := by
  simp [pairing, mul_add, Finsupp.sum_add]

/-- Pairing a monomial on the left reads one coefficient. -/
@[simp] theorem pairing_monomial_left (α : Fin r →₀ ℕ) (a : K)
    (p : MvPolynomial (Fin r) K) :
    pairing (monomial α a) p = factorialWeight α * a * p.coeff α := by
  simp [pairing]

/-- Pairing a monomial on the right gives the same ordinary weight. -/
theorem pairing_monomial_right (q : MvPolynomial (Fin r) K)
    (α : Fin r →₀ ℕ) (a : K) :
    pairing q (monomial α a) = factorialWeight α * a * q.coeff α := by
  classical
  unfold pairing Finsupp.sum
  simp only [coeff_monomial]
  by_cases h : α ∈ q.support
  · rw [sum_eq_single α]
    · simp; ring
    · intro β _ hβ
      simp [Ne.symm hβ]
    · exact fun hn => (hn h).elim
  · have hz : q.coeff α = 0 := notMem_support_iff.mp h
    rw [hz, mul_zero]
    apply sum_eq_zero
    intro β hβ
    have hn : α ≠ β := fun he => h (he ▸ hβ)
    simp [hn]

/-- Multiplying the differential symbol by a variable transposes to a partial. -/
theorem pairing_X_mul (i : Fin r) (q p : MvPolynomial (Fin r) K) :
    pairing (X i * q) p = pairing q (pderiv i p) := by
  induction q using MvPolynomial.induction_on' with
  | add q q' h h' => simp only [mul_add, pairing_add_left, h, h']
  | monomial α a =>
    rw [X, monomial_mul_monomial, one_mul, add_comm,
      pairing_monomial_left, pairing_monomial_left, coeff_pderiv,
      factorialWeight_add_single]
    ring

/-- Multiplying the symbol by a scalar transposes to scaling the result. -/
theorem pairing_C_mul (a : K) (q p : MvPolynomial (Fin r) K) :
    pairing (C a * q) p = a * pairing q p := by
  induction q using MvPolynomial.induction_on' with
  | add q q' h h' => simp only [mul_add, pairing_add_left, h, h']
  | monomial α b =>
    rw [C_apply, monomial_mul_monomial, zero_add, pairing_monomial_left,
      pairing_monomial_left]
    ring

/-- The polynomial encoding a single direction. -/
def linearForm (v : Fin r → K) : MvPolynomial (Fin r) K := ∑ i, C (v i) * X i

/-- The product of direction symbols, retaining every occurrence in the list. -/
def directionProduct (vs : List (Fin r → K)) : MvPolynomial (Fin r) K :=
  (vs.map linearForm).prod

/-- A direction symbol is homogeneous of degree one, even for the zero vector. -/
theorem linearForm_homogeneous (v : Fin r → K) : (linearForm v).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X (v i) i)

/-- The degree of the product counts list occurrences, including repeats. -/
theorem directionProduct_homogeneous (vs : List (Fin r → K)) :
    (directionProduct vs).IsHomogeneous vs.length := by
  induction vs with
  | nil => simpa [directionProduct] using (isHomogeneous_C (Fin r) (1 : K))
  | cons v vs ih =>
    simpa [directionProduct, Nat.add_comm] using (linearForm_homogeneous v).mul ih

/-- A direction symbol is adjoint to the ordinary directional derivative. -/
theorem pairing_linearForm_mul (v : Fin r → K) (q p : MvPolynomial (Fin r) K) :
    pairing (linearForm v * q) p = pairing q (directional v p) := by
  classical
  have hl (s : Finset (Fin r)) :
      pairing ((∑ i ∈ s, C (v i) * X i) * q) p =
        ∑ i ∈ s, v i * pairing q (pderiv i p) := by
    induction s using Finset.induction_on with
    | empty => simp [pairing]
    | @insert i s hi ih =>
      simp only [sum_insert hi, add_mul, pairing_add_left, ih]
      rw [mul_assoc, pairing_C_mul, pairing_X_mul]
  rw [linearForm, hl, directional_apply]
  unfold pairing
  simp only [coeff_sum, coeff_C_mul, mul_sum]
  unfold Finsupp.sum
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro α _
  ring

/-- The empty differential symbol evaluates the constant coefficient. -/
theorem pairing_one (p : MvPolynomial (Fin r) K) : pairing 1 p = p.coeff 0 := by
  rw [← C_1, C_apply, pairing_monomial_left]
  simp [factorialWeight]

/-- The polynomial symbol and the iterated ordinary operator have the same pairing. -/
theorem apolar_eq_pairing (vs : List (Fin r → K)) (p : MvPolynomial (Fin r) K) :
    apolar vs p = pairing (directionProduct vs) p := by
  induction vs generalizing p with
  | nil => simpa [directionProduct, apolar_apply] using (pairing_one p).symm
  | cons v vs ih =>
    change (iterated (v :: vs) p).coeff 0 = _
    rw [iterated_cons, ← iterated_directional]
    change apolar vs (directional v p) = _
    rw [ih]
    simp only [directionProduct, List.map_cons, List.prod_cons]
    exact (pairing_linearForm_mul v _ p).symm

/-- The monomial formula includes multiplicity factorials and arbitrary repeats. -/
theorem apolar_monomial (vs : List (Fin r → K)) (α : Fin r →₀ ℕ) (a : K) :
    apolar vs (monomial α a) =
      factorialWeight α * a * (directionProduct vs).coeff α := by
  rw [apolar_eq_pairing, pairing_monomial_right]

/-- The unit-monomial formula written without the symbol or weight abbreviations. -/
theorem apolar_monomial_one (vs : List (Fin r → K)) (α : Fin r →₀ ℕ) :
    apolar vs (monomial α 1) = (∏ i, (Nat.factorial (α i) : K)) *
      ((vs.map (fun (v : Fin r → K) => ∑ i, C (v i) * X i)).prod).coeff α := by
  rw [apolar_monomial, mul_one]
  rfl

/-- As a linear map, the test is a fixed finite sum of coefficient functionals. -/
theorem apolar_eq_sum_lcoeff (vs : List (Fin r → K)) :
    apolar vs = ∑ α ∈ (directionProduct vs).support,
      (factorialWeight α * (directionProduct vs).coeff α) • lcoeff K α := by
  apply LinearMap.ext
  intro p
  rw [apolar_eq_pairing]
  simp [pairing, MvPolynomial.sum_def, smul_eq_mul]

/-- Any polynomial is tested by the sum of its monomial coefficient functionals. -/
theorem apolar_eq_sum (vs : List (Fin r → K)) (p : MvPolynomial (Fin r) K) :
    apolar vs p = ∑ α ∈ p.support,
      factorialWeight α * p.coeff α * (directionProduct vs).coeff α := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact sum_congr rfl fun α _ => apolar_monomial vs α _

/-- A list test reads exactly the homogeneous component of its own order. -/
theorem apolar_homogeneousComponent (vs : List (Fin r → K))
    (p : MvPolynomial (Fin r) K) :
    apolar vs (homogeneousComponent vs.length p) = apolar vs p := by
  classical
  rw [apolar_eq_pairing, apolar_eq_pairing]
  simp only [pairing, MvPolynomial.sum_def]
  apply sum_congr rfl
  intro α hα
  have he : α.degree = vs.length := by
    by_contra hn
    exact (mem_support_iff.mp hα) ((directionProduct_homogeneous vs).coeff_eq_zero hn)
  simp only [coeff_homogeneousComponent, he, ite_true]

/-- In particular, a five-direction star test reads precisely the fifth jet. -/
theorem apolar_fifthComponent (vs : List (Fin 11 → K)) (hlen : vs.length = 5)
    (p : MvPolynomial (Fin 11) K) :
    apolar vs (homogeneousComponent 5 p) = apolar vs p := by
  simpa only [hlen] using apolar_homogeneousComponent vs p

/-- Killing the substituted generators kills every polynomial in them. -/
theorem directional_aeval_zero {σ : Type*} (v : Fin r → K)
    (L : σ → MvPolynomial (Fin r) K) (hL : ∀ i, directional v (L i) = 0)
    (p : MvPolynomial σ K) : directional v (aeval L p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p i hp => simp only [map_mul, aeval_X, directional_mul, hp, hL, zero_mul,
      mul_zero, add_zero]

/-- A listed killing direction makes the apolar functional vanish after substitution. -/
theorem apolar_aeval_zero {σ : Type*} (vs : List (Fin r → K))
    (L : σ → MvPolynomial (Fin r) K)
    (hL : ∃ v ∈ vs, ∀ i, directional v (L i) = 0) (p : MvPolynomial σ K) :
    apolar vs (aeval L p) = 0 := by
  obtain ⟨v, hv, h⟩ := hL
  rw [apolar_apply, iterated_eq_zero_of_mem vs v hv _ (directional_aeval_zero v L h p)]
  simp

/-- Every face has a killing factor, so the actual closure symbol is annihilated.
This holds for arbitrary face polynomials, hence in particular in degree five. -/
theorem apolar_s_zero (vs : List (Fin 11 → K))
    (hcover : ∀ f : Fin 8, ∃ v ∈ vs,
      ∀ i : Fin 7, directional v (WebSymbols.linearPart f i) = 0)
    (h : WebSymbols.FacePolynomials K) : apolar vs (WebSymbols.s h) = 0 := by
  rw [WebSymbols.s_apply, map_sum]
  apply sum_eq_zero
  intro f _
  rw [map_smul, apolar_aeval_zero vs _ (hcover f), smul_zero]

end IntegrableSystems.Variational.VBKP.ConjH.JApolarity
