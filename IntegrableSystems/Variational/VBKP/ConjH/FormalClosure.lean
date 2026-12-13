module

public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.Tactic

/-!
# Coefficientwise assembly of formal Conjecture H primitives

This module proves the filtered-limit step in design §6. Its input is an actual
linear differential, its order preservation, a linear closure operator killing
that differential, a lift through degree four, and actual order-raising lifts
in every degree at least five. The compatible approximations are constructed
here, rather than assumed. No topology or separate continuity hypothesis is
used: the limit is a function of monomial coefficients, and order preservation
alone identifies its differential.

All results use ordinary `MvPowerSeries` and total monomial degree. The
coefficient formulation of order is equivalent to Mathlib's `order` inequality.
The constants projection and normalization are linear. The assembly theorem
applies to normalized closed face forms; a second theorem restores their exact
original constants. The finite lifting inputs are explicit obligations, not
conclusions about the particular BKP differential or its certificates.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.FormalClosure

noncomputable section

open MvPowerSeries

variable {K : Type*} [Field K]

/-- A componentwise family of formal series. -/
abbrev Cochains (ι σ : Type*) (K : Type*) := ι → MvPowerSeries σ K

/-- Every coefficient of total degree strictly below `n` vanishes. -/
def OrderAtLeast {ι σ : Type*} (n : ℕ) (p : Cochains ι σ K) : Prop :=
  ∀ i e, Finsupp.degree e < n → coeff e (p i) = 0

variable {ι σ : Type*}

/-- The coefficient filtration is exactly the componentwise order filtration. -/
theorem orderAtLeast_iff (n : ℕ) (p : Cochains ι σ K) :
    OrderAtLeast n p ↔ ∀ i, (n : ℕ∞) ≤ (p i).order := by
  constructor
  · intro h i
    exact nat_le_order (h i)
  · intro h i e he
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) (h i))

/-- Order zero imposes no condition. -/
theorem orderAtLeast_zero (p : Cochains ι σ K) : OrderAtLeast 0 p := by
  intro i e he
  omega

/-- The zero family has every order. -/
theorem orderAtLeast_zero_cochain (n : ℕ) :
    OrderAtLeast n (0 : Cochains ι σ K) := by
  intro i e _
  simp

/-- A stronger order bound implies every weaker bound. -/
theorem OrderAtLeast.mono {n m : ℕ} {p : Cochains ι σ K}
    (h : OrderAtLeast n p) (hm : m ≤ n) : OrderAtLeast m p := by
  intro i e he
  exact h i e (lt_of_lt_of_le he hm)

/-- Addition preserves any common order bound. -/
theorem OrderAtLeast.add {n : ℕ} {p q : Cochains ι σ K}
    (hp : OrderAtLeast n p) (hq : OrderAtLeast n q) : OrderAtLeast n (p + q) := by
  intro i e he
  simp only [Pi.add_apply, map_add, hp i e he, hq i e he, add_zero]

/-- Subtraction preserves any common order bound. -/
theorem OrderAtLeast.sub {n : ℕ} {p q : Cochains ι σ K}
    (hp : OrderAtLeast n p) (hq : OrderAtLeast n q) : OrderAtLeast n (p - q) := by
  intro i e he
  simp only [Pi.sub_apply, map_sub, hp i e he, hq i e he, sub_self]

/-- Scalar multiplication preserves order. -/
theorem OrderAtLeast.smul {n : ℕ} {p : Cochains ι σ K}
    (hp : OrderAtLeast n p) (a : K) : OrderAtLeast n (a • p) := by
  intro i e he
  simp only [Pi.smul_apply, map_smul, hp i e he, smul_zero]

/-- Order one is precisely vanishing of all componentwise constant terms. -/
theorem orderAtLeast_one_iff (p : Cochains ι σ K) :
    OrderAtLeast 1 p ↔ ∀ i, constantCoeff (p i) = 0 := by
  rw [orderAtLeast_iff]
  simp only [Nat.cast_one, one_le_order_iff_constCoeff_eq_zero]

/-- Difference order identifies coefficients below the cutoff. -/
theorem coeff_eq_of_orderAtLeast_sub {n : ℕ} {p q : Cochains ι σ K}
    (h : OrderAtLeast n (p - q)) (i : ι) (e : σ →₀ ℕ)
    (he : Finsupp.degree e < n) : coeff e (p i) = coeff e (q i) := by
  have hz := h i e he
  simpa only [Pi.sub_apply, map_sub, sub_eq_zero] using hz

/-- An increasing sequence of orders determines a family uniquely. -/
theorem eq_zero_of_orderAtLeast_all {p : Cochains ι σ K}
    (h : ∀ n, OrderAtLeast n p) : p = 0 := by
  funext i
  apply MvPowerSeries.ext
  intro e
  simpa using h (Finsupp.degree e + 1) i e (by omega)

/-- Each coefficient of the limit is read from a sufficiently late approximation. -/
def coefficientLimit (p : ℕ → Cochains ι σ K) : Cochains ι σ K :=
  fun i e => coeff e (p (Finsupp.degree e + 1) i)

/-- The definition of the limit has no infinite sum or convergence side condition. -/
theorem coeff_coefficientLimit (p : ℕ → Cochains ι σ K)
    (i : ι) (e : σ →₀ ℕ) :
    coeff e (coefficientLimit p i) = coeff e (p (Finsupp.degree e + 1) i) := rfl

/-- Order-raising increments force every low coefficient to stabilize. -/
theorem stabilized_coeff (p : ℕ → Cochains ι σ K) (b : ℕ)
    (hstep : ∀ n, OrderAtLeast (n + b) (p (n + 1) - p n))
    {n m : ℕ} (hnm : n ≤ m) (i : ι) (e : σ →₀ ℕ)
    (he : Finsupp.degree e < n + b) : coeff e (p m i) = coeff e (p n i) := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    exact (coeff_eq_of_orderAtLeast_sub (hstep m) i e (by omega)).trans ih

/-- The coefficient limit agrees with the `n`th approximation below `n+b`. -/
theorem coefficientLimit_sub_order (p : ℕ → Cochains ι σ K) (b : ℕ)
    (hstep : ∀ n, OrderAtLeast (n + b) (p (n + 1) - p n)) (n : ℕ) :
    OrderAtLeast (n + b) (coefficientLimit p - p n) := by
  intro i e he
  simp only [Pi.sub_apply, map_sub, sub_eq_zero, coeff_coefficientLimit]
  rcases le_total n (Finsupp.degree e + 1) with h | h
  · exact stabilized_coeff p b hstep h i e he
  · exact (stabilized_coeff p b hstep h i e (by omega)).symm

/-- A constant normalization possessed by all approximations passes to the limit. -/
theorem coefficientLimit_normalized (p : ℕ → Cochains ι σ K)
    (hp : ∀ n, OrderAtLeast 1 (p n)) : OrderAtLeast 1 (coefficientLimit p) := by
  intro i e he
  exact hp (Finsupp.degree e + 1) i e he

/-- The actual 24 square potentials in four formal variables. -/
abbrev SquarePotentials (K : Type*) := Cochains (Fin 24) (Fin 4) K

/-- The actual eight face forms in seven formal variables. -/
abbrev FaceForms (K : Type*) := Cochains (Fin 8) (Fin 7) K

/-- Order preservation for the square-to-face differential. -/
def PreservesOrder
    (D : SquarePotentials K →ₗ[K] FaceForms K) : Prop :=
  ∀ n p, OrderAtLeast n p → OrderAtLeast n (D p)

/-- An actual lift removes degrees zero through four of a normalized closed form.
The primitive is normalized as well; it need not be homogeneous. -/
def BaseLifting {W : Type*} [AddCommGroup W] [Module K W]
    (D : SquarePotentials K →ₗ[K] FaceForms K) (C : FaceForms K →ₗ[K] W) : Prop :=
  ∀ r, C r = 0 → OrderAtLeast 1 r →
    ∃ p, OrderAtLeast 1 p ∧ OrderAtLeast 5 (r - D p)

/-- A lift of order at least `d` raises a closed residual from order `d` to `d+1`.
This is a statement about the actual differential, not just its leading symbol. -/
def DegreeLifting {W : Type*} [AddCommGroup W] [Module K W]
    (D : SquarePotentials K →ₗ[K] FaceForms K) (C : FaceForms K →ₗ[K] W) : Prop :=
  ∀ d, 5 ≤ d → ∀ r, C r = 0 → OrderAtLeast d r →
    ∃ p, OrderAtLeast d p ∧ OrderAtLeast (d + 1) (r - D p)

section Assembly

variable {W : Type*} [AddCommGroup W] [Module K W]
variable (D : SquarePotentials K →ₗ[K] FaceForms K)
variable (C : FaceForms K →ₗ[K] W)

/-- A finite-stage primitive together with the invariant proved by the recursion. -/
structure Approximation (r : FaceForms K) (n : ℕ) where
  primitive : SquarePotentials K
  normalized : OrderAtLeast 1 primitive
  residual_order : OrderAtLeast (n + 5) (r - D primitive)

/-- The first approximation is obtained from the actual four-jet lift. -/
def initialApproximation (hbase : BaseLifting D C) (r : FaceForms K)
    (hclosed : C r = 0) (hnorm : OrderAtLeast 1 r) : Approximation D r 0 :=
  let p := Classical.choose (hbase r hclosed hnorm)
  ⟨p, (Classical.choose_spec (hbase r hclosed hnorm)).1,
    (Classical.choose_spec (hbase r hclosed hnorm)).2⟩

/-- Closedness of every residual follows from the complex identity. -/
theorem residual_closed (hcomplex : ∀ p, C (D p) = 0)
    {r : FaceForms K} (hclosed : C r = 0) (p : SquarePotentials K) :
    C (r - D p) = 0 := by
  rw [map_sub, hclosed, hcomplex, sub_self]

/-- One genuine correction extends an approximation by one degree. -/
theorem exists_nextApproximation (hcomplex : ∀ p, C (D p) = 0)
    (hdegree : DegreeLifting D C) {r : FaceForms K} (hclosed : C r = 0)
    {n : ℕ} (a : Approximation D r n) :
    ∃ a' : Approximation D r (n + 1),
      OrderAtLeast (n + 5) (a'.primitive - a.primitive) := by
  obtain ⟨q, hq, hres⟩ := hdegree (n + 5) (by omega) (r - D a.primitive)
    (residual_closed D C hcomplex hclosed a.primitive) a.residual_order
  have hn : OrderAtLeast 1 (a.primitive + q) :=
    a.normalized.add (hq.mono (by omega))
  have hr : OrderAtLeast (n + 1 + 5) (r - D (a.primitive + q)) := by
    simpa only [map_add, sub_add_eq_sub_sub, Nat.add_assoc, Nat.add_comm 1 5] using hres
  refine ⟨⟨a.primitive + q, hn, hr⟩, ?_⟩
  simpa only [add_sub_cancel_left] using hq

/-- Recursively choose actual order-raising steps from a supplied initial lift.
Only one approximation is supplied; all later compatible stages are constructed. -/
def approximationSequence (hcomplex : ∀ p, C (D p) = 0)
    (hdegree : DegreeLifting D C) {r : FaceForms K} (hclosed : C r = 0)
    (a₀ : Approximation D r 0) : (n : ℕ) → Approximation D r n
  | 0 => a₀
  | n + 1 => Classical.choose (exists_nextApproximation D C hcomplex hdegree hclosed
      (approximationSequence hcomplex hdegree hclosed a₀ n))

/-- The recursive sequence has order-raising increments by construction. -/
theorem approximationSequence_step (hcomplex : ∀ p, C (D p) = 0)
    (hdegree : DegreeLifting D C) {r : FaceForms K} (hclosed : C r = 0)
    (a₀ : Approximation D r 0) (n : ℕ) :
    OrderAtLeast (n + 5)
      ((approximationSequence D C hcomplex hdegree hclosed a₀ (n + 1)).primitive -
       (approximationSequence D C hcomplex hdegree hclosed a₀ n).primitive) :=
  Classical.choose_spec (exists_nextApproximation D C hcomplex hdegree hclosed
    (approximationSequence D C hcomplex hdegree hclosed a₀ n))

/-- Order preservation identifies the differential of the coefficient limit.
Only the increments and residual bounds are hypotheses; the assembly theorem
below constructs a sequence with both properties from the lifting steps. -/
theorem differential_coefficientLimit (horder : PreservesOrder D)
    (r : FaceForms K) (p : ℕ → SquarePotentials K)
    (hstep : ∀ n, OrderAtLeast (n + 5) (p (n + 1) - p n))
    (hres : ∀ n, OrderAtLeast (n + 5) (r - D (p n))) :
    D (coefficientLimit p) = r := by
  apply sub_eq_zero.mp
  apply eq_zero_of_orderAtLeast_all
  intro n
  have htail := horder (n + 5) (coefficientLimit p - p n)
    (coefficientLimit_sub_order p 5 hstep n)
  have hr := (htail.sub (hres n))
  have heq : D (coefficientLimit p - p n) - (r - D (p n)) =
      D (coefficientLimit p) - r := by
    rw [map_sub]
    abel
  rw [heq] at hr
  exact hr.mono (by omega)

/-- A supplied normalized four-jet lift extends to an exact primitive while
retaining every coefficient of that lift through degree four. -/
theorem assembleFormalPrimitive_of_approximation (horder : PreservesOrder D)
    (hcomplex : ∀ p, C (D p) = 0) (hdegree : DegreeLifting D C)
    {r : FaceForms K} (hclosed : C r = 0) (a₀ : Approximation D r 0) :
    ∃ p : SquarePotentials K, OrderAtLeast 1 p ∧
      OrderAtLeast 5 (p - a₀.primitive) ∧ D p = r := by
  let a := approximationSequence D C hcomplex hdegree hclosed a₀
  let p : ℕ → SquarePotentials K := fun n => (a n).primitive
  have hs := approximationSequence_step D C hcomplex hdegree hclosed a₀
  refine ⟨coefficientLimit p, coefficientLimit_normalized p (fun n => (a n).normalized),
    coefficientLimit_sub_order p 5 hs 0, ?_⟩
  exact differential_coefficientLimit D horder r p hs (fun n => (a n).residual_order)

/-- Assemble a normalized exact formal primitive from the finite base and
actual one-degree corrections. No compatible approximants are assumed. -/
theorem assembleFormalPrimitive (horder : PreservesOrder D)
    (hcomplex : ∀ p, C (D p) = 0)
    (hbase : BaseLifting D C) (hdegree : DegreeLifting D C)
    (r : FaceForms K) (hclosed : C r = 0) (hnorm : OrderAtLeast 1 r) :
    ∃ p : SquarePotentials K, OrderAtLeast 1 p ∧ D p = r := by
  obtain ⟨p, hp, _, heq⟩ := assembleFormalPrimitive_of_approximation D C horder hcomplex
    hdegree hclosed (initialApproximation D C hbase r hclosed hnorm)
  exact ⟨p, hp, heq⟩

/-- The high-order residual has an exact primitive of order at least five.
This result uses no low-degree lifting hypothesis. -/
theorem assembleFormalPrimitive_tail (horder : PreservesOrder D)
    (hcomplex : ∀ p, C (D p) = 0) (hdegree : DegreeLifting D C)
    (r : FaceForms K) (hclosed : C r = 0) (hr : OrderAtLeast 5 r) :
    ∃ p : SquarePotentials K, OrderAtLeast 5 p ∧ D p = r := by
  let a₀ : Approximation D r 0 :=
    ⟨0, orderAtLeast_zero_cochain 1, by simpa using hr⟩
  obtain ⟨p, _, hp, heq⟩ := assembleFormalPrimitive_of_approximation D C horder hcomplex
    hdegree hclosed a₀
  exact ⟨p, by simpa [a₀] using hp, heq⟩

/-- An arbitrary actual four-jet lift extends to an exact formal primitive.
The correction has order at least five, so all low-degree choices are retained.
In particular the base primitive need not be normalized or homogeneous. -/
theorem assembleFormalPrimitive_from_base (horder : PreservesOrder D)
    (hcomplex : ∀ p, C (D p) = 0) (hdegree : DegreeLifting D C)
    (r : FaceForms K) (hclosed : C r = 0)
    (p₀ : SquarePotentials K) (hbase : OrderAtLeast 5 (r - D p₀)) :
    ∃ p : SquarePotentials K, OrderAtLeast 5 (p - p₀) ∧ D p = r := by
  obtain ⟨q, hq, heq⟩ := assembleFormalPrimitive_tail D C horder hcomplex hdegree
    (r - D p₀) (residual_closed D C hcomplex hclosed p₀) hbase
  refine ⟨p₀ + q, by simpa only [add_sub_cancel_left] using hq, ?_⟩
  rw [map_add, heq]
  abel

end Assembly

/-- Embed a family of scalars as constant formal series. -/
def constantEmbedding : (ι → K) →ₗ[K] Cochains ι σ K where
  toFun b i := C (b i)
  map_add' b c := by
    funext i
    exact map_add _ _ _
  map_smul' a b := by
    funext i
    apply MvPowerSeries.ext
    intro e
    classical
    simp [coeff_C, mul_ite]

/-- Read the actual facewise constants, as a linear map. -/
def constantValues : Cochains ι σ K →ₗ[K] (ι → K) where
  toFun p i := coeff 0 (p i)
  map_add' p q := by
    funext i
    exact map_add _ _ _
  map_smul' a p := by
    funext i
    exact (coeff (R := K) (0 : σ →₀ ℕ)).map_smul a (p i)

/-- Linear projection to the componentwise constant cochain. -/
def constantPart : Cochains ι σ K →ₗ[K] Cochains ι σ K :=
  constantEmbedding.comp constantValues

/-- Subtracting actual constants is a linear normalization. -/
def normalize : Cochains ι σ K →ₗ[K] Cochains ι σ K :=
  LinearMap.id - constantPart

/-- Formula for the constant projection in the native power-series convention. -/
theorem constantPart_apply (p : Cochains ι σ K) (i : ι) :
    constantPart p i = C (constantCoeff (p i)) := rfl

/-- Normalization removes exactly the constant coefficients. -/
theorem normalize_order (p : Cochains ι σ K) : OrderAtLeast 1 (normalize p) := by
  rw [orderAtLeast_one_iff]
  intro i
  simp [normalize, constantPart_apply]

/-- The original form is the sum of its actual constants and its normalized part. -/
theorem constantPart_add_normalize (p : Cochains ι σ K) :
    constantPart p + normalize p = p := by
  change constantPart p + (p - constantPart p) = p
  abel

/-- The normalization fixes every form with zero constant coefficients. -/
theorem normalize_eq_self {p : Cochains ι σ K} (hp : OrderAtLeast 1 p) :
    normalize p = p := by
  have hz := (orderAtLeast_one_iff p).mp hp
  have hc : constantPart p = 0 := by
    funext i
    simp [constantPart_apply, hz i]
  change p - constantPart p = p
  rw [hc, sub_zero]

/-- Restore exactly the face constants after assembling the normalized primitive.
The closure equality is explicit: in the BKP application it follows by comparing
the closure identity with its constant term. -/
theorem assembleFormalPrimitive_mod_constants
    {W : Type*} [AddCommGroup W] [Module K W]
    (D : SquarePotentials K →ₗ[K] FaceForms K) (C : FaceForms K →ₗ[K] W)
    (horder : PreservesOrder D) (hcomplex : ∀ p, C (D p) = 0)
    (hbase : BaseLifting D C) (hdegree : DegreeLifting D C)
    (r : FaceForms K) (hclosed : C r = C (constantPart r)) :
    ∃ p : SquarePotentials K, OrderAtLeast 1 p ∧ r = constantPart r + D p := by
  have hc : C (normalize r) = 0 := by
    change C (r - constantPart r) = 0
    rw [map_sub, hclosed, sub_self]
  obtain ⟨p, hp, heq⟩ := assembleFormalPrimitive D C horder hcomplex hbase hdegree
    (normalize r) hc (normalize_order r)
  refine ⟨p, hp, ?_⟩
  rw [heq]
  exact (constantPart_add_normalize r).symm

end

end IntegrableSystems.Variational.VBKP.ConjH.FormalClosure
