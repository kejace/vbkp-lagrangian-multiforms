module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic

/-!
# Square support of an ambient face primitive

Vertices are decimal masks, in increasing order. A square fixes one of the
three binary digits; the antipode of `i` is `7-i`. The coefficient support
criterion and the differential correction below implement steps 3 and 4 of
the boundary prolongation argument. No tangent integration or pure-normal
classification is assumed to have been proved here: the input explicitly
supplies the pure-normal mixed partials that those arguments must produce.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.FacePrimitiveSupport

open MvPolynomial Finset

/-- Local cube vertices, in increasing decimal mask order. -/
abbrev Vertex := Fin 8

/-- The binary digit corresponding to a local axis. -/
def bit (v : Vertex) (a : Fin 3) : ℕ := (v.val / 2 ^ a.val) % 2

/-- Complement all three local bits. -/
def antipode (v : Vertex) : Vertex := ⟨7 - v.val, by omega⟩

/-- A set lies in a square when some bit is constant on it. -/
def InSquare (s : Finset Vertex) : Prop :=
  ∃ a : Fin 3, ∃ b : Fin 2, ∀ v ∈ s, bit v a = b.val

/-- Three distinct vertices spanning all three bits. -/
def SpanningTriple (i j k : Vertex) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ¬ InSquare {i, j, k}

instance (s : Finset Vertex) : Decidable (InSquare s) := by
  unfold InSquare
  infer_instance

instance (i j k : Vertex) : Decidable (SpanningTriple i j k) := by
  unfold SpanningTriple
  infer_instance

@[simp] theorem antipode_antipode (i : Vertex) : antipode (antipode i) = i := by
  apply Fin.ext
  simp only [antipode]
  omega

theorem antipode_ne (i : Vertex) : antipode i ≠ i := by
  fin_cases i <;> decide

/-- No coordinate square contains an antipodal pair. -/
theorem antipodes_not_in_square : ∀ i : Vertex, ¬ InSquare {i, antipode i} := by
  decide +kernel

/-- Exhaustive finite cube combinatorics, with no polynomial computation. -/
theorem unsupported_contains_obstruction : ∀ s : Finset Vertex, ¬ InSquare s →
    (∃ i ∈ s, antipode i ∈ s) ∨
      ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, SpanningTriple i j k := by
  decide +kernel

/-- Containment in a coordinate square is inherited by subsets. -/
theorem InSquare.mono {s t : Finset Vertex} (ht : InSquare t) (h : s ⊆ t) :
    InSquare s := by
  obtain ⟨a, b, hab⟩ := ht
  exact ⟨a, b, fun v hv ↦ hab v (h hv)⟩

variable {K : Type*} [Field K] [CharZero K]

/-- Each nonzero monomial lies in at least one coordinate square. -/
def SquareSupported (P : MvPolynomial Vertex K) : Prop :=
  ∀ m, P.coeff m ≠ 0 → InSquare m.support

/-- Ordered iterated ordinary partials (the head is applied first). -/
def partials : List Vertex → MvPolynomial Vertex K → MvPolynomial Vertex K
  | [], P => P
  | i :: l, P => partials l (pderiv i P)

/-- Removing one occurrence of a variable with positive exponent gives a
nonzero derivative coefficient in characteristic zero. -/
theorem coeff_pderiv_sub_single {P : MvPolynomial Vertex K}
    {m : Vertex →₀ ℕ} {i : Vertex} (hi : m i ≠ 0) :
    (pderiv i P).coeff (m - Finsupp.single i 1) = P.coeff m * (m i : K) := by
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi]
  congr 1
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
  exact_mod_cast (show m i - 1 + 1 = m i by omega)

/-- A vanishing mixed partial removes every monomial containing its distinct
variables. This is the characteristic-zero coefficient criterion. -/
theorem coeff_zero_of_partials_zero {l : List Vertex} (hl : l.Nodup)
    {P : MvPolynomial Vertex K} (hP : partials l P = 0)
    {m : Vertex →₀ ℕ} (hm : ∀ i ∈ l, m i ≠ 0) : P.coeff m = 0 := by
  induction l generalizing P m with
  | nil => simpa [partials] using congrArg (fun Q ↦ Q.coeff m) hP
  | cons i l ih =>
    have hi := hm i (by simp)
    have hz : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by
      apply ih (List.nodup_cons.mp hl).2 hP
      intro j hj
      have hji : j ≠ i := by
        intro he
        exact (List.nodup_cons.mp hl).1 (he ▸ hj)
      simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji] using hm j (by simp [hj])
    rw [coeff_pderiv_sub_single hi] at hz
    exact (mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr hi)

omit [CharZero K] in
/-- Nonzero derivative coefficients come from a nonzero original coefficient
whose support contains every differentiated variable. -/
theorem partials_coeff_origin (l : List Vertex) (P : MvPolynomial Vertex K)
    (m : Vertex →₀ ℕ) (hm : (partials l P).coeff m ≠ 0) :
    ∃ n, P.coeff n ≠ 0 ∧ m.support ⊆ n.support ∧ ∀ i ∈ l, i ∈ n.support := by
  induction l generalizing P m with
  | nil => exact ⟨m, hm, Subset.rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨n, hn, hmn, hln⟩ := ih (pderiv i P) m hm
    rw [coeff_pderiv] at hn
    refine ⟨n + Finsupp.single i 1, (mul_ne_zero_iff.mp hn).1,
      hmn.trans (Finsupp.support_mono le_self_add), ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · simp [Finsupp.mem_support_iff]
    · exact Finsupp.support_mono le_self_add (hln j hj)

omit [CharZero K] in
/-- Square support annihilates every partial whose variable set spans the cube. -/
theorem partials_zero_of_squareSupported {P : MvPolynomial Vertex K}
    (hP : SquareSupported P) (l : List Vertex) (hl : ¬ InSquare l.toFinset) :
    partials l P = 0 := by
  ext m
  by_contra hm
  obtain ⟨n, hn, _, hln⟩ := partials_coeff_origin l P m (by simpa using hm)
  exact hl ((hP n hn).mono (fun i hi ↦ hln i (List.mem_toFinset.mp hi)))

/-- Square support is exactly the antipodal-pair and spanning-triple test. -/
theorem squareSupported_iff (P : MvPolynomial Vertex K) :
    SquareSupported P ↔
      (∀ i, pderiv (antipode i) (pderiv i P) = 0) ∧
      (∀ i j k, SpanningTriple i j k → pderiv k (pderiv j (pderiv i P)) = 0) := by
  constructor
  · intro hP
    constructor
    · intro i
      exact partials_zero_of_squareSupported hP [i, antipode i]
        (by simpa using antipodes_not_in_square i)
    · intro i j k hijk
      exact partials_zero_of_squareSupported hP [i, j, k] (by simpa using hijk.2.2.2)
  · rintro ⟨hp, ht⟩ m hm
    by_contra hs
    rcases unsupported_contains_obstruction m.support hs with hp' | ht'
    · obtain ⟨i, hi, hb⟩ := hp'
      apply hm
      apply coeff_zero_of_partials_zero (l := [i, antipode i])
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, not_false_eq_true, and_self, and_true]
        exact (antipode_ne i).symm
      · exact hp i
      · simpa [Finsupp.mem_support_iff] using
          (show ∀ j ∈ [i, antipode i], j ∈ m.support by simpa using And.intro hi hb)
    · obtain ⟨i, hi, j, hj, k, hk, hijk⟩ := ht'
      apply hm
      apply coeff_zero_of_partials_zero (l := [i, j, k])
      · simp [hijk.1, hijk.2.1, hijk.2.2.1]
      · exact ht i j k hijk
      · simpa [Finsupp.mem_support_iff] using
          (show ∀ v ∈ [i, j, k], v ∈ m.support by simp_all)

/-- The linear normal in the original eight coordinates. -/
def normal (n : Vertex → K) : MvPolynomial Vertex K := ∑ i, C (n i) * X i

omit [CharZero K] in
@[simp] theorem pderiv_normal (n : Vertex → K) (i : Vertex) :
    pderiv i (normal n) = C (n i) := by
  classical
  simp [normal, pderiv_X, Pi.single_apply, mul_ite]

omit [CharZero K] in
theorem normal_ne_zero {n : Vertex → K} (hn : ∀ i, n i ≠ 0) : normal n ≠ 0 := by
  intro hz
  have := congrArg (pderiv (0 : Vertex)) hz
  simp [hn 0] at this

omit [CharZero K] in
/-- First derivative of a power of the linear normal. -/
theorem pderiv_normal_pow (n : Vertex → K) (e : ℕ) (i : Vertex) :
    pderiv i (normal n ^ e) = C ((e : K) * n i) * normal n ^ (e - 1) := by
  rw [pderiv_pow, pderiv_normal, map_mul, map_natCast]
  ring

omit [CharZero K] in
/-- Second derivative, retaining the falling factorial as a scalar. -/
theorem second_normal_pow (n : Vertex → K) (e : ℕ) (i j : Vertex) :
    pderiv j (pderiv i (normal n ^ e)) =
      C ((e : K) * ((e - 1 : ℕ) : K) * n i * n j) * normal n ^ (e - 2) := by
  rw [pderiv_normal_pow, pderiv_C_mul, pderiv_normal_pow]
  rw [show e - 1 - 1 = e - 2 by omega]
  simp only [map_mul]
  ring

omit [CharZero K] in
/-- Third derivative of the normal power, for the triple correction. -/
theorem third_normal_pow (n : Vertex → K) (e : ℕ) (i j k : Vertex) :
    pderiv k (pderiv j (pderiv i (normal n ^ e))) =
      C ((e : K) * ((e - 1 : ℕ) : K) * ((e - 2 : ℕ) : K) * n i * n j * n k) *
        normal n ^ (e - 3) := by
  rw [second_normal_pow, pderiv_C_mul, pderiv_normal_pow]
  rw [show e - 2 - 1 = e - 3 by omega]
  simp only [map_mul]
  ring

omit [CharZero K] in
/-- Swapping two pairs of partials compares the same fourth derivative. -/
theorem fourth_swap (P : MvPolynomial Vertex K) (i j k l : Vertex) :
    pderiv l (pderiv k (pderiv j (pderiv i P))) =
      pderiv j (pderiv i (pderiv l (pderiv k P))) := by
  rw [pderiv_comm k j, pderiv_comm l j, pderiv_comm k i, pderiv_comm l i]

/-- Fourth derivatives force all pair constants to have the same normalization. -/
theorem pair_constants_relation {P : MvPolynomial Vertex K} {n : Vertex → K}
    (hn : ∀ i, n i ≠ 0) {d : ℕ} (hd : 5 ≤ d) (a : Vertex → K)
    (ha : ∀ i, pderiv (antipode i) (pderiv i P) = C (a i) * normal n ^ (d - 2))
    (i j : Vertex) : a i * n j * n (antipode j) = a j * n i * n (antipode i) := by
  have h := fourth_swap P i (antipode i) j (antipode j)
  rw [ha i, ha j, pderiv_C_mul, pderiv_C_mul, second_normal_pow,
    pderiv_C_mul, pderiv_C_mul, second_normal_pow] at h
  have he : d - 2 - 2 = d - 4 := by omega
  rw [he, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul] at h
  have hc := mul_right_cancel₀ (pow_ne_zero (d - 4) (normal_ne_zero hn)) h
  have hs := (C_injective Vertex K) hc
  have h2 : ((d - 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((d - 2 - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ (mul_ne_zero h2 h3)
  linear_combination hs

/-- A positive pure normal power with one zero partial is zero. -/
theorem normal_power_zero_of_partial {n : Vertex → K} (hn : ∀ i, n i ≠ 0)
    {e : ℕ} (he : 0 < e) {c : K} (i : Vertex)
    (h : pderiv i (C c * normal n ^ e) = 0) : c = 0 := by
  rw [pderiv_C_mul, pderiv_normal_pow, ← mul_assoc, ← map_mul] at h
  have hc : C (c * ((e : K) * n i)) = (0 : MvPolynomial Vertex K) :=
    (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (normal_ne_zero hn))
  have hs : c * ((e : K) * n i) = 0 := C_eq_zero.mp hc
  exact (mul_eq_zero.mp hs).resolve_right
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hn i))

/-- After the antipodal derivatives vanish, every pure-normal spanning-triple
derivative vanishes by differentiation at the antipode of its first vertex.
The antipode is allowed to coincide with either of the other two vertices. -/
theorem triple_zero_of_pairs_zero {Q : MvPolynomial Vertex K} {n : Vertex → K}
    (hn : ∀ i, n i ≠ 0) {d : ℕ} (hd : 5 ≤ d)
    (hq : ∀ i, pderiv (antipode i) (pderiv i Q) = 0)
    (i j k : Vertex) (c : K)
    (hc : pderiv k (pderiv j (pderiv i Q)) = C c * normal n ^ (d - 3)) :
    pderiv k (pderiv j (pderiv i Q)) = 0 := by
  have hz : pderiv (antipode i) (pderiv k (pderiv j (pderiv i Q))) = 0 := by
    rw [pderiv_comm (antipode i) k, pderiv_comm (antipode i) j, hq i]
    simp
  rw [hc] at hz
  have := normal_power_zero_of_partial hn (by omega : 0 < d - 3) (antipode i) hz
  simp [hc, this]

/-- The common fourth-derivative normalization removes all four antipodal
pairs simultaneously. No assumption on spanning triples is used here. -/
theorem exists_pair_correction {P : MvPolynomial Vertex K} {n : Vertex → K}
    (hn : ∀ i, n i ≠ 0) {d : ℕ} (hd : 5 ≤ d)
    (hp : ∀ i, ∃ a : K,
      pderiv (antipode i) (pderiv i P) = C a * normal n ^ (d - 2)) :
    ∃ c : K, ∀ i, pderiv (antipode i) (pderiv i (P - C c * normal n ^ d)) = 0 := by
  choose a ha using hp
  let c : K := a 0 / ((d : K) * ((d - 1 : ℕ) : K) * n 0 * n (antipode 0))
  refine ⟨c, fun i ↦ ?_⟩
  have hrel := pair_constants_relation hn hd a ha 0 i
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : ((d - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : a i = c * ((d : K) * ((d - 1 : ℕ) : K) * n i * n (antipode i)) := by
    dsimp [c]
    field_simp [hd0, hd1, hn 0, hn (antipode 0)]
    linear_combination -hrel
  simp only [map_sub, pderiv_C_mul, second_normal_pow, ha i]
  rw [← mul_assoc, ← map_mul, ← he, sub_self]

omit [CharZero K] in
/-- Subtracting a normal power preserves the pure-normal triple property. -/
theorem triple_property_sub_normal {P : MvPolynomial Vertex K} {n : Vertex → K}
    {d : ℕ} (c : K)
    (ht : ∀ i j k, SpanningTriple i j k → ∃ a : K,
      pderiv k (pderiv j (pderiv i P)) = C a * normal n ^ (d - 3)) :
    ∀ i j k, SpanningTriple i j k → ∃ a : K,
      pderiv k (pderiv j (pderiv i (P - C c * normal n ^ d))) =
        C a * normal n ^ (d - 3) := by
  intro i j k hijk
  obtain ⟨a, ha⟩ := ht i j k hijk
  refine ⟨a - c * ((d : K) * ((d - 1 : ℕ) : K) * ((d - 2 : ℕ) : K) *
    n i * n j * n k), ?_⟩
  simp only [map_sub, pderiv_C_mul, third_normal_pow, ha, map_mul]
  ring

/-- Steps 3–4: pure-normal antipodal and spanning-triple partials imply that a
single normal-power correction makes the primitive square-supported.

The statement holds without a homogeneity assumption on `P`; the prescribed
degrees of its mixed partials already contain all the information needed. -/
theorem exists_squareSupported_correction {P : MvPolynomial Vertex K}
    {n : Vertex → K} (hn : ∀ i, n i ≠ 0) {d : ℕ} (hd : 5 ≤ d)
    (hp : ∀ i, ∃ a : K,
      pderiv (antipode i) (pderiv i P) = C a * normal n ^ (d - 2))
    (ht : ∀ i j k, SpanningTriple i j k → ∃ a : K,
      pderiv k (pderiv j (pderiv i P)) = C a * normal n ^ (d - 3)) :
    ∃ c : K, SquareSupported (P - C c * normal n ^ d) := by
  obtain ⟨c, hc⟩ := exists_pair_correction hn hd hp
  refine ⟨c, (squareSupported_iff _).mpr ⟨hc, ?_⟩⟩
  intro i j k hijk
  obtain ⟨a, ha⟩ := triple_property_sub_normal c ht i j k hijk
  exact triple_zero_of_pairs_zero hn hd hc i j k a ha

omit [CharZero K] in
/-- The normal has homogeneous degree one in the original face coordinates. -/
theorem normal_homogeneous (n : Vertex → K) : (normal n).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X K i).C_mul (n i)

/-- The homogeneous version used after integrating a degree-`d-1` tangent
gradient. The corrected polynomial has exactly the same homogeneous degree. -/
theorem exists_homogeneous_squareSupported_correction {P : MvPolynomial Vertex K}
    {n : Vertex → K} (hn : ∀ i, n i ≠ 0) {d : ℕ} (hd : 5 ≤ d)
    (hP : P.IsHomogeneous d)
    (hp : ∀ i, ∃ a : K,
      pderiv (antipode i) (pderiv i P) = C a * normal n ^ (d - 2))
    (ht : ∀ i j k, SpanningTriple i j k → ∃ a : K,
      pderiv k (pderiv j (pderiv i P)) = C a * normal n ^ (d - 3)) :
    ∃ c : K, (P - C c * normal n ^ d).IsHomogeneous d ∧
      SquareSupported (P - C c * normal n ^ d) := by
  obtain ⟨c, hc⟩ := exists_squareSupported_correction hn hd hp ht
  refine ⟨c, hP.sub ?_, hc⟩
  simpa only [one_mul] using ((normal_homogeneous n).pow d).C_mul c

/-- The ordinary constant-coefficient directional derivative in face variables. -/
def directional (t : Vertex → K) (P : MvPolynomial Vertex K) :
    MvPolynomial Vertex K := ∑ i, C (t i) * pderiv i P

omit [CharZero K] in
/-- The correction has zero derivative in every tangent direction. -/
theorem directional_sub_normal (t n : Vertex → K) (ht : ∑ i, t i * n i = 0)
    (P : MvPolynomial Vertex K) (c : K) (d : ℕ) :
    directional t (P - C c * normal n ^ d) = directional t P := by
  simp only [directional, map_sub, pderiv_C_mul, pderiv_normal_pow, mul_sub,
    Finset.sum_sub_distrib]
  have hz : (∑ i : Vertex, C (t i) * (C c *
      (C ((d : K) * n i) * normal n ^ (d - 1)) )) = 0 := by
    calc
      _ = C (c * (d : K)) * C (∑ i, t i * n i) * normal n ^ (d - 1) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [ht]; simp
  rw [hz, sub_zero]

end IntegrableSystems.Variational.VBKP.ConjH.FacePrimitiveSupport
