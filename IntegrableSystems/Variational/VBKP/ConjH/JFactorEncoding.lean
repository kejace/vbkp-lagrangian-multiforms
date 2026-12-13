module

public import IntegrableSystems.Variational.VBKP.ConjH.JDescriptors
public import IntegrableSystems.Variational.VBKP.ConjH.HitPolynomial
public import IntegrableSystems.Variational.VBKP.ConjH.DescriptorMatrix

/-!
# Integer polynomial semantics of the selected J descriptors

The canonical decoder reads eleven base-eight digits, with coordinate zero
least significant. Coordinates are the increasing decimal masks
`0,1,2,3,4,5,6,8,9,10,12`. Integer monomials are interpreted as the indicated
products of coordinate variables, retaining every occurrence and coefficient.

All twenty-two factors are centered encoded terms, and their polynomial
interpretations are reductions of these integer polynomials. Consequently each
selected hit-matrix entry is the row functional of the reduced integer product
specified solely by the column's factor IDs. No chart-entry identification or
claim about the full semantic J map is made here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JFactorEncoding

open MvPolynomial
open HitPolynomial (Exponent Residue Polynomial encode Encoded Positive termPolynomial
  productPolynomial rowFunctional rowSum)

noncomputable section

/-- Eleven base-eight digits of an encoded exponent, least significant first. -/
def decode (key : ℕ) : Exponent :=
  Finsupp.onFinset Finset.univ (fun i : Fin 11 ↦ key / 8 ^ i.val % 8) (by simp)

@[simp] theorem decode_apply (key : ℕ) (i : Fin 11) :
    decode key i = key / 8 ^ i.val % 8 := rfl

/-- Every coordinate of the canonical decoder is a base-eight digit. -/
theorem decode_digit_lt (key : ℕ) (i : Fin 11) : decode key i < 8 :=
  Nat.mod_lt _ (by decide)

/-- Decoding recovers any exponent whose individual digits are below eight. -/
theorem decode_encode (e : Exponent) (he : ∀ i, e i < 8) :
    decode (encode e) = e := by
  apply Finsupp.ext
  intro i
  rw [decode_apply, HitPolynomial.encode_eq_ofDigits,
    Nat.ofDigits_div_pow_eq_ofDigits_drop i.val (by decide) _
      (List.forall_mem_ofFn_iff.mpr he)]
  rw [Nat.ofDigits_mod_eq_head!, List.drop_eq_getElem_cons (by simp),
    List.head!_cons, List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (he i)

/-- The low-degree bound used by the hit-stream engine implies digit bounds. -/
theorem decode_encode_of_degree (e : Exponent) (he : e.degree ≤ 5) :
    decode (encode e) = e := by
  apply decode_encode
  intro i
  have := Finsupp.le_degree i e
  omega

/-- A raw term is interpreted using its key, independently of its degree tag. -/
def exponent (t : FastPilot.Term) : Exponent := decode t.2.1

/-- Natural slot indices extend periodically; valid table entries are below eleven. -/
def slot (n : ℕ) : Fin 11 := ⟨n % 11, Nat.mod_lt _ (by decide)⟩

/-- On valid slots, this extension is the literal coordinate index. -/
theorem slot_of_lt (n : ℕ) (hn : n < 11) : slot n = ⟨n, hn⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hn

/-- Exponent of a product of coordinate variables, counting repeated slots. -/
def slotExponent : List ℕ → Exponent
  | [] => 0
  | n :: ns => Finsupp.single (slot n) 1 + slotExponent ns

/-- Multiplicity counting makes total degree equal to list length. -/
@[simp] theorem slotExponent_degree (ns : List ℕ) :
    (slotExponent ns).degree = ns.length := by
  induction ns with
  | nil => simp [slotExponent]
  | cons n ns ih => simp [slotExponent, Finsupp.degree_single, ih, Nat.add_comm]

/-- The integer table's key is exactly the exponent encoding on valid slots. -/
theorem encode_slotExponent (ns : List ℕ) (hn : ∀ n ∈ ns, n < 11) :
    encode (slotExponent ns) = JDescriptors.monomialKey ns := by
  induction ns with
  | nil => simp [slotExponent, JDescriptors.monomialKey]
  | cons n ns ih =>
    have hns : ∀ n ∈ ns, n < 11 := fun n h ↦ hn n (List.mem_cons_of_mem _ h)
    rw [slotExponent, HitPolynomial.encode_add, HitPolynomial.encode_single,
      slot_of_lt n (hn n List.mem_cons_self), ih hns]
    simp [JDescriptors.monomialKey]

/-- Lists shorter than eight cannot create base-eight carries. -/
theorem decode_monomialKey (ns : List ℕ) (hn : ∀ n ∈ ns, n < 11)
    (hl : ns.length < 8) :
    decode (JDescriptors.monomialKey ns) = slotExponent ns := by
  rw [← encode_slotExponent ns hn]
  apply decode_encode
  intro i
  have hi := Finsupp.le_degree i (slotExponent ns)
  rw [slotExponent_degree] at hi
  omega

/-- Products of coordinate variables realize the multiplicity exponent. -/
theorem monomial_slotExponent {R : Type*} [CommSemiring R] (ns : List ℕ) :
    (monomial (slotExponent ns) (1 : R) : MvPolynomial (Fin 11) R) =
      (ns.map fun n ↦ X (slot n)).prod := by
  induction ns with
  | nil => simp [slotExponent]
  | cons n ns ih =>
    rw [slotExponent, List.map_cons, List.prod_cons, ← ih]
    simp only [X, monomial_mul_monomial, one_mul]

/-- Literal integer polynomial associated to an arbitrary monomial list. -/
def integerPolynomial (ms : List JDescriptors.IntegerMonomial) :
    MvPolynomial (Fin 11) ℤ :=
  (ms.map fun m ↦ C m.2 * (m.1.map fun n ↦ X (slot n)).prod).sum

/-- Reduction of coefficients modulo thirty-one, with unchanged variables. -/
def reduce : MvPolynomial (Fin 11) ℤ →+* Polynomial :=
  MvPolynomial.map (Int.castRingHom Residue)

/-- Reduction preserves coordinate products and reduces only their coefficient. -/
theorem reduce_integerMonomial (m : JDescriptors.IntegerMonomial) :
    reduce (C m.2 * (m.1.map fun n ↦ X (slot n)).prod) =
      monomial (slotExponent m.1) (m.2 : Residue) := by
  rw [map_mul]
  have hC : reduce (C m.2) = C (m.2 : Residue) := by simp [reduce]
  rw [hC, map_list_prod]
  have hx : ∀ n, reduce (X (slot n)) = X (slot n) := fun n ↦ by simp [reduce]
  simp only [List.map_map, Function.comp_def, hx]
  rw [← monomial_slotExponent, C_mul_monomial, mul_one]

/-- Taking the nonnegative representative of an integer residue preserves its value. -/
theorem residue_toNat (c : ℤ) : (((c % 31).toNat : ℕ) : Residue) = (c : Residue) := by
  calc
    _ = ((c % 31 : ℤ) : Residue) :=
      ZMod.natCast_toNat 31 (Int.emod_nonneg _ (by decide))
    _ = _ := by simpa using ZMod.intCast_mod c 31

/-- A removed integer coefficient has zero reduction. -/
theorem residue_zero (c : ℤ) (hc : c % 31 = 0) : (c : Residue) = 0 := by
  have h := congrArg (fun z : ℤ ↦ (z : Residue)) hc
  have hr : ((c % 31 : ℤ) : Residue) = (c : Residue) := by
    simpa using ZMod.intCast_mod c 31
  rw [hr, Int.cast_zero] at h
  exact h

/-- Reduction of a list of monomials agrees with decoding its raw term stream. -/
theorem termPolynomial_reduceMonomials (ms : List JDescriptors.IntegerMonomial)
    (hs : ∀ m ∈ ms, ∀ n ∈ m.1, n < 11)
    (hl : ∀ m ∈ ms, m.1.length < 8) :
    termPolynomial exponent (JDescriptors.reduceMonomials ms) =
      reduce (integerPolynomial ms) := by
  induction ms with
  | nil => simp [JDescriptors.reduceMonomials, termPolynomial, integerPolynomial]
  | cons m ms ih =>
    have hs' : ∀ m ∈ ms, ∀ n ∈ m.1, n < 11 :=
      fun m hm ↦ hs m (List.mem_cons_of_mem _ hm)
    have hl' : ∀ m ∈ ms, m.1.length < 8 :=
      fun m hm ↦ hl m (List.mem_cons_of_mem _ hm)
    have hd := decode_monomialKey m.1 (hs m List.mem_cons_self)
      (hl m List.mem_cons_self)
    have hi := ih hs' hl'
    by_cases hc : m.2 % 31 = 0
    · have hfilter : JDescriptors.reduceMonomials (m :: ms) =
          JDescriptors.reduceMonomials ms := by
        simp [JDescriptors.reduceMonomials, hc]
      rw [hfilter, hi]
      have hz := residue_zero m.2 hc
      change reduce (integerPolynomial ms) =
        reduce (C m.2 * (m.1.map fun n ↦ X (slot n)).prod + integerPolynomial ms)
      rw [map_add, reduce_integerMonomial, hz, monomial_zero, zero_add]
    · have hfilter : JDescriptors.reduceMonomials (m :: ms) =
          (m.1.length, JDescriptors.monomialKey m.1, (m.2 % 31).toNat) ::
            JDescriptors.reduceMonomials ms := by
        simp [JDescriptors.reduceMonomials, hc]
      rw [hfilter]
      change monomial (decode (JDescriptors.monomialKey m.1))
        (((m.2 % 31).toNat : ℕ) : Residue) +
        termPolynomial exponent (JDescriptors.reduceMonomials ms) = _
      rw [hi, hd, residue_toNat]
      change _ = reduce
        (C m.2 * (m.1.map fun n ↦ X (slot n)).prod + integerPolynomial ms)
      rw [map_add, reduce_integerMonomial]

/-- The saved integer lists contain only valid slots and one to three factors. -/
theorem integerMonomials_bounds : (List.range 22).all (fun k ↦
    (JDescriptors.integerMonomials k).all (fun m ↦
      0 < m.1.length && m.1.length ≤ 3 && m.1.all (· < 11))) = true := by
  decide +kernel

/-- Usable slot and degree bounds for every monomial of every saved factor. -/
theorem integerMonomial_bounds (k : ℕ) (hk : k < 22)
    (m : JDescriptors.IntegerMonomial) (hm : m ∈ JDescriptors.integerMonomials k) :
    0 < m.1.length ∧ m.1.length ≤ 3 ∧ ∀ n ∈ m.1, n < 11 := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp integerMonomials_bounds k (List.mem_range.mpr hk)) m hm
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] using h

/-- Integer polynomial for one saved factor ID. -/
def integerFactor (k : ℕ) : MvPolynomial (Fin 11) ℤ :=
  integerPolynomial (JDescriptors.integerMonomials k)

/-- All twenty-two raw factor polynomials are literal integer reductions. -/
theorem factor_polynomial (k : ℕ) (hk : k < 22) :
    termPolynomial exponent (JDescriptors.factor k) = reduce (integerFactor k) := by
  rw [JDescriptors.factor_eq_reduce k hk]
  apply termPolynomial_reduceMonomials
  · intro m hm
    exact (integerMonomial_bounds k hk m hm).2.2
  · intro m hm
    have := (integerMonomial_bounds k hk m hm).2.1
    omega

/-- Every term in a saved factor has the degree and key of its decoded exponent. -/
theorem factor_encoded (k : ℕ) (hk : k < 22) :
    ∀ t ∈ JDescriptors.factor k, Encoded exponent t := by
  intro t ht
  rw [JDescriptors.factor_eq_reduce k hk] at ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  have hmem := (List.mem_filter.mp hm).1
  obtain ⟨_, hl, hs⟩ := integerMonomial_bounds k hk m hmem
  have hd := decode_monomialKey m.1 hs (by omega)
  constructor
  · simp [exponent, hd]
  · simpa [exponent, hd] using encode_slotExponent m.1 hs

/-- Each term in each saved factor has strictly positive degree. -/
theorem factor_positive (k : ℕ) (hk : k < 22) :
    ∀ t ∈ JDescriptors.factor k, 1 ≤ (exponent t).degree := by
  intro t ht
  rw [JDescriptors.factor_eq_reduce k hk] at ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hp, hl, hs⟩ := integerMonomial_bounds k hk m (List.mem_filter.mp hm).1
  have hd := decode_monomialKey m.1 hs (by omega)
  simp only [exponent, hd, slotExponent_degree]
  omega

/-- Every selected column uses only the twenty-two saved factor IDs. -/
theorem column_factorIds_lt (j : ℕ) (hj : j < 403) :
    ∀ k ∈ (JDescriptors.column j).factorIds, k < 22 := by
  have h := List.all_eq_true.mp JDescriptors.column_guards j (List.mem_range.mpr hj)
  simp only [JDescriptors.columnGuard, Bool.and_eq_true] at h
  exact fun k hk ↦ of_decide_eq_true (List.all_eq_true.mp h.1.2 k hk)

/-- All selected descriptor lists satisfy the stream engine's encoding contract. -/
theorem descriptors_encoded (j : ℕ) (hj : j < 403) :
    ∀ p ∈ JDescriptors.descriptors j, ∀ t ∈ p, Encoded exponent t := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact factor_encoded k (column_factorIds_lt j hj k hk)

/-- All selected descriptor lists satisfy the stream engine's centeredness contract. -/
theorem descriptors_positive (j : ℕ) (hj : j < 403) :
    Positive exponent (JDescriptors.descriptors j) := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact factor_positive k (column_factorIds_lt j hj k hk)

/-- Integer product determined only by a list of saved factor IDs. -/
def integerProduct (ids : List ℕ) : MvPolynomial (Fin 11) ℤ :=
  (ids.map integerFactor).prod

/-- Product-level reduction API, independent of any selected column metadata. -/
theorem product_polynomial (ids : List ℕ) (hi : ∀ k ∈ ids, k < 22) :
    productPolynomial exponent (ids.map JDescriptors.factor) =
      reduce (integerProduct ids) := by
  induction ids with
  | nil => simp [integerProduct]
  | cons k ids ih =>
    rw [List.map_cons, HitPolynomial.productPolynomial_cons,
      factor_polynomial k (hi k List.mem_cons_self),
      ih (fun k hk ↦ hi k (List.mem_cons_of_mem _ hk))]
    simp [integerProduct]

/-- The actual integer input product of a selected column. -/
def columnPolynomial (j : ℕ) : MvPolynomial (Fin 11) ℤ :=
  integerProduct (JDescriptors.column j).factorIds

/-- All 403 descriptor products reduce the corresponding integer products. -/
theorem descriptor_polynomial (j : ℕ) (hj : j < 403) :
    productPolynomial exponent (JDescriptors.descriptors j) =
      reduce (columnPolynomial j) :=
  product_polynomial _ (column_factorIds_lt j hj)

/-- Natural hit weights and field-valued row sums retain the same duplicates. -/
theorem rowWeight_cast (hits : List (ℕ × ℕ)) (r : ℕ) :
    (HitMatrix.rowWeight hits r : Residue) = rowSum r hits := by
  induction hits with
  | nil => rfl
  | cons hit hits ih =>
    simp only [HitMatrix.rowWeight_cons, Nat.cast_add, rowSum, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> simp

/-- For any row tree, the selected stream computes the reduced integer product. -/
theorem columnHits_eq_rowFunctional (tree : FastPilot.RowTree) (r j : ℕ)
    (hj : j < 403) :
    rowSum r (FastPilot.hitStream tree (JDescriptors.descriptors j) 0 0 1) =
      rowFunctional tree r (reduce (columnPolynomial j)) := by
  rw [HitPolynomial.hitStream_product tree r exponent _
    (descriptors_encoded j hj) (descriptors_positive j hj), descriptor_polynomial j hj]

/-- Every entry of the complete descriptor hit matrix is the semantic row
functional on the reduced integer product given by its column's factor IDs. -/
theorem hitMatrix_entry (i j : Fin 403) :
    DescriptorMatrix.hitMatrix JDescriptors.descriptors i j =
      rowFunctional FastPilot.rowTree i.val (reduce (columnPolynomial j.val)) := by
  unfold DescriptorMatrix.hitMatrix
  rw [rowWeight_cast]
  exact columnHits_eq_rowFunctional _ _ _ j.isLt

/-- Row functionals can equivalently be applied after the ordinary fifth jet. -/
theorem hitMatrix_entry_truncateFive (i j : Fin 403) :
    DescriptorMatrix.hitMatrix JDescriptors.descriptors i j =
      rowFunctional FastPilot.rowTree i.val
        (HitPolynomial.truncateFive (reduce (columnPolynomial j.val))) := by
  rw [HitPolynomial.rowFunctional_truncateFive, hitMatrix_entry]

end

end IntegrableSystems.Variational.VBKP.ConjH.JFactorEncoding
