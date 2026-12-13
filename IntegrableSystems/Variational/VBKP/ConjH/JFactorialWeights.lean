module

public import IntegrableSystems.Variational.VBKP.ConjH.JApolarity
public import IntegrableSystems.Variational.VBKP.ConjH.JMatchingData
public import IntegrableSystems.Variational.VBKP.ConjH.HitPolynomial

/-!
# Sparse ordinary-apolar weights for the saved fifth-order tests

The executable lists enumerate one slot in each of the five sparse directions.
They retain repeated monomials and repeated slots. Each integer coefficient is
multiplied by the product of coordinate-multiplicity factorials before reduction
modulo 31. Keys are base eight, with coordinate zero least significant, in the
increasing-mask order `0,1,2,3,4,5,6,8,9,10,12`.

The proof expands the product of linear direction symbols as a list of genuine
monomials. Bounded-degree injectivity of `HitPolynomial.encode` then identifies
lookup by a key with lookup by the actual exponent. The result uses ordinary
partials through `JApolarity.apolar_monomial`. It has no table-correctness or
geometric hypothesis and makes no identification with a packed row tree.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JFactorialWeights

open MvPolynomial
open HitPolynomial (Exponent Residue Polynomial encode rowSum)

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- One sparse direction, with signed coefficients and retained occurrences. -/
abbrev Slots := List (Fin 11 × ℤ)

/-- A term records all chosen coordinates and the product of their coefficients. -/
abbrev Term := List (Fin 11) × ℤ

/-- Cartesian expansion: choose one occurrence from each sparse factor. -/
def expand : List Slots → List Term
  | [] => [([], 1)]
  | slots :: rest => slots.flatMap fun s =>
      (expand rest).map fun t => (s.1 :: t.1, s.2 * t.2)

/-- Positional key computed directly from the coordinate occurrences. -/
def key (ns : List (Fin 11)) : ℕ := (ns.map fun i => 8 ^ i.val).sum

/-- The product of coordinate factorials, not the factorial of total degree. -/
def multiplicity (ns : List (Fin 11)) : ℕ :=
  ((List.finRange 11).map fun i => (ns.count i).factorial).prod

/-- Natural representatives of the signed, factorial-weighted coefficients. -/
def weightedTerm (t : Term) : ℕ × ℕ :=
  (key t.1, ((t.2 * (multiplicity t.1 : ℤ)) % 31).toNat)

/-- Duplicate-inclusive executable sparse weights of one saved fifth-order row. -/
def weights (r : Fin 37) : List (ℕ × ℕ) :=
  (expand (JMatchingData.testDirectionSlots r)).map weightedTerm

/-- The exponent counting every coordinate occurrence. Used only in proofs. -/
noncomputable def exponent : List (Fin 11) → Exponent
  | [] => 0
  | i :: ns => Finsupp.single i 1 + exponent ns

/-- Counting slots agrees with the corresponding exponent coordinate. -/
theorem exponent_apply (ns : List (Fin 11)) (i : Fin 11) :
    exponent ns i = ns.count i := by
  induction ns with
  | nil => simp [exponent]
  | cons j ns ih =>
    simp only [exponent, Finsupp.add_apply, ih, List.count_cons]
    by_cases h : j = i
    · subst j; simp [Nat.add_comm]
    · simp [h, Ne.symm h]

/-- Each chosen slot increases the total degree by one. -/
theorem exponent_degree (ns : List (Fin 11)) :
    (exponent ns).degree = ns.length := by
  induction ns with
  | nil => simp [exponent]
  | cons i ns ih => simp [exponent, Finsupp.degree_single, ih, Nat.add_comm]

/-- Executable positional keys are the genuine exponent encodings. -/
theorem key_eq_encode (ns : List (Fin 11)) : key ns = encode (exponent ns) := by
  induction ns with
  | nil => simp [key, exponent]
  | cons i ns ih => simpa [key, exponent] using ih

/-- Executable multiplicities give precisely the ordinary-apolar normalization. -/
theorem multiplicity_cast (ns : List (Fin 11)) :
    (multiplicity ns : Residue) = JApolarity.factorialWeight (exponent ns) := by
  simp only [multiplicity, Nat.cast_list_prod, List.map_map,
    JApolarity.factorialWeight, exponent_apply, Fin.prod_univ_def]
  rfl

/-- Signed reduction to a natural representative leaves its residue unchanged. -/
theorem reduced_cast (c : ℤ) :
    (((c % 31).toNat : ℕ) : Residue) = (c : Residue) := by
  calc
    _ = ((c % 31 : ℤ) : Residue) :=
      ZMod.natCast_toNat 31 (Int.emod_nonneg _ (by decide))
    _ = _ := by simpa using ZMod.intCast_mod c 31

/-- The scalar attached to an expanded term has the required factorial weight. -/
theorem weightedTerm_cast (t : Term) :
    ((weightedTerm t).2 : Residue) =
      JApolarity.factorialWeight (K := Residue) (exponent t.1) * (t.2 : Residue) := by
  change ((((t.2 * (multiplicity t.1 : ℤ)) % 31).toNat : ℕ) : Residue) = _
  rw [reduced_cast, Int.cast_mul, Int.cast_natCast, multiplicity_cast, mul_comm]

/-- Every expanded term contains exactly one occurrence per direction. -/
theorem expand_length (ss : List Slots) (t : Term) (ht : t ∈ expand ss) :
    t.1.length = ss.length := by
  induction ss generalizing t with
  | nil =>
    have h : t = ([], 1) := by simpa [expand] using ht
    rw [h]
    rfl
  | cons slots rest ih =>
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    simp only [List.length_cons]
    exact congrArg Nat.succ (ih u hu)

/-- Five-factor expansions have no base-eight carries. -/
theorem expand_degree_le (ss : List Slots) (hs : ss.length ≤ 5)
    (t : Term) (ht : t ∈ expand ss) : (exponent t.1).degree ≤ 5 := by
  rw [exponent_degree, expand_length ss t ht]
  exact hs

noncomputable section

/-- Reduction of the integer vector interpreted by the committed slot semantics. -/
def castSlots (slots : Slots) : Fin 11 → Residue :=
  fun i => (JMatchingData.ofSlots slots i : Residue)

/-- Polynomial interpretation of an individual expanded integer term. -/
def termPolynomial (t : Term) : Polynomial := monomial (exponent t.1) (t.2 : Residue)

/-- Polynomial interpretation of a duplicate-inclusive sparse expansion. -/
def termsPolynomial (ts : List Term) : Polynomial := (ts.map termPolynomial).sum

/-- Casting and summing a sparse direction gives its genuine linear symbol. -/
theorem linearForm_castSlots (slots : Slots) :
    JApolarity.linearForm (castSlots slots) =
      (slots.map fun t => C (t.2 : Residue) * X t.1).sum := by
  induction slots with
  | nil => simp [JApolarity.linearForm, castSlots, JMatchingData.ofSlots]
  | cons t slots ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp only [JApolarity.linearForm, castSlots, JMatchingData.ofSlots, List.map_cons,
      List.sum_cons, Int.cast_add, C_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single t.1]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

/-- Prepending a chosen slot multiplies by its coefficient and coordinate. -/
theorem termPolynomial_prepend (s : Fin 11 × ℤ) (t : Term) :
    termPolynomial (s.1 :: t.1, s.2 * t.2) =
      (C (s.2 : Residue) * X s.1) * termPolynomial t := by
  simp only [termPolynomial, exponent, Int.cast_mul, X, C_mul_monomial,
    mul_one, monomial_mul_monomial]

/-- Expanding one sparse factor preserves the actual polynomial product. -/
theorem termsPolynomial_expand_cons (slots : Slots) (rest : List Slots) :
    termsPolynomial (expand (slots :: rest)) =
      JApolarity.linearForm (castSlots slots) * termsPolynomial (expand rest) := by
  rw [linearForm_castSlots]
  induction slots with
  | nil => simp [expand, termsPolynomial]
  | cons s slots ih =>
    simp only [expand, List.flatMap_cons, termsPolynomial, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, termPolynomial_prepend]
    rw [List.sum_map_mul_left, List.map_cons, List.sum_cons, add_mul]
    exact congrArg (_ + ·) ih

/-- Sparse Cartesian enumeration is exactly the product of direction symbols. -/
theorem termsPolynomial_expand (ss : List Slots) :
    termsPolynomial (expand ss) = JApolarity.directionProduct (ss.map castSlots) := by
  induction ss with
  | nil => simp [expand, termsPolynomial, termPolynomial, exponent,
      JApolarity.directionProduct]
  | cons slots rest ih =>
    rw [termsPolynomial_expand_cons, ih]
    rfl

/-- Pairing with a list expansion sums every occurrence, even equal monomials. -/
theorem pairing_termsPolynomial (ts : List Term) (p : Polynomial) :
    JApolarity.pairing (termsPolynomial ts) p =
      (ts.map fun t => JApolarity.pairing (termPolynomial t) p).sum := by
  induction ts with
  | nil => simp [termsPolynomial, JApolarity.pairing]
  | cons t ts ih =>
    simpa only [termsPolynomial, List.map_cons, List.sum_cons,
      JApolarity.pairing_add_left] using congrArg (JApolarity.pairing (termPolynomial t) p + ·) ih

/-- At bounded degree, key equality is equivalent to equality of exponents. -/
theorem key_eq_iff (ns : List (Fin 11)) (hn : ns.length ≤ 5)
    (e : Exponent) (he : e.degree ≤ 5) : key ns = encode e ↔ exponent ns = e := by
  rw [key_eq_encode]
  exact HitPolynomial.encode_eq_iff (by rwa [exponent_degree]) he

/-- A single weighted occurrence evaluates the ordinary monomial pairing. -/
theorem weightedTerm_lookup (t : Term) (ht : t.1.length ≤ 5)
    (e : Exponent) (he : e.degree ≤ 5) :
    (if (weightedTerm t).1 = encode e then ((weightedTerm t).2 : Residue) else 0) =
      JApolarity.pairing (termPolynomial t) (monomial e 1) := by
  rw [termPolynomial, JApolarity.pairing_monomial_left]
  change (if key t.1 = encode e then _ else _) = _
  simp only [key_eq_iff t.1 ht e he, weightedTerm_cast]
  by_cases h : exponent t.1 = e
  · simp [h]
  · simp [h, Ne.symm h, coeff_monomial]

/-- Generic list-of-directions bridge with a degree bound, retaining duplicates. -/
theorem weights_expansion_apolar (ss : List Slots) (hs : ss.length ≤ 5)
    (e : Exponent) (he : e.degree ≤ 5) :
    rowSum (encode e) ((expand ss).map weightedTerm) =
      JApolarity.apolar (ss.map castSlots) (monomial e 1) := by
  rw [JApolarity.apolar_eq_pairing, ← termsPolynomial_expand, pairing_termsPolynomial]
  simp only [rowSum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact weightedTerm_lookup t (by rw [expand_length ss t ht]; exact hs) e he

/-- Sparse test directions reduce exactly the committed integer test directions. -/
theorem cast_testDirectionSlots (r : Fin 37) :
    (JMatchingData.testDirectionSlots r).map castSlots =
      (JMatchingData.testDirections r).map (fun v i => (v i : Residue)) := by
  rw [← JMatchingData.map_testDirectionSlots]
  rfl

/-- The executable fifth-row weights agree with ordinary apolarity on every
monomial of total degree at most five, without a numerical-table hypothesis. -/
theorem weights_apolar (r : Fin 37) (e : Exponent) (he : e.degree ≤ 5) :
    rowSum (encode e) (weights r) =
      JApolarity.apolar
        ((JMatchingData.testDirections r).map (fun v i => (v i : Residue)))
        (monomial e 1) := by
  rw [weights, weights_expansion_apolar _ (by simp) e he, cast_testDirectionSlots]

end

end IntegrableSystems.Variational.VBKP.ConjH.JFactorialWeights
