module

public import IntegrableSystems.Variational.VBKP.ConjH.FastPilot
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial semantics of the duplicate-preserving hit stream

The eleven coordinates are indexed in increasing decimal mask order
`0,1,2,3,4,5,6,8,9,10,12`. The positional key puts coordinate zero in
its least significant base-eight digit, as in `emit_pilot.py`'s `key`.

Every row tree defines a linear functional on actual multivariate polynomials:
its value on a monomial of degree at most five is the sum of all matching
labels at its encoded exponent. Higher degree monomials are sent to zero.
No ordering or table-correctness assumption is required for this definition.
The generic bridge retains every occurrence of a term and every row label.

The degree lookahead in `FastPilot.hitStream` is sound provided every term
of each remaining factor has positive degree. The implementation's terminal
case has no cutoff check; consequently the stateful bridge explicitly assumes
that the initial accumulator has degree at most five.

This module supplies no chart-entry checks and no selected matrix identities.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.HitPolynomial

open MvPolynomial
open FastPilot (Term Labels RowTree hitStream)

noncomputable section

/-- Exponents in the increasing-mask star-coordinate order. -/
abbrev Exponent := Fin 11 →₀ ℕ

/-- The residue field used by the saved certificate. -/
abbrev Residue := ZMod 31

/-- Actual star-coordinate polynomials, rather than encoded term streams. -/
abbrev Polynomial := MvPolynomial (Fin 11) Residue

/-- Positional exponent encoding; digit zero is least significant. -/
def encode (e : Exponent) : ℕ := ∑ i : Fin 11, e i * 8 ^ i.val

@[simp] theorem encode_zero : encode 0 = 0 := by simp [encode]

/-- Encoding respects addition even before imposing a no-carry bound. -/
@[simp] theorem encode_add (e f : Exponent) : encode (e + f) = encode e + encode f := by
  simp [encode, add_mul, Finset.sum_add_distrib]

/-- One occurrence of a coordinate contributes its positional weight. -/
@[simp] theorem encode_single (i : Fin 11) (n : ℕ) :
    encode (Finsupp.single i n) = n * 8 ^ i.val := by
  simp [encode, Finsupp.single_apply, mul_comm]

/-- The encoding agrees with the standard least-significant-digit-first API. -/
theorem encode_eq_ofDigits (e : Exponent) :
    encode e = Nat.ofDigits 8 (List.ofFn fun i : Fin 11 ↦ e i) := by
  simp only [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.get_ofFn,
    List.length_ofFn, Fin.val_cast, List.sum_ofFn, encode]
  rfl

/-- Base-eight encoding is injective when all exponent digits are below eight. -/
theorem encode_injective_of_digits {e f : Exponent}
    (he : ∀ i, e i < 8) (hf : ∀ i, f i < 8)
    (h : encode e = encode f) : e = f := by
  apply Finsupp.ext
  have hl : List.ofFn (fun i : Fin 11 ↦ e i) = List.ofFn (fun i : Fin 11 ↦ f i) := by
    apply Nat.ofDigits_inj_of_len_eq (b := 8) (by decide) (by simp)
    · exact List.forall_mem_ofFn_iff.mpr he
    · exact List.forall_mem_ofFn_iff.mpr hf
    · simpa only [← encode_eq_ofDigits] using h
  exact congrFun (List.ofFn_inj.mp hl)

/-- Total degree at most five prevents carries in every exponent lane. -/
theorem encode_injective {e f : Exponent} (he : e.degree ≤ 5) (hf : f.degree ≤ 5)
    (h : encode e = encode f) : e = f := by
  apply encode_injective_of_digits (h := h)
  · intro i; have := Finsupp.le_degree i e; omega
  · intro i; have := Finsupp.le_degree i f; omega

/-- Encoded equality detects precisely the same low-degree exponent. -/
theorem encode_eq_iff {e f : Exponent} (he : e.degree ≤ 5) (hf : f.degree ≤ 5) :
    encode e = encode f ↔ e = f := ⟨encode_injective he hf, congrArg encode⟩

/-- Sum the weights of every occurrence of a given row label. -/
def labelWeight (row : ℕ) (labels : Labels) : Residue :=
  (labels.map fun label ↦ if label.1 = row then (label.2 : Residue) else 0).sum

/-- Duplicate-inclusive sum of reduced hit coefficients in one row. -/
def rowSum (row : ℕ) (hits : List (ℕ × ℕ)) : Residue :=
  (hits.map fun hit ↦ if hit.1 = row then (hit.2 : Residue) else 0).sum

@[simp] theorem rowSum_nil (row : ℕ) : rowSum row [] = 0 := rfl

@[simp] theorem rowSum_append (row : ℕ) (xs ys : List (ℕ × ℕ)) :
    rowSum row (xs ++ ys) = rowSum row xs + rowSum row ys := by
  simp [rowSum]

/-- Flat mapping does not discard repeated contributions. -/
theorem rowSum_flatMap {α : Type*} (row : ℕ) (xs : List α)
    (f : α → List (ℕ × ℕ)) :
    rowSum row (xs.flatMap f) = (xs.map fun x ↦ rowSum row (f x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- At a leaf the row contribution is the scalar times all label weights. -/
theorem rowSum_leaf (row coefficient : ℕ) (labels : Labels) :
    rowSum row (labels.map fun label ↦ (label.1, coefficient * label.2 % 31)) =
      (coefficient : Residue) * labelWeight row labels := by
  induction labels with
  | nil => simp [rowSum, labelWeight]
  | cons label labels ih =>
    simp only [List.map_cons, rowSum, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [labelWeight, List.map_cons, List.sum_cons, mul_add]
    congr 1
    split_ifs <;> simp

/-- The coefficient assigned to a monomial by the row lookup functional. -/
def monomialWeight (tree : RowTree) (row : ℕ) (e : Exponent) : Residue :=
  if e.degree ≤ 5 then labelWeight row (tree.lookup (encode e)) else 0

/-- The semantic row map is linear over the residue field. -/
def rowFunctional (tree : RowTree) (row : ℕ) : Polynomial →ₗ[Residue] Residue :=
  (Finsupp.linearCombination Residue (monomialWeight tree row)).comp
    (AddMonoidAlgebra.coeffLinearEquiv Residue).toLinearMap

/-- The row map acts on an actual polynomial monomial with the specified cutoff. -/
@[simp] theorem rowFunctional_monomial (tree : RowTree) (row : ℕ)
    (e : Exponent) (c : Residue) :
    rowFunctional tree row (monomial e c) = c * monomialWeight tree row e := by
  change Finsupp.linearCombination Residue (monomialWeight tree row)
    (Finsupp.single e c) = _
  exact Finsupp.linearCombination_single Residue c e

/-- Terms strictly beyond the cutoff contribute zero, regardless of lookup data. -/
theorem rowFunctional_monomial_high (tree : RowTree) (row : ℕ)
    (e : Exponent) (c : Residue) (h : 5 < e.degree) :
    rowFunctional tree row (monomial e c) = 0 := by
  simp [monomialWeight, Nat.not_le_of_gt h]

/-- Polynomial truncation through degree five, using the standard homogeneous jets. -/
def truncateFive : Polynomial →ₗ[Residue] Polynomial :=
  ∑ d ∈ Finset.range 6, homogeneousComponent d

/-- Truncation changes no coefficient in degrees zero through five. -/
theorem coeff_truncateFive (p : Polynomial) (e : Exponent) :
    (truncateFive p).coeff e = if e.degree ≤ 5 then p.coeff e else 0 := by
  simp only [truncateFive, LinearMap.sum_apply, coeff_sum, coeff_homogeneousComponent]
  simp [Nat.lt_succ_iff]

/-- A directly usable no-loss statement for each coefficient below the cutoff. -/
theorem coeff_truncateFive_of_le (p : Polynomial) (e : Exponent) (h : e.degree ≤ 5) :
    (truncateFive p).coeff e = p.coeff e := by
  simp [coeff_truncateFive, h]

/-- Monomials below the cutoff survive unchanged; all others vanish. -/
theorem truncateFive_monomial (e : Exponent) (c : Residue) :
    truncateFive (monomial e c) = if e.degree ≤ 5 then monomial e c else 0 := by
  apply MvPolynomial.ext
  intro f
  by_cases h : e = f
  · subst f
    by_cases hd : e.degree ≤ 5 <;> simp [coeff_truncateFive, coeff_monomial, hd]
  · by_cases hd : e.degree ≤ 5 <;> simp [coeff_truncateFive, coeff_monomial, h, hd]

/-- The row functional sees exactly the standard polynomial jet through degree five. -/
theorem rowFunctional_truncateFive (tree : RowTree) (row : ℕ) (p : Polynomial) :
    rowFunctional tree row (truncateFive p) = rowFunctional tree row p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [truncateFive_monomial]
    by_cases h : e.degree ≤ 5
    · simp [h]
    · simp [h, monomialWeight]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Matching degrees and keys for a chosen interpretation of raw terms. -/
def Encoded (exponent : Term → Exponent) (t : Term) : Prop :=
  (exponent t).degree = t.1 ∧ encode (exponent t) = t.2.1

/-- A list may contain repeated monomials and unreduced coefficient literals. -/
def termPolynomial (exponent : Term → Exponent) (p : List Term) : Polynomial :=
  (p.map fun t ↦ monomial (exponent t) (t.2.2 : Residue)).sum

/-- The genuine polynomial product interpreted from all factor lists. -/
def productPolynomial (exponent : Term → Exponent) (ps : List (List Term)) : Polynomial :=
  (ps.map (termPolynomial exponent)).prod

@[simp] theorem productPolynomial_nil (exponent : Term → Exponent) :
    productPolynomial exponent [] = 1 := rfl

@[simp] theorem productPolynomial_cons (exponent : Term → Exponent)
    (p : List Term) (ps : List (List Term)) :
    productPolynomial exponent (p :: ps) =
      termPolynomial exponent p * productPolynomial exponent ps := rfl

/-- Distribute a polynomial accumulator over a factor's raw term list. -/
theorem monomial_mul_product_cons (exponent : Term → Exponent) (e : Exponent)
    (c : Residue) (p : List Term) (ps : List (List Term)) :
    monomial e c * productPolynomial exponent (p :: ps) =
      (p.map fun t ↦ monomial (e + exponent t) (c * (t.2.2 : Residue)) *
        productPolynomial exponent ps).sum := by
  simp only [productPolynomial_cons, ← mul_assoc, termPolynomial,
    ← List.sum_map_mul_left, ← List.sum_map_mul_right, monomial_mul_monomial]

/-- All factors are centered at the monomial level; no constant terms occur. -/
def Positive (exponent : Term → Exponent) (ps : List (List Term)) : Prop :=
  ∀ p ∈ ps, ∀ t ∈ p, 1 ≤ (exponent t).degree

/-- Lookahead pruning removes only contributions beyond degree five. -/
theorem rowFunctional_product_high (tree : RowTree) (row : ℕ)
    (exponent : Term → Exponent) (ps : List (List Term))
    (hp : Positive exponent ps) (e : Exponent) (c : Residue)
    (h : 5 < e.degree + ps.length) :
    rowFunctional tree row (monomial e c * productPolynomial exponent ps) = 0 := by
  induction ps generalizing e c with
  | nil =>
    simp only [productPolynomial_nil, mul_one, List.length_nil, add_zero] at h ⊢
    exact rowFunctional_monomial_high tree row e c h
  | cons p ps ih =>
    rw [monomial_mul_product_cons, map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    apply ih (fun q hq ↦ hp q (List.mem_cons_of_mem p hq))
    have htpos := hp p List.mem_cons_self t ht
    simp only [map_add, List.length_cons] at h ⊢
    omega

/-- Ordinary polynomial truncation kills a product as soon as the partial
monomial and the minimum remaining degrees exceed the cutoff. -/
theorem truncateFive_product_high (exponent : Term → Exponent)
    (ps : List (List Term)) (hp : Positive exponent ps) (e : Exponent) (c : Residue)
    (h : 5 < e.degree + ps.length) :
    truncateFive (monomial e c * productPolynomial exponent ps) = 0 := by
  induction ps generalizing e c with
  | nil =>
    simp only [productPolynomial_nil, mul_one, List.length_nil, add_zero] at h ⊢
    simp [truncateFive_monomial, Nat.not_le_of_gt h]
  | cons p ps ih =>
    rw [monomial_mul_product_cons, map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    apply ih (fun q hq ↦ hp q (List.mem_cons_of_mem p hq))
    have htpos := hp p List.mem_cons_self t ht
    simp only [map_add, List.length_cons] at h ⊢
    omega

/-- The exponent-level polynomial expansion using the very same lookahead rule.
It retains duplicates until polynomial addition combines them. -/
def prunedPolynomial (exponent : Term → Exponent) :
    List (List Term) → Exponent → Residue → Polynomial
  | [], e, c => monomial e c
  | p :: ps, e, c => (p.map fun t ↦
      if e.degree + (exponent t).degree + ps.length ≤ 5 then
        prunedPolynomial exponent ps (e + exponent t) (c * (t.2.2 : Residue))
      else 0).sum

/-- Pruning preserves the complete polynomial jet, independently of any row tree. -/
theorem truncateFive_prunedPolynomial (exponent : Term → Exponent)
    (ps : List (List Term)) (hp : Positive exponent ps) (e : Exponent) (c : Residue) :
    truncateFive (prunedPolynomial exponent ps e c) =
      truncateFive (monomial e c * productPolynomial exponent ps) := by
  induction ps generalizing e c with
  | nil => simp [prunedPolynomial]
  | cons p ps ih =>
    rw [prunedPolynomial, map_list_sum, monomial_mul_product_cons,
      map_list_sum]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply]
    have hprest : Positive exponent ps :=
      fun q hq ↦ hp q (List.mem_cons_of_mem p hq)
    split_ifs with hkeep
    · exact ih hprest _ _
    · rw [map_zero]
      symm
      apply truncateFive_product_high exponent ps hprest
      simp only [map_add]
      omega

/-- Every low-degree coefficient of the pruned expansion equals the coefficient
of the actual polynomial product, even when raw terms repeat or cancel. -/
theorem coeff_prunedPolynomial (exponent : Term → Exponent)
    (ps : List (List Term)) (hp : Positive exponent ps) (e f : Exponent)
    (c : Residue) (hf : f.degree ≤ 5) :
    (prunedPolynomial exponent ps e c).coeff f =
      (monomial e c * productPolynomial exponent ps).coeff f := by
  have h := congrArg (fun p : Polynomial ↦ p.coeff f)
    (truncateFive_prunedPolynomial exponent ps hp e c)
  simpa only [coeff_truncateFive_of_le _ _ hf] using h

/-- The main stateful bridge. The hypotheses express only term interpretation
and centeredness; they contain no assertion about a matrix or chart table. -/
theorem hitStream_eq_functional (tree : RowTree) (row : ℕ)
    (exponent : Term → Exponent) (ps : List (List Term))
    (he : ∀ p ∈ ps, ∀ t ∈ p, Encoded exponent t)
    (hp : Positive exponent ps) (e : Exponent) (coefficient : ℕ) (hd : e.degree ≤ 5) :
    rowSum row (hitStream tree ps e.degree (encode e) coefficient) =
      rowFunctional tree row
        (monomial e (coefficient : Residue) * productPolynomial exponent ps) := by
  induction ps generalizing e coefficient with
  | nil =>
    simp [hitStream, rowSum_leaf, monomialWeight, hd]
  | cons p ps ih =>
    rw [monomial_mul_product_cons, map_list_sum]
    simp only [hitStream, rowSum_flatMap, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    obtain ⟨hdeg, hkey⟩ := he p List.mem_cons_self t ht
    have herest : ∀ q ∈ ps, ∀ t ∈ q, Encoded exponent t :=
      fun q hq ↦ he q (List.mem_cons_of_mem p hq)
    have hprest : Positive exponent ps :=
      fun q hq ↦ hp q (List.mem_cons_of_mem p hq)
    split_ifs with hkeep
    · have hbound : (e + exponent t).degree ≤ 5 := by simp only [map_add]; omega
      have hrec := ih herest hprest (e + exponent t)
        (coefficient * t.2.2 % 31) hbound
      simpa only [map_add, encode_add, hdeg, hkey, ZMod.natCast_mod,
        Nat.cast_mul, Function.comp_apply] using hrec
    · simp only [rowSum_nil]
      symm
      apply rowFunctional_product_high tree row exponent ps hprest
      simp only [map_add]
      omega

/-- At the initial state, the complete duplicate-inclusive row sum is exactly
the lookup functional on the genuine product polynomial. -/
theorem hitStream_product (tree : RowTree) (row : ℕ)
    (exponent : Term → Exponent) (ps : List (List Term))
    (he : ∀ p ∈ ps, ∀ t ∈ p, Encoded exponent t)
    (hp : Positive exponent ps) :
    rowSum row (hitStream tree ps 0 0 1) =
      rowFunctional tree row (productPolynomial exponent ps) := by
  simpa using hitStream_eq_functional tree row exponent ps he hp 0 1 (by simp)

/-- Initial scalar weights, including face signs, multiply the actual product. -/
theorem hitStream_product_scaled (tree : RowTree) (row coefficient : ℕ)
    (exponent : Term → Exponent) (ps : List (List Term))
    (he : ∀ p ∈ ps, ∀ t ∈ p, Encoded exponent t)
    (hp : Positive exponent ps) :
    rowSum row (hitStream tree ps 0 0 coefficient) =
      (coefficient : Residue) * rowFunctional tree row (productPolynomial exponent ps) := by
  have h := hitStream_eq_functional tree row exponent ps he hp 0 coefficient (by simp)
  simpa only [map_zero, encode_zero, monomial_zero', C_mul', map_smul,
    smul_eq_mul] using h

/-- The stream computes the same functional after ordinary polynomial truncation. -/
theorem hitStream_truncateFive (tree : RowTree) (row : ℕ)
    (exponent : Term → Exponent) (ps : List (List Term))
    (he : ∀ p ∈ ps, ∀ t ∈ p, Encoded exponent t)
    (hp : Positive exponent ps) :
    rowSum row (hitStream tree ps 0 0 1) =
      rowFunctional tree row (truncateFive (productPolynomial exponent ps)) := by
  rw [rowFunctional_truncateFive, hitStream_product tree row exponent ps he hp]

end

end IntegrableSystems.Variational.VBKP.ConjH.HitPolynomial
