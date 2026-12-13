module

public import Mathlib.Tactic
public import Mathlib.Algebra.Field.Basic

/-!
# Linear census formula (V-BKP Track 4, N10)

For the linear rule `ℓ_{p,q,r}` with `pqr ≠ 0` over a field `K` of characteristic `≠ 2`,
the number of 8-point Lagrangian 3-forms modulo trivial is

  `N(p,q,r) = [p+q=0] + [q+r=0] + [p+r=0 ∧ (p=q ∨ q=r)]`.

This equals 2 at exactly three projective points `[1:-1:1]`, `[1:1:-1]`, `[1:-1:-1]`,
equals 1 on the two lines `p+q=0` and `q+r=0` away from the special points,
and equals 0 generically.

## Scope

This file formalizes the *counting rule* `N(p,q,r)` as a function of `(p,q,r)` and proves
its case analysis (bounds, level sets, symmetries). It does **not** prove that `N(p,q,r)`
counts Lagrangian 3-form classes; that identification is the content of the V-BKP audit
(N10) and is not claimed here.

## Main results

* `linearCensusCount_le_two` : `N ≤ 2` when `pqr ≠ 0` and `2 ≠ 0`.
* `linearCensusCount_eq_two_iff` : `N = 2` exactly at the three special projective points.
* `linearCensusCount_eq_one_iff` : `N = 1` on the two lines away from the special points.
* `linearCensusCount_eq_zero_iff` : `N = 0` off the three conditions.
* `linearCensusCount_rev` : direction-reversal symmetry `N(r,q,p) = N(p,q,r)`.
* `linearCensusCount_scale` : projective invariance `N(cp,cq,cr) = N(p,q,r)` for `c ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.LinearCensusFormula

variable {K : Type*} [Field K] [DecidableEq K]

/-- The census count for `ℓ_{p,q,r}`: number of independent Lagrangian 3-form classes. -/
def linearCensusCount (p q r : K) : ℕ :=
  (if p + q = 0 then 1 else 0) +
  (if q + r = 0 then 1 else 0) +
  (if p + r = 0 ∧ (p = q ∨ q = r) then 1 else 0)

/-- The disjunction of the three special projective points `[1:-1:1]`, `[1:1:-1]`,
`[1:-1:-1]`, written in affine form. -/
def IsSpecial (p q r : K) : Prop :=
  (p = -q ∧ q = -r) ∨ (p = q ∧ q = -r) ∨ (p = -q ∧ q = r)

section Arithmetic

/-! ### Elementary field arithmetic used in the case analysis -/

omit [DecidableEq K] in
lemma left_ne_zero_of_triple {p q r : K} (hpqr : p * q * r ≠ 0) : p ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul hpqr)

omit [DecidableEq K] in
lemma mid_ne_zero_of_triple {p q r : K} (hpqr : p * q * r ≠ 0) : q ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul hpqr)

omit [DecidableEq K] in
lemma right_ne_zero_of_triple {p q r : K} (hpqr : p * q * r ≠ 0) : r ≠ 0 :=
  right_ne_zero_of_mul hpqr

omit [DecidableEq K] in
/-- In characteristic `≠ 2`, `2 * x = 0` forces `x = 0`. -/
lemma eq_zero_of_two_mul_eq_zero {x : K} (h2 : (2 : K) ≠ 0) (h : 2 * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left h2

omit [DecidableEq K] in
/-- The three linear conditions `p+q = 0`, `q+r = 0`, `p+r = 0` cannot hold together
when `q ≠ 0` and `2 ≠ 0`. -/
lemma not_all_three {p q r : K} (hq : q ≠ 0) (h2 : (2 : K) ≠ 0)
    (h₁ : p + q = 0) (h₂ : q + r = 0) (h₃ : p + r = 0) : False := by
  have h : (2 : K) * q = 0 := by linear_combination h₁ + h₂ - h₃
  exact hq (eq_zero_of_two_mul_eq_zero h2 h)

omit [DecidableEq K] in
/-- `p + q = 0` and `p = q` force `p = 0` in characteristic `≠ 2`. -/
lemma not_add_eq_zero_of_eq {p q : K} (hp : p ≠ 0) (h2 : (2 : K) ≠ 0)
    (h : p + q = 0) (e : p = q) : False := by
  have h' : (2 : K) * p = 0 := by linear_combination h + e
  exact hp (eq_zero_of_two_mul_eq_zero h2 h')

omit [DecidableEq K] in
/-- The third condition forces one of the first two: if `p + r = 0` and `p = q`
then `q + r = 0`; if `p + r = 0` and `q = r` then `p + q = 0`. -/
lemma first_or_second_of_third {p q r : K} (h : p + r = 0 ∧ (p = q ∨ q = r)) :
    p + q = 0 ∨ q + r = 0 := by
  rcases h with ⟨h₃, e | e⟩
  · right
    linear_combination h₃ - e
  · left
    linear_combination h₃ + e

end Arithmetic

section Indicators

/-! ### Unfolding lemmas for the indicator sum -/

/-- An active `0/1` indicator. -/
lemma indicator_pos {P : Prop} [Decidable P] (h : P) : (if P then 1 else 0 : ℕ) = 1 := by
  simp [h]

/-- An inactive `0/1` indicator. -/
lemma indicator_neg {P : Prop} [Decidable P] (h : ¬P) : (if P then 1 else 0 : ℕ) = 0 := by
  simp [h]

lemma linearCensusCount_def (p q r : K) :
    linearCensusCount p q r =
      (if p + q = 0 then 1 else 0) +
      (if q + r = 0 then 1 else 0) +
      (if p + r = 0 ∧ (p = q ∨ q = r) then 1 else 0) := rfl

/-- Crude bound without hypotheses: at most three indicators are active. -/
lemma linearCensusCount_le_three (p q r : K) : linearCensusCount p q r ≤ 3 := by
  unfold linearCensusCount
  split_ifs <;> omega

/-- The count is positive iff one of the two line conditions holds; the third
condition never holds on its own. No nondegeneracy hypothesis is needed. -/
theorem linearCensusCount_pos_iff {p q r : K} :
    0 < linearCensusCount p q r ↔ p + q = 0 ∨ q + r = 0 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h₃ : ¬(p + r = 0 ∧ (p = q ∨ q = r)) := fun h₃ => by
      rcases first_or_second_of_third h₃ with h' | h'
      · exact hn.1 h'
      · exact hn.2 h'
    unfold linearCensusCount at h
    rw [indicator_neg hn.1, indicator_neg hn.2, indicator_neg h₃] at h
    omega
  · rintro (h | h)
    · unfold linearCensusCount
      rw [indicator_pos h]
      omega
    · unfold linearCensusCount
      rw [indicator_pos h]
      omega

end Indicators

section MainTheorems

/-! ### Theorem 1: the count is at most two -/

theorem linearCensusCount_le_two {p q r : K}
    (hpqr : p * q * r ≠ 0) (h2 : (2 : K) ≠ 0) :
    linearCensusCount p q r ≤ 2 := by
  have hq := mid_ne_zero_of_triple hpqr
  unfold linearCensusCount
  split_ifs with a b c
  · exact (not_all_three hq h2 a b c.1).elim
  all_goals omega

/-! ### Theorem 2: the count is two exactly at the special points -/

theorem linearCensusCount_eq_two_iff {p q r : K}
    (hpqr : p * q * r ≠ 0) (h2 : (2 : K) ≠ 0) :
    linearCensusCount p q r = 2 ↔
      (p = -q ∧ q = -r) ∨ (p = q ∧ q = -r) ∨ (p = -q ∧ q = r) := by
  have hp := left_ne_zero_of_triple hpqr
  have hq := mid_ne_zero_of_triple hpqr
  constructor
  · intro h
    unfold linearCensusCount at h
    split_ifs at h <;> try omega
    · -- indicators (1,2)
      exact Or.inl ⟨eq_neg_of_add_eq_zero_left ‹p + q = 0›,
        eq_neg_of_add_eq_zero_left ‹q + r = 0›⟩
    · -- indicators (1,3)
      have a : p + q = 0 := ‹_›
      rcases ‹p + r = 0 ∧ (p = q ∨ q = r)› with ⟨_, e | e⟩
      · exact (not_add_eq_zero_of_eq hp h2 a e).elim
      · exact Or.inr (Or.inr ⟨eq_neg_of_add_eq_zero_left a, e⟩)
    · -- indicators (2,3)
      have b : q + r = 0 := ‹_›
      rcases ‹p + r = 0 ∧ (p = q ∨ q = r)› with ⟨_, e | e⟩
      · exact Or.inr (Or.inl ⟨e, eq_neg_of_add_eq_zero_left b⟩)
      · exact (not_add_eq_zero_of_eq hq h2 b e).elim
  · rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)
    · -- the point `[1:-1:1]`
      have h₁ : p + q = 0 := by rw [e₁]; ring
      have h₂ : q + r = 0 := by rw [e₂]; ring
      have h₃ : ¬(p + r = 0 ∧ (p = q ∨ q = r)) := fun h => not_all_three hq h2 h₁ h₂ h.1
      unfold linearCensusCount
      rw [indicator_pos h₁, indicator_pos h₂, indicator_neg h₃]
    · -- the point `[1:1:-1]`
      have h₁ : ¬(p + q = 0) := fun h => by
        have h' : (2 : K) * q = 0 := by linear_combination h - e₁
        exact hq (eq_zero_of_two_mul_eq_zero h2 h')
      have h₂ : q + r = 0 := by rw [e₂]; ring
      have h₃ : p + r = 0 ∧ (p = q ∨ q = r) :=
        ⟨by linear_combination e₁ + e₂, Or.inl e₁⟩
      unfold linearCensusCount
      rw [indicator_neg h₁, indicator_pos h₂, indicator_pos h₃]
    · -- the point `[1:-1:-1]`
      have h₁ : p + q = 0 := by rw [e₁]; ring
      have h₂ : ¬(q + r = 0) := fun h => by
        have h' : (2 : K) * q = 0 := by linear_combination h + e₂
        exact hq (eq_zero_of_two_mul_eq_zero h2 h')
      have h₃ : p + r = 0 ∧ (p = q ∨ q = r) :=
        ⟨by linear_combination e₁ - e₂, Or.inr e₂⟩
      unfold linearCensusCount
      rw [indicator_pos h₁, indicator_neg h₂, indicator_pos h₃]

/-- `linearCensusCount_eq_two_iff` phrased with `IsSpecial`. -/
theorem linearCensusCount_eq_two_iff_isSpecial {p q r : K}
    (hpqr : p * q * r ≠ 0) (h2 : (2 : K) ≠ 0) :
    linearCensusCount p q r = 2 ↔ IsSpecial p q r :=
  linearCensusCount_eq_two_iff hpqr h2

/-! ### Theorem 3: the count is one on the lines away from the special points -/

theorem linearCensusCount_eq_one_iff {p q r : K}
    (hpqr : p * q * r ≠ 0) (h2 : (2 : K) ≠ 0) :
    linearCensusCount p q r = 1 ↔
      (p + q = 0 ∨ q + r = 0) ∧
      ¬((p = -q ∧ q = -r) ∨ (p = q ∧ q = -r) ∨ (p = -q ∧ q = r)) := by
  rw [← linearCensusCount_pos_iff, ← linearCensusCount_eq_two_iff hpqr h2]
  have hle := linearCensusCount_le_two hpqr h2
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · rintro ⟨h₁, h₂⟩
    omega

/-! ### Theorem 4: the count vanishes off the three conditions -/

theorem linearCensusCount_eq_zero_iff {p q r : K} :
    linearCensusCount p q r = 0 ↔
      p + q ≠ 0 ∧ q + r ≠ 0 ∧ ¬(p + r = 0 ∧ (p = q ∨ q = r)) := by
  unfold linearCensusCount
  split_ifs with a b c <;> simp_all

/-! ### Theorem 5: direction-reversal symmetry -/

theorem linearCensusCount_rev (p q r : K) :
    linearCensusCount r q p = linearCensusCount p q r := by
  have h₁ : (r + q = 0) ↔ (q + r = 0) := by rw [add_comm]
  have h₂ : (q + p = 0) ↔ (p + q = 0) := by rw [add_comm]
  have h₃ : (r + p = 0 ∧ (r = q ∨ q = p)) ↔ (p + r = 0 ∧ (p = q ∨ q = r)) := by
    rw [add_comm r p, @eq_comm _ r q, @eq_comm _ q p, or_comm]
  unfold linearCensusCount
  simp only [h₁, h₂, h₃]
  omega

/-! ### Theorem 6: projective (scaling) invariance -/

theorem linearCensusCount_scale {p q r : K} (c : K) (hc : c ≠ 0) :
    linearCensusCount (c * p) (c * q) (c * r) = linearCensusCount p q r := by
  have hsum : ∀ x y : K, (c * x + c * y = 0) ↔ (x + y = 0) := fun x y => by
    rw [← mul_add, mul_eq_zero]
    simp [hc]
  have heq : ∀ x y : K, (c * x = c * y) ↔ (x = y) := fun x y => mul_right_inj' hc
  unfold linearCensusCount
  simp only [hsum, heq]

end MainTheorems

section SpecialPoints

/-! ### Evaluation at the three special projective points and on the lines -/

/-- At `[1:-1:1]` the count is 2. -/
theorem linearCensusCount_special_a (h2 : (2 : K) ≠ 0) :
    linearCensusCount (1 : K) (-1) 1 = 2 := by
  rw [linearCensusCount_eq_two_iff (by simp) h2]
  left
  constructor <;> ring

/-- At `[1:1:-1]` the count is 2. -/
theorem linearCensusCount_special_b (h2 : (2 : K) ≠ 0) :
    linearCensusCount (1 : K) 1 (-1) = 2 := by
  rw [linearCensusCount_eq_two_iff (by simp) h2]
  right; left
  constructor <;> ring

/-- At `[1:-1:-1]` the count is 2. -/
theorem linearCensusCount_special_c (h2 : (2 : K) ≠ 0) :
    linearCensusCount (1 : K) (-1) (-1) = 2 := by
  rw [linearCensusCount_eq_two_iff (by simp) h2]
  right; right
  constructor <;> ring

/-- Projective form of the special points: for any `t ≠ 0`, the count at
`(t, -t, t)`, `(t, t, -t)`, `(t, -t, -t)` is 2. -/
theorem linearCensusCount_special_scaled (h2 : (2 : K) ≠ 0) {t : K} (ht : t ≠ 0) :
    linearCensusCount t (-t) t = 2 ∧
    linearCensusCount t t (-t) = 2 ∧
    linearCensusCount t (-t) (-t) = 2 := by
  have e₁ : linearCensusCount t (-t) t = linearCensusCount (1 : K) (-1) 1 := by
    have h := linearCensusCount_scale (p := (1 : K)) (q := -1) (r := 1) t ht
    simpa using h
  have e₂ : linearCensusCount t t (-t) = linearCensusCount (1 : K) 1 (-1) := by
    have h := linearCensusCount_scale (p := (1 : K)) (q := 1) (r := -1) t ht
    simpa using h
  have e₃ : linearCensusCount t (-t) (-t) = linearCensusCount (1 : K) (-1) (-1) := by
    have h := linearCensusCount_scale (p := (1 : K)) (q := -1) (r := -1) t ht
    simpa using h
  exact ⟨e₁ ▸ linearCensusCount_special_a h2, e₂ ▸ linearCensusCount_special_b h2,
    e₃ ▸ linearCensusCount_special_c h2⟩

/-- Generic points: if neither line condition holds, the count is zero. -/
theorem linearCensusCount_eq_zero_of_generic {p q r : K}
    (h₁ : p + q ≠ 0) (h₂ : q + r ≠ 0) :
    linearCensusCount p q r = 0 := by
  have hpos : ¬(0 < linearCensusCount p q r) := by
    rw [linearCensusCount_pos_iff]
    rintro (h | h)
    · exact h₁ h
    · exact h₂ h
  omega

/-- The count takes only the values 0, 1, 2 in the nondegenerate regime. -/
theorem linearCensusCount_mem {p q r : K}
    (hpqr : p * q * r ≠ 0) (h2 : (2 : K) ≠ 0) :
    linearCensusCount p q r = 0 ∨ linearCensusCount p q r = 1 ∨
      linearCensusCount p q r = 2 := by
  have := linearCensusCount_le_two hpqr h2
  omega

/-- The special set is invariant under direction reversal `(p,q,r) ↦ (r,q,p)`. -/
theorem isSpecial_rev {p q r : K} (hpqr : p * q * r ≠ 0) (h2 : (2 : K) ≠ 0) :
    IsSpecial r q p ↔ IsSpecial p q r := by
  have hrqp : r * q * p ≠ 0 := by
    have : r * q * p = p * q * r := by ring
    rw [this]; exact hpqr
  rw [← linearCensusCount_eq_two_iff_isSpecial hrqp h2,
    ← linearCensusCount_eq_two_iff_isSpecial hpqr h2, linearCensusCount_rev]

end SpecialPoints

end IntegrableSystems.Variational.VBKP.LinearCensusFormula
