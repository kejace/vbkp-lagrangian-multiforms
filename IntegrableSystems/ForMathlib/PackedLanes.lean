module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Sound packed residue checks

The executable check uses twenty-bit lanes and modulus 31. It requires both exact
whole-word divisibility and a fifteen-bit mask on the quotient. The mask prevents
multiplication by 31 from carrying between lanes. Whole-word divisibility alone
would not imply the entrywise statement.

All arithmetic lemmas apply to arbitrary words satisfying their stated guards.
No particular matrix, polynomial producer, or certificate data is assumed here.
The weighted-sum results allow duplicate hits and justify the bound of 1,024 hits,
each with scalar at most 30 and packed entry at most 31, plus diagonal correction 30.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace PackedLanes

/-- A mask with `lanes` copies of `cap`, separated by `bits` bits. -/
def laneMask (bits cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cap + 2 ^ bits * laneMask bits cap n

/-- The `i`th base-`2^bits` digit, numbered from the least significant digit. -/
def lane (bits x i : ℕ) : ℕ := x / (2 ^ bits) ^ i % 2 ^ bits

/-- Split a five-bit packed word into one of four groups of twenty-bit lanes. -/
def group (lanes g x : ℕ) : ℕ := (x >>> (5 * g)) &&& laneMask 20 31 lanes

/-- Extract the low five bits of each twenty-bit lane using arithmetic recursion.
This has one recursion step per lane, rather than one step per bit. -/
def lowLanes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 32 + 2 ^ 20 * lowLanes n (x / 2 ^ 20)

/-- Arithmetic implementation of the original five-bit group extraction. -/
def fastGroup (n g x : ℕ) : ℕ := lowLanes n (x / 2 ^ (5 * g))

/-- The check includes the essential quotient mask, as well as divisibility by 31. -/
def laneCheck (lanes s : ℕ) : Bool :=
  s % 31 == 0 && ((s / 31) &&& laneMask 20 32767 lanes == s / 31)

@[simp] theorem laneMask_zero (bits cap : ℕ) : laneMask bits cap 0 = 0 := rfl

@[simp] theorem laneMask_succ (bits cap n : ℕ) :
    laneMask bits cap (n + 1) = cap + 2 ^ bits * laneMask bits cap n := rfl

@[simp] theorem lane_zero (bits x : ℕ) : lane bits x 0 = x % 2 ^ bits := by
  simp [lane]

@[simp] theorem lane_zero_word (bits i : ℕ) : lane bits 0 i = 0 := by
  simp [lane]

/-- Advancing one lane is division by its base. -/
theorem lane_succ (bits x i : ℕ) :
    lane bits x (i + 1) = lane bits (x / 2 ^ bits) i := by
  simp only [lane, pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (2 ^ bits) ((2 ^ bits) ^ i)]

/-- Truncating above a lane preserves that lane. This justifies omitting a final
relation lane on column blocks where the relation is not requested. -/
theorem lane_mod_prefix (bits x n i : ℕ) (hi : i < n) :
    lane bits (x % (2 ^ bits) ^ n) i = lane bits x i := by
  have he : n = i + (n - i) := by omega
  have hd : 2 ^ bits ∣ (2 ^ bits) ^ (n - i) := dvd_pow_self _ (by omega)
  unfold lane
  conv_lhs => rw [he, pow_add]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

/-- Taking a lane commutes with bitwise intersection. -/
theorem lane_and (bits x y i : ℕ) :
    lane bits (x &&& y) i = lane bits x i &&& lane bits y i := by
  simp only [lane, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- The low digit of a separated mask is exactly its cap, when the cap fits. -/
theorem laneMask_mod (bits cap n : ℕ) (hcap : cap < 2 ^ bits) :
    laneMask bits cap (n + 1) % 2 ^ bits = cap := by
  simp [laneMask, Nat.add_mod, Nat.mod_eq_of_lt hcap]

/-- Removing the low digit removes one copy of the mask. -/
theorem laneMask_div (bits cap n : ℕ) (hcap : cap < 2 ^ bits) :
    laneMask bits cap (n + 1) / 2 ^ bits = laneMask bits cap n := by
  rw [laneMask_succ, Nat.add_mul_div_left _ _ (by positivity)]
  simp [Nat.div_eq_of_lt hcap]

/-- The repeated mask equals the displayed geometric sum times its cap. -/
theorem laneMask_eq_sum (bits cap n : ℕ) :
    laneMask bits cap n = cap * ∑ i ∈ Finset.range n, 2 ^ (bits * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [laneMask_succ, ih]
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, Nat.mul_succ, pow_add]
    simp_rw [Nat.mul_add, Nat.mul_one, Finset.mul_sum]
    rw [Nat.add_comm cap]
    apply congrArg (fun z ↦ z + cap)
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Each retained digit is exactly the cap. -/
theorem lane_laneMask (bits cap n i : ℕ) (hcap : cap < 2 ^ bits) (hi : i < n) :
    lane bits (laneMask bits cap n) i = cap := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simpa only [lane_zero] using laneMask_mod bits cap n hcap
    | succ i =>
      rw [lane_succ, laneMask_div bits cap n hcap]
      exact ih i (by omega)

/-- A masked word has no low digit above the mask cap. -/
theorem masked_mod_le (bits cap n x : ℕ) (hcap : cap < 2 ^ bits)
    (hx : x &&& laneMask bits cap (n + 1) = x) : x % 2 ^ bits ≤ cap := by
  have h := congrArg (fun z ↦ z % 2 ^ bits) hx
  rw [Nat.and_mod_two_pow, laneMask_mod bits cap n hcap] at h
  rw [← h]
  exact Nat.and_le_right

/-- The tail of a masked word obeys the shorter mask. -/
theorem masked_div (bits cap n x : ℕ) (hcap : cap < 2 ^ bits)
    (hx : x &&& laneMask bits cap (n + 1) = x) :
    (x / 2 ^ bits) &&& laneMask bits cap n = x / 2 ^ bits := by
  have h := congrArg (fun z ↦ z / 2 ^ bits) hx
  rwa [Nat.and_div_two_pow, laneMask_div bits cap n hcap] at h

/-- A word masked by zero is zero. -/
theorem masked_zero (bits cap x : ℕ) (hx : x &&& laneMask bits cap 0 = x) : x = 0 := by
  simpa using hx.symm

/-- Every digit of a masked word is bounded, including digits beyond the mask. -/
theorem masked_lane_le (bits cap n x i : ℕ) (hcap : cap < 2 ^ bits)
    (hx : x &&& laneMask bits cap n = x) : lane bits x i ≤ cap := by
  induction n generalizing x i with
  | zero => simp [masked_zero bits cap x hx]
  | succ n ih =>
    cases i with
    | zero => simpa only [lane_zero] using masked_mod_le bits cap n x hcap hx
    | succ i =>
      rw [lane_succ]
      exact ih (x / 2 ^ bits) i (masked_div bits cap n x hcap hx)

/-- A word is unchanged by applying its mask again. -/
theorem group_masked (lanes g x : ℕ) :
    group lanes g x &&& laneMask 20 31 lanes = group lanes g x := by
  simp only [group, Nat.and_assoc, Nat.and_self]

/-- Every entry extracted into a group is at most 31. -/
theorem group_lane_le (lanes g x i : ℕ) : lane 20 (group lanes g x) i ≤ 31 :=
  masked_lane_le 20 31 lanes (group lanes g x) i (by decide)
    (group_masked lanes g x)

/-- Extraction recovers the intended five-bit matrix digit in every retained lane. -/
theorem group_lane (n g x i : ℕ) (hi : i < n) :
    lane 20 (group n g x) i = x / 2 ^ (5 * (4 * i + g)) % 32 := by
  unfold group
  rw [lane_and, lane_laneMask 20 31 n i (by decide) hi]
  simp only [lane, Nat.shiftRight_eq_div_pow]
  change ((x / 2 ^ (5 * g) / (2 ^ 20) ^ i) % 2 ^ 20) &&& (2 ^ 5 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num : 32 ∣ 2 ^ 20)]
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add]
  congr 3
  omega

/-- Arithmetic extraction agrees exactly with the original bitwise mask,
for arbitrary natural inputs and any number of retained lanes. -/
theorem lowLanes_eq (n x : ℕ) :
    lowLanes n x = x &&& laneMask 20 31 n := by
  induction n generalizing x with
  | zero => simp [lowLanes]
  | succ n ih =>
    have hx : x % 32 < 2 ^ 20 := lt_trans (Nat.mod_lt x (by decide)) (by decide)
    apply Nat.ext_div_mod (n := 2 ^ 20)
    · rw [Nat.and_div_two_pow, laneMask_div 20 31 n (by decide)]
      rw [lowLanes, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx,
        Nat.zero_add]
      exact ih _
    · rw [Nat.and_mod_two_pow, laneMask_mod 20 31 n (by decide)]
      change (x % 32 + 2 ^ 20 * lowLanes n (x / 2 ^ 20)) % 2 ^ 20 =
        (x % 2 ^ 20) &&& (2 ^ 5 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (by norm_num : 32 ∣ 2 ^ 20)]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- The faster extractor preserves the original group's exact natural value.
It is an implementation change; no checker guard or theorem statement changes. -/
theorem fastGroup_eq (n g x : ℕ) : fastGroup n g x = group n g x := by
  simp only [fastGroup, lowLanes_eq, group, Nat.shiftRight_eq_div_pow]

/-- A word with only one cap digit obeys the repeated cap mask.
This provides the diagonal-correction guard without checking individual entries. -/
theorem single_lane_masked (bits cap n j : ℕ) (hcap : cap < 2 ^ bits) (hj : j < n) :
    (cap * (2 ^ bits) ^ j) &&& laneMask bits cap n = cap * (2 ^ bits) ^ j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    let x := cap * (2 ^ bits) ^ j
    have hx := Nat.mod_add_div x (2 ^ bits)
    have ha := Nat.mod_add_div (x &&& laneMask bits cap (n + 1)) (2 ^ bits)
    have hmod : (x &&& laneMask bits cap (n + 1)) % 2 ^ bits = x % 2 ^ bits := by
      rw [Nat.and_mod_two_pow, laneMask_mod bits cap n hcap]
      cases j with
      | zero => simp [x, Nat.mod_eq_of_lt hcap]
      | succ j => simp [x, pow_succ, Nat.mul_mod]
    have hdiv : (x &&& laneMask bits cap (n + 1)) / 2 ^ bits = x / 2 ^ bits := by
      rw [Nat.and_div_two_pow, laneMask_div bits cap n hcap]
      cases j with
      | zero => simp [x, Nat.div_eq_of_lt hcap]
      | succ j =>
        have heq : cap * (2 ^ bits) ^ (j + 1) / 2 ^ bits = cap * (2 ^ bits) ^ j := by
          rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_left _ (by positivity)]
        simp only [x, heq]
        exact ih j (by omega)
    change x &&& laneMask bits cap (n + 1) = x
    rw [hmod, hdiv] at ha
    exact ha.symm.trans hx

/-- A word supported in a single lane decodes to that digit and zero elsewhere. -/
theorem lane_single (bits cap j i : ℕ) (hcap : cap < 2 ^ bits) :
    lane bits (cap * (2 ^ bits) ^ j) i = if i = j then cap else 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp [lane_zero, Nat.mod_eq_of_lt hcap]
    | succ i => simp [lane_succ, Nat.div_eq_of_lt hcap]
  | succ j ih =>
    cases i with
    | zero => simp [lane_zero, pow_succ, Nat.mul_mod]
    | succ i =>
      rw [lane_succ]
      have heq : cap * (2 ^ bits) ^ (j + 1) / 2 ^ bits = cap * (2 ^ bits) ^ j := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_left _ (by positivity)]
      rw [heq, ih]
      simp

/-- One head digit cannot produce a carry if its product is below the base. -/
theorem mul_split (bits a x : ℕ) (h : a * (x % 2 ^ bits) < 2 ^ bits) :
    (a * x) % 2 ^ bits = a * (x % 2 ^ bits) ∧
      (a * x) / 2 ^ bits = a * (x / 2 ^ bits) := by
  have heq : a * x = a * (x % 2 ^ bits) + 2 ^ bits * (a * (x / 2 ^ bits)) := by
    calc
      a * x = a * (x % 2 ^ bits + 2 ^ bits * (x / 2 ^ bits)) :=
        congrArg (fun y ↦ a * y) (Nat.mod_add_div x (2 ^ bits)).symm
      _ = _ := by ring
  rw [heq]
  constructor
  · simp [Nat.add_mod, Nat.mod_eq_of_lt h]
  · rw [Nat.add_mul_div_left _ _ (by positivity)]
    simp [Nat.div_eq_of_lt h]

/-- A bounded quotient mask prevents carries in multiplication in every lane.
The hypotheses are precisely a cap fitting its lane, a masked input, and a
strict bound on the product of the scalar and the cap. -/
theorem lane_mul_of_mask (bits cap n a x : ℕ)
    (hcap : cap < 2 ^ bits) (hprod : a * cap < 2 ^ bits)
    (hx : x &&& laneMask bits cap n = x) (i : ℕ) :
    lane bits (a * x) i = a * lane bits x i := by
  induction n generalizing x i with
  | zero => simp [masked_zero bits cap x hx]
  | succ n ih =>
    have hhead : a * (x % 2 ^ bits) < 2 ^ bits :=
      lt_of_le_of_lt (Nat.mul_le_mul_left a (masked_mod_le bits cap n x hcap hx)) hprod
    have hs := mul_split bits a x hhead
    cases i with
    | zero => simpa only [lane_zero] using hs.1
    | succ i =>
      rw [lane_succ, hs.2, lane_succ]
      exact ih (x / 2 ^ bits) (masked_div bits cap n x hcap hx) i

/-- The checker gives exact whole-word multiplication and a valid mask. -/
theorem laneCheck_spec (n s : ℕ) (h : laneCheck n s = true) :
    s = 31 * (s / 31) ∧ (s / 31) &&& laneMask 20 32767 n = s / 31 := by
  simp only [laneCheck, Bool.and_eq_true, beq_iff_eq] at h
  constructor
  · have hs := Nat.mod_add_div s 31
    omega
  · exact h.2

/-- Successful checking implies each base-`2^20` digit is a multiple of 31.
This theorem includes all lanes, including zero lanes past the stated mask. -/
theorem laneCheck_sound (n s : ℕ) (h : laneCheck n s = true) (i : ℕ) :
    31 ∣ lane 20 s i := by
  obtain ⟨hs, hm⟩ := laneCheck_spec n s h
  rw [hs, lane_mul_of_mask 20 32767 n 31 (s / 31) (by decide) (by decide) hm i]
  exact dvd_mul_right 31 _

/-- The checker supplies the exact quotient digit, without modular ambiguity. -/
theorem laneCheck_digit (n s : ℕ) (h : laneCheck n s = true) (i : ℕ) :
    lane 20 s i = 31 * lane 20 (s / 31) i := by
  obtain ⟨hs, hm⟩ := laneCheck_spec n s h
  conv_lhs => rw [hs]
  exact lane_mul_of_mask 20 32767 n 31 (s / 31) (by decide) (by decide) hm i

/-- The standard hit guard leaves a positive margin below a twenty-bit lane. -/
theorem hit_bound : 1024 * 30 * 31 + 30 < 2 ^ 20 := by decide

/-- Sum of weighted words. Repeated entries are allowed and counted separately. -/
def weightedSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | t :: ts => t.1 * t.2 + weightedSum ts

/-- The corresponding sum of mathematical entries in lane `i`. -/
def weightedLane (bits : ℕ) (ts : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  weightedSum (ts.map fun t ↦ (t.1, lane bits t.2 i))

/-- Remove the head lane from every weighted word. -/
def tails (bits : ℕ) (ts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ts.map fun t ↦ (t.1, t.2 / 2 ^ bits)

/-- The guards describe the actual scalar and mask of every hit. -/
def HitGuards (bits cap n weight : ℕ) (ts : List (ℕ × ℕ)) : Prop :=
  ∀ t ∈ ts, t.1 ≤ weight ∧ t.2 &&& laneMask bits cap n = t.2

/-- The sum splits into a head sum and the weighted sum of its tails. -/
theorem weightedSum_split (bits : ℕ) (ts : List (ℕ × ℕ)) :
    weightedSum ts = weightedLane bits ts 0 + 2 ^ bits * weightedSum (tails bits ts) := by
  induction ts with
  | nil => simp [weightedSum, weightedLane, tails]
  | cons t ts ih =>
    simp only [weightedSum, weightedLane, tails, List.map_cons, lane_zero] at *
    have ht : t.1 * t.2 = t.1 * (t.2 % 2 ^ bits) +
        2 ^ bits * (t.1 * (t.2 / 2 ^ bits)) := by
      calc
        _ = t.1 * (t.2 % 2 ^ bits + 2 ^ bits * (t.2 / 2 ^ bits)) :=
          congrArg (fun y ↦ t.1 * y) (Nat.mod_add_div t.2 (2 ^ bits)).symm
        _ = _ := by ring
    rw [ht, ih]
    ring

/-- Per-hit scalar and entry bounds imply a bound on the summed low lane. -/
theorem weightedHead_le (bits cap n weight : ℕ) (ts : List (ℕ × ℕ))
    (hcap : cap < 2 ^ bits) (hg : HitGuards bits cap (n + 1) weight ts) :
    weightedLane bits ts 0 ≤ ts.length * weight * cap := by
  induction ts with
  | nil => simp [weightedLane, weightedSum]
  | cons t ts ih =>
    have ht := hg t (by simp)
    have hh : HitGuards bits cap (n + 1) weight ts := fun u hu ↦ hg u (by simp [hu])
    have hb := masked_mod_le bits cap n t.2 hcap ht.2
    have hm := Nat.mul_le_mul ht.1 hb
    have hi := ih hh
    simp only [weightedLane, List.map_cons, weightedSum, lane_zero, List.length_cons] at hi ⊢
    nlinarith

/-- Taking tails preserves all hit guards and the number of hits. -/
theorem tails_guards (bits cap n weight : ℕ) (ts : List (ℕ × ℕ))
    (hcap : cap < 2 ^ bits) (hg : HitGuards bits cap (n + 1) weight ts) :
    HitGuards bits cap n weight (tails bits ts) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ⟨(hg u hu).1, masked_div bits cap n u.2 hcap (hg u hu).2⟩

/-- The mathematical entries shift with the packed tails. -/
theorem weightedLane_succ (bits : ℕ) (ts : List (ℕ × ℕ)) (i : ℕ) :
    weightedLane bits ts (i + 1) = weightedLane bits (tails bits ts) i := by
  simp [weightedLane, tails, List.map_map, Function.comp_def, lane_succ]

/-- A zero-length mask forces the entire weighted sum to vanish. -/
theorem weightedSum_zero_mask (bits cap weight : ℕ) (ts : List (ℕ × ℕ))
    (hg : HitGuards bits cap 0 weight ts) : weightedSum ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := masked_zero bits cap t.2 (hg t (by simp)).2
    have hh : HitGuards bits cap 0 weight ts := fun u hu ↦ hg u (by simp [hu])
    simp [weightedSum, ht, ih hh]

/-- Every mathematical lane sum also vanishes under a zero-length mask. -/
theorem weightedLane_zero_mask (bits cap weight : ℕ) (ts : List (ℕ × ℕ))
    (hg : HitGuards bits cap 0 weight ts) (i : ℕ) : weightedLane bits ts i = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := masked_zero bits cap t.2 (hg t (by simp)).2
    have hh : HitGuards bits cap 0 weight ts := fun u hu ↦ hg u (by simp [hu])
    change t.1 * lane bits t.2 i + weightedLane bits ts i = 0
    rw [ht, lane_zero_word, Nat.mul_zero, Nat.zero_add]
    exact ih hh

/-- Weighted addition has no carries under a bound on total possible lane mass.
The separate word `d` may supply a diagonal correction; its lanes are bounded by
`extra`. Duplicate hits count toward `ts.length`. -/
theorem weightedSum_lane_add (bits cap n weight extra : ℕ) (ts : List (ℕ × ℕ))
    (d : ℕ) (hcap : cap < 2 ^ bits) (hextra : extra < 2 ^ bits)
    (hg : HitGuards bits cap n weight ts)
    (hd : d &&& laneMask bits extra n = d)
    (hbound : ts.length * weight * cap + extra < 2 ^ bits) (i : ℕ) :
    lane bits (weightedSum ts + d) i = weightedLane bits ts i + lane bits d i := by
  induction n generalizing ts d i with
  | zero =>
    simp [weightedSum_zero_mask bits cap weight ts hg,
      weightedLane_zero_mask bits cap weight ts hg i]
  | succ n ih =>
    have hh := weightedHead_le bits cap n weight ts hcap hg
    have dh := masked_mod_le bits extra n d hextra hd
    have hb : weightedLane bits ts 0 + d % 2 ^ bits < 2 ^ bits := by omega
    have hs : weightedSum ts + d =
        (weightedLane bits ts 0 + d % 2 ^ bits) +
          2 ^ bits * (weightedSum (tails bits ts) + d / 2 ^ bits) := by
      have hw := weightedSum_split bits ts
      have hw' := Nat.mod_add_div d (2 ^ bits)
      nlinarith
    cases i with
    | zero =>
      rw [lane_zero, hs]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hb]
    | succ i =>
      rw [lane_succ, hs, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hb,
        Nat.zero_add]
      rw [ih (tails bits ts) (d / 2 ^ bits) (tails_guards bits cap n weight ts hcap hg)
        (masked_div bits extra n d hextra hd) (by simpa [tails] using hbound) i]
      rw [← weightedLane_succ, ← lane_succ]

/-- In particular, weighted addition without a diagonal correction is entrywise. -/
theorem weightedSum_lane (bits cap n weight : ℕ) (ts : List (ℕ × ℕ))
    (hcap : cap < 2 ^ bits) (hg : HitGuards bits cap n weight ts)
    (hbound : ts.length * weight * cap < 2 ^ bits) (i : ℕ) :
    lane bits (weightedSum ts) i = weightedLane bits ts i := by
  simpa using weightedSum_lane_add bits cap n weight 0 ts 0 hcap (by positivity)
    hg (by simp) (by simpa using hbound) i

/-- A successful residue check of a bounded hit sum gives the per-entry identity.
All masks and bounds are explicit; no entrywise identity is assumed. -/
theorem checked_hits_sound (n : ℕ) (ts : List (ℕ × ℕ)) (d : ℕ)
    (hg : HitGuards 20 31 n 30 ts) (hd : d &&& laneMask 20 30 n = d)
    (hlen : ts.length ≤ 1024) (hc : laneCheck n (weightedSum ts + d) = true) (i : ℕ) :
    31 ∣ weightedLane 20 ts i + lane 20 d i := by
  have hb : ts.length * 30 * 31 + 30 < 2 ^ 20 := by
    have h := hit_bound
    nlinarith
  rw [← weightedSum_lane_add 20 31 n 30 30 ts d (by decide) (by decide) hg hd hb i]
  exact laneCheck_sound n (weightedSum ts + d) hc i

/-- A five-bit matrix entry; the value 31 represents zero modulo 31. -/
def packedEntry (x r : ℕ) : ℕ := x / 2 ^ (5 * r) % 32

/-- Reduce every scalar and extract one group from every packed inverse column. -/
def groupHits (n g : ℕ) (ts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ts.map fun t ↦ (t.1 % 31, group n g t.2)

/-- Group extraction supplies every per-hit guard automatically. -/
theorem groupHits_guards (n g : ℕ) (ts : List (ℕ × ℕ)) :
    HitGuards 20 31 n 30 (groupHits n g ts) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ⟨by have h := Nat.mod_lt u.1 (by decide : 0 < 31); omega,
    group_masked n g u.2⟩

/-- Group extraction preserves the count of hits, including duplicates. -/
@[simp] theorem groupHits_length (n g : ℕ) (ts : List (ℕ × ℕ)) :
    (groupHits n g ts).length = ts.length := by simp [groupHits]

/-- The semantic lane sum is exactly the weighted sum of original five-bit entries. -/
theorem weightedLane_groupHits (n g : ℕ) (ts : List (ℕ × ℕ)) (i : ℕ) (hi : i < n) :
    weightedLane 20 (groupHits n g ts) i =
      weightedSum (ts.map fun t ↦ (t.1 % 31, packedEntry t.2 (4 * i + g))) := by
  unfold weightedLane groupHits
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact Prod.ext rfl (group_lane n g t.2 i hi)

/-- A checked group of arbitrary packed hits proves the original entrywise identity.
The scalar is reduced modulo 31; entries use five-bit decoding, so 31 denotes zero.
A correction word is permitted only under its explicit cap-30 mask guard. -/
theorem checked_group_entries (n g : ℕ) (ts : List (ℕ × ℕ)) (d : ℕ)
    (hd : d &&& laneMask 20 30 n = d) (hlen : ts.length ≤ 1024)
    (hc : laneCheck n (weightedSum (groupHits n g ts) + d) = true)
    (i : ℕ) (hi : i < n) :
    31 ∣ weightedSum (ts.map fun t ↦ (t.1 % 31, packedEntry t.2 (4 * i + g))) +
      lane 20 d i := by
  rw [← weightedLane_groupHits n g ts i hi]
  exact checked_hits_sound n (groupHits n g ts) d (groupHits_guards n g ts) hd
    (by simpa using hlen) hc i

/-- A single diagonal correction satisfies the cap-30 guard for every valid lane. -/
theorem diagonal_guard (n j : ℕ) (hj : j < n) :
    (30 * (2 ^ 20) ^ j) &&& laneMask 20 30 n = 30 * (2 ^ 20) ^ j :=
  single_lane_masked 20 30 n j (by decide) hj

end PackedLanes
end IntegrableSystems.Variational.VBKP
