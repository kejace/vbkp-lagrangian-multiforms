module

public import IntegrableSystems.ForMathlib.PackedLanes
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Packed left inverses for square sparse matrices

For a matrix of size `4 * n`, the input `hits j` lists row indices and
natural residues for column `j`. Repeated indices contribute repeatedly.
Row indices are compared as natural numbers, without reduction modulo the
matrix size. The row guard ensures every listed hit occurs in the matrix.

Each inverse column is a five-bit packed natural word. Four calls to
`PackedLanes.fastGroup` separate its digits into twenty-bit lanes. The
scalar and hit-count guards prevent carries when weighted words and the
diagonal correction are added. The quotient-mask test in `laneCheck`
then proves the individual product entries modulo 31.

This module contains no matrix data. Interval checks can be proved in
independent certificate files using kernel reduction, and assembled with
the splitting and coverage lemmas below. There is no additional output row.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.SparseInverse

open Matrix

/-- All weights at exactly the specified row, including duplicate hits. -/
def rowWeight (hs : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (hs.map fun h ↦ if h.1 = i then h.2 else 0).sum

/-- Sparse matrix semantics uses exact row equality, never modular indexing. -/
def hitMatrix (n : ℕ) (hits : ℕ → List (ℕ × ℕ)) :
    Matrix (Fin (4 * n)) (Fin (4 * n)) (ZMod 31) :=
  fun i j ↦ (rowWeight (hits j.val) i.val : ZMod 31)

/-- Packed words are columns of the proposed left inverse. -/
def B (n : ℕ) (inverseWords : ℕ → ℕ) :
    Matrix (Fin (4 * n)) (Fin (4 * n)) (ZMod 31) :=
  fun i r ↦ (PackedLanes.packedEntry (inverseWords r.val) i.val : ZMod 31)

/-- The natural-number product entry before reduction modulo 31. -/
def entrySum (inverseWords : ℕ → ℕ) (hits : ℕ → List (ℕ × ℕ))
    (j i : ℕ) : ℕ :=
  PackedLanes.weightedSum ((hits j).map fun h ↦
    (h.2, PackedLanes.packedEntry (inverseWords h.1) i))

/-- Every hit must occur among the finite matrix rows. -/
def rowCheck (n : ℕ) (hits : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  (hits j).all (fun h ↦ h.1 < 4 * n)

/-- Scalars are residues between zero and thirty, inclusive. -/
def scalarCheck (hits : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  (hits j).all (fun h ↦ h.2 ≤ 30)

/-- The carry bound counts duplicates, even when their residues cancel. -/
def countCheck (hits : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  (hits j).length ≤ 1024

/-- A group of weighted inverse words, with the original hit multiplicities. -/
def groupHits (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (j g : ℕ) : List (ℕ × ℕ) :=
  (hits j).map fun h ↦ (h.2, PackedLanes.fastGroup n g (inverseWords h.1))

/-- Adding thirty at the diagonal turns the identity test into divisibility. -/
def correction (j g : ℕ) : ℕ :=
  if j % 4 = g then 30 * 2 ^ (20 * (j / 4)) else 0

/-- Complete quotient-mask test for a single group of one column. -/
def groupCheck (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (j g : ℕ) : Bool :=
  PackedLanes.laneCheck n
    (PackedLanes.weightedSum (groupHits n inverseWords hits j g) + correction j g)

@[simp] theorem rowWeight_nil (i : ℕ) : rowWeight [] i = 0 := rfl

/-- A repeated hit adds to the existing row weight. -/
@[simp] theorem rowWeight_cons (h : ℕ × ℕ) (hs : List (ℕ × ℕ)) (i : ℕ) :
    rowWeight (h :: hs) i =
      (if h.1 = i then h.2 else 0) + rowWeight hs i := rfl

/-- Concatenation adds row weights without removing repeated indices. -/
theorem rowWeight_append (xs ys : List (ℕ × ℕ)) (i : ℕ) :
    rowWeight (xs ++ ys) i = rowWeight xs i + rowWeight ys i := by
  simp [rowWeight, List.map_append, List.sum_append]

/-- Interchange the finite row sum with the duplicate-preserving hit sum. -/
theorem sum_rowWeight {m : ℕ} (hs : List (ℕ × ℕ)) (f : ℕ → ℕ)
    (hr : ∀ h ∈ hs, h.1 < m) :
    (∑ i : Fin m, f i.val * rowWeight hs i.val) =
      PackedLanes.weightedSum (hs.map fun h ↦ (h.2, f h.1)) := by
  induction hs with
  | nil => simp [PackedLanes.weightedSum]
  | cons h hs ih =>
    have hb : h.1 < m := hr h (by simp)
    have ht : ∀ a ∈ hs, a.1 < m := fun a ha ↦ hr a (by simp [ha])
    have hd : (∑ i : Fin m, f i.val * (if h.1 = i.val then h.2 else 0)) =
        h.2 * f h.1 := by
      simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_eq_single (⟨h.1, hb⟩ : Fin m)]
      · simp [mul_comm]
      · intro b _ hne
        have hn : h.1 ≠ b.val := by
          intro he
          exact hne (Fin.ext he.symm)
        simp [hn]
      · simp
    simp only [rowWeight_cons, mul_add, Finset.sum_add_distrib, hd,
      ih ht, List.map_cons, PackedLanes.weightedSum]

/-- Decode the finite-row guard. -/
theorem rows_lt (n : ℕ) (hits : ℕ → List (ℕ × ℕ)) (j : ℕ)
    (hr : rowCheck n hits j = true) : ∀ h ∈ hits j, h.1 < 4 * n := by
  intro h hh
  exact of_decide_eq_true (List.all_eq_true.mp hr h hh)

/-- Exact natural-number semantics of the packed product. -/
theorem entrySum_eq_sum (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (j i : ℕ) (hr : rowCheck n hits j = true) :
    entrySum inverseWords hits j i = ∑ r : Fin (4 * n),
      PackedLanes.packedEntry (inverseWords r.val) i * rowWeight (hits j) r.val :=
  (sum_rowWeight (hits j) (fun r ↦ PackedLanes.packedEntry (inverseWords r) i)
    (rows_lt n hits j hr)).symm

/-- Casting the natural sum yields the actual matrix product. -/
theorem entrySum_cast (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (j i : Fin (4 * n))
    (hr : rowCheck n hits j.val = true) :
    (entrySum inverseWords hits j.val i.val : ZMod 31) =
      (B n inverseWords * hitMatrix n hits) i j := by
  rw [entrySum_eq_sum n inverseWords hits j.val i.val hr]
  simp only [Nat.cast_sum, Nat.cast_mul, Matrix.mul_apply, B, hitMatrix]

/-- The diagonal correction obeys the cap-thirty mask. -/
theorem correction_mask (n j g : ℕ) (hj : j < 4 * n) :
    correction j g &&& PackedLanes.laneMask 20 30 n = correction j g := by
  unfold correction
  split
  · simpa only [pow_mul] using PackedLanes.diagonal_guard n (j / 4) (by omega)
  · simp

/-- Each group places the correction at precisely the diagonal output digit. -/
theorem correction_lane (j g i : ℕ) (hg : g < 4) :
    PackedLanes.lane 20 (correction j g) i = if 4 * i + g = j then 30 else 0 := by
  unfold correction
  by_cases he : j % 4 = g
  · rw [ite_eq_left he, show 2 ^ (20 * (j / 4)) = (2 ^ 20) ^ (j / 4) by rw [pow_mul]]
    rw [PackedLanes.lane_single 20 30 (j / 4) i (by decide)]
    have hiff : i = j / 4 ↔ 4 * i + g = j := by omega
    simp only [hiff]
  · rw [ite_eq_right he, PackedLanes.lane_zero_word]
    have hn : 4 * i + g ≠ j := by omega
    simp [hn]

/-- Extraction masks and the scalar check supply all per-hit guards. -/
theorem groupHits_guards (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (j g : ℕ) (hs : scalarCheck hits j = true) :
    PackedLanes.HitGuards 20 31 n 30 (groupHits n inverseWords hits j g) := by
  intro t ht
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ht
  constructor
  · exact of_decide_eq_true (List.all_eq_true.mp hs h hh)
  · simpa only [PackedLanes.fastGroup_eq] using
      PackedLanes.group_masked n g (inverseWords h.1)

/-- A grouped weighted lane retains the five-bit inverse entry semantics. -/
theorem weightedLane_eq (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (j g i : ℕ) (hi : i < n) :
    PackedLanes.weightedLane 20 (groupHits n inverseWords hits j g) i =
      entrySum inverseWords hits j (4 * i + g) := by
  unfold PackedLanes.weightedLane groupHits entrySum
  simp only [List.map_map, Function.comp_def]
  apply congrArg PackedLanes.weightedSum
  apply List.map_congr_left
  intro h _
  exact Prod.ext rfl (by
    simpa only [PackedLanes.fastGroup_eq, PackedLanes.packedEntry] using
      PackedLanes.group_lane n g (inverseWords h.1) i hi)

/-- A checked group implies divisibility in each lane, with no carry ambiguity. -/
theorem groupCheck_entries (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (j g i : ℕ) (hj : j < 4 * n)
    (hg : g < 4) (hi : i < n) (hs : scalarCheck hits j = true)
    (hb : countCheck hits j = true) (hc : groupCheck n inverseWords hits j g = true) :
    31 ∣ entrySum inverseWords hits j (4 * i + g) +
      if 4 * i + g = j then 30 else 0 := by
  have hlen : (groupHits n inverseWords hits j g).length ≤ 1024 := by
    have hh : (hits j).length ≤ 1024 := of_decide_eq_true hb
    simpa [groupHits] using hh
  have hd := PackedLanes.checked_hits_sound n (groupHits n inverseWords hits j g)
    (correction j g) (groupHits_guards n inverseWords hits j g hs)
    (correction_mask n j g hj) hlen hc i
  simpa only [weightedLane_eq n inverseWords hits j g i hi,
    correction_lane j g i hg] using hd

/-- Four group tests cover every output entry of the square matrix. -/
theorem checked_entry_residue (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (j r : ℕ) (hj : j < 4 * n) (hr : r < 4 * n)
    (hs : scalarCheck hits j = true) (hb : countCheck hits j = true)
    (hc : ∀ g < 4, groupCheck n inverseWords hits j g = true) :
    entrySum inverseWords hits j r % 31 = if r = j then 1 else 0 := by
  have hg : r % 4 < 4 := Nat.mod_lt r (by decide)
  have hi : r / 4 < n := by omega
  have he : 4 * (r / 4) + r % 4 = r := by omega
  have hd := groupCheck_entries n inverseWords hits j (r % 4) (r / 4)
    hj hg hi hs hb (hc _ hg)
  rw [he] at hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  by_cases heq : r = j
  · subst r
    simp only [ite_true] at hz ⊢
    have hlt := Nat.mod_lt (entrySum inverseWords hits j j) (by decide : 0 < 31)
    rw [Nat.add_mod] at hz
    omega
  · simpa [heq] using hz

/-- Universal computational guards and group checks prove a matrix left inverse. -/
theorem leftInverse_of_checks (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ))
    (hr : ∀ j : Fin (4 * n), rowCheck n hits j.val = true)
    (hs : ∀ j : Fin (4 * n), scalarCheck hits j.val = true)
    (hb : ∀ j : Fin (4 * n), countCheck hits j.val = true)
    (hc : ∀ j : Fin (4 * n), ∀ g < 4, groupCheck n inverseWords hits j.val g = true) :
    B n inverseWords * hitMatrix n hits = 1 := by
  ext i j
  rw [← entrySum_cast n inverseWords hits j i (hr j), ← ZMod.natCast_mod]
  rw [checked_entry_residue n inverseWords hits j.val i.val j.isLt i.isLt
    (hs j) (hb j) (hc j)]
  by_cases hij : i = j <;> simp [Fin.ext_iff.symm, hij, Matrix.one_apply]

/-- Increasing columns in the half-open interval `[start, start + count)`. -/
def columns (start count : ℕ) : List ℕ := (List.range count).map (start + ·)

/-- Exact interval membership includes empty intervals. -/
theorem mem_columns (start count j : ℕ) :
    j ∈ columns start count ↔ start ≤ j ∧ j < start + count := by
  simp only [columns, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨j - start, by omega, by omega⟩

/-- Independently reducible row guards. -/
def rowsCheck (n : ℕ) (hits : ℕ → List (ℕ × ℕ)) (js : List ℕ) : Bool :=
  js.all (rowCheck n hits)

/-- Independently reducible scalar guards. -/
def scalarsCheck (hits : ℕ → List (ℕ × ℕ)) (js : List ℕ) : Bool :=
  js.all (scalarCheck hits)

/-- Independently reducible hit-count guards. -/
def countsCheck (hits : ℕ → List (ℕ × ℕ)) (js : List ℕ) : Bool :=
  js.all (countCheck hits)

/-- One group can be kernel-checked separately from the other three. -/
def groupsCheck (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (js : List ℕ) (g : ℕ) : Bool :=
  js.all (fun j ↦ groupCheck n inverseWords hits j g)

/-- Assemble independent guard and group checks for a list of columns. -/
def listCheck (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (js : List ℕ) : Bool :=
  rowsCheck n hits js && scalarsCheck hits js && countsCheck hits js &&
    (List.range 4).all (groupsCheck n inverseWords hits js)

/-- Assembly does not evaluate the group producers again. -/
theorem listCheck_iff (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (js : List ℕ) :
    listCheck n inverseWords hits js = true ↔
      rowsCheck n hits js = true ∧ scalarsCheck hits js = true ∧
      countsCheck hits js = true ∧ ∀ g < 4, groupsCheck n inverseWords hits js g = true := by
  simp [listCheck, List.all_eq_true, and_assoc]

/-- Extract every guard and group test for a member of a checked list. -/
theorem listCheck_column (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (js : List ℕ)
    (hc : listCheck n inverseWords hits js = true) (j : ℕ) (hj : j ∈ js) :
    rowCheck n hits j = true ∧ scalarCheck hits j = true ∧ countCheck hits j = true ∧
      ∀ g < 4, groupCheck n inverseWords hits j g = true := by
  obtain ⟨hr, hs, hb, hg⟩ := (listCheck_iff n inverseWords hits js).mp hc
  exact ⟨List.all_eq_true.mp hr j hj, List.all_eq_true.mp hs j hj,
    List.all_eq_true.mp hb j hj, fun g hgb ↦ List.all_eq_true.mp (hg g hgb) j hj⟩

/-- A closed interval checker suitable for `decide +kernel` certificates. -/
def intervalCheck (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (start count : ℕ) : Bool :=
  listCheck n inverseWords hits (columns start count)

/-- A checked interval gives all checks for any column in its bounds. -/
theorem intervalCheck_column (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (start count : ℕ)
    (hc : intervalCheck n inverseWords hits start count = true)
    (j : ℕ) (hlo : start ≤ j) (hhi : j < start + count) :
    rowCheck n hits j = true ∧ scalarCheck hits j = true ∧ countCheck hits j = true ∧
      ∀ g < 4, groupCheck n inverseWords hits j g = true :=
  listCheck_column n inverseWords hits (columns start count) hc j
    ((mem_columns start count j).mpr ⟨hlo, hhi⟩)

/-- Splitting a check permits independent compilation of adjacent intervals. -/
theorem intervalCheck_split (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (start a b : ℕ) :
    intervalCheck n inverseWords hits start (a + b) = true ↔
      intervalCheck n inverseWords hits start a = true ∧
      intervalCheck n inverseWords hits (start + a) b = true := by
  have hcols : columns start (a + b) = columns start a ++ columns (start + a) b := by
    simp only [columns, List.range_add, List.map_append, List.map_map, Function.comp_def]
    simp only [Nat.add_assoc]
  simp only [intervalCheck, listCheck_iff, hcols, rowsCheck, scalarsCheck,
    countsCheck, groupsCheck, List.all_append, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hr₁, hr₂⟩, ⟨hs₁, hs₂⟩, ⟨hb₁, hb₂⟩, hg⟩
    exact ⟨⟨hr₁, hs₁, hb₁, fun g h ↦ (hg g h).1⟩,
      ⟨hr₂, hs₂, hb₂, fun g h ↦ (hg g h).2⟩⟩
  · rintro ⟨⟨hr₁, hs₁, hb₁, hg₁⟩, ⟨hr₂, hs₂, hb₂, hg₂⟩⟩
    exact ⟨⟨hr₁, hr₂⟩, ⟨hs₁, hs₂⟩, ⟨hb₁, hb₂⟩, fun g h ↦ ⟨hg₁ g h, hg₂ g h⟩⟩

/-- Coverage by checked intervals proves the square matrix identity. -/
theorem leftInverse_of_interval_cover (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ)) (blocks : List (ℕ × ℕ))
    (hc : ∀ block ∈ blocks,
      intervalCheck n inverseWords hits block.1 block.2 = true)
    (hcover : ∀ j < 4 * n, ∃ block ∈ blocks, block.1 ≤ j ∧ j < block.1 + block.2) :
    B n inverseWords * hitMatrix n hits = 1 := by
  have hchecks (j : Fin (4 * n)) :
      rowCheck n hits j.val = true ∧ scalarCheck hits j.val = true ∧
      countCheck hits j.val = true ∧
      ∀ g < 4, groupCheck n inverseWords hits j.val g = true := by
    obtain ⟨block, hmem, hlo, hhi⟩ := hcover j.val j.isLt
    exact intervalCheck_column n inverseWords hits block.1 block.2
      (hc block hmem) j.val hlo hhi
  exact leftInverse_of_checks n inverseWords hits (fun j ↦ (hchecks j).1)
    (fun j ↦ (hchecks j).2.1) (fun j ↦ (hchecks j).2.2.1)
    (fun j ↦ (hchecks j).2.2.2)

/-- A complete checked interval is the most direct square-certificate interface. -/
theorem leftInverse_of_interval (n : ℕ) (inverseWords : ℕ → ℕ)
    (hits : ℕ → List (ℕ × ℕ))
    (hc : intervalCheck n inverseWords hits 0 (4 * n) = true) :
    B n inverseWords * hitMatrix n hits = 1 := by
  have hchecks (j : Fin (4 * n)) :=
    intervalCheck_column n inverseWords hits 0 (4 * n) hc j.val
      (Nat.zero_le _) (by simp)
  exact leftInverse_of_checks n inverseWords hits (fun j ↦ (hchecks j).1)
    (fun j ↦ (hchecks j).2.1) (fun j ↦ (hchecks j).2.2.1)
    (fun j ↦ (hchecks j).2.2.2)

end IntegrableSystems.Variational.VBKP.ConjH.SparseInverse
