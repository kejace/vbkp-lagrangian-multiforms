module

public import IntegrableSystems.Variational.VBKP.ConjH.HitMatrix

/-!
# Descriptor-parametric selected matrix certificates

All column-dependent computations take an arbitrary descriptor family. The
committed row tree, inverse words, spaced words, correction and hit producer
are shared with `FastPilot`; no witness table is copied here. In particular,
this module does not certify all columns of the incomplete pilot descriptors.

The Boolean checks imply rank bounds only after their universal discharge,
integer matrix linkage, and the structural cubic-row zero block. The modular
flag is retained on quartic columns and discarded on cubic columns. Interval
checks below provide a reusable interface for independent certificate leaves.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.DescriptorMatrix

open Matrix
open IntegrableSystems.Variational.VBKP.MinorTransfer
open FastPilot (Term rowTree inverseColumns groupHits group_eq_mask
  hitStream hitStream_scalar correction correction_mask correction_lane
  spacedWord spacedWord_eq visitWord visitWord_eq_fold fold_word)

/-- A family of factored columns, with no assertion of semantic linkage. -/
abbrev Descriptors := ℕ → List (List Term)

set_option exponentiation.threshold 4096

variable (desc : Descriptors)

/-- Duplicate-preserving hits from the shared tree and the supplied factors. -/
def columnHits (j : ℕ) : List (ℕ × ℕ) := hitStream rowTree (desc j) 0 0 1

/-- The inverse words supply mask bounds, and the producer reduces every scalar. -/
theorem columnHits_guards (j g : ℕ) :
    PackedLanes.HitGuards 20 31 101 30 (groupHits inverseColumns g (columnHits desc j)) := by
  intro t ht
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ht
  constructor
  · exact hitStream_scalar rowTree (desc j) 0 0 1 h hh
  · simpa only [group_eq_mask] using
      PackedLanes.group_masked 101 g inverseColumns[h.1]!

/-- The entrywise weighted sum of original five-bit inverse digits. -/
def entrySum (j r : ℕ) : ℕ := PackedLanes.weightedSum ((columnHits desc j).map fun h ↦
  (h.2, PackedLanes.packedEntry inverseColumns[h.1]! r))

/-- Group extraction has exactly the original five-bit entry semantics. -/
theorem group_entry_sum (j g i : ℕ) (hi : i < 101) :
    PackedLanes.weightedLane 20 (groupHits inverseColumns g (columnHits desc j)) i =
      entrySum desc j (4 * i + g) := by
  unfold PackedLanes.weightedLane groupHits entrySum
  simp only [List.map_map, Function.comp_def]
  apply congrArg PackedLanes.weightedSum
  apply List.map_congr_left
  intro h _hh
  exact Prod.ext rfl (by
    simpa only [group_eq_mask, PackedLanes.packedEntry] using
      PackedLanes.group_lane 101 g inverseColumns[h.1]! i hi)

/-- The optimized group sum shares the saved tree and spaced inverse words. -/
def columnSum (j g : ℕ) : ℕ :=
  visitWord rowTree (spacedWord g) (desc j) 0 0 1 0

/-- A finite row-bound guard; unlike a matrix identity, this is bookkeeping. -/
def rowCheck (j : ℕ) : Bool := (columnHits desc j).all (fun h ↦ h.1 < 403)

/-- The original duplicate-inclusive bound is checked independently. -/
def countCheck (j : ℕ) : Bool := (columnHits desc j).length ≤ 1024

/-- The optimized sum has exactly the original packed-word semantics. -/
theorem columnSum_eq (j g : ℕ) (hg : g < 4) (hr : rowCheck desc j = true) :
    columnSum desc j g =
      PackedLanes.weightedSum (groupHits inverseColumns g (columnHits desc j)) := by
  rw [columnSum, visitWord_eq_fold, fold_word, Nat.zero_add]
  apply congrArg PackedLanes.weightedSum
  apply List.map_congr_left
  intro h hh
  have hrow : h.1 < 403 := by
    exact of_decide_eq_true (List.all_eq_true.mp hr h hh)
  exact Prod.ext rfl (spacedWord_eq g h.1 hg hrow)

/-- Original correction and cubic-only relation truncation. -/
def testedSum (j g : ℕ) : ℕ :=
  let s := columnSum desc j g + correction j g
  if 335 ≤ j ∧ g = 3 then s % 2 ^ 2000 else s

/-- One carry-safe group check, with preexpanded inverse words. -/
def groupCheck (j g : ℕ) : Bool := PackedLanes.laneCheck 101 (testedSum desc j g)

/-- Any checked group proves the original entrySum identity in every retained
lane. The row and count guards remain explicit for the supplied descriptors. -/
theorem groupCheck_entries (j g i : ℕ) (hj : j < 403) (hg : g < 4)
    (hi : i < 101) (hr : rowCheck desc j = true) (hb : countCheck desc j = true)
    (hc : groupCheck desc j g = true) (hretain : 335 ≤ j ∧ g = 3 → i < 100) :
    31 ∣ entrySum desc j (4 * i + g) + PackedLanes.lane 20 (correction j g) i := by
  let ts := groupHits inverseColumns g (columnHits desc j)
  have hlen : ts.length ≤ 1024 := by
    have hh : (columnHits desc j).length ≤ 1024 := of_decide_eq_true hb
    simpa [ts, groupHits] using hh
  have hbound : ts.length * 30 * 31 + 30 < 2 ^ 20 := by
    have := PackedLanes.hit_bound
    nlinarith
  have hsum := PackedLanes.weightedSum_lane_add 20 31 101 30 30 ts (correction j g)
    (by decide) (by decide) (columnHits_guards desc j g) (correction_mask j g hj) hbound i
  have htest : PackedLanes.lane 20 (testedSum desc j g) i =
      PackedLanes.lane 20 (PackedLanes.weightedSum ts + correction j g) i := by
    unfold testedSum
    rw [columnSum_eq desc j g hg hr]
    change PackedLanes.lane 20
      (if 335 ≤ j ∧ g = 3 then
        (PackedLanes.weightedSum ts + correction j g) % 2 ^ 2000
      else PackedLanes.weightedSum ts + correction j g) i = _
    split_ifs with hcut
    · simpa only [← pow_mul] using PackedLanes.lane_mod_prefix 20
        (PackedLanes.weightedSum ts + correction j g) 100 i (hretain hcut)
    · rfl
  have hd := PackedLanes.laneCheck_sound 101 (testedSum desc j g) hc i
  rw [htest, hsum, group_entry_sum desc j g i hi] at hd
  exact hd

/-- The selected matrix for the supplied descriptor family. -/
def hitMatrix : Matrix (Fin 403) (Fin 403) (ZMod 31) :=
  fun i j ↦ (HitMatrix.rowWeight (columnHits desc j.val) i.val : ZMod 31)

open HitMatrix (B h rowWeight sum_rowWeight nonzero_test_tail)

/-- The Boolean guard gives the bound needed for finite sum interchange. -/
theorem rows_lt (j : ℕ) (hr : rowCheck desc j = true) :
    ∀ hit ∈ columnHits desc j, hit.1 < 403 := by
  intro hit hh
  exact of_decide_eq_true (List.all_eq_true.mp hr hit hh)

/-- All 404 inverse-output lanes share one natural-number summation law. -/
theorem entrySum_eq_sum (j r : ℕ) (hr : rowCheck desc j = true) :
    entrySum desc j r = ∑ k : Fin 403,
      PackedLanes.packedEntry FastPilot.inverseColumns[k.val]! r *
        rowWeight (columnHits desc j) k.val := by
  exact (sum_rowWeight (columnHits desc j)
    (fun k ↦ PackedLanes.packedEntry FastPilot.inverseColumns[k]! r) (rows_lt desc j hr)).symm

/-- Ordinary output lanes are precisely entries of `B * hitMatrix desc`. -/
theorem entrySum_cast (j r : Fin 403) (hr : rowCheck desc j.val = true) :
    (entrySum desc j.val r.val : ZMod 31) = (B * hitMatrix desc) r j := by
  rw [entrySum_eq_sum desc j.val r.val hr]
  simp only [Nat.cast_sum, Nat.cast_mul, Matrix.mul_apply, B, hitMatrix]

/-- Lane 403 is precisely the row product of the saved modular relation. -/
theorem flag_entrySum_cast (j : Fin 403) (hr : rowCheck desc j.val = true) :
    (entrySum desc j.val 403 : ZMod 31) = (h ᵥ* hitMatrix desc) j := by
  rw [entrySum_eq_sum desc j.val 403 hr]
  simp only [Nat.cast_sum, Nat.cast_mul, Matrix.vecMul, dotProduct, h, hitMatrix]

/-- Taking the residue before casting has the same matrix-product meaning. -/
theorem entrySum_residue (j r : Fin 403) (hr : rowCheck desc j.val = true) :
    ((entrySum desc j.val r.val % 31 : ℕ) : ZMod 31) =
      (B * hitMatrix desc) r j := by
  rw [ZMod.natCast_mod, entrySum_cast desc j r hr]

/-- The flag residue has the same row-product meaning. No quartic or cubic
restriction is needed for the summation law itself. -/
theorem flag_entrySum_residue (j : Fin 403) (hr : rowCheck desc j.val = true) :
    ((entrySum desc j.val 403 % 31 : ℕ) : ZMod 31) = (h ᵥ* hitMatrix desc) j := by
  rw [ZMod.natCast_mod, flag_entrySum_cast desc j hr]

/-- Universally checked ordinary residues supply the matrix left inverse. -/
theorem leftInverse_of_entries
    (hr : ∀ j : Fin 403, rowCheck desc j.val = true)
    (he : ∀ j r : Fin 403,
      entrySum desc j.val r.val % 31 = if r = j then 1 else 0) :
    B * hitMatrix desc = 1 := by
  ext r j
  rw [← entrySum_residue desc j r (hr j), he j r]
  by_cases hij : r = j <;> simp [hij, Matrix.one_apply]

/-- Only the first 335 flag residues are needed. The other 68 flag lanes
are deliberately absent from this hypothesis. -/
theorem relation_of_entries
    (hr : ∀ j : Fin 403, rowCheck desc j.val = true)
    (he : ∀ j : Fin 335, entrySum desc j.val 403 % 31 = 0) :
    h ᵥ* SelectedRankBounds.quarticColumns (hitMatrix desc) = 0 := by
  funext j
  change (h ᵥ* hitMatrix desc) (SelectedRankBounds.quarticColumn j) = 0
  rw [← flag_entrySum_residue desc _ (hr _)]
  simp only [SelectedRankBounds.quarticColumn_val, he, Nat.cast_zero]

/-- The four group checks imply divisibility at every retained lane.
Lane 403 is retained exactly when the input is quartic. -/
theorem checked_entry_identity (j r : ℕ) (hj : j < 403) (hr : r < 404)
    (hrow : rowCheck desc j = true) (hcount : countCheck desc j = true)
    (hgroups : ∀ g, g < 4 → groupCheck desc j g = true)
    (hretain : 335 ≤ j → r < 403) :
    31 ∣ entrySum desc j r + if r = j then 30 else 0 := by
  have hg : r % 4 < 4 := Nat.mod_lt r (by decide)
  have hi : r / 4 < 101 := by omega
  have he : 4 * (r / 4) + r % 4 = r := by omega
  have hd := groupCheck_entries desc j (r % 4) (r / 4) hj hg hi
    hrow hcount (hgroups _ hg) (by
      intro hc
      have := hretain hc.1
      omega)
  simpa only [correction_lane j (r % 4) (r / 4) hg, he] using hd

/-- A checked retained lane has its required residue. This includes the
flag on quartic inputs without imposing it on cubic inputs. -/
theorem checked_entry_residue (j r : ℕ) (hj : j < 403) (hr : r < 404)
    (hrow : rowCheck desc j = true) (hcount : countCheck desc j = true)
    (hgroups : ∀ g, g < 4 → groupCheck desc j g = true)
    (hretain : 335 ≤ j → r < 403) :
    entrySum desc j r % 31 = if r = j then 1 else 0 := by
  have hd := Nat.mod_eq_zero_of_dvd
    (checked_entry_identity desc j r hj hr hrow hcount hgroups hretain)
  by_cases he : r = j
  · subst r
    simp only [ite_true] at hd ⊢
    have hs := Nat.mod_lt (entrySum desc j j) (by decide : 0 < 31)
    rw [Nat.add_mod] at hd
    omega
  · simpa only [he, ite_false, Nat.add_zero] using hd

/-- Transfer the selected full rank and the quartic-block lower bound to
any characteristic-zero field. Matrix linkage and the structural integer
zero block remain explicit obligations for the semantic closure matrix. -/
theorem selected_rank_bounds (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix desc)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i) (SelectedRankBounds.quarticColumn j) = 0)
    (hr : ∀ j : Fin 403, rowCheck desc j.val = true)
    (he : ∀ j r : Fin 403,
      entrySum desc j.val r.val % 31 = if r = j then 1 else 0)
    (hf : ∀ j : Fin 335, entrySum desc j.val 403 % 31 = 0) :
    (castMatrix K M).rank = 403 ∧
      299 ≤ (SelectedRankBounds.quarticBlock (castMatrix K M)).rank := by
  apply SelectedRankBounds.selected_rank_bounds K M B
  · rw [hm]
    exact leftInverse_of_entries desc hr he
  · exact hz
  · rw [hm]
    exact relation_of_entries desc hr hf
  · exact nonzero_test_tail

/-- The same rank conclusions directly from universal Boolean checks.
Independent interval modules may discharge these guards; this module
performs no enumeration of the 403 columns. -/
theorem selected_rank_bounds_of_checks (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix desc)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0)
    (hr : ∀ j : Fin 403, rowCheck desc j.val = true)
    (hc : ∀ j : Fin 403, countCheck desc j.val = true)
    (hg : ∀ j : Fin 403, ∀ g, g < 4 → groupCheck desc j.val g = true) :
    (castMatrix K M).rank = 403 ∧
      299 ≤ (SelectedRankBounds.quarticBlock (castMatrix K M)).rank := by
  apply selected_rank_bounds desc K M hm hz hr
  · intro j r
    have he := checked_entry_residue desc j.val r.val j.isLt (by omega)
      (hr j) (hc j) (hg j) (by omega)
    simpa only [Fin.ext_iff] using he
  · intro j
    have hj : j.val < 335 := j.isLt
    have he := checked_entry_residue desc j.val 403 (by omega) (by decide)
      (hr (SelectedRankBounds.quarticColumn j))
      (hc (SelectedRankBounds.quarticColumn j))
      (hg (SelectedRankBounds.quarticColumn j)) (by omega)
    simpa only [show 403 ≠ j.val by omega, ite_false] using he

/-! ## Independent intervals and the cubic flag exemption -/

/-- All bookkeeping and four packed groups for a single supplied column. -/
def columnCheck (j : ℕ) : Bool :=
  rowCheck desc j && countCheck desc j &&
    (List.range 4).all (groupCheck desc j)

/-- Check precisely the half-open interval `[start, start + count)`. -/
def intervalCheck (start count : ℕ) : Bool :=
  (List.range count).all fun offset ↦ columnCheck desc (start + offset)

/-- A column check exposes the row/count guards and each of its four groups. -/
theorem columnCheck_checks (j : ℕ) (hc : columnCheck desc j = true) :
    rowCheck desc j = true ∧ countCheck desc j = true ∧
      ∀ g, g < 4 → groupCheck desc j g = true := by
  simp only [columnCheck, Bool.and_eq_true] at hc
  exact ⟨hc.1.1, hc.1.2, fun g hg ↦
    List.all_eq_true.mp hc.2 g (List.mem_range.mpr hg)⟩

/-- An independently checked interval supplies all guards for any column in it. -/
theorem intervalCheck_checks (start count j : ℕ)
    (hc : intervalCheck desc start count = true)
    (hlo : start ≤ j) (hhi : j < start + count) :
    rowCheck desc j = true ∧ countCheck desc j = true ∧
      ∀ g, g < 4 → groupCheck desc j g = true := by
  have hoff : j - start < count := by omega
  have he : start + (j - start) = j := by omega
  have hj := List.all_eq_true.mp hc (j - start) (List.mem_range.mpr hoff)
  rw [he] at hj
  exact columnCheck_checks desc j hj

/-- Covering intervals yield universal column guards without evaluating a
particular descriptor table in this module. Overlap between intervals is harmless. -/
theorem checks_of_intervals (intervals : List (ℕ × ℕ))
    (hc : ∀ interval ∈ intervals, intervalCheck desc interval.1 interval.2 = true)
    (hcover : ∀ j, j < 403 → ∃ interval ∈ intervals,
      interval.1 ≤ j ∧ j < interval.1 + interval.2) :
    (∀ j : Fin 403, rowCheck desc j.val = true) ∧
    (∀ j : Fin 403, countCheck desc j.val = true) ∧
    (∀ j : Fin 403, ∀ g, g < 4 → groupCheck desc j.val g = true) := by
  have hall (j : Fin 403) : rowCheck desc j.val = true ∧
      countCheck desc j.val = true ∧
      ∀ g, g < 4 → groupCheck desc j.val g = true := by
    obtain ⟨interval, hm, hlo, hhi⟩ := hcover j.val j.isLt
    exact intervalCheck_checks desc interval.1 interval.2 j.val (hc interval hm) hlo hhi
  exact ⟨fun j ↦ (hall j).1, fun j ↦ (hall j).2.1, fun j ↦ (hall j).2.2⟩

/-- Interval certificates directly give the two selected rank bounds, with
semantic linkage and the integer zero block still explicit. -/
theorem selected_rank_bounds_of_intervals (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix desc)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0)
    (intervals : List (ℕ × ℕ))
    (hc : ∀ interval ∈ intervals, intervalCheck desc interval.1 interval.2 = true)
    (hcover : ∀ j, j < 403 → ∃ interval ∈ intervals,
      interval.1 ≤ j ∧ j < interval.1 + interval.2) :
    (castMatrix K M).rank = 403 ∧
      299 ≤ (SelectedRankBounds.quarticBlock (castMatrix K M)).rank := by
  obtain ⟨hr, hn, hg⟩ := checks_of_intervals desc intervals hc hcover
  exact selected_rank_bounds_of_checks desc K M hm hz hr hn hg

/-- Quartic columns keep all 404 output digits. -/
theorem testedSum_quartic (j g : ℕ) (hj : j < 335) :
    testedSum desc j g = columnSum desc j g + correction j g := by
  simp [testedSum, show ¬335 ≤ j by omega]

/-- Cubic columns cut group three at 100 lanes, before output digit 403. -/
theorem testedSum_cubic (j : ℕ) (hj : 335 ≤ j) :
    testedSum desc j 3 = (columnSum desc j 3 + correction j 3) % 2 ^ 2000 := by
  simp [testedSum, hj]

/-- On a cubic column, group three depends only on its first 100 lanes.
Any change to the discarded flag or higher digits leaves the check unchanged. -/
theorem groupCheck_cubic_eq_of_prefix (other : Descriptors) (j : ℕ)
    (hj : 335 ≤ j)
    (he : columnSum desc j 3 % 2 ^ 2000 = columnSum other j 3 % 2 ^ 2000) :
    groupCheck desc j 3 = groupCheck other j 3 := by
  unfold groupCheck
  rw [testedSum_cubic desc j hj, testedSum_cubic other j hj]
  rw [Nat.add_mod (columnSum desc j 3), Nat.add_mod (columnSum other j 3), he]

/-- All 403 ordinary residues follow for cubic columns; no flag residue
is assumed or concluded. This is exactly the input needed for the left inverse. -/
theorem checked_cubic_residue (j r : ℕ) (hj : j < 403) (hcubic : 335 ≤ j)
    (hr : r < 403) (hc : columnCheck desc j = true) :
    entrySum desc j r % 31 = if r = j then 1 else 0 := by
  obtain ⟨hrow, hcount, hgroups⟩ := columnCheck_checks desc j hc
  have hretain : 335 ≤ j → r < 403 := by
    intro _
    exact hr
  have hbounded : r < 404 := by omega
  have hdegree : j < 403 ∧ 335 ≤ j := ⟨hj, hcubic⟩
  exact checked_entry_residue desc j r hdegree.1 hbounded hrow hcount hgroups hretain

end IntegrableSystems.Variational.VBKP.ConjH.DescriptorMatrix
