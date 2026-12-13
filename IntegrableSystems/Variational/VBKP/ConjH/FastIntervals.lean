module

public import IntegrableSystems.Variational.VBKP.ConjH.FastPilot

/-!
# Interval checks of the saved J pilot

The saved descriptors use selected matrix column indices, starting at zero.
Column 334 is the last quartic column. Columns 352 through 383 are cubic
columns, rather than columns numbered relative to the cubic block. Only these
saved descriptors and the committed FastPilot words are used here.

Rows 0 through 402 belong to the inverse product. Row 403 belongs to the
additional relation, which annihilates quartic columns only. Its values on the
cubic interval are checked separately; they are not zero. Thus the interval
product theorem retains row 403 exactly when the column is quartic.

The list and interval implications separate column bounds, duplicate-inclusive
hit bounds, row coverage, and all four carry-safe group checks. They can be
reused on any checked interval without further entrywise reduction. Their
closed instances certify literal streamed products. Identifying those products
with the geometric integer matrix and assembling the full rank remain separate
obligations. Descriptors omitted by FastPilot are not supplied by this module.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.FastIntervals

open FastPilot

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
set_option profiler true
set_option profiler.threshold 100
set_option Elab.async false

/-- The half-open interval `[start, start + count)`, in increasing order. -/
def columns (start count : ℕ) : List ℕ :=
  (List.range count).map (start + ·)

/-- Exact membership, including the empty-interval case. -/
theorem mem_columns (start count j : ℕ) :
    j ∈ columns start count ↔ start ≤ j ∧ j < start + count := by
  simp only [columns, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨j - start, by omega, by omega⟩

/-- Row bounds for every hit of every selected column. -/
def rowsCheck (js : List ℕ) : Bool := js.all rowCheck

/-- The original 1,024-hit bound is per column, including duplicates. -/
def countsCheck (js : List ℕ) : Bool := js.all countCheck

/-- One independently reducible packed group across a list of columns. -/
def groupsCheck (js : List ℕ) (g : ℕ) : Bool :=
  js.all (fun j ↦ groupCheck j g)

/-- Complete checker, useful when composing independently proved blocks. -/
def listCheck (js : List ℕ) : Bool :=
  rowsCheck js && countsCheck js &&
    (List.range 4).all (groupsCheck js)

/-- The checker is exactly the conjunction of its reusable closed pieces. -/
theorem listCheck_iff (js : List ℕ) : listCheck js = true ↔
    rowsCheck js = true ∧ countsCheck js = true ∧
      ∀ g < 4, groupsCheck js g = true := by
  simp [listCheck, List.all_eq_true, and_assoc]

/-- All guards and groups for a single column, extracted from list checks. -/
theorem listCheck_column (js : List ℕ) (hc : listCheck js = true)
    (j : ℕ) (hj : j ∈ js) :
    rowCheck j = true ∧ countCheck j = true ∧
      ∀ g < 4, groupCheck j g = true := by
  obtain ⟨hr, hb, hg⟩ := (listCheck_iff js).mp hc
  refine ⟨List.all_eq_true.mp hr j hj, List.all_eq_true.mp hb j hj, ?_⟩
  intro g hgb
  exact List.all_eq_true.mp (hg g hgb) j hj

/-- The corrected product is divisible by 31 in every retained output row.
For cubic columns the added relation row is deliberately excluded. -/
theorem column_entry_identity (j r : ℕ) (hj : j < 403) (hr : r < 404)
    (hretain : r < 403 ∨ j < 335)
    (hrows : rowCheck j = true) (hcount : countCheck j = true)
    (hgroups : ∀ g < 4, groupCheck j g = true) :
    31 ∣ entrySum j r + if r = j then 30 else 0 := by
  have hg : r % 4 < 4 := Nat.mod_lt r (by decide)
  have hi : r / 4 < 101 := by omega
  have he : 4 * (r / 4) + r % 4 = r := by omega
  have h := groupCheck_entries j (r % 4) (r / 4) hj hg hi
    hrows hcount (hgroups _ hg) (by omega)
  simpa only [correction_lane j (r % 4) (r / 4) hg, he] using h

/-- Generic residue conclusion for any checked column. -/
theorem column_product_residue (j r : ℕ) (hj : j < 403) (hr : r < 404)
    (hretain : r < 403 ∨ j < 335)
    (hrows : rowCheck j = true) (hcount : countCheck j = true)
    (hgroups : ∀ g < 4, groupCheck j g = true) :
    entrySum j r % 31 = if r = j then 1 else 0 := by
  have h := Nat.mod_eq_zero_of_dvd
    (column_entry_identity j r hj hr hretain hrows hcount hgroups)
  by_cases he : r = j
  · subst r
    simp only [ite_true] at h ⊢
    have hs := Nat.mod_lt (entrySum j j) (by decide : 0 < 31)
    rw [Nat.add_mod] at h
    omega
  · simpa [he] using h

/-- Any list of checked columns has the original five-bit product semantics. -/
theorem list_product_residue (js : List ℕ) (hc : listCheck js = true)
    (j : ℕ) (hj : j ∈ js) (hbound : j < 403)
    (r : ℕ) (hr : r < 404) (hretain : r < 403 ∨ j < 335) :
    entrySum j r % 31 = if r = j then 1 else 0 := by
  obtain ⟨hrows, hcount, hgroups⟩ := listCheck_column js hc j hj
  exact column_product_residue j r hbound hr hretain hrows hcount hgroups

/-- Reusable checker for any half-open interval of selected column indices. -/
def intervalCheck (start count : ℕ) : Bool := listCheck (columns start count)

/-- Interval soundness needs only its checked pieces and its endpoint bound. -/
theorem interval_product_residue (start count : ℕ)
    (hc : intervalCheck start count = true) (hend : start + count ≤ 403)
    (j : ℕ) (hlo : start ≤ j) (hhi : j < start + count)
    (r : ℕ) (hr : r < 404) (hretain : r < 403 ∨ j < 335) :
    entrySum j r % 31 = if r = j then 1 else 0 := by
  exact list_product_residue (columns start count) hc j
    ((mem_columns start count j).mpr ⟨hlo, hhi⟩) (by omega) r hr hretain

/-- List union permits coverage proofs without rerunning any packed producer. -/
theorem listCheck_append (xs ys : List ℕ) :
    listCheck (xs ++ ys) = true ↔ listCheck xs = true ∧ listCheck ys = true := by
  simp only [listCheck_iff, rowsCheck, countsCheck, groupsCheck, List.all_append,
    Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hrx, hry⟩, ⟨hcx, hcy⟩, hg⟩
    exact ⟨⟨hrx, hcx, fun g hgb ↦ (hg g hgb).1⟩,
      ⟨hry, hcy, fun g hgb ↦ (hg g hgb).2⟩⟩
  · rintro ⟨⟨hrx, hcx, hgx⟩, ⟨hry, hcy, hgy⟩⟩
    exact ⟨⟨hrx, hry⟩, ⟨hcx, hcy⟩, fun g hgb ↦ ⟨hgx g hgb, hgy g hgb⟩⟩

/-! The following version accepts arbitrary factor descriptors. A future emitter
can provide all 403 columns while importing the same inverse words and row tree;
it need not extend or replace FastPilot's partial descriptor function. -/

/-- Duplicate-preserving hits for an arbitrary column descriptor. -/
def streamHits (ps : List (List Term)) : List (ℕ × ℕ) :=
  hitStream rowTree ps 0 0 1

/-- The mathematical product entry for an arbitrary descriptor. -/
def streamEntry (ps : List (List Term)) (r : ℕ) : ℕ :=
  PackedLanes.weightedSum ((streamHits ps).map fun h ↦
    (h.2, PackedLanes.packedEntry inverseColumns[h.1]! r))

/-- A general column checker with the same row and no-carry guards. -/
def streamRows (ps : List (List Term)) : Bool :=
  (streamHits ps).all (fun h ↦ h.1 < 403)

/-- The duplicate-inclusive hit bound for a general column. -/
def streamCount (ps : List (List Term)) : Bool := (streamHits ps).length ≤ 1024

/-- General optimized group sum, importing rather than duplicating all words. -/
def streamSum (ps : List (List Term)) (g : ℕ) : ℕ :=
  visitWord rowTree (spacedWord g) ps 0 0 1 0

/-- Apply the original global-column correction and cubic truncation. -/
def streamTest (ps : List (List Term)) (j g : ℕ) : ℕ :=
  let s := streamSum ps g + correction j g
  if 335 ≤ j ∧ g = 3 then s % 2 ^ 2000 else s

/-- One carry-safe group check of an arbitrary descriptor. -/
def streamGroup (ps : List (List Term)) (j g : ℕ) : Bool :=
  PackedLanes.laneCheck 101 (streamTest ps j g)

/-- All computational guards for a general selected column. -/
def streamCheck (ps : List (List Term)) (j : ℕ) : Bool :=
  streamRows ps && streamCount ps && (List.range 4).all (streamGroup ps j)

/-- Optimized general sums preserve the original five-bit inverse semantics. -/
theorem streamSum_eq (ps : List (List Term)) (g : ℕ) (hg : g < 4)
    (hr : streamRows ps = true) :
    streamSum ps g =
      PackedLanes.weightedSum (groupHits inverseColumns g (streamHits ps)) := by
  rw [streamSum, visitWord_eq_fold, fold_word, Nat.zero_add]
  apply congrArg PackedLanes.weightedSum
  apply List.map_congr_left
  intro h hh
  have hrow : h.1 < 403 := of_decide_eq_true (List.all_eq_true.mp hr h hh)
  exact Prod.ext rfl (spacedWord_eq g h.1 hg hrow)

/-- Scalar reduction and inverse masks hold for arbitrary descriptors. -/
theorem streamHits_guards (ps : List (List Term)) (g : ℕ) :
    PackedLanes.HitGuards 20 31 101 30 (groupHits inverseColumns g (streamHits ps)) := by
  intro t ht
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ht
  constructor
  · exact hitStream_scalar rowTree ps 0 0 1 h hh
  · simpa only [group_eq_mask] using
      PackedLanes.group_masked 101 g inverseColumns[h.1]!

/-- The general packed checker implies divisibility in every retained lane. -/
theorem streamGroup_entries (ps : List (List Term)) (j g i : ℕ)
    (hj : j < 403) (hg : g < 4) (hi : i < 101)
    (hr : streamRows ps = true) (hb : streamCount ps = true)
    (hc : streamGroup ps j g = true) (hretain : 335 ≤ j ∧ g = 3 → i < 100) :
    31 ∣ streamEntry ps (4 * i + g) +
      PackedLanes.lane 20 (correction j g) i := by
  let ts := groupHits inverseColumns g (streamHits ps)
  have hlen : ts.length ≤ 1024 := by
    have hh : (streamHits ps).length ≤ 1024 := of_decide_eq_true hb
    simpa [ts, groupHits] using hh
  have hbound : ts.length * 30 * 31 + 30 < 2 ^ 20 := by
    have := PackedLanes.hit_bound
    nlinarith
  have hsum := PackedLanes.weightedSum_lane_add 20 31 101 30 30 ts (correction j g)
    (by decide) (by decide) (streamHits_guards ps g) (correction_mask j g hj) hbound i
  have htest : PackedLanes.lane 20 (streamTest ps j g) i =
      PackedLanes.lane 20 (PackedLanes.weightedSum ts + correction j g) i := by
    unfold streamTest
    rw [streamSum_eq ps g hg hr]
    split_ifs with hcut
    · simpa only [← pow_mul] using PackedLanes.lane_mod_prefix 20
        (PackedLanes.weightedSum ts + correction j g) 100 i (hretain hcut)
    · rfl
  have hd := PackedLanes.laneCheck_sound 101 (streamTest ps j g) hc i
  have hentry : PackedLanes.weightedLane 20 ts i = streamEntry ps (4 * i + g) := by
    unfold PackedLanes.weightedLane streamEntry
    simp only [ts, groupHits, List.map_map, Function.comp_def]
    apply congrArg PackedLanes.weightedSum
    apply List.map_congr_left
    intro h _hh
    exact Prod.ext rfl (by
      simpa only [group_eq_mask, PackedLanes.packedEntry] using
        PackedLanes.group_lane 101 g inverseColumns[h.1]! i hi)
  rw [htest, hsum, hentry] at hd
  exact hd

/-- General descriptor soundness, with no assumed product or geometric claim. -/
theorem stream_product_residue (ps : List (List Term)) (j : ℕ)
    (hc : streamCheck ps j = true) (hj : j < 403)
    (r : ℕ) (hr : r < 404) (hretain : r < 403 ∨ j < 335) :
    streamEntry ps r % 31 = if r = j then 1 else 0 := by
  have hchecks : streamRows ps = true ∧ streamCount ps = true ∧
      ∀ g < 4, streamGroup ps j g = true := by
    simpa only [streamCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      and_assoc] using hc
  obtain ⟨hrows, hcount, hgroups⟩ := hchecks
  have hg : r % 4 < 4 := Nat.mod_lt r (by decide)
  have hi : r / 4 < 101 := by omega
  have he : 4 * (r / 4) + r % 4 = r := by omega
  have hgroup := hgroups (r % 4) hg
  have hd := streamGroup_entries ps j (r % 4) (r / 4) hj hg hi
    hrows hcount hgroup (by omega)
  rw [correction_lane j (r % 4) (r / 4) hg, he] at hd
  have h := Nat.mod_eq_zero_of_dvd hd
  by_cases heq : r = j
  · subst r
    simp only [ite_true] at h ⊢
    have hs := Nat.mod_lt (streamEntry ps j) (by decide : 0 < 31)
    rw [Nat.add_mod] at h
    omega
  · simpa [heq] using h

/-- A future full descriptor table can be checked in independent intervals. -/
def descriptorIntervalCheck (ds : ℕ → List (List Term)) (start count : ℕ) : Bool :=
  (columns start count).all (fun j ↦ streamCheck (ds j) j)

/-- Soundness for any interval and any future table, using the committed inverse.
All assumptions are index bounds or closed Boolean checks, not matrix identities. -/
theorem descriptor_interval_product_residue (ds : ℕ → List (List Term))
    (start count : ℕ) (hc : descriptorIntervalCheck ds start count = true)
    (hend : start + count ≤ 403) (j : ℕ) (hlo : start ≤ j) (hhi : j < start + count)
    (r : ℕ) (hr : r < 404) (hretain : r < 403 ∨ j < 335) :
    streamEntry (ds j) r % 31 = if r = j then 1 else 0 := by
  have hmem := (mem_columns start count j).mpr ⟨hlo, hhi⟩
  exact stream_product_residue (ds j) j (List.all_eq_true.mp hc j hmem)
    (by omega) r hr hretain

/-- The generic entry notion specializes definitionally to the original pilot. -/
theorem streamEntry_descriptors (j r : ℕ) :
    streamEntry (descriptors j) r = entrySum j r := rfl

/-- The saved largest-raw descriptor is indexed by the last quartic column. -/
theorem raw_descriptor : descriptors 334 = [factor 2, factor 1, factor 1, factor 1] :=
  rfl

/-- Every saved typical-interval descriptor has three factors. -/
theorem typical_descriptor_lengths :
    (columns 352 32).all (fun j ↦ (descriptors j).length == 3) = true := by decide

/-- Largest-raw row coverage, independently checked from the literal stream. -/
theorem raw_rows : rowsCheck (columns 334 1) = true := by decide +kernel

/-- Largest-raw duplicate-inclusive hit bound. -/
theorem raw_counts : countsCheck (columns 334 1) = true := by decide +kernel

/-- Largest-raw group zero, using the committed preexpanded inverse words. -/
theorem raw_g0 : groupsCheck (columns 334 1) 0 = true := by decide +kernel

/-- Largest-raw group one. -/
theorem raw_g1 : groupsCheck (columns 334 1) 1 = true := by decide +kernel

/-- Largest-raw group two. -/
theorem raw_g2 : groupsCheck (columns 334 1) 2 = true := by decide +kernel

/-- Largest-raw group three includes the untruncated relation row 403. -/
theorem raw_g3 : groupsCheck (columns 334 1) 3 = true := by decide +kernel

/-- All largest-raw column checks, assembled from independent declarations. -/
theorem raw_checked : intervalCheck 334 1 = true := by
  apply (listCheck_iff _).mpr
  refine ⟨raw_rows, raw_counts, ?_⟩
  intro g hg
  interval_cases g
  · exact raw_g0
  · exact raw_g1
  · exact raw_g2
  · exact raw_g3

/-- Largest-raw identity column, including the additional relation row. -/
theorem raw_product_residue (r : ℕ) (hr : r < 404) :
    entrySum 334 r % 31 = if r = 334 then 1 else 0 :=
  interval_product_residue 334 1 raw_checked (by decide) 334
    (by decide) (by decide) r hr (Or.inr (by decide))

/-- The extra quartic relation has residue zero at the largest-raw column. -/
theorem raw_relation_flag : entrySum 334 403 % 31 = 0 :=
  raw_product_residue 403 (by decide)

/-- All typical-interval hits are valid inverse column indices. -/
theorem typical_rows : rowsCheck (columns 352 32) = true := by decide +kernel

/-- Every typical-interval column separately satisfies the no-carry hit bound. -/
theorem typical_counts : countsCheck (columns 352 32) = true := by decide +kernel

/-- Typical interval group zero, with the actual global column corrections. -/
theorem typical_g0 : groupsCheck (columns 352 32) 0 = true := by decide +kernel

/-- Typical interval group one. -/
theorem typical_g1 : groupsCheck (columns 352 32) 1 = true := by decide +kernel

/-- Typical interval group two. -/
theorem typical_g2 : groupsCheck (columns 352 32) 2 = true := by decide +kernel

/-- Typical interval group three uses the specified cubic truncation. -/
theorem typical_g3 : groupsCheck (columns 352 32) 3 = true := by decide +kernel

/-- The 32 saved cubic columns pass all independent interval checks. -/
theorem typical_checked : intervalCheck 352 32 = true := by
  apply (listCheck_iff _).mpr
  refine ⟨typical_rows, typical_counts, ?_⟩
  intro g hg
  interval_cases g
  · exact typical_g0
  · exact typical_g1
  · exact typical_g2
  · exact typical_g3

/-- Every saved typical-interval column is an identity column on inverse rows. -/
theorem typical_product_residue (j : ℕ) (hlo : 352 ≤ j) (hhi : j < 384)
    (r : ℕ) (hr : r < 403) :
    entrySum j r % 31 = if r = j then 1 else 0 :=
  interval_product_residue 352 32 typical_checked (by decide) j hlo hhi
    r (by omega) (Or.inl hr)

/-- Scalar producer for the untruncated extra relation row, with no new words. -/
def relationSum (j : ℕ) : ℕ :=
  visitWord rowTree (fun i ↦ PackedLanes.packedEntry inverseColumns[i]! 403)
    (descriptors j) 0 0 1 0

/-- The scalar producer has exactly the original five-bit entry semantics. -/
theorem relationSum_eq (j : ℕ) : relationSum j = entrySum j 403 := by
  rw [relationSum, visitWord_eq_fold,
    fold_word (fun i ↦ PackedLanes.packedEntry inverseColumns[i]! 403), Nat.zero_add]
  rfl

/-- Actual cubic relation residues, in increasing selected column order.
Their nonzero values explain why the relation row must be dropped for cubics. -/
theorem typical_relation_values :
    (columns 352 32).map (fun j ↦ relationSum j % 31) =
      [4, 1, 22, 7, 11, 6, 28, 12, 29, 18, 17, 13, 1, 23, 21, 29,
       10, 9, 23, 26, 2, 21, 18, 30, 21, 8, 9, 5, 2, 16, 15, 12] := by
  decide +kernel

/-- The recorded extra-row values concern `entrySum`, without a new semantics. -/
theorem typical_relation_residues :
    (columns 352 32).map (fun j ↦ entrySum j 403 % 31) =
      [4, 1, 22, 7, 11, 6, 28, 12, 29, 18, 17, 13, 1, 23, 21, 29,
       10, 9, 23, 26, 2, 21, 18, 30, 21, 8, 9, 5, 2, 16, 15, 12] := by
  simpa only [relationSum_eq] using typical_relation_values

end IntegrableSystems.Variational.VBKP.ConjH.FastIntervals
