module

public import IntegrableSystems.Variational.VBKP.ConjH.FastPilot
public import IntegrableSystems.Variational.VBKP.ConjH.SelectedRankBounds

/-!
# From duplicate-preserving hits to the selected matrix

The saved hit stream defines a 403-square matrix over `ZMod 31`. Each entry
sums every hit at its row, including repeated hits. The first 403 lanes of
the saved inverse words define `B`; lane 403 defines the relation `h`.

Finite sum interchange identifies the natural-number `entrySum` with the
corresponding matrix product after reduction. The row guard is essential:
it ensures that the finite matrix accounts for every emitted hit.

The rank conclusions below are conditional on the still separate universal
column checks and on linkage to an integer matrix with its structural zero
block. The flag identity is required only on the 335 quartic columns.
No characteristic-zero relation is inferred from the modular flag.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.HitMatrix

open Matrix
open IntegrableSystems.Variational.VBKP.MinorTransfer


/-- Sum all weights at one row, retaining repeated hits. -/
def rowWeight (hs : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (hs.map fun hit ↦ if hit.1 = i then hit.2 else 0).sum

/-- The selected matrix, with one column for each saved descriptor. -/
def hitMatrix : Matrix (Fin 403) (Fin 403) (ZMod 31) :=
  fun i j ↦ (rowWeight (FastPilot.columnHits j.val) i.val : ZMod 31)

/-- The first 403 inverse-output lanes, in matrix row and column order. -/
def B : Matrix (Fin 403) (Fin 403) (ZMod 31) :=
  fun i k ↦ (PackedLanes.packedEntry FastPilot.inverseColumns[k.val]! i.val : ZMod 31)

/-- The extra inverse-output lane, used only as a modular relation. -/
def h : Fin 403 → ZMod 31 :=
  fun k ↦ (PackedLanes.packedEntry FastPilot.inverseColumns[k.val]! 403 : ZMod 31)

@[simp] theorem rowWeight_nil (i : ℕ) : rowWeight [] i = 0 := rfl

/-- A new hit is added even when earlier hits already use its row. -/
@[simp] theorem rowWeight_cons (hit : ℕ × ℕ) (hs : List (ℕ × ℕ)) (i : ℕ) :
    rowWeight (hit :: hs) i =
      (if hit.1 = i then hit.2 else 0) + rowWeight hs i := rfl

/-- Concatenated streams add their row weights; neither is deduplicated. -/
theorem rowWeight_append (xs ys : List (ℕ × ℕ)) (i : ℕ) :
    rowWeight (xs ++ ys) i = rowWeight xs i + rowWeight ys i := by
  simp [rowWeight, List.map_append, List.sum_append]

/-- Interchange the row sum and the list sum. The bound says that every
hit is represented among the finite rows. -/
theorem sum_rowWeight {n : ℕ} (hs : List (ℕ × ℕ)) (f : ℕ → ℕ)
    (hr : ∀ hit ∈ hs, hit.1 < n) :
    (∑ i : Fin n, f i.val * rowWeight hs i.val) =
      PackedLanes.weightedSum (hs.map fun hit ↦ (hit.2, f hit.1)) := by
  induction hs with
  | nil => simp [PackedLanes.weightedSum]
  | cons hit hs ih =>
    have hb : hit.1 < n := hr hit (by simp)
    have ht : ∀ a ∈ hs, a.1 < n := fun a ha ↦ hr a (by simp [ha])
    have hd : (∑ i : Fin n, f i.val * (if hit.1 = i.val then hit.2 else 0)) =
        hit.2 * f hit.1 := by
      simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_eq_single (⟨hit.1, hb⟩ : Fin n)]
      · simp [mul_comm]
      · intro b _ hne
        have hn : hit.1 ≠ b.val := by
          intro he
          exact hne (Fin.ext he.symm)
        simp [hn]
      · simp
    simp only [rowWeight_cons, mul_add, Finset.sum_add_distrib, hd,
      ih ht, List.map_cons, PackedLanes.weightedSum]

/-- The Boolean guard gives the bound needed for finite sum interchange. -/
theorem rows_lt (j : ℕ) (hr : FastPilot.rowCheck j = true) :
    ∀ hit ∈ FastPilot.columnHits j, hit.1 < 403 := by
  intro hit hh
  exact of_decide_eq_true (List.all_eq_true.mp hr hit hh)

/-- All 404 inverse-output lanes share one natural-number summation law. -/
theorem entrySum_eq_sum (j r : ℕ) (hr : FastPilot.rowCheck j = true) :
    FastPilot.entrySum j r = ∑ k : Fin 403,
      PackedLanes.packedEntry FastPilot.inverseColumns[k.val]! r *
        rowWeight (FastPilot.columnHits j) k.val := by
  exact (sum_rowWeight (FastPilot.columnHits j)
    (fun k ↦ PackedLanes.packedEntry FastPilot.inverseColumns[k]! r) (rows_lt j hr)).symm

/-- Ordinary output lanes are precisely entries of `B * hitMatrix`. -/
theorem entrySum_cast (j r : Fin 403) (hr : FastPilot.rowCheck j.val = true) :
    (FastPilot.entrySum j.val r.val : ZMod 31) = (B * hitMatrix) r j := by
  rw [entrySum_eq_sum j.val r.val hr]
  simp only [Nat.cast_sum, Nat.cast_mul, Matrix.mul_apply, B, hitMatrix]

/-- Lane 403 is precisely the row product of the saved modular relation. -/
theorem flag_entrySum_cast (j : Fin 403) (hr : FastPilot.rowCheck j.val = true) :
    (FastPilot.entrySum j.val 403 : ZMod 31) = (h ᵥ* hitMatrix) j := by
  rw [entrySum_eq_sum j.val 403 hr]
  simp only [Nat.cast_sum, Nat.cast_mul, Matrix.vecMul, dotProduct, h, hitMatrix]

/-- Taking the residue before casting has the same matrix-product meaning. -/
theorem entrySum_residue (j r : Fin 403) (hr : FastPilot.rowCheck j.val = true) :
    ((FastPilot.entrySum j.val r.val % 31 : ℕ) : ZMod 31) =
      (B * hitMatrix) r j := by
  rw [ZMod.natCast_mod, entrySum_cast j r hr]

/-- The flag residue has the same row-product meaning. No quartic or cubic
restriction is needed for the summation law itself. -/
theorem flag_entrySum_residue (j : Fin 403) (hr : FastPilot.rowCheck j.val = true) :
    ((FastPilot.entrySum j.val 403 % 31 : ℕ) : ZMod 31) = (h ᵥ* hitMatrix) j := by
  rw [ZMod.natCast_mod, flag_entrySum_cast j hr]

/-- The committed nonzero-tail check supplies an actual nonzero field entry. -/
theorem nonzero_test_tail : ∃ i : Fin 37, h (SelectedRankBounds.testRow i) ≠ 0 := by
  obtain ⟨i, hi, hn⟩ := List.any_eq_true.mp FastPilot.nonzero_test_tail
  have hib : i < 37 := List.mem_range.mp hi
  refine ⟨⟨i, hib⟩, ?_⟩
  have hn' : PackedLanes.packedEntry FastPilot.inverseColumns[366 + i]! 403 % 31 ≠ 0 := by
    simpa using hn
  change (PackedLanes.packedEntry FastPilot.inverseColumns[(SelectedRankBounds.testRow ⟨i, hib⟩).val]!
    403 : ZMod 31) ≠ 0
  rw [SelectedRankBounds.testRow_val]
  intro hz
  apply hn'
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)

/-- Universally checked ordinary residues supply the matrix left inverse. -/
theorem leftInverse_of_entries
    (hr : ∀ j : Fin 403, FastPilot.rowCheck j.val = true)
    (he : ∀ j r : Fin 403,
      FastPilot.entrySum j.val r.val % 31 = if r = j then 1 else 0) :
    B * hitMatrix = 1 := by
  ext r j
  rw [← entrySum_residue j r (hr j), he j r]
  by_cases hij : r = j <;> simp [hij, Matrix.one_apply]

/-- Only the first 335 flag residues are needed. The other 68 flag lanes
are deliberately absent from this hypothesis. -/
theorem relation_of_entries
    (hr : ∀ j : Fin 403, FastPilot.rowCheck j.val = true)
    (he : ∀ j : Fin 335, FastPilot.entrySum j.val 403 % 31 = 0) :
    h ᵥ* SelectedRankBounds.quarticColumns hitMatrix = 0 := by
  funext j
  change (h ᵥ* hitMatrix) (SelectedRankBounds.quarticColumn j) = 0
  rw [← flag_entrySum_residue _ (hr _)]
  simp only [SelectedRankBounds.quarticColumn_val, he, Nat.cast_zero]

/-- The four group checks imply divisibility at every retained lane.
Lane 403 is retained exactly when the input is quartic. -/
theorem checked_entry_identity (j r : ℕ) (hj : j < 403) (hr : r < 404)
    (hrow : FastPilot.rowCheck j = true) (hcount : FastPilot.countCheck j = true)
    (hgroups : ∀ g, g < 4 → FastPilot.groupCheck j g = true)
    (hretain : 335 ≤ j → r < 403) :
    31 ∣ FastPilot.entrySum j r + if r = j then 30 else 0 := by
  have hg : r % 4 < 4 := Nat.mod_lt r (by decide)
  have hi : r / 4 < 101 := by omega
  have he : 4 * (r / 4) + r % 4 = r := by omega
  have hd := FastPilot.groupCheck_entries j (r % 4) (r / 4) hj hg hi
    hrow hcount (hgroups _ hg) (by
      intro hc
      have := hretain hc.1
      omega)
  simpa only [FastPilot.correction_lane j (r % 4) (r / 4) hg, he] using hd

/-- A checked retained lane has its required residue. This includes the
flag on quartic inputs without imposing it on cubic inputs. -/
theorem checked_entry_residue (j r : ℕ) (hj : j < 403) (hr : r < 404)
    (hrow : FastPilot.rowCheck j = true) (hcount : FastPilot.countCheck j = true)
    (hgroups : ∀ g, g < 4 → FastPilot.groupCheck j g = true)
    (hretain : 335 ≤ j → r < 403) :
    FastPilot.entrySum j r % 31 = if r = j then 1 else 0 := by
  have hd := Nat.mod_eq_zero_of_dvd
    (checked_entry_identity j r hj hr hrow hcount hgroups hretain)
  by_cases he : r = j
  · subst r
    simp only [ite_true] at hd ⊢
    have hs := Nat.mod_lt (FastPilot.entrySum j j) (by decide : 0 < 31)
    rw [Nat.add_mod] at hd
    omega
  · simpa only [he, ite_false, Nat.add_zero] using hd

/-- Transfer the selected full rank and the quartic-block lower bound to
any characteristic-zero field. Matrix linkage and the structural integer
zero block remain explicit obligations for the semantic closure matrix. -/
theorem selected_rank_bounds (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i) (SelectedRankBounds.quarticColumn j) = 0)
    (hr : ∀ j : Fin 403, FastPilot.rowCheck j.val = true)
    (he : ∀ j r : Fin 403,
      FastPilot.entrySum j.val r.val % 31 = if r = j then 1 else 0)
    (hf : ∀ j : Fin 335, FastPilot.entrySum j.val 403 % 31 = 0) :
    (castMatrix K M).rank = 403 ∧
      299 ≤ (SelectedRankBounds.quarticBlock (castMatrix K M)).rank := by
  apply SelectedRankBounds.selected_rank_bounds K M B
  · rw [hm]
    exact leftInverse_of_entries hr he
  · exact hz
  · rw [hm]
    exact relation_of_entries hr hf
  · exact nonzero_test_tail

/-- The same rank conclusions directly from universal Boolean checks.
Independent interval modules may discharge these guards; this module
performs no enumeration of the 403 columns. -/
theorem selected_rank_bounds_of_checks (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = hitMatrix)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0)
    (hr : ∀ j : Fin 403, FastPilot.rowCheck j.val = true)
    (hc : ∀ j : Fin 403, FastPilot.countCheck j.val = true)
    (hg : ∀ j : Fin 403, ∀ g, g < 4 → FastPilot.groupCheck j.val g = true) :
    (castMatrix K M).rank = 403 ∧
      299 ≤ (SelectedRankBounds.quarticBlock (castMatrix K M)).rank := by
  apply selected_rank_bounds K M hm hz hr
  · intro j r
    have he := checked_entry_residue j.val r.val j.isLt (by omega)
      (hr j) (hc j) (hg j) (by omega)
    simpa only [Fin.ext_iff] using he
  · intro j
    have hj : j.val < 335 := j.isLt
    have he := checked_entry_residue j.val 403 (by omega) (by decide)
      (hr (SelectedRankBounds.quarticColumn j))
      (hc (SelectedRankBounds.quarticColumn j))
      (hg (SelectedRankBounds.quarticColumn j)) (by omega)
    simpa only [show 403 ≠ j.val by omega, ite_false] using he

end IntegrableSystems.Variational.VBKP.ConjH.HitMatrix
