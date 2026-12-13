module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionTerms
public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionLookup
public import IntegrableSystems.Variational.VBKP.ConjH.SparseInverse
public import IntegrableSystems.Variational.VBKP.ConjH.WitnessBoundary

/-!
# Semantic restriction matrix and packed interval soundness

The executable input `hits` uses the committed multiplier order and balanced
selected-row lookup. Every contribution is retained, including repetitions.
The polynomial coefficient matrix over the integers reduces to exactly this
hit matrix modulo 31. The row, scalar and count guards hold for every column;
in particular the duplicate-inclusive count is at most twelve.

The inverse words remain arbitrary parameters. Checked intervals covering all
360 columns imply a left inverse of the actual geometric matrix, injectivity
of the multiplier map W, and the cubic boundary injection at the witness.
No inverse words or closed inverse-product checks are supplied here. The
first sixteen columns pilot only the executable guards and hit counts.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix

/-- Executable restriction columns, with empty output outside the matrix. -/
def hits (j : ℕ) : List (ℕ × ℕ) :=
  if hj : j < 360 then RestrictionLookup.hits (RestrictionTerms.terms ⟨j, hj⟩)
  else []

/-- At a genuine column, evaluation needs no index conversion or enumeration. -/
@[simp] theorem hits_fin (j : Fin 360) :
    hits j.val = RestrictionLookup.hits (RestrictionTerms.terms j) := by
  simp only [hits, dite_eq_left j.isLt]

/-- Outside the finite column domain the producer is empty. -/
theorem hits_of_ge {j : ℕ} (hj : 360 ≤ j) : hits j = [] := by
  simp only [hits, dite_eq_right (by omega : ¬j < 360)]

/-- A binary lookup produces at most one selected row. This is independent
of ordering, key bounds, or the concrete saved table. -/
theorem lookup_length_le_one (t : RestrictionLookup.RowTree) (k : ℕ) :
    (t.lookup k).length ≤ 1 := by
  induction t with
  | nil => simp [RestrictionLookup.RowTree.lookup]
  | node key row l r hl hr =>
    simp only [RestrictionLookup.RowTree.lookup]
    split_ifs <;> simp_all

/-- A term hits at most one selected row, so lookup cannot inflate its count. -/
theorem lookup_hits_length_le (ts : List (ℕ × ℕ)) :
    (RestrictionLookup.hits ts).length ≤ ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := lookup_length_le_one RestrictionLookup.rowTree t.1
    simp only [RestrictionLookup.hits, List.flatMap_cons, List.length_append,
      List.length_map, List.length_cons] at ih ⊢
    change (RestrictionLookup.rowTree.lookup t.1).length + _ ≤ _
    omega

/-- The actual stream has at most twelve hits, even before combining residues. -/
theorem hits_length_le (j : ℕ) : (hits j).length ≤ 12 := by
  by_cases hj : j < 360
  · rw [hits, dite_eq_left hj]
    exact (lookup_hits_length_le _).trans (RestrictionTerms.terms_length_le _)
  · simp only [hits, dite_eq_right hj, List.length_nil]
    omega

/-- Every emitted row is one of the 360 selected semantic rows. -/
theorem hits_row_lt (j : ℕ) (h : ℕ × ℕ) (hh : h ∈ hits j) : h.1 < 360 := by
  by_cases hj : j < 360
  · rw [hits, dite_eq_left hj] at hh
    exact RestrictionLookup.hits_lt _ h hh
  · simp only [hits, dite_eq_right hj, List.not_mem_nil] at hh

/-- Every emitted scalar is the canonical residue of an integer coefficient. -/
theorem hits_scalar_lt (j : ℕ) (h : ℕ × ℕ) (hh : h ∈ hits j) : h.2 < 31 := by
  by_cases hj : j < 360
  · rw [hits, dite_eq_left hj] at hh
    obtain ⟨t, ht, hh⟩ := List.mem_flatMap.mp hh
    obtain ⟨i, _, he⟩ := List.mem_map.mp hh
    have hscalar := RestrictionTerms.term_weight_lt ⟨j, hj⟩ t ht
    rw [← he]
    exact hscalar
  · simp only [hits, dite_eq_right hj, List.not_mem_nil] at hh

/-- The finite-row guard holds without any inverse data. -/
theorem rowCheck (j : ℕ) : SparseInverse.rowCheck 90 hits j = true := by
  apply List.all_eq_true.mpr
  intro h hh
  exact decide_eq_true (hits_row_lt j h hh)

/-- The cap-thirty scalar guard holds without any inverse data. -/
theorem scalarCheck (j : ℕ) : SparseInverse.scalarCheck hits j = true := by
  apply List.all_eq_true.mpr
  intro h hh
  exact decide_eq_true (by have := hits_scalar_lt j h hh; omega)

/-- Twelve terms are well within the carry-safe bound of 1,024 hits. -/
theorem countCheck (j : ℕ) : SparseInverse.countCheck hits j = true := by
  exact decide_eq_true ((hits_length_le j).trans (by decide))

/-- Casting the natural row weight agrees with the duplicate-inclusive
field sum used by the lookup specification. -/
theorem rowWeight_cast (hs : List (ℕ × ℕ)) (i : ℕ) :
    (SparseInverse.rowWeight hs i : ZMod 31) = RestrictionLookup.rowSum hs i := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [SparseInverse.rowWeight_cons, Nat.cast_add, RestrictionLookup.rowSum,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split <;> simp

noncomputable section

/-- The actual integer R minor, with every row and column order explicit. -/
def matrixZ : Matrix (Fin 360) (Fin 360) ℤ :=
  RestrictionEntries.orderedMatrixZ RestrictionOrder.rows RestrictionOrder.order

/-- Every entry of the geometric matrix is exactly the packed checker's entry
after reduction modulo 31. No matrix identity is an input hypothesis. -/
theorem matrixZ_entry (i j : Fin 360) :
    (matrixZ i j : ZMod 31) = SparseInverse.hitMatrix 90 hits i j := by
  rw [SparseInverse.hitMatrix, hits_fin, rowWeight_cast, RestrictionLookup.rowSum_hits]
  exact RestrictionTerms.orderedMatrixZ_eq_weightSum i j

/-- Matrix-level semantic linkage for consuming a packed left inverse. -/
theorem castMatrix_eq_hitMatrix :
    MinorTransfer.castMatrix (ZMod 31) matrixZ = SparseInverse.hitMatrix 90 hits := by
  ext i j
  exact matrixZ_entry i j

end

/-- Group-only interval check: all other computational guards are theorems. -/
def groupIntervalCheck (inverseWords : ℕ → ℕ) (start count : ℕ) : Bool :=
  (List.range 4).all (SparseInverse.groupsCheck 90 inverseWords hits
    (SparseInverse.columns start count))

/-- Adding the already proved guards gives the original complete checker. -/
theorem intervalCheck_iff (inverseWords : ℕ → ℕ) (start count : ℕ) :
    SparseInverse.intervalCheck 90 inverseWords hits start count = true ↔
      groupIntervalCheck inverseWords start count = true := by
  rw [SparseInverse.intervalCheck, SparseInverse.listCheck_iff]
  have hr : SparseInverse.rowsCheck 90 hits (SparseInverse.columns start count) = true :=
    List.all_eq_true.mpr (fun j _ => rowCheck j)
  have hs : SparseInverse.scalarsCheck hits (SparseInverse.columns start count) = true :=
    List.all_eq_true.mpr (fun j _ => scalarCheck j)
  have hb : SparseInverse.countsCheck hits (SparseInverse.columns start count) = true :=
    List.all_eq_true.mpr (fun j _ => countCheck j)
  simp only [hr, hs, hb, true_and, groupIntervalCheck, List.all_eq_true, List.mem_range]

noncomputable section

/-- Checked intervals covering the column domain give an actual R left inverse. -/
theorem leftInverse_of_interval_cover (inverseWords : ℕ → ℕ)
    (blocks : List (ℕ × ℕ))
    (hc : ∀ block ∈ blocks, SparseInverse.intervalCheck 90 inverseWords hits
      block.1 block.2 = true)
    (hcover : ∀ j < 360, ∃ block ∈ blocks,
      block.1 ≤ j ∧ j < block.1 + block.2) :
    SparseInverse.B 90 inverseWords * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1 := by
  rw [castMatrix_eq_hitMatrix]
  exact SparseInverse.leftInverse_of_interval_cover 90 inverseWords hits blocks hc hcover

/-- The full interval interface remains usable without selecting a partition. -/
theorem leftInverse_of_interval (inverseWords : ℕ → ℕ)
    (hc : SparseInverse.intervalCheck 90 inverseWords hits 0 360 = true) :
    SparseInverse.B 90 inverseWords * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1 := by
  rw [castMatrix_eq_hitMatrix]
  exact SparseInverse.leftInverse_of_interval 90 inverseWords hits hc

variable {K : Type*} [Field K] [CharZero K]

/-- Interval certificates for arbitrary words imply injectivity of semantic W
over every characteristic-zero field, via the proved integer matrix linkage. -/
theorem W_injective_of_interval_cover (inverseWords : ℕ → ℕ)
    (blocks : List (ℕ × ℕ))
    (hc : ∀ block ∈ blocks, SparseInverse.intervalCheck 90 inverseWords hits
      block.1 block.2 = true)
    (hcover : ∀ j < 360, ∃ block ∈ blocks,
      block.1 ≤ j ∧ j < block.1 + block.2) :
    Function.Injective (JetRestriction.W (K := K)) :=
  RestrictionEntries.W_injective_of_ordered_leftInverse RestrictionOrder.rows
    RestrictionOrder.order (SparseInverse.B 90 inverseWords)
    (leftInverse_of_interval_cover inverseWords blocks hc hcover)

/-- A full checked interval gives the same semantic injection directly. -/
theorem W_injective_of_interval (inverseWords : ℕ → ℕ)
    (hc : SparseInverse.intervalCheck 90 inverseWords hits 0 360 = true) :
    Function.Injective (JetRestriction.W (K := K)) :=
  RestrictionEntries.W_injective_of_ordered_leftInverse RestrictionOrder.rows
    RestrictionOrder.order (SparseInverse.B 90 inverseWords)
    (leftInverse_of_interval inverseWords hc)

/-- Cubic boundary injection at the actual witness follows from the same
interval checks, with the tangent geometry already discharged. -/
theorem injectiveThree_of_interval_cover (inverseWords : ℕ → ℕ)
    (blocks : List (ℕ × ℕ))
    (hc : ∀ block ∈ blocks, SparseInverse.intervalCheck 90 inverseWords hits
      block.1 block.2 = true)
    (hcover : ∀ j < 360, ∃ block ∈ blocks,
      block.1 ≤ j ∧ j < block.1 + block.2) :
    BoundaryProlongation.InjectiveThree (WitnessTangent.dx (K := K)) :=
  WitnessBoundary.injectiveThree (W_injective_of_interval_cover inverseWords blocks hc hcover)

/-- The direct full-interval version of cubic boundary injection. -/
theorem injectiveThree_of_interval (inverseWords : ℕ → ℕ)
    (hc : SparseInverse.intervalCheck 90 inverseWords hits 0 360 = true) :
    BoundaryProlongation.InjectiveThree (WitnessTangent.dx (K := K)) :=
  WitnessBoundary.injectiveThree (W_injective_of_interval inverseWords hc)

/-- Group checks suffice for a covering family, since all guards are proved. -/
theorem W_injective_of_group_interval_cover (inverseWords : ℕ → ℕ)
    (blocks : List (ℕ × ℕ))
    (hc : ∀ block ∈ blocks, groupIntervalCheck inverseWords block.1 block.2 = true)
    (hcover : ∀ j < 360, ∃ block ∈ blocks,
      block.1 ≤ j ∧ j < block.1 + block.2) :
    Function.Injective (JetRestriction.W (K := K)) :=
  W_injective_of_interval_cover inverseWords blocks
    (fun block hb => (intervalCheck_iff inverseWords block.1 block.2).mpr (hc block hb)) hcover

end

/-! Small closed kernel pilots evaluate the original producer, with no alternate
table. They deliberately check no inverse products. -/

set_option profiler true in
/-- First sixteen columns: row-bound pilot by direct kernel conversion. -/
theorem pilot_rows_rfl :
    SparseInverse.rowsCheck 90 hits (SparseInverse.columns 0 16) = true := rfl

set_option profiler true in
/-- The same row-bound pilot using the kernel decision procedure. -/
theorem pilot_rows :
    SparseInverse.rowsCheck 90 hits (SparseInverse.columns 0 16) = true := by decide +kernel

/-- First sixteen columns: scalar guard pilot. -/
theorem pilot_scalars :
    SparseInverse.scalarsCheck hits (SparseInverse.columns 0 16) = true := by decide +kernel

/-- First sixteen columns: duplicate-inclusive count guard pilot. -/
theorem pilot_counts :
    SparseInverse.countsCheck hits (SparseInverse.columns 0 16) = true := by decide +kernel

/-- The tighter twelve-hit bound is checked on the same literal producer. -/
theorem pilot_tight_counts :
    (SparseInverse.columns 0 16).all (fun j => (hits j).length ≤ 12) = true := by
  decide +kernel

end IntegrableSystems.Variational.VBKP.ConjH.RestrictionMatrix
