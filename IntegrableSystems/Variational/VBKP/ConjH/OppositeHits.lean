module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeExtraEntries
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeLookup
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeMatrix
public import IntegrableSystems.Variational.VBKP.ConjH.InverseWords

/-!
# Actual opposite-face coefficients as packed modular hits

The producer concatenates the committed 288 normal columns and sixteen
split-normal product differences in their saved order. Terms are never
combined or deduplicated. Every coefficient is extracted from the integer
polynomial before reduction modulo 31. The balanced lookup is already
proved to return precisely the selected ordinary cubic rows.

The checker uses 76 lanes in each of four groups, hence all 304 rows.
The row and scalar bounds and the duplicate-inclusive count guard are
proved structurally, independently of the inverse words. Only the four
inverse-product group checks remain for the computational leaves.

A covering family of checked intervals therefore supplies a left inverse
of the genuine selected integer matrix. Its geometric consequences use
OppositeMatrix, including its normal-division and signed-boundary bridges.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OFullCheck

/-- Ordered, duplicate-inclusive terms of one actual selected O column. -/
def terms (j : Fin 304) : List (ℕ × ℕ) :=
  if h : j.val < 288 then OppositeNormalEntries.normalTerms ⟨j.val, h⟩
  else OppositeExtraEntries.extraTerms ⟨j.val - 288, by omega⟩

/-- The first block uses ordinary normal times quadratic monomials. -/
@[simp] theorem terms_normal (j : Fin 288) :
    terms (OppositeOrder.normalEmbedding j) = OppositeNormalEntries.normalTerms j := by
  simp [terms, OppositeOrder.normalEmbedding, j.isLt]

/-- The last block uses lower product minus upper product, without a face sign. -/
@[simp] theorem terms_extra (j : Fin 16) :
    terms (OppositeOrder.extraEmbedding j) = OppositeExtraEntries.extraTerms j := by
  simp [terms, OppositeOrder.extraEmbedding]

/-- At most 128 occurrences precede row lookup, including repeated keys. -/
theorem terms_length_le (j : Fin 304) : (terms j).length ≤ 128 := by
  unfold terms
  split <;> simp

/-- Every supplied scalar is the canonical residue of its integer coefficient. -/
theorem terms_scalar_lt (j : Fin 304) (t : ℕ × ℕ) (ht : t ∈ terms j) : t.2 < 31 := by
  unfold terms at ht
  split at ht
  · exact OppositeNormalEntries.normalTerms_weight_lt _ t ht
  · exact OppositeExtraEntries.extraTerms_weight_lt _ t ht

/-- Every supplied key is a carry-free ambient cubic key. -/
theorem terms_key_lt (j : Fin 304) (t : ℕ × ℕ) (ht : t ∈ terms j) : t.1 < 2 ^ 32 := by
  unfold terms at ht
  split at ht
  · exact OppositeNormalEntries.normalTerms_key_lt _ t ht
  · exact OppositeExtraEntries.extraTerms_key_lt _ t ht

/-- Executable column hits, empty outside the selected matrix domain. -/
def hits (j : ℕ) : List (ℕ × ℕ) :=
  if hj : j < 304 then OppositeLookup.hits (terms ⟨j, hj⟩) else []

/-- No finite enumeration is needed to evaluate a genuine selected column. -/
@[simp] theorem hits_fin (j : Fin 304) :
    hits j.val = OppositeLookup.hits (terms j) := by
  simp only [hits, dite_eq_left j.isLt]

/-- Inputs beyond the column domain have no contributions. -/
theorem hits_of_ge {j : ℕ} (hj : 304 ≤ j) : hits j = [] := by
  simp only [hits, dite_eq_right (by omega : ¬j < 304)]

/-- Normal column evaluation preserves the committed order and all occurrences. -/
theorem hits_normal (j : Fin 288) :
    hits j.val = OppositeLookup.hits (OppositeNormalEntries.normalTerms j) := by
  have h := hits_fin (OppositeOrder.normalEmbedding j)
  rw [terms_normal] at h
  simpa only [OppositeOrder.normalEmbedding, Function.Embedding.coeFn_mk,
    terms_normal] using h

/-- Extra column evaluation preserves both complete sixty-four-term products. -/
theorem hits_extra (j : Fin 16) :
    hits (288 + j.val) = OppositeLookup.hits (OppositeExtraEntries.extraTerms j) := by
  have h := hits_fin (OppositeOrder.extraEmbedding j)
  rw [terms_extra] at h
  simpa only [OppositeOrder.extraEmbedding, Function.Embedding.coeFn_mk,
    terms_extra] using h

/-- Lookup cannot increase the duplicate-inclusive count. -/
theorem hits_length_le (j : ℕ) : (hits j).length ≤ 128 := by
  by_cases hj : j < 304
  · rw [hits, dite_eq_left hj]
    exact (OppositeLookup.hits_length_le _).trans (terms_length_le _)
  · simp only [hits, dite_eq_right hj, List.length_nil]
    omega

/-- Every emitted row belongs to the selected 304-row minor. -/
theorem hits_row_lt (j : ℕ) (h : ℕ × ℕ) (hh : h ∈ hits j) : h.1 < 304 := by
  by_cases hj : j < 304
  · rw [hits, dite_eq_left hj] at hh
    exact OppositeLookup.hits_lt _ h hh
  · simp only [hits, dite_eq_right hj, List.not_mem_nil] at hh

/-- Balanced lookup copies the supplied canonical coefficient unchanged. -/
theorem hits_scalar_lt (j : ℕ) (h : ℕ × ℕ) (hh : h ∈ hits j) : h.2 < 31 := by
  by_cases hj : j < 304
  · rw [hits, dite_eq_left hj] at hh
    exact OppositeLookup.hits_residue_lt _ 31 (terms_scalar_lt _) h hh
  · simp only [hits, dite_eq_right hj, List.not_mem_nil] at hh

/-- The finite-row checker guard holds independently of the inverse words. -/
theorem rowCheck (j : ℕ) : SparseInverse.rowCheck 76 hits j = true := by
  apply List.all_eq_true.mpr
  intro h hh
  exact decide_eq_true (hits_row_lt j h hh)

/-- Every coefficient meets the cap-thirty scalar guard. -/
theorem scalarCheck (j : ℕ) : SparseInverse.scalarCheck hits j = true := by
  apply List.all_eq_true.mpr
  intro h hh
  exact decide_eq_true (by have := hits_scalar_lt j h hh; omega)

/-- The complete 128-term stream is below the carry-safe 1,024-hit bound. -/
theorem countCheck (j : ℕ) : SparseInverse.countCheck hits j = true := by
  exact decide_eq_true ((hits_length_le j).trans (by decide))

/-- Casting natural row weights gives the duplicate-inclusive modular sum. -/
theorem rowWeight_cast (hs : List (ℕ × ℕ)) (i : ℕ) :
    (SparseInverse.rowWeight hs i : ZMod 31) = OppositeLookup.rowSum hs i := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [SparseInverse.rowWeight_cons, Nat.cast_add, OppositeLookup.rowSum,
      RestrictionLookup.rowSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split <;> simp

noncomputable section

/-- Exact coefficient formula for the whole selected integer minor modulo 31. -/
theorem matrixZ_coeff_eq_weightSum (i j : Fin 304) :
    (OppositeMatrix.matrixZ i j : ZMod 31) =
      RestrictionTerms.weightSum (terms j) (OppositeOrder.rowKey i) := by
  by_cases hj : j.val < 288
  · let k : Fin 288 := ⟨j.val, hj⟩
    have he : OppositeOrder.normalEmbedding k = j := Fin.ext rfl
    rw [← he, OppositeMatrix.matrixZ_normal, terms_normal]
    exact OppositeNormalEntries.normalColumnZ_coeff_eq_weightSum i k
  · let k : Fin 16 := ⟨j.val - 288, by omega⟩
    have he : OppositeOrder.extraEmbedding k = j := Fin.ext (by
      simp only [OppositeOrder.extraEmbedding, Function.Embedding.coeFn_mk, k]
      omega)
    rw [← he, OppositeMatrix.matrixZ_extra, terms_extra]
    exact OppositeExtraEntries.differenceZ_coeff_eq_weightSum i k

/-- The actual integer coefficient and the executable sparse entry coincide. -/
theorem matrixZ_entry (i j : Fin 304) :
    (OppositeMatrix.matrixZ i j : ZMod 31) = SparseInverse.hitMatrix 76 hits i j := by
  rw [SparseInverse.hitMatrix, hits_fin, rowWeight_cast, OppositeLookup.rowSum_hits]
  exact matrixZ_coeff_eq_weightSum i j

/-- The semantic minor is exactly the saved hit matrix, with 76 lanes per group. -/
theorem castMatrix_eq_hitMatrix :
    MinorTransfer.castMatrix (ZMod 31) OppositeMatrix.matrixZ =
      SparseInverse.hitMatrix 76 hits := by
  ext i j
  exact matrixZ_entry i j

end

/-- The four independent packed groups on an interval of selected columns. -/
def groupIntervalCheck (inverseWords : ℕ → ℕ) (start count : ℕ) : Bool :=
  (List.range 4).all (SparseInverse.groupsCheck 76 inverseWords hits
    (SparseInverse.columns start count))

/-- Structural guards reduce the full interval checker to its four group checks. -/
theorem intervalCheck_iff (inverseWords : ℕ → ℕ) (start count : ℕ) :
    SparseInverse.intervalCheck 76 inverseWords hits start count = true ↔
      groupIntervalCheck inverseWords start count = true := by
  rw [SparseInverse.intervalCheck, SparseInverse.listCheck_iff]
  have hr : SparseInverse.rowsCheck 76 hits (SparseInverse.columns start count) = true :=
    List.all_eq_true.mpr (fun j _ => rowCheck j)
  have hs : SparseInverse.scalarsCheck hits (SparseInverse.columns start count) = true :=
    List.all_eq_true.mpr (fun j _ => scalarCheck j)
  have hb : SparseInverse.countsCheck hits (SparseInverse.columns start count) = true :=
    List.all_eq_true.mpr (fun j _ => countCheck j)
  simp only [hr, hs, hb, true_and, groupIntervalCheck, List.all_eq_true, List.mem_range]

noncomputable section

/-- Interval coverage supplies a left inverse of the genuine selected O minor. -/
theorem leftInverse_of_interval_cover (inverseWords : ℕ → ℕ)
    (blocks : List (ℕ × ℕ))
    (hc : ∀ block ∈ blocks, SparseInverse.intervalCheck 76 inverseWords hits
      block.1 block.2 = true)
    (hcover : ∀ j < 304, ∃ block ∈ blocks,
      block.1 ≤ j ∧ j < block.1 + block.2) :
    SparseInverse.B 76 inverseWords *
      MinorTransfer.castMatrix (ZMod 31) OppositeMatrix.matrixZ = 1 := by
  rw [castMatrix_eq_hitMatrix]
  exact SparseInverse.leftInverse_of_interval_cover 76 inverseWords hits blocks hc hcover

/-- A single full-interval certificate supplies the same actual left inverse. -/
theorem leftInverse_of_interval (inverseWords : ℕ → ℕ)
    (hc : SparseInverse.intervalCheck 76 inverseWords hits 0 304 = true) :
    SparseInverse.B 76 inverseWords *
      MinorTransfer.castMatrix (ZMod 31) OppositeMatrix.matrixZ = 1 := by
  rw [castMatrix_eq_hitMatrix]
  exact SparseInverse.leftInverse_of_interval 76 inverseWords hits hc

end

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
set_option Elab.async false

/-- Normal six-column group: kernel decision benchmark. -/
theorem pilot_normal_decide :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 0 6) 0 = true := by decide +kernel

/-- The same complete extra column: kernel decision benchmark. -/
theorem pilot_extra_decide :
    SparseInverse.groupsCheck 76 InverseWords.oppositeWords hits
      (SparseInverse.columns 303 1) 0 = true := by decide +kernel

end IntegrableSystems.Variational.VBKP.ConjH.OFullCheck
