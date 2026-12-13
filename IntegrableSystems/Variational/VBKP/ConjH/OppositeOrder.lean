module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionOrder

/-!
# Concrete ordering of the selected opposite-face minor

The 304 ambient rows are cubic monomials, transcribed from the pinned
`opposites.row_keys`. The first 288 columns are all face-major quadratic
multipliers, in the degree-two part (offset nine) of `RestrictionOrder`.
The final sixteen columns are the saved selection from the forty opposite
cubics. Each such cubic is indexed by a pair and a sorted triple from the
first three of its six transverse slots. Local masks have increasing decimal
order. This module supplies ordering and exponent metadata only.

`scripts/cas/vbkp-conjh/tier1/emit_o_order.py --check` checks the transcription
against the pinned JSON, without computing matrix entries or new witnesses.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeOrder

open RestrictionOrder

-- BEGIN GENERATED ROWS
set_option maxRecDepth 2048 in
/-- The 304 cubic row keys of the pinned O minor. -/
def rowData : Fin 304 → {xs : List (Fin 16) // xs.length = 3} :=
  ![⟨[0, 0, 0], by decide⟩,
    ⟨[0, 0, 1], by decide⟩,
    ⟨[0, 0, 2], by decide⟩,
    ⟨[0, 0, 3], by decide⟩,
    ⟨[0, 0, 4], by decide⟩,
    ⟨[0, 0, 5], by decide⟩,
    ⟨[0, 0, 6], by decide⟩,
    ⟨[0, 0, 7], by decide⟩,
    ⟨[0, 0, 8], by decide⟩,
    ⟨[0, 0, 9], by decide⟩,
    ⟨[0, 0, 10], by decide⟩,
    ⟨[0, 0, 11], by decide⟩,
    ⟨[0, 0, 12], by decide⟩,
    ⟨[0, 0, 13], by decide⟩,
    ⟨[0, 0, 14], by decide⟩,
    ⟨[0, 1, 1], by decide⟩,
    ⟨[0, 1, 2], by decide⟩,
    ⟨[0, 1, 3], by decide⟩,
    ⟨[0, 1, 4], by decide⟩,
    ⟨[0, 1, 5], by decide⟩,
    ⟨[0, 1, 6], by decide⟩,
    ⟨[0, 1, 7], by decide⟩,
    ⟨[0, 1, 8], by decide⟩,
    ⟨[0, 1, 9], by decide⟩,
    ⟨[0, 1, 10], by decide⟩,
    ⟨[0, 1, 11], by decide⟩,
    ⟨[0, 1, 12], by decide⟩,
    ⟨[0, 1, 13], by decide⟩,
    ⟨[0, 2, 2], by decide⟩,
    ⟨[0, 2, 3], by decide⟩,
    ⟨[0, 2, 4], by decide⟩,
    ⟨[0, 2, 5], by decide⟩,
    ⟨[0, 2, 6], by decide⟩,
    ⟨[0, 2, 7], by decide⟩,
    ⟨[0, 2, 8], by decide⟩,
    ⟨[0, 2, 9], by decide⟩,
    ⟨[0, 2, 10], by decide⟩,
    ⟨[0, 2, 11], by decide⟩,
    ⟨[0, 2, 12], by decide⟩,
    ⟨[0, 2, 14], by decide⟩,
    ⟨[0, 3, 3], by decide⟩,
    ⟨[0, 3, 4], by decide⟩,
    ⟨[0, 3, 5], by decide⟩,
    ⟨[0, 3, 6], by decide⟩,
    ⟨[0, 3, 7], by decide⟩,
    ⟨[0, 3, 8], by decide⟩,
    ⟨[0, 3, 9], by decide⟩,
    ⟨[0, 3, 10], by decide⟩,
    ⟨[0, 3, 11], by decide⟩,
    ⟨[0, 4, 4], by decide⟩,
    ⟨[0, 4, 5], by decide⟩,
    ⟨[0, 4, 6], by decide⟩,
    ⟨[0, 4, 7], by decide⟩,
    ⟨[0, 4, 8], by decide⟩,
    ⟨[0, 4, 9], by decide⟩,
    ⟨[0, 4, 10], by decide⟩,
    ⟨[0, 4, 12], by decide⟩,
    ⟨[0, 4, 13], by decide⟩,
    ⟨[0, 4, 14], by decide⟩,
    ⟨[0, 5, 5], by decide⟩,
    ⟨[0, 5, 6], by decide⟩,
    ⟨[0, 5, 7], by decide⟩,
    ⟨[0, 5, 8], by decide⟩,
    ⟨[0, 5, 9], by decide⟩,
    ⟨[0, 5, 12], by decide⟩,
    ⟨[0, 5, 13], by decide⟩,
    ⟨[0, 6, 6], by decide⟩,
    ⟨[0, 6, 7], by decide⟩,
    ⟨[0, 6, 8], by decide⟩,
    ⟨[0, 6, 10], by decide⟩,
    ⟨[0, 6, 12], by decide⟩,
    ⟨[0, 6, 14], by decide⟩,
    ⟨[0, 7, 7], by decide⟩,
    ⟨[0, 8, 8], by decide⟩,
    ⟨[0, 8, 9], by decide⟩,
    ⟨[0, 8, 10], by decide⟩,
    ⟨[0, 8, 11], by decide⟩,
    ⟨[0, 8, 12], by decide⟩,
    ⟨[0, 8, 13], by decide⟩,
    ⟨[0, 8, 14], by decide⟩,
    ⟨[0, 9, 9], by decide⟩,
    ⟨[0, 9, 10], by decide⟩,
    ⟨[0, 9, 11], by decide⟩,
    ⟨[0, 9, 12], by decide⟩,
    ⟨[0, 9, 13], by decide⟩,
    ⟨[0, 10, 10], by decide⟩,
    ⟨[0, 10, 11], by decide⟩,
    ⟨[0, 10, 12], by decide⟩,
    ⟨[0, 10, 14], by decide⟩,
    ⟨[0, 11, 11], by decide⟩,
    ⟨[0, 12, 12], by decide⟩,
    ⟨[0, 12, 13], by decide⟩,
    ⟨[0, 12, 14], by decide⟩,
    ⟨[0, 13, 13], by decide⟩,
    ⟨[0, 14, 14], by decide⟩,
    ⟨[1, 1, 1], by decide⟩,
    ⟨[1, 1, 2], by decide⟩,
    ⟨[1, 1, 3], by decide⟩,
    ⟨[1, 1, 4], by decide⟩,
    ⟨[1, 1, 5], by decide⟩,
    ⟨[1, 1, 6], by decide⟩,
    ⟨[1, 1, 7], by decide⟩,
    ⟨[1, 1, 8], by decide⟩,
    ⟨[1, 1, 9], by decide⟩,
    ⟨[1, 1, 10], by decide⟩,
    ⟨[1, 1, 11], by decide⟩,
    ⟨[1, 1, 12], by decide⟩,
    ⟨[1, 1, 13], by decide⟩,
    ⟨[1, 1, 15], by decide⟩,
    ⟨[1, 2, 2], by decide⟩,
    ⟨[1, 2, 3], by decide⟩,
    ⟨[1, 2, 4], by decide⟩,
    ⟨[1, 2, 5], by decide⟩,
    ⟨[1, 2, 6], by decide⟩,
    ⟨[1, 2, 7], by decide⟩,
    ⟨[1, 2, 8], by decide⟩,
    ⟨[1, 2, 9], by decide⟩,
    ⟨[1, 2, 10], by decide⟩,
    ⟨[1, 2, 11], by decide⟩,
    ⟨[1, 3, 3], by decide⟩,
    ⟨[1, 3, 4], by decide⟩,
    ⟨[1, 3, 5], by decide⟩,
    ⟨[1, 3, 6], by decide⟩,
    ⟨[1, 3, 7], by decide⟩,
    ⟨[1, 3, 8], by decide⟩,
    ⟨[1, 3, 9], by decide⟩,
    ⟨[1, 3, 10], by decide⟩,
    ⟨[1, 3, 11], by decide⟩,
    ⟨[1, 3, 13], by decide⟩,
    ⟨[1, 3, 15], by decide⟩,
    ⟨[1, 4, 4], by decide⟩,
    ⟨[1, 4, 5], by decide⟩,
    ⟨[1, 4, 6], by decide⟩,
    ⟨[1, 4, 7], by decide⟩,
    ⟨[1, 4, 8], by decide⟩,
    ⟨[1, 4, 9], by decide⟩,
    ⟨[1, 4, 12], by decide⟩,
    ⟨[1, 4, 13], by decide⟩,
    ⟨[1, 5, 5], by decide⟩,
    ⟨[1, 5, 6], by decide⟩,
    ⟨[1, 5, 7], by decide⟩,
    ⟨[1, 5, 8], by decide⟩,
    ⟨[1, 5, 9], by decide⟩,
    ⟨[1, 5, 11], by decide⟩,
    ⟨[1, 5, 12], by decide⟩,
    ⟨[1, 5, 13], by decide⟩,
    ⟨[1, 5, 15], by decide⟩,
    ⟨[1, 6, 6], by decide⟩,
    ⟨[1, 6, 7], by decide⟩,
    ⟨[1, 7, 7], by decide⟩,
    ⟨[1, 7, 9], by decide⟩,
    ⟨[1, 7, 11], by decide⟩,
    ⟨[1, 7, 13], by decide⟩,
    ⟨[1, 7, 15], by decide⟩,
    ⟨[1, 8, 8], by decide⟩,
    ⟨[1, 8, 9], by decide⟩,
    ⟨[1, 8, 10], by decide⟩,
    ⟨[1, 8, 11], by decide⟩,
    ⟨[1, 8, 12], by decide⟩,
    ⟨[1, 8, 13], by decide⟩,
    ⟨[1, 9, 9], by decide⟩,
    ⟨[1, 9, 10], by decide⟩,
    ⟨[1, 9, 11], by decide⟩,
    ⟨[1, 9, 12], by decide⟩,
    ⟨[1, 9, 13], by decide⟩,
    ⟨[1, 9, 15], by decide⟩,
    ⟨[1, 10, 10], by decide⟩,
    ⟨[1, 10, 11], by decide⟩,
    ⟨[1, 11, 11], by decide⟩,
    ⟨[1, 11, 13], by decide⟩,
    ⟨[1, 11, 15], by decide⟩,
    ⟨[1, 12, 12], by decide⟩,
    ⟨[1, 12, 13], by decide⟩,
    ⟨[1, 13, 13], by decide⟩,
    ⟨[1, 13, 15], by decide⟩,
    ⟨[1, 15, 15], by decide⟩,
    ⟨[2, 2, 2], by decide⟩,
    ⟨[2, 2, 3], by decide⟩,
    ⟨[2, 2, 4], by decide⟩,
    ⟨[2, 2, 5], by decide⟩,
    ⟨[2, 2, 6], by decide⟩,
    ⟨[2, 2, 7], by decide⟩,
    ⟨[2, 2, 8], by decide⟩,
    ⟨[2, 2, 9], by decide⟩,
    ⟨[2, 2, 10], by decide⟩,
    ⟨[2, 2, 11], by decide⟩,
    ⟨[2, 2, 12], by decide⟩,
    ⟨[2, 2, 14], by decide⟩,
    ⟨[2, 2, 15], by decide⟩,
    ⟨[2, 3, 3], by decide⟩,
    ⟨[2, 3, 4], by decide⟩,
    ⟨[2, 3, 6], by decide⟩,
    ⟨[2, 3, 7], by decide⟩,
    ⟨[2, 3, 10], by decide⟩,
    ⟨[2, 3, 11], by decide⟩,
    ⟨[2, 3, 14], by decide⟩,
    ⟨[2, 3, 15], by decide⟩,
    ⟨[2, 4, 4], by decide⟩,
    ⟨[2, 4, 5], by decide⟩,
    ⟨[2, 4, 6], by decide⟩,
    ⟨[2, 4, 8], by decide⟩,
    ⟨[2, 5, 5], by decide⟩,
    ⟨[2, 6, 6], by decide⟩,
    ⟨[2, 6, 7], by decide⟩,
    ⟨[2, 6, 10], by decide⟩,
    ⟨[2, 6, 11], by decide⟩,
    ⟨[2, 6, 14], by decide⟩,
    ⟨[2, 6, 15], by decide⟩,
    ⟨[2, 7, 7], by decide⟩,
    ⟨[2, 7, 10], by decide⟩,
    ⟨[2, 7, 11], by decide⟩,
    ⟨[2, 7, 14], by decide⟩,
    ⟨[2, 7, 15], by decide⟩,
    ⟨[2, 8, 8], by decide⟩,
    ⟨[2, 8, 9], by decide⟩,
    ⟨[2, 8, 10], by decide⟩,
    ⟨[2, 9, 9], by decide⟩,
    ⟨[2, 10, 10], by decide⟩,
    ⟨[2, 10, 11], by decide⟩,
    ⟨[2, 10, 14], by decide⟩,
    ⟨[2, 10, 15], by decide⟩,
    ⟨[2, 11, 11], by decide⟩,
    ⟨[2, 11, 14], by decide⟩,
    ⟨[2, 11, 15], by decide⟩,
    ⟨[2, 14, 14], by decide⟩,
    ⟨[2, 14, 15], by decide⟩,
    ⟨[2, 15, 15], by decide⟩,
    ⟨[3, 3, 4], by decide⟩,
    ⟨[4, 4, 4], by decide⟩,
    ⟨[4, 4, 5], by decide⟩,
    ⟨[4, 4, 6], by decide⟩,
    ⟨[4, 4, 7], by decide⟩,
    ⟨[4, 4, 8], by decide⟩,
    ⟨[4, 4, 9], by decide⟩,
    ⟨[4, 4, 12], by decide⟩,
    ⟨[4, 4, 13], by decide⟩,
    ⟨[4, 4, 14], by decide⟩,
    ⟨[4, 4, 15], by decide⟩,
    ⟨[4, 5, 5], by decide⟩,
    ⟨[4, 5, 6], by decide⟩,
    ⟨[4, 5, 7], by decide⟩,
    ⟨[4, 5, 12], by decide⟩,
    ⟨[4, 5, 13], by decide⟩,
    ⟨[4, 5, 14], by decide⟩,
    ⟨[4, 5, 15], by decide⟩,
    ⟨[4, 6, 6], by decide⟩,
    ⟨[4, 6, 7], by decide⟩,
    ⟨[4, 6, 12], by decide⟩,
    ⟨[4, 6, 13], by decide⟩,
    ⟨[4, 6, 14], by decide⟩,
    ⟨[4, 6, 15], by decide⟩,
    ⟨[4, 7, 7], by decide⟩,
    ⟨[4, 7, 12], by decide⟩,
    ⟨[4, 7, 13], by decide⟩,
    ⟨[4, 7, 14], by decide⟩,
    ⟨[4, 7, 15], by decide⟩,
    ⟨[4, 8, 8], by decide⟩,
    ⟨[4, 8, 9], by decide⟩,
    ⟨[4, 12, 12], by decide⟩,
    ⟨[4, 12, 13], by decide⟩,
    ⟨[4, 12, 14], by decide⟩,
    ⟨[4, 12, 15], by decide⟩,
    ⟨[4, 13, 13], by decide⟩,
    ⟨[4, 13, 14], by decide⟩,
    ⟨[4, 13, 15], by decide⟩,
    ⟨[4, 14, 14], by decide⟩,
    ⟨[4, 14, 15], by decide⟩,
    ⟨[4, 15, 15], by decide⟩,
    ⟨[8, 8, 8], by decide⟩,
    ⟨[8, 8, 9], by decide⟩,
    ⟨[8, 8, 10], by decide⟩,
    ⟨[8, 8, 11], by decide⟩,
    ⟨[8, 8, 12], by decide⟩,
    ⟨[8, 8, 13], by decide⟩,
    ⟨[8, 8, 14], by decide⟩,
    ⟨[8, 8, 15], by decide⟩,
    ⟨[8, 9, 9], by decide⟩,
    ⟨[8, 9, 10], by decide⟩,
    ⟨[8, 9, 11], by decide⟩,
    ⟨[8, 9, 12], by decide⟩,
    ⟨[8, 9, 13], by decide⟩,
    ⟨[8, 9, 14], by decide⟩,
    ⟨[8, 9, 15], by decide⟩,
    ⟨[8, 10, 10], by decide⟩,
    ⟨[8, 10, 11], by decide⟩,
    ⟨[8, 10, 12], by decide⟩,
    ⟨[8, 10, 13], by decide⟩,
    ⟨[8, 10, 14], by decide⟩,
    ⟨[8, 10, 15], by decide⟩,
    ⟨[8, 11, 11], by decide⟩,
    ⟨[8, 11, 12], by decide⟩,
    ⟨[8, 11, 13], by decide⟩,
    ⟨[8, 11, 14], by decide⟩,
    ⟨[8, 11, 15], by decide⟩,
    ⟨[8, 12, 12], by decide⟩,
    ⟨[8, 12, 13], by decide⟩,
    ⟨[8, 12, 14], by decide⟩,
    ⟨[8, 12, 15], by decide⟩,
    ⟨[8, 13, 13], by decide⟩,
    ⟨[8, 13, 14], by decide⟩,
    ⟨[8, 13, 15], by decide⟩,
    ⟨[8, 14, 14], by decide⟩,
    ⟨[8, 14, 15], by decide⟩,
    ⟨[8, 15, 15], by decide⟩]
-- END GENERATED ROWS

/-- Ambient slots of the selected cubic row, retaining repetitions. -/
def rowSlots (i : Fin 304) : List (Fin 16) := (rowData i).val

/-- Ordinary ambient exponent of a selected row. -/
def rows (i : Fin 304) : Fin 16 →₀ ℕ := listExponent (rowSlots i)

/-- Every selected row has degree exactly three. -/
@[simp] theorem rows_degree (i : Fin 304) : (rows i).degree = 3 := by
  rw [rows, listExponent_degree]
  exact (rowData i).property

/-- Base-four key, with the mask-zero digit least significant. -/
def rowKey (i : Fin 304) : ℕ := listKey (rowSlots i)

/-- List keys equal positional exponent keys. -/
theorem rowKey_eq_exponentKey (i : Fin 304) : rowKey i = exponentKey (rows i) :=
  (exponentKey_listExponent (rowSlots i)).symm

/-- Each key fits within sixteen base-four digits. -/
theorem rowKey_lt (i : Fin 304) : rowKey i < 2 ^ 32 := by
  change listKey (rowSlots i) < 4 ^ 16
  exact listKey_lt _ (by rw [rowSlots, (rowData i).property])

/-- Carry-free key lookup is precisely ordinary exponent lookup. -/
theorem rowKey_lookup_iff (i : Fin 304) (e : Fin 16 →₀ ℕ) (he : e.degree ≤ 3) :
    rowKey i = exponentKey e ↔ rows i = e := by
  rw [rowKey_eq_exponentKey]
  exact ⟨exponentKey_injective (by simp) he, congrArg exponentKey⟩

/-- Two row keys agree exactly when their exponents agree. -/
theorem rowKey_eq_iff (i j : Fin 304) : rowKey i = rowKey j ↔ rows i = rows j := by
  rw [rowKey_eq_exponentKey, rowKey_eq_exponentKey]
  exact ⟨exponentKey_injective (by simp) (by simp), congrArg exponentKey⟩

/-- Offset nine skips the constant and eight linear multipliers. -/
def quadraticOffset (i : Fin 36) : Fin 45 := ⟨9 + i.val, by omega⟩

/-- Quadratic slots in the extractor's combinations-with-replacement order. -/
def quadraticSlots (i : Fin 36) : List (Fin 8) := localSlots (quadraticOffset i)

/-- All thirty-six slot lists have length two. -/
@[simp] theorem quadraticSlots_length (i : Fin 36) : (quadraticSlots i).length = 2 := by
  fin_cases i <;> rfl

/-- The local unordered quadratic tuple. -/
def quadraticColumn (i : Fin 36) : Sym (Fin 8) 2 :=
  ⟨(quadraticSlots i : Multiset (Fin 8)), by simp⟩

/-- Sorted-tuple ranking gives an executable inverse for the quadratic block. -/
def quadraticInverse (c : Sym (Fin 8) 2) : Fin 36 :=
  ⟨(tupleRank ((c : Multiset (Fin 8)).sort (· ≤ ·)) - 9) % 36,
    Nat.mod_lt _ (by decide)⟩

/-- Ranking and unranking agree in each of the thirty-six cases. -/
theorem quadraticInverse_leftInverse :
    Function.LeftInverse quadraticInverse quadraticColumn := by
  intro i
  apply Fin.ext
  change (tupleRank ((quadraticSlots i : Multiset (Fin 8)).sort (· ≤ ·)) - 9) % 36 = i.val
  rw [Multiset.coe_sort]
  fin_cases i <;> norm_num [quadraticSlots, quadraticOffset, localSlots, localData, tupleRank]

/-- Bijection with all unordered degree-two tuples, in the saved local order. -/
def quadraticOrder : Fin 36 ≃ Sym (Fin 8) 2 :=
  Equiv.ofLeftInverseOfCardLE
    (by simp [Sym.card_sym_eq_choose, Nat.choose])
    quadraticColumn quadraticInverse quadraticInverse_leftInverse

/-- The normal-column block is eight faces times thirty-six quadratic tuples. -/
def normalOrder : Fin 288 ≃ Fin 8 × Sym (Fin 8) 2 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin 8)) quadraticOrder)

/-- Normal columns are face-major. -/
@[simp] theorem normalOrder_face (i : Fin 288) :
    (normalOrder i).1.val = i.val / 36 := rfl

/-- The local quadratic is selected by the remainder modulo thirty-six. -/
theorem normalOrder_local (i : Fin 288) :
    (normalOrder i).2 = quadraticColumn ⟨i.val % 36, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Ordinary local exponent of the quadratic multiplier. -/
def normalExponent (i : Fin 288) : Fin 8 →₀ ℕ :=
  ((normalOrder i).2 : Multiset (Fin 8)).toFinsupp

/-- The saved local exponent is exactly RestrictionOrder's offset-nine list. -/
theorem normalOrder_exponent (i : Fin 288) :
    normalExponent i = listExponent
      (localSlots (quadraticOffset ⟨i.val % 36, Nat.mod_lt _ (by decide)⟩)) := rfl

/-- Every normal multiplier has degree two. -/
@[simp] theorem normalExponent_degree (i : Fin 288) : (normalExponent i).degree = 2 := by
  rw [normalOrder_exponent, listExponent_degree]
  exact quadraticSlots_length _

/-- The ambient slot list of a normal multiplier uses the committed mask map. -/
def normalSlots (i : Fin 288) : List (Fin 16) :=
  (quadraticSlots ⟨i.val % 36, Nat.mod_lt _ (by decide)⟩).map
    (MaskCharts.faceMask (normalOrder i).1)

/-- Embedding a local exponent agrees with mapping every local slot. -/
theorem normalOrder_ambient_exponent (i : Fin 288) :
    (normalExponent i).mapDomain (MaskCharts.faceMask (normalOrder i).1) =
      listExponent (normalSlots i) := by
  rw [normalSlots, listExponent_map, normalOrder_exponent]
  rfl

/-- The normal block embeds as the first 288 selected columns. -/
def normalEmbedding : Fin 288 ↪ Fin 304 where
  toFun i := ⟨i.val, by omega⟩
  inj' := by intro i j h; exact Fin.ext (congrArg (fun k : Fin 304 ↦ k.val) h)

/-- The extra block embeds as the final sixteen selected columns. -/
def extraEmbedding : Fin 16 ↪ Fin 304 where
  toFun i := ⟨288 + i.val, by omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg (fun k : Fin 304 ↦ k.val) h
    change 288 + i.val = 288 + j.val at hv
    omega

@[simp] theorem normalEmbedding_val (i : Fin 288) : (normalEmbedding i).val = i.val := rfl

@[simp] theorem extraEmbedding_val (i : Fin 16) : (extraEmbedding i).val = 288 + i.val := rfl

/-- The two selected-column blocks are disjoint. -/
theorem normalEmbedding_ne_extraEmbedding (i : Fin 288) (j : Fin 16) :
    normalEmbedding i ≠ extraEmbedding j := by
  intro h
  have := congrArg Fin.val h
  simp only [normalEmbedding_val, extraEmbedding_val] at this
  omega

/-- Each selected column belongs to one of the two explicit blocks. -/
theorem column_cases (i : Fin 304) :
    (∃ j, i = normalEmbedding j) ∨ (∃ j, i = extraEmbedding j) := by
  by_cases h : i.val < 288
  · exact Or.inl ⟨⟨i.val, h⟩, rfl⟩
  · right
    refine ⟨⟨i.val - 288, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [extraEmbedding_val]
    omega

-- BEGIN GENERATED EXTRA
/-- Selected offsets in the forty opposite columns. -/
def selectedExtra : Fin 16 → Fin 40 :=
  ![1,
    2,
    4,
    5,
    11,
    12,
    14,
    15,
    21,
    22,
    23,
    24,
    31,
    32,
    33,
    34]

/-- Lexicographic cubic tuples in the first three transverse slots. -/
def cubicTriple : Fin 10 → Fin 3 → Fin 6 :=
  ![![0, 0, 0],
    ![0, 0, 1],
    ![0, 0, 2],
    ![0, 1, 1],
    ![0, 1, 2],
    ![0, 2, 2],
    ![1, 1, 1],
    ![1, 1, 2],
    ![1, 2, 2],
    ![2, 2, 2]]
-- END GENERATED EXTRA

/-- Opposite pair, in increasing order of its omitted ambient bit. -/
def pair (i : Fin 16) : Fin 4 := ⟨(selectedExtra i).val / 10, by
  have := (selectedExtra i).isLt
  omega⟩

/-- Rank of the cubic tuple among the ten sorted triples. -/
def tripleIndex (i : Fin 16) : Fin 10 :=
  ⟨(selectedExtra i).val % 10, Nat.mod_lt _ (by decide)⟩

/-- Three factors, using the first three of the six transverse slots. -/
def triple (i : Fin 16) : Fin 3 → Fin 6 := cubicTriple (tripleIndex i)

/-- The selected offset decodes into pair-major, lexicographic triple order. -/
theorem selectedExtra_decode (i : Fin 16) :
    (selectedExtra i).val = 10 * (pair i).val + (tripleIndex i).val := by
  simp only [pair, tripleIndex]
  omega

/-- Every cubic factor uses one of the first three transverse faces. -/
theorem triple_lt_three (i : Fin 16) (j : Fin 3) : (triple i j).val < 3 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Cubic factors retain the combinations-with-replacement order. -/
theorem triple_sorted (i : Fin 16) :
    (triple i 0).val ≤ (triple i 1).val ∧
      (triple i 1).val ≤ (triple i 2).val := by
  fin_cases i <;> decide

/-- Four selected triples belong to each successive opposite pair. -/
theorem pair_eq_div_four (i : Fin 16) : (pair i).val = i.val / 4 := by
  fin_cases i <;> decide

/-- The complete selected-column numbering in the original 328-column matrix. -/
def selectedColumn (i : Fin 304) : Fin 328 :=
  if h : i.val < 288 then ⟨i.val, by omega⟩
  else ⟨288 + (selectedExtra ⟨i.val - 288, by omega⟩).val, by
    have := (selectedExtra ⟨i.val - 288, by omega⟩).isLt
    omega⟩

/-- All normal columns are retained with their original indices. -/
@[simp] theorem selectedColumn_normal (i : Fin 288) :
    (selectedColumn (normalEmbedding i)).val = i.val := by
  simp [selectedColumn, normalEmbedding, i.isLt]

/-- The final sixteen indices are the saved opposite-column offsets plus 288. -/
@[simp] theorem selectedColumn_extra (i : Fin 16) :
    (selectedColumn (extraEmbedding i)).val = 288 + (selectedExtra i).val := by
  simp [selectedColumn, extraEmbedding]

/-- No selected opposite columns repeat. -/
theorem selectedExtra_injective : Function.Injective selectedExtra := by decide

/-- The final sixteen selected original indices, in their exact saved order. -/
theorem selectedColumn_extra_metadata :
    List.ofFn (fun i : Fin 16 ↦ (selectedColumn (extraEmbedding i)).val) =
      [289, 290, 292, 293, 299, 300, 302, 303,
       309, 310, 311, 312, 319, 320, 321, 322] := by decide

end IntegrableSystems.Variational.VBKP.ConjH.OppositeOrder
