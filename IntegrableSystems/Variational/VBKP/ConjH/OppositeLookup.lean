module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionLookup
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeOrder

import all Mathlib.Data.List.Sort

/-!
# Complete sparse lookup for the selected opposite-face rows

The balanced tree transcribes only the 304 saved cubic row keys of O from
`cas-data/vbkp-conjh/tier1/packed.json` (SHA256
`df5fd64a5386956f85cd46e5d626db9f48337817300b1d620895de1687ea8818`).
Its strict ordering and permutation correspondence with the committed
`OppositeOrder.rowKey` are checked by kernel reduction. The generic tree
semantics and modular row-sum algebra come from `RestrictionLookup`.

The API is parallel to `RestrictionLookup`: `lookup` finds a selected row,
`hits` retains every occurrence of each supplied (key,residue), and
`rowSum_hits` identifies its sum in `ZMod 31` with the direct semantic sum.
Neither residues nor input multiplicities are restricted by that identity.
Only the lookup table is supplied here; polynomial entries and the inverse
certificate require their own linkage and checks.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeLookup

open RestrictionLookup (RowTree flatLookup count_flatLookup)

-- BEGIN SAVED ROW TREE
/-- Balanced tree generated solely by sorting the saved 304 row keys. -/
def rowTree : RowTree :=
  (.node 1310721 81
    (.node 16452 123
      (.node 1056 179
        (.node 258 4
          (.node 48 176
            (.node 18 2
              (.node 9 15
                (.node 6 1
                  (.node 3 0 .nil .nil)
                  .nil)
                (.node 12 95 .nil .nil))
              (.node 33 28
                (.node 24 96
                  (.node 21 16 .nil .nil)
                  .nil)
                (.node 36 109 .nil .nil)))
            (.node 84 110
              (.node 72 97
                (.node 69 17
                  (.node 66 3 .nil .nil)
                  .nil)
                (.node 81 29 .nil .nil))
              (.node 132 119
                (.node 129 40
                  (.node 96 177 .nil .nil)
                  .nil)
                (.node 144 189 .nil .nil))))
          (.node 513 49
            (.node 288 178
              (.node 273 30
                (.node 264 98
                  (.node 261 18 .nil .nil)
                  .nil)
                (.node 276 111 .nil .nil))
              (.node 336 190
                (.node 324 120
                  (.node 321 41 .nil .nil)
                  .nil)
                (.node 384 227 .nil .nil)))
            (.node 1029 19
              (.node 768 228
                (.node 528 197
                  (.node 516 130 .nil .nil)
                  .nil)
                (.node 1026 5 .nil .nil))
              (.node 1041 31
                (.node 1032 99 .nil .nil)
                (.node 1044 112 .nil .nil)))))
        (.node 4176 191
          (.node 2304 238
            (.node 1296 198
              (.node 1281 50
                (.node 1092 121
                  (.node 1089 42 .nil .nil)
                  .nil)
                (.node 1284 131 .nil .nil))
              (.node 2052 138
                (.node 2049 59
                  (.node 1536 229 .nil .nil)
                  .nil)
                (.node 2064 201 .nil .nil)))
            (.node 4116 113
              (.node 4104 100
                (.node 4101 20
                  (.node 4098 6 .nil .nil)
                  .nil)
                (.node 4113 32 .nil .nil))
              (.node 4161 43
                (.node 4128 180 .nil .nil)
                (.node 4164 122 .nil .nil))))
          (.node 8208 202
            (.node 5121 60
              (.node 4368 199
                (.node 4356 132
                  (.node 4353 51 .nil .nil)
                  .nil)
                (.node 4608 230 .nil .nil))
              (.node 8193 66
                (.node 5376 239
                  (.node 5124 139 .nil .nil)
                  .nil)
                (.node 8196 147 .nil .nil)))
            (.node 16401 33
              (.node 16389 21
                (.node 16386 7
                  (.node 8448 245 .nil .nil)
                  .nil)
                (.node 16392 101 .nil .nil))
              (.node 16416 181
                (.node 16404 114 .nil .nil)
                (.node 16449 44 .nil .nil))))))
      (.node 262152 103
        (.node 65553 34
          (.node 20496 203
            (.node 17409 61
              (.node 16644 133
                (.node 16641 52
                  (.node 16464 192 .nil .nil)
                  .nil)
                (.node 16896 231 .nil .nil))
              (.node 20481 67
                (.node 17664 240
                  (.node 17412 140 .nil .nil)
                  .nil)
                (.node 20484 148 .nil .nil)))
            (.node 33024 251
              (.node 32772 149
                (.node 32769 72
                  (.node 20736 246 .nil .nil)
                  .nil)
                (.node 32784 208 .nil .nil))
              (.node 65541 22
                (.node 65538 8 .nil .nil)
                (.node 65544 102 .nil .nil))))
          (.node 66564 141
            (.node 65793 53
              (.node 65601 45
                (.node 65568 182
                  (.node 65556 115 .nil .nil)
                  .nil)
                (.node 65604 124 .nil .nil))
              (.node 66048 232
                (.node 65808 200
                  (.node 65796 134 .nil .nil)
                  .nil)
                (.node 66561 62 .nil .nil)))
            (.node 131328 256
              (.node 131076 154
                (.node 131073 73
                  (.node 69633 68 .nil .nil)
                  .nil)
                (.node 131088 213 .nil .nil))
              (.node 262146 9
                (.node 196608 268 .nil .nil)
                (.node 262149 23 .nil .nil)))))
        (.node 524304 216
          (.node 263172 142
            (.node 262212 125
              (.node 262176 183
                (.node 262164 116
                  (.node 262161 35 .nil .nil)
                  .nil)
                (.node 262209 46 .nil .nil))
              (.node 262656 233
                (.node 262404 135
                  (.node 262401 54 .nil .nil)
                  .nil)
                (.node 263169 63 .nil .nil)))
            (.node 327936 257
              (.node 327684 155
                (.node 327681 74
                  (.node 278532 150 .nil .nil)
                  .nil)
                (.node 327696 214 .nil .nil))
              (.node 524289 80
                (.node 393216 269 .nil .nil)
                (.node 524292 160 .nil .nil))))
          (.node 1048656 193
            (.node 1048593 36
              (.node 1048581 24
                (.node 1048578 10
                  (.node 589824 276 .nil .nil)
                  .nil)
                (.node 1048584 104 .nil .nil))
              (.node 1048641 47
                (.node 1048608 184
                  (.node 1048596 117 .nil .nil)
                  .nil)
                (.node 1048644 126 .nil .nil)))
            (.node 1114113 75
              (.node 1052688 204
                (.node 1052673 69
                  (.node 1048833 55 .nil .nil)
                  .nil)
                (.node 1064976 209 .nil .nil))
              (.node 1114128 215
                (.node 1114116 156 .nil .nil)
                (.node 1179648 270 .nil .nil)))))))
    (.node 67239936 273
      (.node 16777248 186
        (.node 4210704 210
          (.node 4194321 37
            (.node 2097168 217
              (.node 2097153 85
                (.node 1376256 277
                  (.node 1310724 161 .nil .nil)
                  .nil)
                (.node 2097156 166 .nil .nil))
              (.node 4194309 25
                (.node 4194306 11
                  (.node 2162688 283 .nil .nil)
                  .nil)
                (.node 4194312 105 .nil .nil)))
            (.node 4194384 194
              (.node 4194369 48
                (.node 4194336 185
                  (.node 4194324 118 .nil .nil)
                  .nil)
                (.node 4194372 127 .nil .nil))
              (.node 4198416 205
                (.node 4195332 143 .nil .nil)
                (.node 4210692 151 .nil .nil))))
          (.node 5308416 284
            (.node 4456452 162
              (.node 4325376 271
                (.node 4259844 157
                  (.node 4259841 76 .nil .nil)
                  .nil)
                (.node 4456449 82 .nil .nil))
              (.node 5242884 167
                (.node 5242881 86
                  (.node 4521984 278 .nil .nil)
                  .nil)
                (.node 5242896 218 .nil .nil)))
            (.node 16777218 12
              (.node 8388624 221
                (.node 8388612 168
                  (.node 8388609 89 .nil .nil)
                  .nil)
                (.node 8454144 289 .nil .nil))
              (.node 16777224 106
                (.node 16777221 26 .nil .nil)
                (.node 16777233 38 .nil .nil)))))
        (.node 33554433 90
          (.node 16842753 77
            (.node 16778244 144
              (.node 16777728 234
                (.node 16777476 136
                  (.node 16777473 56 .nil .nil)
                  .nil)
                (.node 16778241 64 .nil .nil))
              (.node 16781568 247
                (.node 16781313 70
                  (.node 16778496 241 .nil .nil)
                  .nil)
                (.node 16793856 252 .nil .nil)))
            (.node 17104896 279
              (.node 17039361 83
                (.node 16908288 272
                  (.node 16842756 158 .nil .nil)
                  .nil)
                (.node 17039364 163 .nil .nil))
              (.node 17891328 285
                (.node 17825793 87 .nil .nil)
                (.node 21037056 290 .nil .nil))))
          (.node 67109376 235
            (.node 67108869 27
              (.node 33619968 294
                (.node 33554688 258
                  (.node 33554436 171 .nil .nil)
                  .nil)
                (.node 67108866 13 .nil .nil))
              (.node 67109121 57
                (.node 67108932 128
                  (.node 67108872 107 .nil .nil)
                  .nil)
                (.node 67109124 137 .nil .nil)))
            (.node 67125252 152
              (.node 67110144 242
                (.node 67109892 145
                  (.node 67109889 65 .nil .nil)
                  .nil)
                (.node 67113216 248 .nil .nil))
              (.node 67174401 78
                (.node 67125504 253 .nil .nil)
                (.node 67174404 159 .nil .nil))))))
      (.node 335544576 263
        (.node 268435713 58
          (.node 83951616 295
            (.node 71303172 169
              (.node 67436544 280
                (.node 67371012 164
                  (.node 67371009 84 .nil .nil)
                  .nil)
                (.node 68222976 286 .nil .nil))
              (.node 83886084 172
                (.node 83886081 91
                  (.node 71368704 291 .nil .nil)
                  .nil)
                (.node 83886336 259 .nil .nil)))
            (.node 268435458 14
              (.node 134217984 262
                (.node 134217732 173
                  (.node 134217729 93 .nil .nil)
                  .nil)
                (.node 134283264 298 .nil .nil))
              (.node 268435488 187
                (.node 268435473 39 .nil .nil)
                (.node 268435536 195 .nil .nil))))
          (.node 268763136 281
            (.node 268439808 249
              (.node 268439553 71
                (.node 268436736 243
                  (.node 268435968 236 .nil .nil)
                  .nil)
                (.node 268439568 206 .nil .nil))
              (.node 268500993 79
                (.node 268452096 254
                  (.node 268451856 211 .nil .nil)
                  .nil)
                (.node 268566528 274 .nil .nil)))
            (.node 272695296 292
              (.node 269549568 287
                (.node 269484048 219
                  (.node 269484033 88 .nil .nil)
                  .nil)
                (.node 272629776 222 .nil .nil))
              (.node 285212928 260
                (.node 285212673 92 .nil .nil)
                (.node 285278208 296 .nil .nil)))))
        (.node 1074003972 165
          (.node 1073742336 237
            (.node 536936448 301
              (.node 536870928 224
                (.node 536870913 94
                  (.node 335609856 299 .nil .nil)
                  .nil)
                (.node 536871168 265 .nil .nil))
              (.node 1073741892 129
                (.node 1073741856 188
                  (.node 1073741832 108 .nil .nil)
                  .nil)
                (.node 1073741904 196 .nil .nil)))
            (.node 1073758212 153
              (.node 1073745936 207
                (.node 1073743104 244
                  (.node 1073742852 146 .nil .nil)
                  .nil)
                (.node 1073746176 250 .nil .nil))
              (.node 1073758464 255
                (.node 1073758224 212 .nil .nil)
                (.node 1073872896 275 .nil .nil))))
          (.node 1140850944 264
            (.node 1077936144 223
              (.node 1074855936 288
                (.node 1074790416 220
                  (.node 1074069504 282 .nil .nil)
                  .nil)
                (.node 1077936132 170 .nil .nil))
              (.node 1090584576 297
                (.node 1090519296 261
                  (.node 1078001664 293 .nil .nil)
                  .nil)
                (.node 1140850692 174 .nil .nil)))
            (.node 2147483652 175
              (.node 1342177536 266
                (.node 1342177296 225
                  (.node 1140916224 300 .nil .nil)
                  .nil)
                (.node 1342242816 302 .nil .nil))
              (.node 2147483904 267
                (.node 2147483664 226 .nil .nil)
                (.node 2147549184 303 .nil .nil))))))))
-- END SAVED ROW TREE

/-- Canonical enumeration uses the committed row keys and original indices. -/
def canonicalEntries : List (ℕ × ℕ) :=
  (List.finRange 304).map fun i ↦ (OppositeOrder.rowKey i, i.val)

/-- Every branch satisfies strict key ordering. -/
theorem rowTree_ordered : rowTree.ordered = true := by decide +kernel

/-- Sorting by row index recovers the complete committed row table. -/
theorem rowTree_entries_sorted :
    rowTree.entries.insertionSort (fun a b ↦ a.2 ≤ b.2) = canonicalEntries := by
  decide +kernel

/-- The tree neither omits nor duplicates any key-index entry. -/
theorem rowTree_entries_perm : rowTree.entries.Perm canonicalEntries := by
  rw [← rowTree_entries_sorted]
  exact (List.perm_insertionSort _ _).symm

/-- Kernel-fast lookup at any natural base-four key. -/
def lookup (k : ℕ) : List ℕ := rowTree.lookup k

/-- Semantic specification of the concrete lookup. -/
theorem lookup_eq_flat (k : ℕ) : lookup k = flatLookup k rowTree.entries :=
  RowTree.lookup_eq_flat rowTree rowTree_ordered k

/-- The canonical table has no repeated pair, since indices are distinct. -/
theorem canonicalEntries_nodup : canonicalEntries.Nodup := by
  apply (List.nodup_finRange 304).map
  intro a b hab
  exact Fin.ext (congrArg Prod.snd hab)

/-- Membership in the canonical table identifies the row and its actual key. -/
theorem mem_canonicalEntries (k i : ℕ) :
    (k, i) ∈ canonicalEntries ↔ ∃ h : i < 304,
      k = OppositeOrder.rowKey ⟨i, h⟩ := by
  simp only [canonicalEntries, List.mem_map]
  constructor
  · rintro ⟨j, _, hj⟩
    have hv : j.val = i := congrArg Prod.snd hj
    subst i
    exact ⟨j.isLt, (congrArg Prod.fst hj).symm⟩
  · rintro ⟨hi, hk⟩
    exact ⟨⟨i, hi⟩, List.mem_finRange _, by simp [hk]⟩

/-- Every selected row occurs once precisely at its committed key. -/
theorem lookup_count (k i : ℕ) (hi : i < 304) :
    (lookup k).count i = if k = OppositeOrder.rowKey ⟨i, hi⟩ then 1 else 0 := by
  rw [lookup_eq_flat, count_flatLookup, rowTree_entries_perm.count_eq]
  by_cases hk : k = OppositeOrder.rowKey ⟨i, hi⟩
  · rw [ite_eq_left hk]
    exact List.count_eq_one_of_mem canonicalEntries_nodup
      ((mem_canonicalEntries k i).mpr ⟨hi, hk⟩)
  · rw [ite_eq_right hk]
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨_, he⟩ := (mem_canonicalEntries k i).mp hm
    exact hk he

/-- There are no outputs outside the selected 304 rows. -/
theorem lookup_lt (k i : ℕ) (hi : i ∈ lookup k) : i < 304 := by
  have hc : 0 < (lookup k).count i := List.count_pos_iff.mpr hi
  rw [lookup_eq_flat, count_flatLookup, rowTree_entries_perm.count_eq] at hc
  obtain ⟨h, _⟩ := (mem_canonicalEntries k i).mp (List.count_pos_iff.mp hc)
  exact h

/-- The count specification with a bundled row index. -/
theorem lookup_count_fin (k : ℕ) (i : Fin 304) :
    (lookup k).count i.val = if k = OppositeOrder.rowKey i then 1 else 0 :=
  lookup_count k i.val i.isLt

/-- Each raw (key,residue) produces every matching (rowIndex,residue). -/
def hits (terms : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  terms.flatMap fun t ↦ (lookup t.1).map fun i ↦ (i, t.2)

/-- Every hit has a selected row, without restrictions on keys or residues. -/
theorem hits_lt (terms : List (ℕ × ℕ)) (h : ℕ × ℕ) (hh : h ∈ hits terms) :
    h.1 < 304 := by
  obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hh
  obtain ⟨i, hi, he⟩ := List.mem_map.mp ht
  subst h
  exact lookup_lt t.1 i hi

/-- Duplicate-inclusive modular row sum, shared with the restriction checker. -/
abbrev rowSum := RestrictionLookup.rowSum

/-- Direct semantic sum over terms with the requested committed key. -/
def termSum (terms : List (ℕ × ℕ)) (i : Fin 304) : ZMod 31 :=
  (terms.map fun t ↦
    if t.1 = OppositeOrder.rowKey i then (t.2 : ZMod 31) else 0).sum

/-- Concatenation adds all contributions, including repeated rows. -/
theorem rowSum_append (xs ys : List (ℕ × ℕ)) (i : ℕ) :
    rowSum (xs ++ ys) i = rowSum xs i + rowSum ys i :=
  RestrictionLookup.rowSum_append xs ys i

/-- Repeating one residue contributes with the exact index multiplicity. -/
theorem rowSum_map (xs : List ℕ) (r i : ℕ) :
    rowSum (xs.map fun j ↦ (j, r)) i = (xs.count i : ZMod 31) * r :=
  RestrictionLookup.rowSum_map xs r i

/-- One raw term contributes once at its matching row and zero elsewhere. -/
theorem rowSum_singleTerm (k r : ℕ) (i : Fin 304) :
    rowSum ((lookup k).map fun j ↦ (j, r)) i.val =
      if k = OppositeOrder.rowKey i then (r : ZMod 31) else 0 := by
  rw [rowSum_map, lookup_count_fin]
  split <;> simp

/-- Modular row sums of the hit stream equal the original conditional term sums.
Every occurrence of a repeated input term is retained on both sides. -/
theorem rowSum_hits (terms : List (ℕ × ℕ)) (i : Fin 304) :
    rowSum (hits terms) i.val = termSum terms i := by
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    simp only [hits, List.flatMap_cons]
    rw [rowSum_append, rowSum_singleTerm]
    change _ + rowSum (hits terms) i.val = _
    rw [ih]
    rfl

/-- Membership identifies the unique selected row key, with no lost terms. -/
theorem mem_lookup (k i : ℕ) :
    i ∈ lookup k ↔ ∃ h : i < 304, k = OppositeOrder.rowKey ⟨i, h⟩ := by
  constructor
  · intro hm
    have hi := lookup_lt k i hm
    refine ⟨hi, ?_⟩
    have hc := List.count_pos_iff.mpr hm
    rw [lookup_count k i hi] at hc
    split at hc
    · assumption
    · omega
  · rintro ⟨hi, hk⟩
    apply List.count_pos_iff.mp
    rw [lookup_count k i hi, ite_eq_left hk]
    omega

/-- Every selected row is returned at its own committed key. -/
theorem mem_lookup_rowKey (i : Fin 304) :
    i.val ∈ lookup (OppositeOrder.rowKey i) :=
  (mem_lookup _ _).mpr ⟨i.isLt, rfl⟩

/-- A lookup never repeats a selected row. Input terms may still repeat. -/
theorem lookup_nodup (k : ℕ) : (lookup k).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro i
  by_cases hi : i < 304
  · rw [lookup_count k i hi]
    split <;> omega
  · rw [List.count_eq_zero_of_not_mem (fun h ↦ hi (lookup_lt k i h))]
    omega

/-- Keys absent from the selected row table produce no hits. -/
theorem lookup_eq_nil (k : ℕ) (hk : ∀ i : Fin 304, k ≠ OppositeOrder.rowKey i) :
    lookup k = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨h, he⟩ := (mem_lookup k i).mp hi
  exact hk ⟨i, h⟩ he

/-- Searching one key returns at most one row. -/
theorem lookup_length_le_one (k : ℕ) : (lookup k).length ≤ 1 := by
  have h : ∀ t : RowTree, (t.lookup k).length ≤ 1 := by
    intro t
    induction t with
    | nil => exact Nat.zero_le 1
    | node q i l r hl hr =>
      simp only [RowTree.lookup]
      split
      · exact hl
      · split
        · exact hr
        · exact Nat.le_refl 1
  exact h rowTree

/-- The hit stream is no longer than the original term stream, even with duplicates. -/
theorem hits_length_le (terms : List (ℕ × ℕ)) : (hits terms).length ≤ terms.length := by
  induction terms with
  | nil => exact Nat.le_refl 0
  | cons t terms ih =>
    simp only [hits, List.flatMap_cons, List.length_append, List.length_map]
    change (lookup t.1).length + (hits terms).length ≤ terms.length + 1
    have := lookup_length_le_one t.1
    omega

/-- The residue of every hit is copied from one actual occurrence of an input term. -/
theorem mem_hits (terms : List (ℕ × ℕ)) (i r : ℕ) :
    (i, r) ∈ hits terms ↔
      ∃ t ∈ terms, i ∈ lookup t.1 ∧ t.2 = r := by
  simp only [hits, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, j, hj, he, hr⟩
    subst j
    exact ⟨t, ht, hj, hr⟩
  · rintro ⟨t, ht, hi, hr⟩
    exact ⟨t, ht, i, hi, rfl, hr⟩

/-- Any bound on the supplied residues is preserved verbatim in the hit stream. -/
theorem hits_residue_lt (terms : List (ℕ × ℕ)) (b : ℕ)
    (hb : ∀ t ∈ terms, t.2 < b) (h : ℕ × ℕ) (hh : h ∈ hits terms) :
    h.2 < b := by
  obtain ⟨t, ht, _, hr⟩ := (mem_hits terms h.1 h.2).mp hh
  rw [← hr]
  exact hb t ht

/-- One term contributes its residue once to its matching row, including residue zero. -/
theorem count_singleTerm (k s i r : ℕ) :
    ((lookup k).map fun j ↦ (j, s)).count (i, r) =
      if s = r then (lookup k).count i else 0 := by
  by_cases hs : s = r
  · subst s
    rw [ite_eq_left rfl]
    exact List.count_map_of_injective _ (fun j ↦ (j, r))
      (fun _ _ h ↦ congrArg Prod.fst h) i
  · rw [ite_eq_right hs]
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨j, _, he⟩ := List.mem_map.mp hm
    exact hs (congrArg Prod.snd he)

/-- Exact multiplicity of a (row,residue) is the number of matching input occurrences. -/
theorem hits_count (terms : List (ℕ × ℕ)) (i : Fin 304) (r : ℕ) :
    (hits terms).count (i.val, r) =
      (terms.filter fun t ↦ t.1 = OppositeOrder.rowKey i ∧ t.2 = r).length := by
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    simp only [hits, List.flatMap_cons, List.count_append]
    rw [count_singleTerm, lookup_count_fin]
    change _ + (hits terms).count (i.val, r) = _
    rw [ih]
    by_cases hk : t.1 = OppositeOrder.rowKey i <;> by_cases hr : t.2 = r <;>
      simp [hk, hr, Nat.add_comm]

/-- Concatenating term streams preserves all their hits in the same order. -/
theorem hits_append (xs ys : List (ℕ × ℕ)) : hits (xs ++ ys) = hits xs ++ hits ys := by
  simp [hits, List.flatMap_append]

/-- Direct semantic sums add under concatenation of the original terms. -/
theorem termSum_append (xs ys : List (ℕ × ℕ)) (i : Fin 304) :
    termSum (xs ++ ys) i = termSum xs i + termSum ys i := by
  simp [termSum, List.map_append, List.sum_append]

/-- Repeating the same raw term repeats its contribution, with no deduplication. -/
theorem rowSum_hits_replicate (n k r : ℕ) (i : Fin 304) :
    rowSum (hits (List.replicate n (k, r))) i.val =
      if k = OppositeOrder.rowKey i then (n : ZMod 31) * r else 0 := by
  rw [rowSum_hits]
  by_cases hk : k = OppositeOrder.rowKey i <;> simp [termSum, hk]

end IntegrableSystems.Variational.VBKP.ConjH.OppositeLookup
