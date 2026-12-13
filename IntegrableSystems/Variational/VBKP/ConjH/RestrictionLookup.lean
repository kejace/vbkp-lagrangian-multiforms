module

public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionOrder
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

import all Mathlib.Data.List.Sort

/-!
# Complete sparse lookup for the selected restriction rows

The balanced tree transcribes only the existing packed restriction row keys.
Its strict ordering and its permutation correspondence with the committed
`RestrictionOrder.rowKey` are checked by kernel reduction. A lookup follows
at most nine nodes. The proof compares its duplicate-inclusive flat semantics
with the canonical enumeration of all 360 rows.

`hits` attaches each supplied residue to every matching row. The row-sum
identity works for arbitrary input lists, including repeated terms and
unbounded residues. No matrix entries, polynomial terms, inverse witness,
or rank assertion are supplied in this module.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.RestrictionLookup

/-- A binary search tree with a key and one selected row index at each node. -/
inductive RowTree where
  | nil
  | node (key row : ℕ) (left right : RowTree)
  deriving DecidableEq

/-- The complete in-order table, retaining every node. -/
def RowTree.entries : RowTree → List (ℕ × ℕ)
  | .nil => []
  | .node k i l r => l.entries ++ (k, i) :: r.entries

/-- Search follows one branch and returns either one row or no rows. -/
def RowTree.lookup (q : ℕ) : RowTree → List ℕ
  | .nil => []
  | .node k i l r => if q < k then l.lookup q else if k < q then r.lookup q else [i]

/-- Strict recursive ordering, checked independently of the labels. -/
def RowTree.ordered : RowTree → Bool
  | .nil => true
  | .node k _ l r => l.ordered && r.ordered &&
      l.entries.all (fun e ↦ e.1 < k) && r.entries.all (fun e ↦ k < e.1)

/-- Flat semantics includes one output for every matching entry. -/
def flatLookup (q : ℕ) (xs : List (ℕ × ℕ)) : List ℕ :=
  xs.flatMap fun e ↦ if q = e.1 then [e.2] else []

private theorem flatLookup_nil_of_ne (q : ℕ) (xs : List (ℕ × ℕ))
    (h : ∀ e ∈ xs, q ≠ e.1) : flatLookup q xs = [] := by
  unfold flatLookup
  apply List.flatMap_eq_nil_iff.mpr
  intro e he
  simp [h e he]

/-- Ordered binary lookup agrees with the complete flat table. -/
theorem RowTree.lookup_eq_flat (t : RowTree) (h : t.ordered = true) (q : ℕ) :
    t.lookup q = flatLookup q t.entries := by
  induction t with
  | nil => rfl
  | node k i l r il ir =>
    simp only [ordered, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hl, hr⟩, hleft⟩, hright⟩ := h
    have hleft' : ∀ e ∈ l.entries, e.1 < k := by simpa using hleft
    have hright' : ∀ e ∈ r.entries, k < e.1 := by simpa using hright
    have expand : flatLookup q (RowTree.node k i l r).entries =
        flatLookup q l.entries ++ (if q = k then [i] else []) ++
          flatLookup q r.entries := by
      simp [entries, flatLookup, List.flatMap_append, List.append_assoc]
    rw [expand]
    by_cases hq : q < k
    · have hz := flatLookup_nil_of_ne q r.entries (by
        intro e he; have := hright' e he; omega)
      simp [lookup, hq, il hl, hz, ne_of_lt hq]
    · by_cases hk : k < q
      · have hz := flatLookup_nil_of_ne q l.entries (by
          intro e he; have := hleft' e he; omega)
        simp [lookup, hq, hk, ir hr, hz, ne_of_gt hk]
      · have heq : q = k := by omega
        have hz₁ := flatLookup_nil_of_ne q l.entries (by
          intro e he; have := hleft' e he; omega)
        have hz₂ := flatLookup_nil_of_ne q r.entries (by
          intro e he; have := hright' e he; omega)
        subst q
        simp [lookup, hz₁, hz₂]

/-- Counting an output is exactly counting its key-index pair in the table. -/
theorem count_flatLookup (q i : ℕ) (xs : List (ℕ × ℕ)) :
    (flatLookup q xs).count i = xs.count (q, i) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨k, j⟩
    change ((if q = k then [j] else []) ++ flatLookup q xs).count i =
      ((k, j) :: xs).count (q, i)
    rw [List.count_append, ih]
    by_cases hk : q = k <;> by_cases hi : i = j <;>
      simp [hk, hi, Prod.mk.injEq, eq_comm, Nat.add_comm]

-- BEGIN SAVED ROW TREE
/-- Balanced tree generated solely by sorting the saved 360 row keys. -/
def rowTree : RowTree :=
  (.node 1048832 54
    (.node 8196 214
      (.node 512 48
        (.node 69 84
          (.node 18 69
            (.node 6 68
              (.node 3 67
                (.node 2 5
                  (.node 1 0 .nil .nil)
                  .nil)
                (.node 5 6
                  (.node 4 1 .nil .nil)
                  .nil))
              (.node 12 162
                (.node 9 82
                  (.node 8 20 .nil .nil)
                  .nil)
                (.node 17 7
                  (.node 16 2 .nil .nil)
                  .nil)))
            (.node 36 176
              (.node 24 163
                (.node 21 83
                  (.node 20 21 .nil .nil)
                  .nil)
                (.node 33 95
                  (.node 32 34 .nil .nil)
                  .nil))
              (.node 66 70
                (.node 65 8
                  (.node 48 242 .nil .nil)
                  .nil)
                (.node 68 22 .nil .nil))))
          (.node 260 23
            (.node 129 107
              (.node 81 96
                (.node 80 35
                  (.node 72 164 .nil .nil)
                  .nil)
                (.node 96 243
                  (.node 84 177 .nil .nil)
                  .nil))
              (.node 256 3
                (.node 144 254
                  (.node 132 186 .nil .nil)
                  .nil)
                (.node 258 71
                  (.node 257 9 .nil .nil)
                  .nil)))
            (.node 288 244
              (.node 272 36
                (.node 264 165
                  (.node 261 85 .nil .nil)
                  .nil)
                (.node 276 178
                  (.node 273 97 .nil .nil)
                  .nil))
              (.node 324 187
                (.node 321 108
                  (.node 320 47 .nil .nil)
                  .nil)
                (.node 384 287 .nil .nil)))))
        (.node 2304 296
          (.node 1044 179
            (.node 1026 72
              (.node 528 261
                (.node 516 197
                  (.node 513 116 .nil .nil)
                  .nil)
                (.node 1025 10
                  (.node 768 288 .nil .nil)
                  .nil))
              (.node 1032 166
                (.node 1029 86
                  (.node 1028 24 .nil .nil)
                  .nil)
                (.node 1041 98
                  (.node 1040 37 .nil .nil)
                  .nil)))
            (.node 1284 198
              (.node 1092 188
                (.node 1089 109
                  (.node 1056 245 .nil .nil)
                  .nil)
                (.node 1281 117
                  (.node 1280 49 .nil .nil)
                  .nil))
              (.node 2052 205
                (.node 2049 126
                  (.node 1536 289 .nil .nil)
                  .nil)
                (.node 2064 263 .nil .nil))))
          (.node 4164 189
            (.node 4112 38
              (.node 4100 25
                (.node 4098 73
                  (.node 4097 11 .nil .nil)
                  .nil)
                (.node 4104 167
                  (.node 4101 87 .nil .nil)
                  .nil))
              (.node 4128 246
                (.node 4116 180
                  (.node 4113 99 .nil .nil)
                  .nil)
                (.node 4161 110 .nil .nil)))
            (.node 4608 290
              (.node 4353 118
                (.node 4352 50
                  (.node 4176 255 .nil .nil)
                  .nil)
                (.node 4368 262
                  (.node 4356 199 .nil .nil)
                  .nil))
              (.node 5376 297
                (.node 5124 206
                  (.node 5121 127 .nil .nil)
                  .nil)
                (.node 8193 133 .nil .nil))))))
      (.node 66561 129
        (.node 20484 215
          (.node 16449 111
            (.node 16389 88
              (.node 16385 12
                (.node 8448 303
                  (.node 8208 264 .nil .nil)
                  .nil)
                (.node 16388 26
                  (.node 16386 74 .nil .nil)
                  .nil))
              (.node 16401 100
                (.node 16400 39
                  (.node 16392 168 .nil .nil)
                  .nil)
                (.node 16416 247
                  (.node 16404 181 .nil .nil)
                  .nil)))
            (.node 16896 291
              (.node 16640 51
                (.node 16464 256
                  (.node 16452 190 .nil .nil)
                  .nil)
                (.node 16644 200
                  (.node 16641 119 .nil .nil)
                  .nil))
              (.node 17664 298
                (.node 17412 207
                  (.node 17409 128 .nil .nil)
                  .nil)
                (.node 20481 134 .nil .nil))))
          (.node 65541 89
            (.node 33024 309
              (.node 32769 139
                (.node 20736 304
                  (.node 20496 265 .nil .nil)
                  .nil)
                (.node 32784 270
                  (.node 32772 216 .nil .nil)
                  .nil))
              (.node 65538 75
                (.node 65537 13
                  (.node 65536 4 .nil .nil)
                  .nil)
                (.node 65540 27 .nil .nil)))
            (.node 65601 112
              (.node 65553 101
                (.node 65552 40
                  (.node 65544 169 .nil .nil)
                  .nil)
                (.node 65568 248
                  (.node 65556 182 .nil .nil)
                  .nil))
              (.node 65793 120
                (.node 65792 52
                  (.node 65604 191 .nil .nil)
                  .nil)
                (.node 65796 201 .nil .nil)))))
        (.node 263172 209
          (.node 262152 170
            (.node 131088 275
              (.node 131072 59
                (.node 69633 135
                  (.node 66564 208 .nil .nil)
                  .nil)
                (.node 131076 221
                  (.node 131073 140 .nil .nil)
                  .nil))
              (.node 262146 76
                (.node 262145 14
                  (.node 196608 324 .nil .nil)
                  .nil)
                (.node 262149 90
                  (.node 262148 28 .nil .nil)
                  .nil)))
            (.node 262212 192
              (.node 262164 183
                (.node 262161 102
                  (.node 262160 41 .nil .nil)
                  .nil)
                (.node 262209 113
                  (.node 262176 249 .nil .nil)
                  .nil))
              (.node 262404 202
                (.node 262401 121
                  (.node 262400 53 .nil .nil)
                  .nil)
                (.node 263169 130 .nil .nil))))
          (.node 1048578 77
            (.node 524289 147
              (.node 327681 141
                (.node 327680 60
                  (.node 278532 217 .nil .nil)
                  .nil)
                (.node 393216 325
                  (.node 327684 222 .nil .nil)
                  .nil))
              (.node 589824 332
                (.node 524304 276
                  (.node 524292 227 .nil .nil)
                  .nil)
                (.node 1048577 15 .nil .nil)))
            (.node 1048596 184
              (.node 1048584 171
                (.node 1048581 91
                  (.node 1048580 29 .nil .nil)
                  .nil)
                (.node 1048593 103
                  (.node 1048592 42 .nil .nil)
                  .nil))
              (.node 1048644 193
                (.node 1048641 114
                  (.node 1048608 250 .nil .nil)
                  .nil)
                (.node 1048656 257 .nil .nil)))))))
    (.node 67110144 300
      (.node 8388624 281
        (.node 4194324 185
          (.node 2097153 152
            (.node 1114113 142
              (.node 1052688 266
                (.node 1052673 136
                  (.node 1048833 122 .nil .nil)
                  .nil)
                (.node 1114112 61
                  (.node 1064976 271 .nil .nil)
                  .nil))
              (.node 1310721 148
                (.node 1179648 326
                  (.node 1114116 223 .nil .nil)
                  .nil)
                (.node 1376256 333
                  (.node 1310724 228 .nil .nil)
                  .nil)))
            (.node 4194308 30
              (.node 2162688 339
                (.node 2097168 277
                  (.node 2097156 233 .nil .nil)
                  .nil)
                (.node 4194306 78
                  (.node 4194305 16 .nil .nil)
                  .nil))
              (.node 4194320 43
                (.node 4194312 172
                  (.node 4194309 92 .nil .nil)
                  .nil)
                (.node 4194321 104 .nil .nil))))
          (.node 4259844 224
            (.node 4198416 267
              (.node 4194372 194
                (.node 4194369 115
                  (.node 4194336 251 .nil .nil)
                  .nil)
                (.node 4195332 210
                  (.node 4194384 258 .nil .nil)
                  .nil))
              (.node 4259840 62
                (.node 4210704 272
                  (.node 4210692 218 .nil .nil)
                  .nil)
                (.node 4259841 143 .nil .nil)))
            (.node 5242884 234
              (.node 4456452 229
                (.node 4456449 149
                  (.node 4325376 327 .nil .nil)
                  .nil)
                (.node 5242881 153
                  (.node 4521984 334 .nil .nil)
                  .nil))
              (.node 8388609 156
                (.node 5308416 340
                  (.node 5242896 278 .nil .nil)
                  .nil)
                (.node 8388612 235 .nil .nil)))))
        (.node 17039361 150
          (.node 16777728 292
            (.node 16777224 173
              (.node 16777218 79
                (.node 16777217 17
                  (.node 8454144 345 .nil .nil)
                  .nil)
                (.node 16777221 93
                  (.node 16777220 31 .nil .nil)
                  .nil))
              (.node 16777472 55
                (.node 16777233 105
                  (.node 16777232 44 .nil .nil)
                  .nil)
                (.node 16777476 203
                  (.node 16777473 123 .nil .nil)
                  .nil)))
            (.node 16793856 310
              (.node 16778496 299
                (.node 16778244 211
                  (.node 16778241 131 .nil .nil)
                  .nil)
                (.node 16781568 305
                  (.node 16781313 137 .nil .nil)
                  .nil))
              (.node 16842756 225
                (.node 16842753 144
                  (.node 16842752 63 .nil .nil)
                  .nil)
                (.node 16908288 328 .nil .nil))))
          (.node 67108866 80
            (.node 33554433 157
              (.node 17825793 154
                (.node 17104896 335
                  (.node 17039364 230 .nil .nil)
                  .nil)
                (.node 21037056 346
                  (.node 17891328 341 .nil .nil)
                  .nil))
              (.node 33619968 350
                (.node 33554688 314
                  (.node 33554436 238 .nil .nil)
                  .nil)
                (.node 67108865 18 .nil .nil)))
            (.node 67109121 124
              (.node 67108872 174
                (.node 67108869 94
                  (.node 67108868 32 .nil .nil)
                  .nil)
                (.node 67109120 56
                  (.node 67108932 195 .nil .nil)
                  .nil))
              (.node 67109889 132
                (.node 67109376 293
                  (.node 67109124 204 .nil .nil)
                  .nil)
                (.node 67109892 212 .nil .nil))))))
      (.node 285212673 159
        (.node 268435472 45
          (.node 71303172 236
            (.node 67174404 226
              (.node 67125504 311
                (.node 67125252 219
                  (.node 67113216 306 .nil .nil)
                  .nil)
                (.node 67174401 145
                  (.node 67174400 64 .nil .nil)
                  .nil))
              (.node 67371012 231
                (.node 67371009 151
                  (.node 67239936 329 .nil .nil)
                  .nil)
                (.node 68222976 342
                  (.node 67436544 336 .nil .nil)
                  .nil)))
            (.node 134217732 239
              (.node 83886336 315
                (.node 83886081 158
                  (.node 71368704 347 .nil .nil)
                  .nil)
                (.node 134217729 160
                  (.node 83951616 351 .nil .nil)
                  .nil))
              (.node 268435457 19
                (.node 134283264 354
                  (.node 134217984 318 .nil .nil)
                  .nil)
                (.node 268435458 81 .nil .nil))))
          (.node 268451856 273
            (.node 268435968 294
              (.node 268435536 259
                (.node 268435488 252
                  (.node 268435473 106 .nil .nil)
                  .nil)
                (.node 268435713 125
                  (.node 268435712 57 .nil .nil)
                  .nil))
              (.node 268439568 268
                (.node 268439553 138
                  (.node 268436736 301 .nil .nil)
                  .nil)
                (.node 268439808 307 .nil .nil)))
            (.node 269484033 155
              (.node 268500993 146
                (.node 268500992 65
                  (.node 268452096 312 .nil .nil)
                  .nil)
                (.node 268763136 337
                  (.node 268566528 330 .nil .nil)
                  .nil))
              (.node 272629776 282
                (.node 269549568 343
                  (.node 269484048 279 .nil .nil)
                  .nil)
                (.node 272695296 348 .nil .nil)))))
        (.node 1073758464 313
          (.node 1073741856 253
            (.node 536870928 284
              (.node 335544576 319
                (.node 285278208 352
                  (.node 285212928 316 .nil .nil)
                  .nil)
                (.node 536870913 161
                  (.node 335609856 355 .nil .nil)
                  .nil))
              (.node 1073741828 33
                (.node 536936448 357
                  (.node 536871168 321 .nil .nil)
                  .nil)
                (.node 1073741840 46
                  (.node 1073741832 175 .nil .nil)
                  .nil)))
            (.node 1073743104 302
              (.node 1073742080 58
                (.node 1073741904 260
                  (.node 1073741892 196 .nil .nil)
                  .nil)
                (.node 1073742852 213
                  (.node 1073742336 295 .nil .nil)
                  .nil))
              (.node 1073758212 220
                (.node 1073746176 308
                  (.node 1073745936 269 .nil .nil)
                  .nil)
                (.node 1073758224 274 .nil .nil))))
          (.node 1090584576 353
            (.node 1074855936 344
              (.node 1074003972 232
                (.node 1073872896 331
                  (.node 1073807360 66 .nil .nil)
                  .nil)
                (.node 1074790416 280
                  (.node 1074069504 338 .nil .nil)
                  .nil))
              (.node 1078001664 349
                (.node 1077936144 283
                  (.node 1077936132 237 .nil .nil)
                  .nil)
                (.node 1090519296 317 .nil .nil)))
            (.node 1342242816 358
              (.node 1140916224 356
                (.node 1140850944 320
                  (.node 1140850692 240 .nil .nil)
                  .nil)
                (.node 1342177536 322
                  (.node 1342177296 285 .nil .nil)
                  .nil))
              (.node 2147483904 323
                (.node 2147483664 286
                  (.node 2147483652 241 .nil .nil)
                  .nil)
                (.node 2147549184 359 .nil .nil))))))))
-- END SAVED ROW TREE

/-- Canonical enumeration uses the committed row keys and original indices. -/
def canonicalEntries : List (ℕ × ℕ) :=
  (List.finRange 360).map fun i ↦ (RestrictionOrder.rowKey i, i.val)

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
  apply (List.nodup_finRange 360).map
  intro a b hab
  exact Fin.ext (congrArg Prod.snd hab)

/-- Membership in the canonical table identifies the row and its actual key. -/
theorem mem_canonicalEntries (k i : ℕ) :
    (k, i) ∈ canonicalEntries ↔ ∃ h : i < 360,
      k = RestrictionOrder.rowKey ⟨i, h⟩ := by
  simp only [canonicalEntries, List.mem_map]
  constructor
  · rintro ⟨j, _, hj⟩
    have hv : j.val = i := congrArg Prod.snd hj
    subst i
    exact ⟨j.isLt, (congrArg Prod.fst hj).symm⟩
  · rintro ⟨hi, hk⟩
    exact ⟨⟨i, hi⟩, List.mem_finRange _, by simp [hk]⟩

/-- Every selected row occurs once precisely at its committed key. -/
theorem lookup_count (k i : ℕ) (hi : i < 360) :
    (lookup k).count i = if k = RestrictionOrder.rowKey ⟨i, hi⟩ then 1 else 0 := by
  rw [lookup_eq_flat, count_flatLookup, rowTree_entries_perm.count_eq]
  by_cases hk : k = RestrictionOrder.rowKey ⟨i, hi⟩
  · rw [ite_eq_left hk]
    exact List.count_eq_one_of_mem canonicalEntries_nodup
      ((mem_canonicalEntries k i).mpr ⟨hi, hk⟩)
  · rw [ite_eq_right hk]
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨_, he⟩ := (mem_canonicalEntries k i).mp hm
    exact hk he

/-- There are no outputs outside the selected 360 rows. -/
theorem lookup_lt (k i : ℕ) (hi : i ∈ lookup k) : i < 360 := by
  have hc : 0 < (lookup k).count i := List.count_pos_iff.mpr hi
  rw [lookup_eq_flat, count_flatLookup, rowTree_entries_perm.count_eq] at hc
  obtain ⟨h, _⟩ := (mem_canonicalEntries k i).mp (List.count_pos_iff.mp hc)
  exact h

/-- The count specification with a bundled row index. -/
theorem lookup_count_fin (k : ℕ) (i : Fin 360) :
    (lookup k).count i.val = if k = RestrictionOrder.rowKey i then 1 else 0 :=
  lookup_count k i.val i.isLt

/-- Each raw (key,residue) produces every matching (rowIndex,residue). -/
def hits (terms : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  terms.flatMap fun t ↦ (lookup t.1).map fun i ↦ (i, t.2)

/-- Every hit has a selected row, without restrictions on keys or residues. -/
theorem hits_lt (terms : List (ℕ × ℕ)) (h : ℕ × ℕ) (hh : h ∈ hits terms) :
    h.1 < 360 := by
  obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hh
  obtain ⟨i, hi, he⟩ := List.mem_map.mp ht
  subst h
  exact lookup_lt t.1 i hi

/-- Duplicate-inclusive modular row sum of an arbitrary hit list. -/
def rowSum (hs : List (ℕ × ℕ)) (i : ℕ) : ZMod 31 :=
  (hs.map fun h ↦ if h.1 = i then (h.2 : ZMod 31) else 0).sum

/-- Direct semantic sum over terms with the requested committed key. -/
def termSum (terms : List (ℕ × ℕ)) (i : Fin 360) : ZMod 31 :=
  (terms.map fun t ↦
    if t.1 = RestrictionOrder.rowKey i then (t.2 : ZMod 31) else 0).sum

/-- Concatenation adds all contributions, including repeated rows. -/
theorem rowSum_append (xs ys : List (ℕ × ℕ)) (i : ℕ) :
    rowSum (xs ++ ys) i = rowSum xs i + rowSum ys i := by
  simp [rowSum, List.map_append, List.sum_append]

/-- A constant residue repeated at the selected indices is counted by multiplicity. -/
theorem rowSum_map (xs : List ℕ) (r i : ℕ) :
    rowSum (xs.map fun j ↦ (j, r)) i = (xs.count i : ZMod 31) * r := by
  induction xs with
  | nil => simp [rowSum]
  | cons j xs ih =>
    change (if j = i then (r : ZMod 31) else 0) +
      rowSum (xs.map fun j ↦ (j, r)) i = _
    rw [ih]
    by_cases h : j = i <;>
      simp [h, Nat.cast_add, add_mul, add_comm]

/-- One raw term contributes once at its matching row and zero elsewhere. -/
theorem rowSum_singleTerm (k r : ℕ) (i : Fin 360) :
    rowSum ((lookup k).map fun j ↦ (j, r)) i.val =
      if k = RestrictionOrder.rowKey i then (r : ZMod 31) else 0 := by
  rw [rowSum_map, lookup_count_fin]
  split <;> simp

/-- Modular row sums of the hit stream equal the original conditional term sums.
Every occurrence of a repeated input term is retained on both sides. -/
theorem rowSum_hits (terms : List (ℕ × ℕ)) (i : Fin 360) :
    rowSum (hits terms) i.val = termSum terms i := by
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    simp only [hits, List.flatMap_cons]
    rw [rowSum_append, rowSum_singleTerm]
    change _ + rowSum (hits terms) i.val = _
    rw [ih]
    rfl

end IntegrableSystems.Variational.VBKP.ConjH.RestrictionLookup
