module

public import IntegrableSystems.Variational.VBKP.ConjH.HitPolynomial

/-!
# Certified sparse rows of the saved J lookup tree

`flatEntries` retains all 978 labels of the committed `FastPilot.rowTree`,
including repeated row labels at different keys. `lookup_eq_flatWeight` works
for arbitrary natural-number keys and rows, with no bounded-key assumption.
The only tree hypothesis in the generic bridge is its executable strict BST
ordering; the saved tree already has that certificate in `FastPilot`.

`rowTable` is a transcription grouped by row, then increasing key. The
kernel checks literal list equality of every bucket with the filtered flat
entries. Thus omissions, multiplicities, keys, and unreduced weights are
checked, before any reduction modulo 31. `rowEntries` uses array indexing,
so later polynomial linkage checks need only traverse the requested row.

To compare an independently produced factorial-weight list or a singleton
pivot, use `compareRow`; lists must be in the same increasing-key order,
retaining repetitions. For unordered or uncombined terms, `compareRowSums`
checks the modular sums on the finite union of key supports.
`compareRow_sound` gives literal equality and
`lookup_eq_expected` gives the resulting weight identity. These statements
supply no apolarity, geometric matching, or rank claim.

The literal block is emitted solely from the existing FastPilot Lean source
by `scripts/cas/vbkp-conjh/tier1/emit_j_row_table.py`. No witnesses are searched
for or regenerated.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JRowTree

open FastPilot (RowTree Labels flatLookup)
open HitPolynomial (Residue labelWeight)

set_option maxRecDepth 10000

/-- One duplicate-preserving `(key, row, weight)` occurrence. -/
abbrev Entry := ℕ × ℕ × ℕ

/-- Expand every label at every node, preserving the in-order traversal. -/
def flatten (xs : List (ℕ × Labels)) : List Entry :=
  xs.flatMap fun e ↦ e.2.map fun label ↦ (e.1, label.1, label.2)

/-- Complete flattening of an arbitrary tree, without filtering its labels. -/
def entries (tree : RowTree) : List Entry := flatten tree.entries

/-- Sum every matching occurrence, with weights interpreted modulo 31. -/
def flatWeight (key row : ℕ) (xs : List Entry) : Residue :=
  (xs.map fun e ↦ if key = e.1 ∧ e.2.1 = row then (e.2.2 : Residue) else 0).sum

@[simp] theorem flatWeight_nil (key row : ℕ) : flatWeight key row [] = 0 := rfl

@[simp] theorem flatWeight_append (key row : ℕ) (xs ys : List Entry) :
    flatWeight key row (xs ++ ys) = flatWeight key row xs + flatWeight key row ys := by
  simp [flatWeight]

private theorem flatWeight_labels (key row k : ℕ) (labels : Labels) :
    flatWeight key row (labels.map fun label ↦ (k, label.1, label.2)) =
      if key = k then labelWeight row labels else 0 := by
  induction labels with
  | nil => simp [flatWeight, labelWeight]
  | cons label labels ih =>
    by_cases h : key = k <;>
      simp [flatWeight, labelWeight, h] at ih ⊢ <;> exact ih

/-- Flattening the label lists preserves the full scan, including duplicates. -/
theorem labelWeight_flatLookup (key row : ℕ) (xs : List (ℕ × Labels)) :
    labelWeight row (flatLookup key xs) = flatWeight key row (flatten xs) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [flatten, List.flatMap_cons, flatWeight_append, flatWeight_labels]
    change labelWeight row ((if key = e.1 then e.2 else []) ++ flatLookup key xs) = _
    by_cases h : key = e.1 <;>
      simp [labelWeight, h] at ih ⊢ <;> exact ih

/-- Checked BST order makes lookup agree with the complete flat weight sum. -/
theorem lookup_eq_flatWeight_of_ordered (tree : RowTree)
    (h : tree.ordered = true) (key row : ℕ) :
    labelWeight row (tree.lookup key) = flatWeight key row (entries tree) := by
  rw [RowTree.lookup_eq_flat tree h key]
  exact labelWeight_flatLookup key row tree.entries

/-- All labels in the committed tree, in increasing-key traversal order. -/
def flatEntries : List Entry := entries FastPilot.rowTree

/-- Lookup fidelity for arbitrary natural keys and rows in the saved tree. -/
theorem lookup_eq_flatWeight (key row : ℕ) :
    labelWeight row (FastPilot.rowTree.lookup key) = flatWeight key row flatEntries :=
  lookup_eq_flatWeight_of_ordered FastPilot.rowTree FastPilot.rowTree_ordered key row

/-- A row bucket retains the key and unreduced weight of every occurrence. -/
def bucket (row : ℕ) (xs : List Entry) : List (ℕ × ℕ) :=
  xs.flatMap fun e ↦ if e.2.1 = row then [(e.1, e.2.2)] else []

/-- Evaluate a sparse row against one key, including repeated entries. -/
def bucketWeight (key : ℕ) (xs : List (ℕ × ℕ)) : Residue :=
  (xs.map fun e ↦ if key = e.1 then (e.2 : Residue) else 0).sum

@[simp] theorem bucket_nil (row : ℕ) : bucket row [] = [] := rfl

@[simp] theorem bucket_append (row : ℕ) (xs ys : List Entry) :
    bucket row (xs ++ ys) = bucket row xs ++ bucket row ys := by
  simp [bucket]

@[simp] theorem bucketWeight_nil (key : ℕ) : bucketWeight key [] = 0 := rfl

@[simp] theorem bucketWeight_append (key : ℕ) (xs ys : List (ℕ × ℕ)) :
    bucketWeight key (xs ++ ys) = bucketWeight key xs + bucketWeight key ys := by
  simp [bucketWeight]

/-- Grouping by row preserves every modular contribution for every key. -/
theorem bucketWeight_bucket (key row : ℕ) (xs : List Entry) :
    bucketWeight key (bucket row xs) = flatWeight key row xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases hr : e.2.1 = row <;> by_cases hk : key = e.1 <;>
      simp [bucket, bucketWeight, flatWeight, hr, hk] at ih ⊢ <;> exact ih

/-- Generic sparse-row form of the BST lookup identity. -/
theorem lookup_eq_bucketWeight_of_ordered (tree : RowTree)
    (h : tree.ordered = true) (key row : ℕ) :
    labelWeight row (tree.lookup key) = bucketWeight key (bucket row (entries tree)) := by
  rw [bucketWeight_bucket]
  exact lookup_eq_flatWeight_of_ordered tree h key row

-- BEGIN SAVED ROW TABLE
/-- Indexed sparse buckets transcribed from the saved lookup tree. -/
def rowTable : Array (List (ℕ × ℕ)) := #[
  [(1073742337,1)], -- row 0
  [(134250497,1)], -- row 1
  [(17039361,1)], -- row 2
  [(1073741896,1)], -- row 3
  [(1073742344,1)], -- row 4
  [(134221832,1)], -- row 5
  [(134250504,1)], -- row 6
  [(2359304,1)], -- row 7
  [(17039368,1)], -- row 8
  [(134479880,1)], -- row 9
  [(1074003976,1)], -- row 10
  [(1207959560,1)], -- row 11
  [(1073742400,1)], -- row 12
  [(16781376,1)], -- row 13
  [(2129984,1)], -- row 14
  [(16810048,1)], -- row 15
  [(134250560,1)], -- row 16
  [(1073774656,1)], -- row 17
  [(17039424,1)], -- row 18
  [(1090519104,1)], -- row 19
  [(1073742848,1)], -- row 20
  [(2101760,1)], -- row 21
  [(16781824,1)], -- row 22
  [(134222336,1)], -- row 23
  [(1073746432,1)], -- row 24
  [(2130432,1)], -- row 25
  [(16810496,1)], -- row 26
  [(134251008,1)], -- row 27
  [(1073775104,1)], -- row 28
  [(2359808,1)], -- row 29
  [(17039872,1)], -- row 30
  [(134480384,1)], -- row 31
  [(1074004480,1)], -- row 32
  [(1075839488,1)], -- row 33
  [(1090519552,1)], -- row 34
  [(1207960064,1)], -- row 35
  [(2147484160,1)], -- row 36
  [(134254592,1)], -- row 37
  [(17043456,1)], -- row 38
  [(150999040,1)], -- row 39
  [(134283264,1)], -- row 40
  [(2392064,1)], -- row 41
  [(17072128,1)], -- row 42
  [(134512640,1)], -- row 43
  [(1074036736,1)], -- row 44
  [(136347648,1)], -- row 45
  [(151027712,1)], -- row 46
  [(268468224,1)], -- row 47
  [(1207992320,1)], -- row 48
  [(17301504,1)], -- row 49
  [(19136512,1)], -- row 50
  [(33816576,1)], -- row 51
  [(151257088,1)], -- row 52
  [(1090781184,1)], -- row 53
  [(1224736768,1)], -- row 54
  [(1073742338,1)], -- row 55
  [(134250498,1)], -- row 56
  [(17039362,1)], -- row 57
  [(1073741897,1)], -- row 58
  [(1073742345,1)], -- row 59
  [(134221833,1)], -- row 60
  [(134250505,1)], -- row 61
  [(2359305,1)], -- row 62
  [(17039369,1)], -- row 63
  [(134479881,1)], -- row 64
  [(1074003977,1)], -- row 65
  [(1207959561,1)], -- row 66
  [(1073742401,1)], -- row 67
  [(16781377,1)], -- row 68
  [(2129985,1)], -- row 69
  [(16810049,1)], -- row 70
  [(134250561,1)], -- row 71
  [(1073774657,1)], -- row 72
  [(17039425,1)], -- row 73
  [(1090519105,1)], -- row 74
  [(1073742849,1)], -- row 75
  [(2101761,1)], -- row 76
  [(16781825,1)], -- row 77
  [(134222337,1)], -- row 78
  [(1073746433,1)], -- row 79
  [(2130433,1)], -- row 80
  [(16810497,1)], -- row 81
  [(134251009,1)], -- row 82
  [(1073775105,1)], -- row 83
  [(2359809,1)], -- row 84
  [(17039873,1)], -- row 85
  [(134480385,1)], -- row 86
  [(1074004481,1)], -- row 87
  [(1075839489,1)], -- row 88
  [(1090519553,1)], -- row 89
  [(1207960065,1)], -- row 90
  [(2147484161,1)], -- row 91
  [(134254593,1)], -- row 92
  [(17043457,1)], -- row 93
  [(150999041,1)], -- row 94
  [(134283265,1)], -- row 95
  [(2392065,1)], -- row 96
  [(17072129,1)], -- row 97
  [(134512641,1)], -- row 98
  [(1074036737,1)], -- row 99
  [(136347649,1)], -- row 100
  [(151027713,1)], -- row 101
  [(268468225,1)], -- row 102
  [(1207992321,1)], -- row 103
  [(17301505,1)], -- row 104
  [(19136513,1)], -- row 105
  [(33816577,1)], -- row 106
  [(151257089,1)], -- row 107
  [(1090781185,1)], -- row 108
  [(1224736769,1)], -- row 109
  [(1073741904,1)], -- row 110
  [(1073742352,1)], -- row 111
  [(134221840,1)], -- row 112
  [(134250512,1)], -- row 113
  [(2359312,1)], -- row 114
  [(17039376,1)], -- row 115
  [(134479888,1)], -- row 116
  [(1074003984,1)], -- row 117
  [(1207959568,1)], -- row 118
  [(1073741960,1)], -- row 119
  [(1073742408,1)], -- row 120
  [(2101320,1)], -- row 121
  [(16781384,1)], -- row 122
  [(134221896,1)], -- row 123
  [(1073745992,1)], -- row 124
  [(2129992,1)], -- row 125
  [(16810056,1)], -- row 126
  [(134250568,1)], -- row 127
  [(1073774664,1)], -- row 128
  [(2359368,1)], -- row 129
  [(17039432,1)], -- row 130
  [(134479944,1)], -- row 131
  [(1074004040,1)], -- row 132
  [(1075839048,1)], -- row 133
  [(1090519112,1)], -- row 134
  [(1207959624,1)], -- row 135
  [(2147483720,1)], -- row 136
  [(1073742856,1)], -- row 137
  [(2101768,1)], -- row 138
  [(16781832,1)], -- row 139
  [(134222344,1)], -- row 140
  [(1073746440,1)], -- row 141
  [(2130440,1)], -- row 142
  [(16810504,1)], -- row 143
  [(134251016,1)], -- row 144
  [(1073775112,1)], -- row 145
  [(2359816,1)], -- row 146
  [(17039880,1)], -- row 147
  [(134480392,1)], -- row 148
  [(1074004488,1)], -- row 149
  [(1075839496,1)], -- row 150
  [(1090519560,1)], -- row 151
  [(1207960072,1)], -- row 152
  [(2147484168,1)], -- row 153
  [(134225928,1)], -- row 154
  [(134254600,1)], -- row 155
  [(2363400,1)], -- row 156
  [(17043464,1)], -- row 157
  [(134483976,1)], -- row 158
  [(1074008072,1)], -- row 159
  [(136318984,1)], -- row 160
  [(150999048,1)], -- row 161
  [(268439560,1)], -- row 162
  [(1207963656,1)], -- row 163
  [(134283272,1)], -- row 164
  [(2392072,1)], -- row 165
  [(17072136,1)], -- row 166
  [(134512648,1)], -- row 167
  [(1074036744,1)], -- row 168
  [(136347656,1)], -- row 169
  [(151027720,1)], -- row 170
  [(268468232,1)], -- row 171
  [(1207992328,1)], -- row 172
  [(2621448,1)], -- row 173
  [(17301512,1)], -- row 174
  [(134742024,1)], -- row 175
  [(1074266120,1)], -- row 176
  [(4456456,1)], -- row 177
  [(19136520,1)], -- row 178
  [(136577032,1)], -- row 179
  [(1076101128,1)], -- row 180
  [(33816584,1)], -- row 181
  [(151257096,1)], -- row 182
  [(1090781192,1)], -- row 183
  [(268697608,1)], -- row 184
  [(1208221704,1)], -- row 185
  [(2147745800,1)], -- row 186
  [(1210056712,1)], -- row 187
  [(1224736776,1)], -- row 188
  [(1342177288,1)], -- row 189
  [(2281701384,1)], -- row 190
  [(1073742464,1)], -- row 191
  [(16781440,1)], -- row 192
  [(2130048,1)], -- row 193
  [(16810112,1)], -- row 194
  [(134250624,1)], -- row 195
  [(1073774720,1)], -- row 196
  [(17039488,1)], -- row 197
  [(1090519168,1)], -- row 198
  [(1073742912,1)], -- row 199
  [(2101824,1)], -- row 200
  [(16781888,1)], -- row 201
  [(134222400,1)], -- row 202
  [(1073746496,1)], -- row 203
  [(2130496,1)], -- row 204
  [(16810560,1)], -- row 205
  [(134251072,1)], -- row 206
  [(1073775168,1)], -- row 207
  [(2359872,1)], -- row 208
  [(17039936,1)], -- row 209
  [(134480448,1)], -- row 210
  [(1074004544,1)], -- row 211
  [(1075839552,1)], -- row 212
  [(1090519616,1)], -- row 213
  [(1207960128,1)], -- row 214
  [(2147484224,1)], -- row 215
  [(16785472,1)], -- row 216
  [(2134080,1)], -- row 217
  [(16814144,1)], -- row 218
  [(134254656,1)], -- row 219
  [(1073778752,1)], -- row 220
  [(17043520,1)], -- row 221
  [(18878528,1)], -- row 222
  [(33558592,1)], -- row 223
  [(150999104,1)], -- row 224
  [(1090523200,1)], -- row 225
  [(2162752,1)], -- row 226
  [(16842816,1)], -- row 227
  [(134283328,1)], -- row 228
  [(1073807424,1)], -- row 229
  [(2392128,1)], -- row 230
  [(17072192,1)], -- row 231
  [(134512704,1)], -- row 232
  [(1074036800,1)], -- row 233
  [(4227136,1)], -- row 234
  [(18907200,1)], -- row 235
  [(136347712,1)], -- row 236
  [(1075871808,1)], -- row 237
  [(33587264,1)], -- row 238
  [(151027776,1)], -- row 239
  [(1090551872,1)], -- row 240
  [(268468288,1)], -- row 241
  [(1207992384,1)], -- row 242
  [(2147516480,1)], -- row 243
  [(17301568,1)], -- row 244
  [(19136576,1)], -- row 245
  [(33816640,1)], -- row 246
  [(151257152,1)], -- row 247
  [(1092616256,1)], -- row 248
  [(1107296320,1)], -- row 249
  [(1224736832,1)], -- row 250
  [(2164260928,1)], -- row 251
  [(1073743360,1)], -- row 252
  [(2102272,1)], -- row 253
  [(16782336,1)], -- row 254
  [(134222848,1)], -- row 255
  [(1073746944,1)], -- row 256
  [(2130944,1)], -- row 257
  [(16811008,1)], -- row 258
  [(134251520,1)], -- row 259
  [(1073775616,1)], -- row 260
  [(2360320,1)], -- row 261
  [(17040384,1)], -- row 262
  [(134480896,1)], -- row 263
  [(1074004992,1)], -- row 264
  [(1075840000,1)], -- row 265
  [(1090520064,1)], -- row 266
  [(1207960576,1)], -- row 267
  [(2105856,1)], -- row 268
  [(16785920,1)], -- row 269
  [(134226432,1)], -- row 270
  [(1073750528,1)], -- row 271
  [(2134528,1)], -- row 272
  [(16814592,1)], -- row 273
  [(134255104,1)], -- row 274
  [(1073779200,1)], -- row 275
  [(2363904,1)], -- row 276
  [(17043968,1)], -- row 277
  [(134484480,1)], -- row 278
  [(1074008576,1)], -- row 279
  [(4198912,1)], -- row 280
  [(18878976,1)], -- row 281
  [(33559040,1)], -- row 282
  [(268440064,1)], -- row 283
  [(2147488256,1)], -- row 284
  [(2163200,1)], -- row 285
  [(16843264,1)], -- row 286
  [(134283776,1)], -- row 287
  [(1073807872,1)], -- row 288
  [(17072640,1)], -- row 289
  [(134513152,1)], -- row 290
  [(1074037248,1)], -- row 291
  [(4227584,1)], -- row 292
  [(33587712,1)], -- row 293
  [(151028224,1)], -- row 294
  [(1090552320,1)], -- row 295
  [(268468736,1)], -- row 296
  [(1207992832,1)], -- row 297
  [(2147516928,1)], -- row 298
  [(2621952,1)], -- row 299
  [(17302016,1)], -- row 300
  [(134742528,1)], -- row 301
  [(1074266624,1)], -- row 302
  [(33817088,1)], -- row 303
  [(268698112,1)], -- row 304
  [(1208222208,1)], -- row 305
  [(2147746304,1)], -- row 306
  [(1077936640,1)], -- row 307
  [(1092616704,1)], -- row 308
  [(1210057216,1)], -- row 309
  [(2149581312,1)], -- row 310
  [(1107296768,1)], -- row 311
  [(1224737280,1)], -- row 312
  [(2164261376,1)], -- row 313
  [(1342177792,1)], -- row 314
  [(2281701888,1)], -- row 315
  [(3221225984,1)], -- row 316
  [(134258688,1)], -- row 317
  [(17047552,1)], -- row 318
  [(151003136,1)], -- row 319
  [(134287360,1)], -- row 320
  [(2396160,1)], -- row 321
  [(17076224,1)], -- row 322
  [(134516736,1)], -- row 323
  [(1074040832,1)], -- row 324
  [(136351744,1)], -- row 325
  [(151031808,1)], -- row 326
  [(268472320,1)], -- row 327
  [(1207996416,1)], -- row 328
  [(17305600,1)], -- row 329
  [(19140608,1)], -- row 330
  [(33820672,1)], -- row 331
  [(153096192,1)], -- row 332
  [(167776256,1)], -- row 333
  [(285216768,1)], -- row 334
  [(1224740864,1)], -- row 335
  [(134316032,1)], -- row 336
  [(2424832,1)], -- row 337
  [(17104896,1)], -- row 338
  [(134545408,1)], -- row 339
  [(1074069504,1)], -- row 340
  [(136380416,1)], -- row 341
  [(151060480,1)], -- row 342
  [(2654208,1)], -- row 343
  [(17334272,1)], -- row 344
  [(134774784,1)], -- row 345
  [(1074298880,1)], -- row 346
  [(33849344,1)], -- row 347
  [(268730368,1)], -- row 348
  [(1208254464,1)], -- row 349
  [(2147778560,1)], -- row 350
  [(138444800,1)], -- row 351
  [(153124864,1)], -- row 352
  [(270565376,1)], -- row 353
  [(167804928,1)], -- row 354
  [(285245440,1)], -- row 355
  [(402685952,1)], -- row 356
  [(17563648,1)], -- row 357
  [(19398656,1)], -- row 358
  [(21233664,1)], -- row 359
  [(35913728,1)], -- row 360
  [(50593792,1)], -- row 361
  [(1226833920,1)], -- row 362
  [(1241513984,1)], -- row 363
  [(1358954496,1)], -- row 364
  [(2298478592,1)], -- row 365
  [(1073742339,29),(1073742346,27),(1073742402,18),(1073742850,10),(1073746434,19),(1073746441,26),(1073746497,7),(1073746945,28),(1075839490,17),(1075839497,20),(1075839553,3),(1075840001,12),(2147484162,27),(2147484169,19),(2147484225,23),(2147484673,30)], -- row 366
  [(1073742346,20),(1073742353,27),(1073742409,9),(1073742857,5),(1073746441,25),(1073746448,21),(1073746504,7),(1073746952,28),(1075839497,24),(1075839504,9),(1075839560,3),(1075840008,12),(2147484169,29),(2147484176,7),(2147484232,23),(2147484680,30)], -- row 367
  [(1073742402,20),(1073742409,29),(1073742465,18),(1073742913,5),(1073746497,25),(1073746504,26),(1073746560,14),(1073747008,28),(1075839553,24),(1075839560,20),(1075839616,6),(1075840064,12),(2147484225,29),(2147484232,19),(2147484288,15),(2147484736,30)], -- row 368
  [(1073742850,9),(1073742857,27),(1073742913,18),(1073743361,15),(1073746945,19),(1073746952,21),(1073747008,14),(1073747456,22),(1075840001,17),(1075840008,9),(1075840064,6),(1075840512,5),(2147484673,27),(2147484680,7),(2147484736,15),(2147485184,28)], -- row 369
  [(1073746434,20),(1073746441,29),(1073746497,9),(1073746945,5),(1073750529,19),(1073750536,21),(1073750592,14),(1073751040,25),(1075843585,24),(1075843592,20),(1075843648,3),(1075844096,12),(2147488257,29),(2147488264,19),(2147488320,23),(2147488768,30)], -- row 370
  [(1073775106,20),(1073775113,29),(1073775169,9),(1073775617,5),(1073779201,25),(1073779208,26),(1073779264,7),(1073779712,28),(1075872257,24),(1075872264,20),(1075872320,3),(1075872768,12),(2147516929,29),(2147516936,19),(2147516992,23),(2147517440,30)], -- row 371
  [(1074004482,20),(1074004489,29),(1074004545,9),(1074004993,5),(1074008577,25),(1074008584,26),(1074008640,7),(1074009088,28),(1076101633,24),(1076101640,20),(1076101696,3),(1076102144,12),(2147746305,29),(2147746312,19),(2147746368,23),(2147746816,30)], -- row 372
  [(1075839490,20),(1075839497,29),(1075839553,9),(1075840001,5),(1075843585,25),(1075843592,26),(1075843648,7),(1075844096,28),(1077936641,17),(1077936648,9),(1077936704,6),(1077937152,24),(2149581313,29),(2149581320,19),(2149581376,23),(2149581824,30)], -- row 373
  [(1090519554,20),(1090519561,29),(1090519617,9),(1090520065,5),(1090523649,25),(1090523656,26),(1090523712,7),(1090524160,28),(1092616705,24),(1092616712,20),(1092616768,3),(1092617216,12),(2164261377,29),(2164261384,19),(2164261440,23),(2164261888,30)], -- row 374
  [(1207960066,20),(1207960073,29),(1207960129,9),(1207960577,5),(1207964161,25),(1207964168,26),(1207964224,7),(1207964672,28),(1210057217,24),(1210057224,20),(1210057280,3),(1210057728,12),(2281701889,29),(2281701896,19),(2281701952,23),(2281702400,30)], -- row 375
  [(1073742339,30),(1073742346,16),(1073742402,14),(1073742409,5),(1073746434,21),(1073746497,24),(1073775106,11),(1073775169,17),(1075839490,6),(1075839497,11),(1075843585,28),(1075872257,25),(1207960066,23),(1207960073,6),(1207964161,4),(1207992833,8)], -- row 376
  [(1073742346,10),(1073742353,16),(1073742409,7),(1073742416,10),(1073746441,26),(1073746504,24),(1073775113,21),(1073775176,17),(1075839497,3),(1075839504,22),(1075843592,28),(1075872264,25),(1207960073,27),(1207960080,12),(1207964168,4),(1207992840,8)], -- row 377
  [(1073742402,10),(1073742409,8),(1073742465,14),(1073742472,10),(1073746497,26),(1073746560,17),(1073775169,21),(1073775232,3),(1075839553,3),(1075839560,11),(1075843648,28),(1075872320,25),(1207960129,27),(1207960136,6),(1207964224,4),(1207992896,8)], -- row 378
  [(1073742850,20),(1073742857,16),(1073742913,14),(1073742920,10),(1073746945,21),(1073747008,17),(1073775617,11),(1073775680,3),(1075840001,6),(1075840008,22),(1075844096,25),(1075872768,19),(1207960577,23),(1207960584,12),(1207964672,8),(1207993344,16)], -- row 379
  [(1073746434,10),(1073746441,8),(1073746497,7),(1073746504,5),(1073750529,21),(1073750592,17),(1073779201,21),(1073779264,17),(1075843585,3),(1075843592,11),(1075847680,25),(1075876352,25),(1207964161,27),(1207964168,6),(1207968256,8),(1207996928,8)], -- row 380
  [(1073775106,10),(1073775113,8),(1073775169,7),(1073775176,5),(1073779201,26),(1073779264,24),(1073807873,11),(1073807936,3),(1075872257,3),(1075872264,11),(1075876352,28),(1075905024,19),(1207992833,27),(1207992840,6),(1207996928,4),(1208025600,16)], -- row 381
  [(1074004482,10),(1074004489,8),(1074004545,7),(1074004552,5),(1074008577,26),(1074008640,24),(1074037249,21),(1074037312,17),(1076101633,3),(1076101640,11),(1076105728,28),(1076134400,25),(1208222209,27),(1208222216,6),(1208226304,4),(1208254976,8)], -- row 382
  [(1075839490,10),(1075839497,8),(1075839553,7),(1075839560,5),(1075843585,26),(1075843648,24),(1075872257,21),(1075872320,17),(1077936641,6),(1077936648,22),(1077940736,25),(1077969408,19),(1210057217,27),(1210057224,6),(1210061312,4),(1210089984,8)], -- row 383
  [(1090519554,10),(1090519561,8),(1090519617,7),(1090519624,5),(1090523649,26),(1090523712,24),(1090552321,21),(1090552384,17),(1092616705,3),(1092616712,11),(1092620800,28),(1092649472,25),(1224737281,27),(1224737288,6),(1224741376,4),(1224770048,8)], -- row 384
  [(1207960066,10),(1207960073,8),(1207960129,7),(1207960136,5),(1207964161,26),(1207964224,24),(1207992833,21),(1207992896,17),(1210057217,3),(1210057224,11),(1210061312,28),(1210089984,25),(1342177793,23),(1342177800,12),(1342181888,8),(1342210560,16)], -- row 385
  [(134250499,29),(134250506,27),(134250562,18),(134251010,5),(134254594,19),(134254601,26),(134254657,7),(134255105,14),(136347650,17),(136347657,20),(136347713,3),(136348161,6),(1207992322,29),(1207992329,25),(1207992385,27),(1207992833,23)], -- row 386
  [(134250506,20),(134250513,27),(134250569,9),(134251017,18),(134254601,25),(134254608,21),(134254664,7),(134255112,14),(136347657,24),(136347664,9),(136347720,3),(136348168,6),(1207992329,30),(1207992336,19),(1207992392,27),(1207992840,23)], -- row 387
  [(134250562,20),(134250569,29),(134250625,18),(134251073,18),(134254657,25),(134254664,26),(134254720,14),(134255168,14),(136347713,24),(136347720,20),(136347776,6),(136348224,6),(1207992385,30),(1207992392,25),(1207992448,23),(1207992896,23)], -- row 388
  [(134251010,20),(134251017,29),(134251073,9),(134251521,5),(134255105,25),(134255112,26),(134255168,7),(134255616,28),(136348161,24),(136348168,20),(136348224,3),(136348672,12),(1207992833,30),(1207992840,25),(1207992896,27),(1207993344,15)], -- row 389
  [(134254594,20),(134254601,29),(134254657,9),(134255105,18),(134258689,19),(134258696,21),(134258752,14),(134259200,28),(136351745,24),(136351752,20),(136351808,3),(136352256,6),(1207996417,30),(1207996424,25),(1207996480,27),(1207996928,23)], -- row 390
  [(134283266,9),(134283273,27),(134283329,18),(134283777,5),(134287361,19),(134287368,21),(134287424,14),(134287872,28),(136380417,17),(136380424,9),(136380480,6),(136380928,12),(1208025089,29),(1208025096,19),(1208025152,23),(1208025600,15)], -- row 391
  [(134512642,20),(134512649,29),(134512705,9),(134513153,18),(134516737,25),(134516744,26),(134516800,7),(134517248,14),(136609793,24),(136609800,20),(136609856,3),(136610304,6),(1208254465,30),(1208254472,25),(1208254528,27),(1208254976,23)], -- row 392
  [(136347650,20),(136347657,29),(136347713,9),(136348161,18),(136351745,25),(136351752,26),(136351808,7),(136352256,14),(138444801,17),(138444808,9),(138444864,6),(138445312,12),(1210089473,30),(1210089480,25),(1210089536,27),(1210089984,23)], -- row 393
  [(151027714,20),(151027721,29),(151027777,9),(151028225,18),(151031809,25),(151031816,26),(151031872,7),(151032320,14),(153124865,24),(153124872,20),(153124928,3),(153125376,6),(1224769537,30),(1224769544,25),(1224769600,27),(1224770048,23)], -- row 394
  [(268468226,9),(268468233,27),(268468289,18),(268468737,5),(268472321,19),(268472328,21),(268472384,14),(268472832,28),(270565377,17),(270565384,9),(270565440,6),(270565888,12),(1342210049,29),(1342210056,19),(1342210112,23),(1342210560,15)], -- row 395
  [(134250499,30),(134250506,16),(134250562,14),(134250569,5),(134254594,21),(134254657,24),(134283266,22),(134283329,3),(136347650,6),(136347657,11),(136351745,28),(136380417,19),(268468226,15),(268468233,12),(268472321,8),(268500993,1)], -- row 396
  [(134250506,10),(134250513,16),(134250569,7),(134250576,10),(134254601,26),(134254664,24),(134283273,11),(134283336,3),(136347657,3),(136347664,22),(136351752,28),(136380424,19),(268468233,23),(268468240,24),(268472328,8),(268501000,1)], -- row 397
  [(134250562,10),(134250569,8),(134250625,14),(134250632,10),(134254657,26),(134254720,17),(134283329,11),(134283392,6),(136347713,3),(136347720,11),(136351808,28),(136380480,19),(268468289,23),(268468296,12),(268472384,8),(268501056,1)], -- row 398
  [(134251010,10),(134251017,8),(134251073,7),(134251080,5),(134255105,26),(134255168,24),(134283777,11),(134283840,3),(136348161,3),(136348168,11),(136352256,28),(136380928,19),(268468737,23),(268468744,12),(268472832,8),(268501504,1)], -- row 399
  [(134254594,10),(134254601,8),(134254657,7),(134254664,5),(134258689,21),(134258752,17),(134287361,11),(134287424,3),(136351745,3),(136351752,11),(136355840,25),(136384512,19),(268472321,23),(268472328,12),(268476416,16),(268505088,1)], -- row 400
  [(134283266,20),(134283273,16),(134283329,14),(134283336,10),(134287361,21),(134287424,17),(134316033,2),(134316096,9),(136380417,6),(136380424,22),(136384512,25),(136413184,26),(268500993,15),(268501000,24),(268505088,16),(268533760,3)], -- row 401
  [(2101762,19),(2105857,1),(2130434,3),(2134529,27),(2359810,2),(2363905,18),(4198913,27),(4227585,1),(4456961,11),(16781826,21),(16785921,6),(16810498,18),(16814593,7),(17039874,12),(17043969,15),(18878977,19),(18907649,3),(19137025,2),(134222338,22),(134226433,24),(134251010,10),(134255105,28),(134480386,17),(134484481,29),(136319489,14),(136348161,12),(136577537,8),(1075843585,13),(1075872257,20),(1076101633,3),(1090523649,16),(1090552321,27),(1090781697,18),(1207964161,2),(1207992833,15),(1208222209,10)] -- row 402
]
-- END SAVED ROW TABLE

/-- Constant-time bucket selection; indices outside the table give an empty row. -/
def rowEntries (row : ℕ) : List (ℕ × ℕ) := rowTable[row]?.getD []

/-- Executable literal equality with the complete bucket for every selected row. -/
def tableCheck : Bool :=
  (List.range 403).all fun row ↦ rowEntries row == bucket row flatEntries

/-- Small interval used to compare the two kernel evaluation methods. -/
def comparisonPilot : Bool :=
  (List.range 16).all fun row ↦ rowEntries row == bucket row flatEntries

set_option profiler true in
/-- Direct-conversion benchmark on the first sixteen complete sparse rows. -/
theorem comparisonPilot_rfl : comparisonPilot = true := rfl

set_option profiler true in
/-- Kernel-decision benchmark on the identical sixteen rows. -/
theorem comparisonPilot_checked : comparisonPilot = true := by decide +kernel

/-- A bounded interval of literal row comparisons. -/
def intervalCheck (start stop : ℕ) : Bool :=
  (List.range (stop - start)).all fun i ↦
    rowEntries (start + i) == bucket (start + i) flatEntries

private theorem intervalCheck_sound (start stop : ℕ)
    (h : intervalCheck start stop = true) (row : ℕ)
    (hlo : start ≤ row) (hhi : row < stop) :
    rowEntries row = bucket row flatEntries := by
  have hi : row - start < stop - start := by omega
  have h' := List.all_eq_true.mp h (row - start) (List.mem_range.mpr hi)
  have he : start + (row - start) = row := by omega
  rw [he] at h'
  exact eq_of_beq h'

/-! Separate certificates keep kernel reduction memory bounded to one interval. -/
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[0, 32)`. -/
theorem interval00_checked : intervalCheck 0 32 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[32, 64)`. -/
theorem interval01_checked : intervalCheck 32 64 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[64, 96)`. -/
theorem interval02_checked : intervalCheck 64 96 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[96, 128)`. -/
theorem interval03_checked : intervalCheck 96 128 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[128, 160)`. -/
theorem interval04_checked : intervalCheck 128 160 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[160, 192)`. -/
theorem interval05_checked : intervalCheck 160 192 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[192, 224)`. -/
theorem interval06_checked : intervalCheck 192 224 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[224, 256)`. -/
theorem interval07_checked : intervalCheck 224 256 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[256, 288)`. -/
theorem interval08_checked : intervalCheck 256 288 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[288, 320)`. -/
theorem interval09_checked : intervalCheck 288 320 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[320, 352)`. -/
theorem interval10_checked : intervalCheck 320 352 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[352, 384)`. -/
theorem interval11_checked : intervalCheck 352 384 = true := by decide +kernel
set_option profiler true in
/-- Exact sparse rows in the half-open interval `[384, 403)`. -/
theorem interval12_checked : intervalCheck 384 403 = true := by decide +kernel
private theorem rowEntries_eq_bucket_lt (row : ℕ) (hr : row < 403) :
    rowEntries row = bucket row flatEntries := by
  by_cases h0 : row < 32
  · exact intervalCheck_sound 0 32 interval00_checked row (by omega) h0
  by_cases h1 : row < 64
  · exact intervalCheck_sound 32 64 interval01_checked row (by omega) h1
  by_cases h2 : row < 96
  · exact intervalCheck_sound 64 96 interval02_checked row (by omega) h2
  by_cases h3 : row < 128
  · exact intervalCheck_sound 96 128 interval03_checked row (by omega) h3
  by_cases h4 : row < 160
  · exact intervalCheck_sound 128 160 interval04_checked row (by omega) h4
  by_cases h5 : row < 192
  · exact intervalCheck_sound 160 192 interval05_checked row (by omega) h5
  by_cases h6 : row < 224
  · exact intervalCheck_sound 192 224 interval06_checked row (by omega) h6
  by_cases h7 : row < 256
  · exact intervalCheck_sound 224 256 interval07_checked row (by omega) h7
  by_cases h8 : row < 288
  · exact intervalCheck_sound 256 288 interval08_checked row (by omega) h8
  by_cases h9 : row < 320
  · exact intervalCheck_sound 288 320 interval09_checked row (by omega) h9
  by_cases h10 : row < 352
  · exact intervalCheck_sound 320 352 interval10_checked row (by omega) h10
  by_cases h11 : row < 384
  · exact intervalCheck_sound 352 384 interval11_checked row (by omega) h11
  exact intervalCheck_sound 384 403 interval12_checked row (by omega) hr

/-- Complete literal table equality, assembled from the checked intervals. -/
theorem tableCheck_checked : tableCheck = true := by
  apply List.all_eq_true.mpr
  intro row hr
  exact beq_iff_eq.mpr (rowEntries_eq_bucket_lt row (List.mem_range.mp hr))

/-- Every selected row is exactly its duplicate-preserving flat bucket. -/
theorem rowEntries_eq_bucket (row : Fin 403) :
    rowEntries row.val = bucket row.val flatEntries :=
  rowEntries_eq_bucket_lt row.val row.isLt

/-- Lookup may be evaluated using only the selected sparse row. -/
theorem lookup_eq_rowEntries (key : ℕ) (row : Fin 403) :
    labelWeight row.val (FastPilot.rowTree.lookup key) =
      bucketWeight key (rowEntries row.val) := by
  rw [rowEntries_eq_bucket, bucketWeight_bucket]
  exact lookup_eq_flatWeight key row.val

/-- Compare one row with an independently generated, ordered sparse list. -/
def compareRow (row : Fin 403) (expected : List (ℕ × ℕ)) : Bool :=
  rowEntries row.val == expected

/-- A successful comparison certifies literal equality, including multiplicity. -/
theorem compareRow_sound (row : Fin 403) (expected : List (ℕ × ℕ))
    (h : compareRow row expected = true) : rowEntries row.val = expected := by
  exact eq_of_beq h

/-- Exact row comparisons give the desired functional identity at every key. -/
theorem lookup_eq_expected (row : Fin 403) (expected : List (ℕ × ℕ))
    (h : compareRow row expected = true) (key : ℕ) :
    labelWeight row.val (FastPilot.rowTree.lookup key) = bucketWeight key expected := by
  rw [lookup_eq_rowEntries, compareRow_sound row expected h]

/-- Compare sparse lists by their sums on the union of their key supports.
This accepts arbitrary order, repeated keys, and unreduced natural weights. -/
def compareSums (xs ys : List (ℕ × ℕ)) : Bool :=
  (xs ++ ys).all fun e ↦ bucketWeight e.1 xs == bucketWeight e.1 ys

private theorem bucketWeight_zero_of_absent (key : ℕ) (xs : List (ℕ × ℕ))
    (h : ∀ e ∈ xs, key ≠ e.1) : bucketWeight key xs = 0 := by
  unfold bucketWeight
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  simp [h e he]

/-- Checking the finite union of supports proves equality at every natural key. -/
theorem compareSums_sound (xs ys : List (ℕ × ℕ))
    (h : compareSums xs ys = true) (key : ℕ) :
    bucketWeight key xs = bucketWeight key ys := by
  by_cases hk : ∃ e ∈ xs ++ ys, key = e.1
  · obtain ⟨e, he, rfl⟩ := hk
    exact eq_of_beq (List.all_eq_true.mp h e he)
  · have hx : ∀ e ∈ xs, key ≠ e.1 := by
      intro e he heq
      exact hk ⟨e, List.mem_append_left ys he, heq⟩
    have hy : ∀ e ∈ ys, key ≠ e.1 := by
      intro e he heq
      exact hk ⟨e, List.mem_append_right xs he, heq⟩
    rw [bucketWeight_zero_of_absent key xs hx, bucketWeight_zero_of_absent key ys hy]

/-- Executable comparison with an independent sparse row, allowing cancellation. -/
def compareRowSums (row : Fin 403) (expected : List (ℕ × ℕ)) : Bool :=
  compareSums (rowEntries row.val) expected

/-- Sum comparisons link an independent row to lookup at every key. -/
theorem lookup_eq_expected_sums (row : Fin 403) (expected : List (ℕ × ℕ))
    (h : compareRowSums row expected = true) (key : ℕ) :
    labelWeight row.val (FastPilot.rowTree.lookup key) = bucketWeight key expected := by
  rw [lookup_eq_rowEntries]
  exact compareSums_sound (rowEntries row.val) expected h key

/-- A singleton comparison identifies the row with one coefficient functional. -/
theorem lookup_eq_singleton (row : Fin 403) (pivot weight : ℕ)
    (h : compareRowSums row [(pivot, weight)] = true) (key : ℕ) :
    labelWeight row.val (FastPilot.rowTree.lookup key) =
      if key = pivot then (weight : Residue) else 0 := by
  simpa [bucketWeight] using lookup_eq_expected_sums row [(pivot, weight)] h key

/-- Small executable check exercising duplicate terms, reordered keys and reduction. -/
theorem compareSums_pilot :
    compareSums [(9,2),(3,31),(9,30),(7,4)] [(7,35),(9,1)] = true := by decide +kernel

/-- The saved tree has 697 distinct-key nodes. -/
theorem saved_key_count : FastPilot.rowTree.entries.length = 697 := by decide +kernel

/-- Flattening retains all 978 saved labels. -/
theorem saved_label_count : flatEntries.length = 978 := by decide +kernel

/-- All saved labels have selected rows; no row outside `Fin 403` is hidden. -/
theorem saved_row_bounds : flatEntries.all (fun e ↦ e.2.1 < 403) = true :=
  by decide +kernel

/-- The indexed table contains exactly the 403 selected rows. -/
theorem saved_table_size : rowTable.size = 403 := by decide +kernel

end IntegrableSystems.Variational.VBKP.ConjH.JRowTree
