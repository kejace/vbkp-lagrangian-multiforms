module

public import IntegrableSystems.Variational.VBKP.ConjH.JFactorialWeights

/-!
# Canonical sparse normalization of the 37 ordinary-apolar rows

The input is the committed duplicate-inclusive integer-direction expansion in
`JFactorialWeights.weights`. Keys are unchanged base-eight exponent encodings
in increasing mask order `0,1,2,3,4,5,6,8,9,10,12`. Insertion adds all repeated
weights modulo 31 and removes zero totals. The output is strictly increasing
in keys, with natural representatives in `1,...,30`.

The row-zero pilot took about 0.34 seconds with `rfl` and 0.37 seconds with
`decide +kernel` in the initial local comparison; both are comfortably small.
Each of the 37 literal rows is checked separately against executable
normalization, by pure kernel reduction. The literal table has 612 entries.
The generic insertion proof preserves `HitPolynomial.rowSum` at every natural
key, including keys absent from both lists. In particular the literal data
inherits the committed ordinary-apolar interpretation; no table hypothesis is
used. This module does not compare against any saved row tree or assert a
selected-matrix rank, a chart identity, or formal closure exactness.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JWeightNormalize

open HitPolynomial (Residue rowSum)

/-- Insert a reduced nonzero weight, aggregating a matching key modulo 31.
The semantic preservation lemma also applies to arbitrary natural weights. -/
def insert (key coefficient : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(key, coefficient)]
  | t :: ts =>
    if key < t.1 then (key, coefficient) :: t :: ts
    else if key = t.1 then
      if (coefficient + t.2) % 31 = 0 then ts
      else (key, (coefficient + t.2) % 31) :: ts
    else t :: insert key coefficient ts

/-- Reduce one input coefficient, skipping its contribution if it is zero. -/
def addWeight (t : ℕ × ℕ) (ts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if t.2 % 31 = 0 then ts else insert t.1 (t.2 % 31) ts

/-- Executable sparse normalization, retaining every input occurrence. -/
def normalize : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | t :: ts => addWeight t (normalize ts)

/-- The canonical sparse representation uses strictly increasing keys and
nonzero natural representatives below 31. -/
def IsCanonical (ts : List (ℕ × ℕ)) : Prop :=
  ts.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ ts, 0 < t.2 ∧ t.2 < 31

private theorem rowSum_cons (q : ℕ) (t : ℕ × ℕ) (ts : List (ℕ × ℕ)) :
    rowSum q (t :: ts) = (if t.1 = q then (t.2 : Residue) else 0) + rowSum q ts := rfl

private theorem cast_mod (n : ℕ) : ((n % 31 : ℕ) : Residue) = (n : Residue) := by
  exact ZMod.natCast_mod n 31

/-- Insertion preserves the sum of every occurrence of a queried key, even
when aggregation cancels the inserted key entirely. No ordering is assumed. -/
theorem rowSum_insert (q key coefficient : ℕ) (ts : List (ℕ × ℕ)) :
    rowSum q (insert key coefficient ts) =
      (if key = q then (coefficient : Residue) else 0) + rowSum q ts := by
  induction ts with
  | nil => simp [insert, rowSum_cons]
  | cons t ts ih =>
    rw [insert]
    by_cases hlt : key < t.1
    · rw [ite_eq_left hlt, rowSum_cons]
    · rw [ite_eq_right hlt]
      by_cases heq : key = t.1
      · rw [ite_eq_left heq]
        by_cases hzero : (coefficient + t.2) % 31 = 0
        · rw [ite_eq_left hzero]
          subst key
          have hz : ((coefficient + t.2 : ℕ) : Residue) = 0 := by
            rw [← cast_mod, hzero]
            rfl
          simp only [Nat.cast_add] at hz
          by_cases hq : t.1 = q
          · simp [rowSum_cons, hq, ← add_assoc, hz]
          · simp [rowSum_cons, hq]
        · rw [ite_eq_right hzero]
          subst key
          simp only [rowSum_cons, cast_mod, Nat.cast_add]
          by_cases hq : t.1 = q <;> simp [hq, add_assoc]
      · rw [ite_eq_right heq, rowSum_cons, ih, rowSum_cons]
        ac_rfl

/-- Reducing a coefficient and omitting zero residues preserves its row sum. -/
theorem rowSum_addWeight (q : ℕ) (t : ℕ × ℕ) (ts : List (ℕ × ℕ)) :
    rowSum q (addWeight t ts) = rowSum q (t :: ts) := by
  unfold addWeight
  split_ifs with hz
  · have hc : (t.2 : Residue) = 0 := by rw [← cast_mod, hz]; rfl
    simp [rowSum_cons, hc]
  · rw [rowSum_insert, cast_mod, rowSum_cons]

/-- Normalization preserves the modular row sum at every natural key. -/
theorem rowSum_normalize (q : ℕ) (ts : List (ℕ × ℕ)) :
    rowSum q (normalize ts) = rowSum q ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [normalize, rowSum_addWeight, rowSum_cons, rowSum_cons, ih]

private theorem insert_lower (a key coefficient : ℕ) (ts : List (ℕ × ℕ))
    (hk : a < key) (ht : ∀ t ∈ ts, a < t.1) :
    ∀ t ∈ insert key coefficient ts, a < t.1 := by
  induction ts with
  | nil => simpa [insert] using hk
  | cons t ts ih =>
    have hhead := ht t (by simp)
    have htail : ∀ u ∈ ts, a < u.1 := fun u hu => ht u (by simp [hu])
    simp only [insert]
    split_ifs with hlt heq hzero
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hk, hhead, htail⟩
    · exact htail
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hk, htail⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hhead, ih htail⟩

/-- Strictly increasing keys remain strictly increasing after insertion. -/
theorem insert_pairwise (key coefficient : ℕ) (ts : List (ℕ × ℕ))
    (ht : ts.Pairwise (fun a b => a.1 < b.1)) :
    (insert key coefficient ts).Pairwise (fun a b => a.1 < b.1) := by
  induction ts with
  | nil => simp [insert]
  | cons t ts ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp ht
    rw [insert]
    split_ifs with hlt heq hzero
    · apply List.pairwise_cons.mpr
      refine ⟨?_, List.pairwise_cons.mpr ⟨hhead, htail⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hlt
      · exact lt_trans hlt (hhead u hu)
    · exact htail
    · apply List.pairwise_cons.mpr
      exact ⟨fun u hu => heq ▸ hhead u hu, htail⟩
    · apply List.pairwise_cons.mpr
      exact ⟨insert_lower t.1 key coefficient ts (by omega) hhead, ih htail⟩

/-- Inserting a nonzero representative preserves the coefficient range. -/
theorem insert_reduced (key coefficient : ℕ) (ts : List (ℕ × ℕ))
    (hc : 0 < coefficient ∧ coefficient < 31)
    (ht : ∀ t ∈ ts, 0 < t.2 ∧ t.2 < 31) :
    ∀ t ∈ insert key coefficient ts, 0 < t.2 ∧ t.2 < 31 := by
  induction ts with
  | nil => simpa [insert] using hc
  | cons t ts ih =>
    have hhead := ht t (by simp)
    have htail : ∀ u ∈ ts, 0 < u.2 ∧ u.2 < 31 := fun u hu => ht u (by simp [hu])
    have hm : (coefficient + t.2) % 31 < 31 := Nat.mod_lt _ (by decide)
    simp only [insert]
    split_ifs with hlt heq hzero
    · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hc (And.intro hhead htail)
    · exact htail
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨by omega, hm⟩, htail⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hhead, ih htail⟩

/-- Reducing and inserting one occurrence preserves canonical form. -/
theorem addWeight_canonical (t : ℕ × ℕ) (ts : List (ℕ × ℕ))
    (ht : IsCanonical ts) : IsCanonical (addWeight t ts) := by
  unfold addWeight
  split_ifs with hz
  · exact ht
  · exact ⟨insert_pairwise _ _ _ ht.1,
      insert_reduced _ _ _ ⟨by omega, Nat.mod_lt _ (by decide)⟩ ht.2⟩

/-- Every input list normalizes to sorted, duplicate-free, nonzero residues. -/
theorem normalize_canonical (ts : List (ℕ × ℕ)) : IsCanonical (normalize ts) := by
  induction ts with
  | nil => simp [normalize, IsCanonical]
  | cons t ts ih => exact addWeight_canonical t _ ih

-- BEGIN CANONICAL WEIGHTS
/-- Literal canonical sparse rows, in saved test order. -/
def canonical : Fin 37 → List (ℕ × ℕ) :=
  ![
    [(1073742339, 29), (1073742346, 27), (1073742402, 18), (1073742850, 10), (1073746434, 19), (1073746441, 26), (1073746497, 7), (1073746945, 28), (1075839490, 17), (1075839497, 20), (1075839553, 3), (1075840001, 12), (2147484162, 27), (2147484169, 19), (2147484225, 23), (2147484673, 30)], -- row 0
    [(1073742346, 20), (1073742353, 27), (1073742409, 9), (1073742857, 5), (1073746441, 25), (1073746448, 21), (1073746504, 7), (1073746952, 28), (1075839497, 24), (1075839504, 9), (1075839560, 3), (1075840008, 12), (2147484169, 29), (2147484176, 7), (2147484232, 23), (2147484680, 30)], -- row 1
    [(1073742402, 20), (1073742409, 29), (1073742465, 18), (1073742913, 5), (1073746497, 25), (1073746504, 26), (1073746560, 14), (1073747008, 28), (1075839553, 24), (1075839560, 20), (1075839616, 6), (1075840064, 12), (2147484225, 29), (2147484232, 19), (2147484288, 15), (2147484736, 30)], -- row 2
    [(1073742850, 9), (1073742857, 27), (1073742913, 18), (1073743361, 15), (1073746945, 19), (1073746952, 21), (1073747008, 14), (1073747456, 22), (1075840001, 17), (1075840008, 9), (1075840064, 6), (1075840512, 5), (2147484673, 27), (2147484680, 7), (2147484736, 15), (2147485184, 28)], -- row 3
    [(1073746434, 20), (1073746441, 29), (1073746497, 9), (1073746945, 5), (1073750529, 19), (1073750536, 21), (1073750592, 14), (1073751040, 25), (1075843585, 24), (1075843592, 20), (1075843648, 3), (1075844096, 12), (2147488257, 29), (2147488264, 19), (2147488320, 23), (2147488768, 30)], -- row 4
    [(1073775106, 20), (1073775113, 29), (1073775169, 9), (1073775617, 5), (1073779201, 25), (1073779208, 26), (1073779264, 7), (1073779712, 28), (1075872257, 24), (1075872264, 20), (1075872320, 3), (1075872768, 12), (2147516929, 29), (2147516936, 19), (2147516992, 23), (2147517440, 30)], -- row 5
    [(1074004482, 20), (1074004489, 29), (1074004545, 9), (1074004993, 5), (1074008577, 25), (1074008584, 26), (1074008640, 7), (1074009088, 28), (1076101633, 24), (1076101640, 20), (1076101696, 3), (1076102144, 12), (2147746305, 29), (2147746312, 19), (2147746368, 23), (2147746816, 30)], -- row 6
    [(1075839490, 20), (1075839497, 29), (1075839553, 9), (1075840001, 5), (1075843585, 25), (1075843592, 26), (1075843648, 7), (1075844096, 28), (1077936641, 17), (1077936648, 9), (1077936704, 6), (1077937152, 24), (2149581313, 29), (2149581320, 19), (2149581376, 23), (2149581824, 30)], -- row 7
    [(1090519554, 20), (1090519561, 29), (1090519617, 9), (1090520065, 5), (1090523649, 25), (1090523656, 26), (1090523712, 7), (1090524160, 28), (1092616705, 24), (1092616712, 20), (1092616768, 3), (1092617216, 12), (2164261377, 29), (2164261384, 19), (2164261440, 23), (2164261888, 30)], -- row 8
    [(1207960066, 20), (1207960073, 29), (1207960129, 9), (1207960577, 5), (1207964161, 25), (1207964168, 26), (1207964224, 7), (1207964672, 28), (1210057217, 24), (1210057224, 20), (1210057280, 3), (1210057728, 12), (2281701889, 29), (2281701896, 19), (2281701952, 23), (2281702400, 30)], -- row 9
    [(1073742339, 30), (1073742346, 16), (1073742402, 14), (1073742409, 5), (1073746434, 21), (1073746497, 24), (1073775106, 11), (1073775169, 17), (1075839490, 6), (1075839497, 11), (1075843585, 28), (1075872257, 25), (1207960066, 23), (1207960073, 6), (1207964161, 4), (1207992833, 8)], -- row 10
    [(1073742346, 10), (1073742353, 16), (1073742409, 7), (1073742416, 10), (1073746441, 26), (1073746504, 24), (1073775113, 21), (1073775176, 17), (1075839497, 3), (1075839504, 22), (1075843592, 28), (1075872264, 25), (1207960073, 27), (1207960080, 12), (1207964168, 4), (1207992840, 8)], -- row 11
    [(1073742402, 10), (1073742409, 8), (1073742465, 14), (1073742472, 10), (1073746497, 26), (1073746560, 17), (1073775169, 21), (1073775232, 3), (1075839553, 3), (1075839560, 11), (1075843648, 28), (1075872320, 25), (1207960129, 27), (1207960136, 6), (1207964224, 4), (1207992896, 8)], -- row 12
    [(1073742850, 20), (1073742857, 16), (1073742913, 14), (1073742920, 10), (1073746945, 21), (1073747008, 17), (1073775617, 11), (1073775680, 3), (1075840001, 6), (1075840008, 22), (1075844096, 25), (1075872768, 19), (1207960577, 23), (1207960584, 12), (1207964672, 8), (1207993344, 16)], -- row 13
    [(1073746434, 10), (1073746441, 8), (1073746497, 7), (1073746504, 5), (1073750529, 21), (1073750592, 17), (1073779201, 21), (1073779264, 17), (1075843585, 3), (1075843592, 11), (1075847680, 25), (1075876352, 25), (1207964161, 27), (1207964168, 6), (1207968256, 8), (1207996928, 8)], -- row 14
    [(1073775106, 10), (1073775113, 8), (1073775169, 7), (1073775176, 5), (1073779201, 26), (1073779264, 24), (1073807873, 11), (1073807936, 3), (1075872257, 3), (1075872264, 11), (1075876352, 28), (1075905024, 19), (1207992833, 27), (1207992840, 6), (1207996928, 4), (1208025600, 16)], -- row 15
    [(1074004482, 10), (1074004489, 8), (1074004545, 7), (1074004552, 5), (1074008577, 26), (1074008640, 24), (1074037249, 21), (1074037312, 17), (1076101633, 3), (1076101640, 11), (1076105728, 28), (1076134400, 25), (1208222209, 27), (1208222216, 6), (1208226304, 4), (1208254976, 8)], -- row 16
    [(1075839490, 10), (1075839497, 8), (1075839553, 7), (1075839560, 5), (1075843585, 26), (1075843648, 24), (1075872257, 21), (1075872320, 17), (1077936641, 6), (1077936648, 22), (1077940736, 25), (1077969408, 19), (1210057217, 27), (1210057224, 6), (1210061312, 4), (1210089984, 8)], -- row 17
    [(1090519554, 10), (1090519561, 8), (1090519617, 7), (1090519624, 5), (1090523649, 26), (1090523712, 24), (1090552321, 21), (1090552384, 17), (1092616705, 3), (1092616712, 11), (1092620800, 28), (1092649472, 25), (1224737281, 27), (1224737288, 6), (1224741376, 4), (1224770048, 8)], -- row 18
    [(1207960066, 10), (1207960073, 8), (1207960129, 7), (1207960136, 5), (1207964161, 26), (1207964224, 24), (1207992833, 21), (1207992896, 17), (1210057217, 3), (1210057224, 11), (1210061312, 28), (1210089984, 25), (1342177793, 23), (1342177800, 12), (1342181888, 8), (1342210560, 16)], -- row 19
    [(134250499, 29), (134250506, 27), (134250562, 18), (134251010, 5), (134254594, 19), (134254601, 26), (134254657, 7), (134255105, 14), (136347650, 17), (136347657, 20), (136347713, 3), (136348161, 6), (1207992322, 29), (1207992329, 25), (1207992385, 27), (1207992833, 23)], -- row 20
    [(134250506, 20), (134250513, 27), (134250569, 9), (134251017, 18), (134254601, 25), (134254608, 21), (134254664, 7), (134255112, 14), (136347657, 24), (136347664, 9), (136347720, 3), (136348168, 6), (1207992329, 30), (1207992336, 19), (1207992392, 27), (1207992840, 23)], -- row 21
    [(134250562, 20), (134250569, 29), (134250625, 18), (134251073, 18), (134254657, 25), (134254664, 26), (134254720, 14), (134255168, 14), (136347713, 24), (136347720, 20), (136347776, 6), (136348224, 6), (1207992385, 30), (1207992392, 25), (1207992448, 23), (1207992896, 23)], -- row 22
    [(134251010, 20), (134251017, 29), (134251073, 9), (134251521, 5), (134255105, 25), (134255112, 26), (134255168, 7), (134255616, 28), (136348161, 24), (136348168, 20), (136348224, 3), (136348672, 12), (1207992833, 30), (1207992840, 25), (1207992896, 27), (1207993344, 15)], -- row 23
    [(134254594, 20), (134254601, 29), (134254657, 9), (134255105, 18), (134258689, 19), (134258696, 21), (134258752, 14), (134259200, 28), (136351745, 24), (136351752, 20), (136351808, 3), (136352256, 6), (1207996417, 30), (1207996424, 25), (1207996480, 27), (1207996928, 23)], -- row 24
    [(134283266, 9), (134283273, 27), (134283329, 18), (134283777, 5), (134287361, 19), (134287368, 21), (134287424, 14), (134287872, 28), (136380417, 17), (136380424, 9), (136380480, 6), (136380928, 12), (1208025089, 29), (1208025096, 19), (1208025152, 23), (1208025600, 15)], -- row 25
    [(134512642, 20), (134512649, 29), (134512705, 9), (134513153, 18), (134516737, 25), (134516744, 26), (134516800, 7), (134517248, 14), (136609793, 24), (136609800, 20), (136609856, 3), (136610304, 6), (1208254465, 30), (1208254472, 25), (1208254528, 27), (1208254976, 23)], -- row 26
    [(136347650, 20), (136347657, 29), (136347713, 9), (136348161, 18), (136351745, 25), (136351752, 26), (136351808, 7), (136352256, 14), (138444801, 17), (138444808, 9), (138444864, 6), (138445312, 12), (1210089473, 30), (1210089480, 25), (1210089536, 27), (1210089984, 23)], -- row 27
    [(151027714, 20), (151027721, 29), (151027777, 9), (151028225, 18), (151031809, 25), (151031816, 26), (151031872, 7), (151032320, 14), (153124865, 24), (153124872, 20), (153124928, 3), (153125376, 6), (1224769537, 30), (1224769544, 25), (1224769600, 27), (1224770048, 23)], -- row 28
    [(268468226, 9), (268468233, 27), (268468289, 18), (268468737, 5), (268472321, 19), (268472328, 21), (268472384, 14), (268472832, 28), (270565377, 17), (270565384, 9), (270565440, 6), (270565888, 12), (1342210049, 29), (1342210056, 19), (1342210112, 23), (1342210560, 15)], -- row 29
    [(134250499, 30), (134250506, 16), (134250562, 14), (134250569, 5), (134254594, 21), (134254657, 24), (134283266, 22), (134283329, 3), (136347650, 6), (136347657, 11), (136351745, 28), (136380417, 19), (268468226, 15), (268468233, 12), (268472321, 8), (268500993, 1)], -- row 30
    [(134250506, 10), (134250513, 16), (134250569, 7), (134250576, 10), (134254601, 26), (134254664, 24), (134283273, 11), (134283336, 3), (136347657, 3), (136347664, 22), (136351752, 28), (136380424, 19), (268468233, 23), (268468240, 24), (268472328, 8), (268501000, 1)], -- row 31
    [(134250562, 10), (134250569, 8), (134250625, 14), (134250632, 10), (134254657, 26), (134254720, 17), (134283329, 11), (134283392, 6), (136347713, 3), (136347720, 11), (136351808, 28), (136380480, 19), (268468289, 23), (268468296, 12), (268472384, 8), (268501056, 1)], -- row 32
    [(134251010, 10), (134251017, 8), (134251073, 7), (134251080, 5), (134255105, 26), (134255168, 24), (134283777, 11), (134283840, 3), (136348161, 3), (136348168, 11), (136352256, 28), (136380928, 19), (268468737, 23), (268468744, 12), (268472832, 8), (268501504, 1)], -- row 33
    [(134254594, 10), (134254601, 8), (134254657, 7), (134254664, 5), (134258689, 21), (134258752, 17), (134287361, 11), (134287424, 3), (136351745, 3), (136351752, 11), (136355840, 25), (136384512, 19), (268472321, 23), (268472328, 12), (268476416, 16), (268505088, 1)], -- row 34
    [(134283266, 20), (134283273, 16), (134283329, 14), (134283336, 10), (134287361, 21), (134287424, 17), (134316033, 2), (134316096, 9), (136380417, 6), (136380424, 22), (136384512, 25), (136413184, 26), (268500993, 15), (268501000, 24), (268505088, 16), (268533760, 3)], -- row 35
    [(2101762, 19), (2105857, 1), (2130434, 3), (2134529, 27), (2359810, 2), (2363905, 18), (4198913, 27), (4227585, 1), (4456961, 11), (16781826, 21), (16785921, 6), (16810498, 18), (16814593, 7), (17039874, 12), (17043969, 15), (18878977, 19), (18907649, 3), (19137025, 2), (134222338, 22), (134226433, 24), (134251010, 10), (134255105, 28), (134480386, 17), (134484481, 29), (136319489, 14), (136348161, 12), (136577537, 8), (1075843585, 13), (1075872257, 20), (1076101633, 3), (1090523649, 16), (1090552321, 27), (1090781697, 18), (1207964161, 2), (1207992833, 15), (1208222209, 10)] -- row 36
  ]
-- END CANONICAL WEIGHTS


set_option maxRecDepth 4096 in
/-- A pilot equality by direct kernel reduction, for timing comparison. -/
theorem normalize_row00_rfl : normalize (JFactorialWeights.weights 0) = canonical 0 := rfl

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 0; no table-correctness hypothesis. -/
theorem normalize_row00 : normalize (JFactorialWeights.weights 0) = canonical 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 1; no table-correctness hypothesis. -/
theorem normalize_row01 : normalize (JFactorialWeights.weights 1) = canonical 1 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 2; no table-correctness hypothesis. -/
theorem normalize_row02 : normalize (JFactorialWeights.weights 2) = canonical 2 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 3; no table-correctness hypothesis. -/
theorem normalize_row03 : normalize (JFactorialWeights.weights 3) = canonical 3 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 4; no table-correctness hypothesis. -/
theorem normalize_row04 : normalize (JFactorialWeights.weights 4) = canonical 4 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 5; no table-correctness hypothesis. -/
theorem normalize_row05 : normalize (JFactorialWeights.weights 5) = canonical 5 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 6; no table-correctness hypothesis. -/
theorem normalize_row06 : normalize (JFactorialWeights.weights 6) = canonical 6 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 7; no table-correctness hypothesis. -/
theorem normalize_row07 : normalize (JFactorialWeights.weights 7) = canonical 7 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 8; no table-correctness hypothesis. -/
theorem normalize_row08 : normalize (JFactorialWeights.weights 8) = canonical 8 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 9; no table-correctness hypothesis. -/
theorem normalize_row09 : normalize (JFactorialWeights.weights 9) = canonical 9 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 10; no table-correctness hypothesis. -/
theorem normalize_row10 : normalize (JFactorialWeights.weights 10) = canonical 10 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 11; no table-correctness hypothesis. -/
theorem normalize_row11 : normalize (JFactorialWeights.weights 11) = canonical 11 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 12; no table-correctness hypothesis. -/
theorem normalize_row12 : normalize (JFactorialWeights.weights 12) = canonical 12 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 13; no table-correctness hypothesis. -/
theorem normalize_row13 : normalize (JFactorialWeights.weights 13) = canonical 13 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 14; no table-correctness hypothesis. -/
theorem normalize_row14 : normalize (JFactorialWeights.weights 14) = canonical 14 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 15; no table-correctness hypothesis. -/
theorem normalize_row15 : normalize (JFactorialWeights.weights 15) = canonical 15 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 16; no table-correctness hypothesis. -/
theorem normalize_row16 : normalize (JFactorialWeights.weights 16) = canonical 16 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 17; no table-correctness hypothesis. -/
theorem normalize_row17 : normalize (JFactorialWeights.weights 17) = canonical 17 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 18; no table-correctness hypothesis. -/
theorem normalize_row18 : normalize (JFactorialWeights.weights 18) = canonical 18 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 19; no table-correctness hypothesis. -/
theorem normalize_row19 : normalize (JFactorialWeights.weights 19) = canonical 19 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 20; no table-correctness hypothesis. -/
theorem normalize_row20 : normalize (JFactorialWeights.weights 20) = canonical 20 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 21; no table-correctness hypothesis. -/
theorem normalize_row21 : normalize (JFactorialWeights.weights 21) = canonical 21 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 22; no table-correctness hypothesis. -/
theorem normalize_row22 : normalize (JFactorialWeights.weights 22) = canonical 22 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 23; no table-correctness hypothesis. -/
theorem normalize_row23 : normalize (JFactorialWeights.weights 23) = canonical 23 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 24; no table-correctness hypothesis. -/
theorem normalize_row24 : normalize (JFactorialWeights.weights 24) = canonical 24 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 25; no table-correctness hypothesis. -/
theorem normalize_row25 : normalize (JFactorialWeights.weights 25) = canonical 25 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 26; no table-correctness hypothesis. -/
theorem normalize_row26 : normalize (JFactorialWeights.weights 26) = canonical 26 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 27; no table-correctness hypothesis. -/
theorem normalize_row27 : normalize (JFactorialWeights.weights 27) = canonical 27 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 28; no table-correctness hypothesis. -/
theorem normalize_row28 : normalize (JFactorialWeights.weights 28) = canonical 28 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 29; no table-correctness hypothesis. -/
theorem normalize_row29 : normalize (JFactorialWeights.weights 29) = canonical 29 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 30; no table-correctness hypothesis. -/
theorem normalize_row30 : normalize (JFactorialWeights.weights 30) = canonical 30 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 31; no table-correctness hypothesis. -/
theorem normalize_row31 : normalize (JFactorialWeights.weights 31) = canonical 31 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 32; no table-correctness hypothesis. -/
theorem normalize_row32 : normalize (JFactorialWeights.weights 32) = canonical 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 33; no table-correctness hypothesis. -/
theorem normalize_row33 : normalize (JFactorialWeights.weights 33) = canonical 33 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 34; no table-correctness hypothesis. -/
theorem normalize_row34 : normalize (JFactorialWeights.weights 34) = canonical 34 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 35; no table-correctness hypothesis. -/
theorem normalize_row35 : normalize (JFactorialWeights.weights 35) = canonical 35 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Kernel check of saved row 36; no table-correctness hypothesis. -/
theorem normalize_row36 : normalize (JFactorialWeights.weights 36) = canonical 36 := by
  decide +kernel

/-- Every literal row is exactly the executable normalization of its complete
duplicate-inclusive committed expansion. -/
theorem normalize_weights (r : Fin 37) :
    normalize (JFactorialWeights.weights r) = canonical r := by
  fin_cases r
  · exact normalize_row00
  · exact normalize_row01
  · exact normalize_row02
  · exact normalize_row03
  · exact normalize_row04
  · exact normalize_row05
  · exact normalize_row06
  · exact normalize_row07
  · exact normalize_row08
  · exact normalize_row09
  · exact normalize_row10
  · exact normalize_row11
  · exact normalize_row12
  · exact normalize_row13
  · exact normalize_row14
  · exact normalize_row15
  · exact normalize_row16
  · exact normalize_row17
  · exact normalize_row18
  · exact normalize_row19
  · exact normalize_row20
  · exact normalize_row21
  · exact normalize_row22
  · exact normalize_row23
  · exact normalize_row24
  · exact normalize_row25
  · exact normalize_row26
  · exact normalize_row27
  · exact normalize_row28
  · exact normalize_row29
  · exact normalize_row30
  · exact normalize_row31
  · exact normalize_row32
  · exact normalize_row33
  · exact normalize_row34
  · exact normalize_row35
  · exact normalize_row36

/-- Literal canonical rows preserve the sum at every key, including absent keys. -/
theorem rowSum_canonical (r : Fin 37) (q : ℕ) :
    rowSum q (canonical r) = rowSum q (JFactorialWeights.weights r) := by
  rw [← normalize_weights, rowSum_normalize]

/-- The certified literal rows have increasing keys and coefficients in `1,...,30`. -/
theorem canonical_isCanonical (r : Fin 37) : IsCanonical (canonical r) := by
  rw [← normalize_weights]
  exact normalize_canonical _

/-- Strict key order of each certified row. -/
theorem canonical_pairwise (r : Fin 37) :
    (canonical r).Pairwise (fun a b => a.1 < b.1) :=
  (canonical_isCanonical r).1

/-- Every retained coefficient is a nonzero reduced natural representative. -/
theorem canonical_reduced (r : Fin 37) (t : ℕ × ℕ) (ht : t ∈ canonical r) :
    0 < t.2 ∧ t.2 < 31 := (canonical_isCanonical r).2 t ht

/-- The literal rows contain 612 nonzero weights in total. -/
theorem canonical_total_length :
    ((List.finRange 37).map fun r => (canonical r).length).sum = 612 := by
  decide +kernel

end IntegrableSystems.Variational.VBKP.ConjH.JWeightNormalize
