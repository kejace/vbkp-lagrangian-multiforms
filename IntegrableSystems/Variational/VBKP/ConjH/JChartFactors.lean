module

public import IntegrableSystems.Variational.VBKP.ConjH.JFactorEncoding
public import IntegrableSystems.Variational.VBKP.ConjH.ChartEntries
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Selected J factors are actual sheared chart jets

Star coordinates have increasing decimal masks `0,1,2,3,4,5,6,8,9,10,12`.
Face `f=2*l+s` fixes bit `l` to `s`, and local slots increase from 0 to 7.
The selected inputs omit local slot 7. The shear removes only linear terms
in free vertices of the selected face, and only from dependent coordinates.
Quadratic and cubic chart entries are retained without change.

The finite guards concern provenance, not polynomial equalities. The latter
are proved over the integers using the actual `ChartEntries` polynomials.
Repeated free factors may have a canonical origin in another face; the guard
checks the global mask and permits this precisely for free coordinates.
The formal-series statements use actual homogeneous chart components. They
make no claim about the low-degree columns of the full semantic J map (R3).
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JChartFactors

open MvPolynomial

noncomputable section

/-- Total extension of a face number; valid metadata never wraps. -/
def face (f : ℕ) : Fin 8 := ⟨f % 8, Nat.mod_lt _ (by decide)⟩

/-- Total extension of a decimal vertex mask; valid metadata never wraps. -/
def vertex (v : ℕ) : Fin 16 := ⟨v % 16, Nat.mod_lt _ (by decide)⟩

/-- A free vertex is one of the eleven independent star coordinates. -/
def isFree (v : Fin 16) : Bool := JDescriptors.starMasks.contains v.val

/-- The linear terms removed from a dependent vertex on a given face.
Ordinary partial derivatives extract the coefficients of the linear entry. -/
def freeCorrection (f : Fin 8) (v : Fin 16) : ChartEntries.IntPoly :=
  ∑ i : Fin 11, if (JDescriptors.faceMasks f.val).contains (MaskCharts.starMask i).val
    then pderiv i (ChartEntries.linear v) * X i else 0

/-- Linear coordinate shear, acting only on dependent vertices. -/
def shearedLinear (f : Fin 8) (v : Fin 16) : ChartEntries.IntPoly :=
  if isFree v then ChartEntries.linear v
  else ChartEntries.linear v - freeCorrection f v

/-- The integer third-order chart polynomial used in a selected factor. -/
def shearedJet (f : Fin 8) (v : Fin 16) : ChartEntries.IntPoly :=
  shearedLinear f v + ChartEntries.quadratic v + ChartEntries.cubic v

/-- The saved star-mask list uses exactly the actual chart coordinate order. -/
theorem starMasks_eq :
    JDescriptors.starMasks = (List.finRange 11).map (fun i ↦ (MaskCharts.starMask i).val) := by
  decide

/-- The saved face list uses the actual increasing local-mask order. -/
theorem faceMasks_eq (f : Fin 8) :
    JDescriptors.faceMasks f.val =
      (List.finRange 8).map (fun i ↦ (MaskCharts.faceMask f i).val) := by
  fin_cases f <;> decide

/-- Free-coordinate detection is the mathematical range of the star map. -/
theorem isFree_iff (v : Fin 16) : isFree v = true ↔ ∃ i, MaskCharts.starMask i = v := by
  rw [isFree, List.contains_iff_mem, starMasks_eq]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, congrArg Fin.val hi⟩

/-- A factor at a free vertex does not depend on the selected face. -/
theorem shearedJet_free (f g : Fin 8) (v : Fin 16) (hv : isFree v = true) :
    shearedJet f v = shearedJet g v := by
  simp [shearedJet, shearedLinear, hv]

/-- At free vertices the complete factor is just the corresponding variable. -/
theorem shearedJet_star (f : Fin 8) (i : Fin 11) :
    shearedJet f (MaskCharts.starMask i) = X i := by
  have hi : isFree (MaskCharts.starMask i) = true := isFree_iff _ |>.mpr ⟨i, rfl⟩
  simp [shearedJet, shearedLinear, hi, ChartEntries.linear_free,
    ChartEntries.quadratic_free, ChartEntries.cubic_free]

/-- Every factor's canonical origin has valid face and vertex bounds. -/
theorem origin_bounds : (List.range 22).all (fun k ↦
    (JDescriptors.factorOrigin k).1 < 8 && (JDescriptors.factorOrigin k).2 < 16) = true := by
  decide

/-- Ordinary differentiation of a chart linear entry extracts its linear coefficient. -/
theorem pderiv_linear (i : Fin 11) (v : Fin 16) :
    pderiv i (ChartEntries.linear v) =
      C ((ChartEntries.linear v).coeff (Finsupp.single i 1)) := by
  ext e
  rw [coeff_pderiv]
  by_cases he : e = 0
  · subst e
    simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one, coeff_C, ite_true]
  · have hd : 0 < e.degree := Nat.pos_of_ne_zero (by
      intro h
      exact he ((Finsupp.degree_eq_zero_iff e).mp h))
    have hn : (e + Finsupp.single i 1).degree ≠ 1 := by
      simp only [map_add, Finsupp.degree_single]
      omega
    rw [(ChartEntries.linear_homogeneous v).coeff_eq_zero hn]
    rw [coeff_C, ite_eq_right (Ne.symm he)]
    exact zero_mul _

private theorem coeff_mul_ofNat (p : ChartEntries.IntPoly) (n : ℕ) [n.AtLeastTwo]
    (e : Fin 11 →₀ ℕ) :
    (p * OfNat.ofNat n).coeff e = p.coeff e * (n : ℤ) := by
  change (p * (n : ChartEntries.IntPoly)).coeff e = _
  rw [← map_natCast (C : ℤ →+* ChartEntries.IntPoly) n, mul_comm, coeff_C_mul, mul_comm]

private theorem coeff_ofNat_mul (p : ChartEntries.IntPoly) (n : ℕ) [n.AtLeastTwo]
    (e : Fin 11 →₀ ℕ) :
    (OfNat.ofNat n * p).coeff e = (n : ℤ) * p.coeff e := by
  rw [mul_comm, coeff_mul_ofNat, mul_comm]

set_option maxHeartbeats 800000 in
/-- All twenty-two saved integer factors are the actual sheared chart polynomials
at their canonical origins, before reduction modulo any prime. -/
theorem integerFactor_eq_origin (k : Fin 22) :
    JFactorEncoding.integerFactor k.val =
      shearedJet (face (JDescriptors.factorOrigin k.val).1)
        (vertex (JDescriptors.factorOrigin k.val).2) := by
  unfold shearedJet shearedLinear freeCorrection
  simp only [pderiv_linear]
  fin_cases k <;>
    norm_num [JFactorEncoding.integerFactor, JFactorEncoding.integerPolynomial,
      JDescriptors.integerMonomials, JDescriptors.factorOrigin, JFactorEncoding.slot,
      isFree, JDescriptors.starMasks, JDescriptors.faceMasks, MaskCharts.starMask,
      face, vertex, ChartEntries.linear, ChartEntries.quadratic, ChartEntries.cubic,
      ChartEntries.numerator2, Fin.sum_univ_succ, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.neg_apply, neg_mul, coeff_C_mul, coeff_X,
      coeff_mul_ofNat, coeff_ofNat_mul, Finsupp.single_left_inj] <;> ring_nf
  all_goals
    repeat rw [coeff_mul_ofNat]
    norm_num [coeff_X, Finsupp.single_left_inj]
  all_goals ring

/-- Boolean provenance for one factor at its actual selected face and mask. -/
def factorMatches (f v k : ℕ) : Bool :=
  (JDescriptors.factorOrigin k).2 == v &&
    ((JDescriptors.factorOrigin k).1 == f || JDescriptors.starMasks.contains v)

/-- Provenance permits a different face only when the factor is free. -/
theorem integerFactor_eq_of_matches (f v k : ℕ) (hk : k < 22)
    (hm : factorMatches f v k = true) :
    JFactorEncoding.integerFactor k = shearedJet (face f) (vertex v) := by
  have hm' : (JDescriptors.factorOrigin k).2 = v ∧
      ((JDescriptors.factorOrigin k).1 = f ∨ JDescriptors.starMasks.contains v = true) := by
    simpa only [factorMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using hm
  rw [integerFactor_eq_origin ⟨k, hk⟩, hm'.1]
  rcases hm'.2 with hf | hv
  · rw [hf]
  · apply shearedJet_free
    have hb := List.all_eq_true.mp origin_bounds k (List.mem_range.mpr hk)
    have hvlt : v < 16 := by
      have : (JDescriptors.factorOrigin k).2 < 16 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact hb.2
      omega
    simpa only [isFree, vertex, Nat.mod_eq_of_lt hvlt] using hv

/-- A guard checks the zipped factor/mask pairs as well as the complete lengths. -/
def metadataGuard (j : ℕ) : Bool :=
  let c := JDescriptors.column j
  c.factorIds.length == c.masks.length &&
    (c.masks.zip c.factorIds).all (fun vk ↦ factorMatches c.face vk.1 vk.2)

/-- All 403 selected columns have valid factor provenance, including shared factors. -/
theorem metadata_guards : (List.range 403).all metadataGuard = true := by
  decide +kernel

/-- List-level polynomial identification from checked provenance. -/
theorem integerFactors_eq (f : ℕ) (vs ks : List ℕ) (hlen : ks.length = vs.length)
    (hb : ∀ k ∈ ks, k < 22)
    (hm : (vs.zip ks).all (fun vk ↦ factorMatches f vk.1 vk.2) = true) :
    ks.map JFactorEncoding.integerFactor = vs.map (fun v ↦ shearedJet (face f) (vertex v)) := by
  induction vs generalizing ks with
  | nil =>
    have : ks = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst ks
    rfl
  | cons v vs ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hm
      simp only [List.map_cons]
      rw [integerFactor_eq_of_matches f v k (hb k List.mem_cons_self) hm.1,
        ih ks (by simpa using hlen)
          (fun k hk ↦ hb k (List.mem_cons_of_mem _ hk)) hm.2]

/-- Every selected integer column is a product of actual sheared chart jets
on its own face, retaining multiplicities and the saved mask order. -/
theorem columnPolynomial_eq (j : ℕ) (hj : j < 403) :
    JFactorEncoding.columnPolynomial j =
      ((JDescriptors.column j).masks.map fun v ↦
        shearedJet (face (JDescriptors.column j).face) (vertex v)).prod := by
  have hm := List.all_eq_true.mp metadata_guards j (List.mem_range.mpr hj)
  have h : (JDescriptors.column j).factorIds.length = (JDescriptors.column j).masks.length ∧
      ((JDescriptors.column j).masks.zip (JDescriptors.column j).factorIds).all
        (fun vk ↦ factorMatches (JDescriptors.column j).face vk.1 vk.2) = true := by
    simpa only [metadataGuard, Bool.and_eq_true, beq_iff_eq] using hm
  unfold JFactorEncoding.columnPolynomial JFactorEncoding.integerProduct
  rw [integerFactors_eq _ _ _ h.1
    (JFactorEncoding.column_factorIds_lt j hj) h.2]

/-- Recover a local slot by increasing mask position, omitting local slot seven.
The checked metadata below ensures that the modulo operation never wraps. -/
def localSlot (f v : ℕ) : Fin 7 :=
  ⟨(JDescriptors.faceMasks f).idxOf v % 7, Nat.mod_lt _ (by decide)⟩

/-- Selected local input slots, in exactly the saved order with repetitions. -/
def columnSlots (j : ℕ) : List (Fin 7) :=
  (JDescriptors.column j).masks.map (localSlot (JDescriptors.column j).face)

/-- Bounds and local-to-global agreement, checked against the actual face map. -/
def localGuard (j : ℕ) : Bool :=
  let c := JDescriptors.column j
  c.face < 8 && c.masks.all (fun v ↦ v < 16 &&
    (JDescriptors.faceMasks c.face).idxOf v < 7 &&
    decide (MaskCharts.faceMask (face c.face) (localSlot c.face v).castSucc = vertex v))

/-- Every saved global mask is a valid selected local slot, without wrapping. -/
theorem local_guards : (List.range 403).all localGuard = true := by
  decide +kernel

/-- Usable bounds and exact agreement for each occurrence of each selected mask. -/
theorem column_mask_valid (j : ℕ) (hj : j < 403) (v : ℕ)
    (hv : v ∈ (JDescriptors.column j).masks) :
    (JDescriptors.column j).face < 8 ∧ v < 16 ∧
      (JDescriptors.faceMasks (JDescriptors.column j).face).idxOf v < 7 ∧
      MaskCharts.faceMask (face (JDescriptors.column j).face)
        (localSlot (JDescriptors.column j).face v).castSucc = vertex v := by
  have h := List.all_eq_true.mp local_guards j (List.mem_range.mpr hj)
  simp only [localGuard, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h' := h.2 v hv
  exact ⟨h.1, h'.1.1, h'.1.2, h'.2⟩

/-- Integer column products in the seven-variable local input convention. -/
theorem columnPolynomial_eq_local (j : ℕ) (hj : j < 403) :
    JFactorEncoding.columnPolynomial j =
      ((columnSlots j).map fun i ↦ shearedJet (face (JDescriptors.column j).face)
        (MaskCharts.faceMask (face (JDescriptors.column j).face) i.castSucc)).prod := by
  rw [columnPolynomial_eq j hj]
  unfold columnSlots
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v hv
  rw [(column_mask_valid j hj v hv).2.2.2]

/-- The number of local slots is precisely the advertised cubic or quartic degree. -/
theorem columnSlots_length (j : ℕ) (hj : j < 403) :
    (columnSlots j).length = JDescriptors.inputDegree j := by
  have h := List.all_eq_true.mp JDescriptors.column_guards j (List.mem_range.mpr hj)
  simp only [JDescriptors.columnGuard, Bool.and_eq_true] at h
  simpa only [columnSlots, List.length_map] using (beq_iff_eq.mp h.1.1.1.1.1.2)

/-- The semantic formal-series jet, using the actual chart components. -/
def chartJet {K : Type*} [Field K] (f : Fin 8) (v : Fin 16) :
    MvPowerSeries (Fin 11) K :=
  (MaskCharts.x v).homogeneousComponent 1 + (MaskCharts.x v).homogeneousComponent 2 +
    (MaskCharts.x v).homogeneousComponent 3 -
    if isFree v then 0 else ChartEntries.series (freeCorrection f v)

/-- Casting the integer chart polynomial gives exactly the actual sheared jet. -/
theorem series_shearedJet {K : Type*} [Field K] (f : Fin 8) (v : Fin 16) :
    ChartEntries.series (K := K) (shearedJet f v) = chartJet f v := by
  rw [chartJet, ChartEntries.x_component_one, ChartEntries.x_component_two,
    ChartEntries.x_component_three]
  cases hv : isFree v <;>
    simp [shearedJet, shearedLinear, hv, ChartEntries.series, ChartEntries.cast,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  ring

/-- All selected columns agree with products of actual formal chart jets
in every field, with no geometric hypothesis supplied by the caller. -/
theorem column_series_eq {K : Type*} [Field K] (j : ℕ) (hj : j < 403) :
    ChartEntries.series (K := K) (JFactorEncoding.columnPolynomial j) =
      ((JDescriptors.column j).masks.map fun v ↦
        chartJet (face (JDescriptors.column j).face) (vertex v)).prod := by
  rw [columnPolynomial_eq j hj]
  change (MvPolynomial.coeToMvPowerSeries.ringHom.comp
    (MvPolynomial.map (Int.castRingHom K))) _ = _
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def, RingHom.comp_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  exact congrArg List.prod (List.map_congr_left fun v _ ↦ series_shearedJet _ _)


/-- The selected formal-series product uses precisely local slots zero through six. -/
theorem column_series_eq_local {K : Type*} [Field K] (j : ℕ) (hj : j < 403) :
    ChartEntries.series (K := K) (JFactorEncoding.columnPolynomial j) =
      ((columnSlots j).map fun i ↦ chartJet (face (JDescriptors.column j).face)
        (MaskCharts.faceMask (face (JDescriptors.column j).face) i.castSucc)).prod := by
  rw [column_series_eq j hj]
  unfold columnSlots
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v hv
  rw [(column_mask_valid j hj v hv).2.2.2]

/-- The full sheared coordinate, without a finite truncation hypothesis. -/
def shearedChart {K : Type*} [Field K] (f : Fin 8) (v : Fin 16) :
    MvPowerSeries (Fin 11) K :=
  MaskCharts.x v - if isFree v then 0 else ChartEntries.series (freeCorrection f v)

/-- The selected factor is the third-order polynomial part of the actual
sheared coordinate. Its omitted remainder has the same exact inverse as the chart. -/
theorem shearedChart_expansion {K : Type*} [Field K] (f : Fin 8) (v : Fin 16) :
    shearedChart (K := K) f v = chartJet f v +
      MvPowerSeries.X 0 ^ 2 * ChartEntries.series (ChartEntries.quadratic v) *
        MaskCharts.centralInverse := by
  rw [shearedChart, chartJet, ChartEntries.x_component_one,
    ChartEntries.x_component_two, ChartEntries.x_component_three, ChartEntries.x_expansion]
  ring

/-- There is no unproved higher-order chart agreement assumption: the actual
coordinate and the cast integer factor differ by a series of order at least four. -/
theorem shearedChart_sub_factor_order {K : Type*} [Field K] (f : Fin 8) (v : Fin 16) :
    (4 : ℕ∞) ≤ (shearedChart (K := K) f v - ChartEntries.series (shearedJet f v)).order := by
  rw [series_shearedJet, shearedChart_expansion, add_sub_cancel_left]
  exact ChartEntries.remainder_order v

end

end IntegrableSystems.Variational.VBKP.ConjH.JChartFactors
