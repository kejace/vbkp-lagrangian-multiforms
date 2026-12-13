module

public import IntegrableSystems.Variational.VBKP.ConjH.WitnessTangent
public import IntegrableSystems.Variational.VBKP.ConjH.WebSymbols

/-!
# Saved fifth-degree matching directions and their actual annihilation

The 37 rows are transcribed from `closure.row_keys[366:]` and
`closure.directions` of the saved `packed.json`, SHA256
`df5fd64a5386956f85cd46e5d626db9f48337817300b1d620895de1687ea8818`.
The emitter performs no witness search. All integer signs are retained.
Sparse lists use star slots for masks `0,1,2,3,4,5,6,8,9,10,12`.
Face slots are increasing local masks; only the first seven are tested.

Each matching covers all eight faces. Each incident direction kills all
seven actual chart rows, proved over the integers before coefficient casting.
Thus every five-direction list has a member killing any prescribed face's
actual `WebSymbols.linearPart` under ordinary directional differentiation.
The fifth direction is the positive basis direction indexed by the saved mask.
Sparse lists are exposed for future factorial-weight linkage. No polynomial
weight or identification with the packed row tree is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JMatchingData

open Finset MvPolynomial

-- BEGIN SAVED MATCHING DATA
/-- Adjacent face pairs, in saved direction-table order. -/
def edgeFaces : Fin 24 → Fin 8 × Fin 8 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)]

/-- Sparse signed integer directions as (star slot, coefficient) lists. -/
def directionSlots : Fin 24 → List (Fin 11 × ℤ) :=
  ![[(3, -1)],
    [(1, -3), (5, -13), (8, -23)],
    [(5, -1)],
    [(1, 7), (3, -13), (8, 29)],
    [(8, -1)],
    [(1, -17), (3, 23), (5, 29)],
    [(2, -2), (6, -11), (9, -19)],
    [(0, -5), (4, -28), (7, -74), (10, -139)],
    [(4, -2), (6, 5), (10, -19)],
    [(0, 11), (2, -28), (7, 112), (9, -139)],
    [(7, 2), (9, -5), (10, -11)],
    [(0, 19), (2, -74), (4, -112), (6, 139)],
    [(6, -1)],
    [(2, 7), (3, 11), (9, 29)],
    [(9, -1)],
    [(2, -17), (3, -19), (6, 29)],
    [(4, -3), (5, -5), (10, -23)],
    [(0, 13), (1, 28), (7, 147), (8, 139)],
    [(7, 3), (8, 5), (10, -13)],
    [(0, 23), (1, 74), (4, -147), (5, -139)],
    [(10, -1)],
    [(4, -17), (5, -19), (6, -23)],
    [(7, 7), (8, 11), (9, 13)],
    [(0, 29), (1, 112), (2, 147), (3, 139)]]

/-- The five saved perfect matchings, as four direction-table indices. -/
def selectedMatching : Fin 5 → Fin 4 → Fin 24 :=
  ![![0, 7, 20, 23],
    ![0, 9, 19, 20],
    ![2, 7, 14, 23],
    ![2, 9, 14, 19],
    ![0, 7, 21, 22]]

/-- The 37 selected rows: (matching index, basis star slot), in replay order. -/
def selectedRows : Fin 37 → Fin 5 × Fin 11 :=
  ![(0, 0),
    (0, 1),
    (0, 2),
    (0, 3),
    (0, 4),
    (0, 5),
    (0, 6),
    (0, 7),
    (0, 8),
    (0, 9),
    (1, 0),
    (1, 1),
    (1, 2),
    (1, 3),
    (1, 4),
    (1, 5),
    (1, 6),
    (1, 7),
    (1, 8),
    (1, 9),
    (2, 0),
    (2, 1),
    (2, 2),
    (2, 3),
    (2, 4),
    (2, 5),
    (2, 6),
    (2, 7),
    (2, 8),
    (2, 9),
    (3, 0),
    (3, 1),
    (3, 2),
    (3, 3),
    (3, 4),
    (3, 5),
    (4, 0)]
-- END SAVED MATCHING DATA

/-- Interpret sparse integer slots by summing their contributions, with multiplicity. -/
def ofSlots (slots : List (Fin 11 × ℤ)) (i : Fin 11) : ℤ :=
  (slots.map fun t => if t.1 = i then t.2 else 0).sum

/-- An integer direction in the increasing-mask star coordinates. -/
def direction (e : Fin 24) : Fin 11 → ℤ := ofSlots (directionSlots e)

/-- The positive basis direction used as the fifth factor of a selected test. -/
def basisDirection (i : Fin 11) : Fin 11 → ℤ := ofSlots [(i, 1)]

/-- Direction-table indices of the four edges in a selected row. -/
def matching (r : Fin 37) : Fin 4 → Fin 24 := selectedMatching (selectedRows r).1

/-- The saved mask converted to its increasing-mask star slot. -/
def basisSlot (r : Fin 37) : Fin 11 := (selectedRows r).2

/-- Four sparse signed directions followed by the sparse positive basis direction. -/
def testDirectionSlots (r : Fin 37) : List (List (Fin 11 × ℤ)) :=
  List.ofFn (fun k : Fin 4 => directionSlots (matching r k)) ++ [[(basisSlot r, 1)]]

/-- The five integer directions defining the selected row, in replay factor order. -/
def testDirections (r : Fin 37) : List (Fin 11 → ℤ) :=
  List.ofFn (fun k : Fin 4 => direction (matching r k)) ++ [basisDirection (basisSlot r)]

/-- Sparse-slot interpretation gives exactly the public test-direction list. -/
theorem map_testDirectionSlots (r : Fin 37) :
    (testDirectionSlots r).map ofSlots = testDirections r := by
  simp [testDirectionSlots, testDirections, direction, basisDirection]

/-- There are four matching factors and one extra basis factor. -/
@[simp] theorem testDirections_length (r : Fin 37) : (testDirections r).length = 5 := by
  simp [testDirections]

/-- The exposed sparse representation has the same five factors. -/
@[simp] theorem testDirectionSlots_length (r : Fin 37) :
    (testDirectionSlots r).length = 5 := by
  simp [testDirectionSlots]

/-- The extra factor is a positive coordinate direction. -/
theorem basisDirection_apply (i j : Fin 11) :
    basisDirection i j = if i = j then 1 else 0 := by
  simp [basisDirection, ofSlots]

/-- Each of the five saved matchings meets every face. -/
theorem selectedMatching_covers (m : Fin 5) (f : Fin 8) :
    ∃ k : Fin 4, f = (edgeFaces (selectedMatching m k)).1 ∨
      f = (edgeFaces (selectedMatching m k)).2 := by
  revert m f
  decide

/-- Consequently each selected row has an incident edge for every face. -/
theorem matching_covers (r : Fin 37) (f : Fin 8) :
    ∃ k : Fin 4, f = (edgeFaces (matching r k)).1 ∨
      f = (edgeFaces (matching r k)).2 :=
  selectedMatching_covers (selectedRows r).1 f

/-- A literal coefficient table used only to make the exact finite check small.
Its identification with the committed polynomial coefficients is proved below. -/
def tangentRows : Fin 16 → Fin 11 → ℤ :=
  ![![1,0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0,0,0,0],
    ![0,0,1,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,0,0,0],
    ![0,0,0,0,1,0,0,0,0,0,0],
    ![0,0,0,0,0,1,0,0,0,0,0],
    ![0,0,0,0,0,0,1,0,0,0,0],
    ![-28,13,-11,7,5,-3,2,0,0,0,0],
    ![0,0,0,0,0,0,0,1,0,0,0],
    ![0,0,0,0,0,0,0,0,1,0,0],
    ![0,0,0,0,0,0,0,0,0,1,0],
    ![-74,23,-19,17,0,0,0,5,-3,2,0],
    ![0,0,0,0,0,0,0,0,0,0,1],
    ![-112,29,0,0,-19,17,0,11,-7,0,2],
    ![-147,0,29,0,-23,0,17,13,0,-7,3],
    ![-139,0,0,29,0,-23,19,0,13,-11,5]]

private theorem linear_eq_tangentRows (v : Fin 16) :
    ChartEntries.linear v = ∑ i : Fin 11, C (tangentRows v i) * X i := by
  fin_cases v <;> norm_num [ChartEntries.linear, tangentRows, Fin.sum_univ_succ] <;> ring

/-- Every entry of the finite table is the actual committed integer coefficient. -/
theorem rowCoeff_eq_tangentRows (v : Fin 16) (i : Fin 11) :
    WitnessTangent.rowCoeff v i = tangentRows v i := by
  rw [WitnessTangent.rowCoeff, linear_eq_tangentRows]
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  simp [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), mul_ite]

/-- Both incident faces are annihilated exactly over the integers, on all
seven actual linear rows. No reduction modulo a prime is involved. -/
theorem direction_annihilates_int (e : Fin 24) (s : Bool) (j : Fin 7) :
    (∑ i : Fin 11, WitnessTangent.rowCoeff
      (MaskCharts.faceMask (if s then (edgeFaces e).2 else (edgeFaces e).1) j.castSucc) i *
        direction e i) = 0 := by
  simp only [rowCoeff_eq_tangentRows]
  have h : ∀ (a : Fin 24) (b : Bool) (k : Fin 7),
      (∑ i : Fin 11, tangentRows
        (MaskCharts.faceMask (if b then (edgeFaces a).2 else (edgeFaces a).1) k.castSucc) i *
          direction a i) = 0 := by decide +kernel
  exact h e s j

/-- An arbitrary incident face satisfies the same exact integer identities. -/
theorem incident_annihilates_int (e : Fin 24) (f : Fin 8)
    (hf : f = (edgeFaces e).1 ∨ f = (edgeFaces e).2) (j : Fin 7) :
    (∑ i : Fin 11, WitnessTangent.rowCoeff (MaskCharts.faceMask f j.castSucc) i *
      direction e i) = 0 := by
  rcases hf with rfl | rfl
  · exact direction_annihilates_int e false j
  · exact direction_annihilates_int e true j

/-- Each selected matching factor belongs to the corresponding five-factor list. -/
theorem matching_direction_mem (r : Fin 37) (k : Fin 4) :
    direction (matching r k) ∈ testDirections r := by
  apply List.mem_append_left
  exact List.mem_ofFn.mpr ⟨k, rfl⟩

/-- The extra basis direction is the final member of the test list. -/
theorem basisDirection_mem (r : Fin 37) : basisDirection (basisSlot r) ∈ testDirections r := by
  simp [testDirections]

/-- Integer annihilation of every face by a member of each selected row. -/
theorem testDirections_annihilate_int (r : Fin 37) (f : Fin 8) :
    ∃ v ∈ testDirections r, ∀ j : Fin 7,
      (∑ i : Fin 11, WitnessTangent.rowCoeff (MaskCharts.faceMask f j.castSucc) i * v i) = 0 := by
  obtain ⟨k, hk⟩ := matching_covers r f
  exact ⟨direction (matching r k), matching_direction_mem r k,
    incident_annihilates_int (matching r k) f hk⟩

noncomputable section

variable {K : Type*} [Field K]

/-- Ordinary directional differentiation by a star vector. -/
def directional (v : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    MvPolynomial (Fin 11) K := ∑ i, C (v i) * pderiv i p

/-- Actual face linear parts have exactly the committed integer coefficient rows. -/
theorem linearPart_eq_sum (f : Fin 8) (j : Fin 7) :
    WebSymbols.linearPart (K := K) f j =
      ∑ i : Fin 11, C (WitnessTangent.rowCoeff (MaskCharts.faceMask f j.castSucc) i : K) *
        X i := by
  rw [← WitnessTangent.cast_linear_eq_sum]
  apply MvPolynomial.coe_injective
  change (↑(HomogeneousJets.jet 1 (MaskCharts.pi (K := K) f j)) :
    MvPowerSeries (Fin 11) K) = _
  rw [HomogeneousJets.coe_jet, ChartEntries.pi_component_one]
  rfl

/-- Ordinary partials read the actual row coefficients, without factorials. -/
theorem pderiv_linearPart (f : Fin 8) (j : Fin 7) (i : Fin 11) :
    pderiv i (WebSymbols.linearPart (K := K) f j) =
      C (WitnessTangent.rowCoeff (MaskCharts.faceMask f j.castSucc) i : K) := by
  rw [linearPart_eq_sum]
  simp [Pi.single_apply, mul_ite]

/-- Casting any exact integer annihilation identity kills the actual linear part. -/
theorem directional_linearPart_eq_zero (v : Fin 11 → ℤ) (f : Fin 8) (j : Fin 7)
    (h : (∑ i : Fin 11, WitnessTangent.rowCoeff (MaskCharts.faceMask f j.castSucc) i * v i) = 0) :
    directional (fun i => (v i : K)) (WebSymbols.linearPart f j) = 0 := by
  have hK : (∑ i : Fin 11,
      (WitnessTangent.rowCoeff (MaskCharts.faceMask f j.castSucc) i : K) * (v i : K)) = 0 := by
    have hc := congrArg (Int.castRingHom K) h
    simpa only [map_sum, map_mul, map_zero, Int.coe_castRingHom] using hc
  simp only [directional, pderiv_linearPart, ← map_mul, mul_comm (v _ : K) _,
    ← map_sum, hK, map_zero]

/-- Each test row contains a direction killing all seven actual linear face
coordinates. This holds over any field, in particular every characteristic-zero field. -/
theorem testDirections_annihilate (r : Fin 37) (f : Fin 8) :
    ∃ v ∈ testDirections r, ∀ j : Fin 7,
      directional (fun i => (v i : K)) (WebSymbols.linearPart f j) = 0 := by
  obtain ⟨v, hv, hzero⟩ := testDirections_annihilate_int r f
  exact ⟨v, hv, fun j => directional_linearPart_eq_zero v f j (hzero j)⟩

end

end IntegrableSystems.Variational.VBKP.ConjH.JMatchingData
