module

public import IntegrableSystems.Variational.VBKP.ConjH.JCoefficientRows
public import IntegrableSystems.Variational.VBKP.ConjH.ClosurePivots
public import IntegrableSystems.Variational.VBKP.ConjH.LowSymbol
public import IntegrableSystems.Variational.VBKP.ConjH.JFullCheck

/-!
# The fixed selected-row projection of actual closure

The projection `P` reads the committed 55 cubic coefficient rows, the 311
quartic coefficient rows, and all 37 test coordinates, in that order. It is
independent of the choice of tests and of any integer matrix. Its indices
are exactly the three selectors of `SelectedRankBounds`.

The selected full monomials kill the pure cubic and quartic missing-span
outputs. Consequently the 403 independent selected columns add to the 880
lower-face pivots and the 77 actual low-symbol pivots. The final rank bound
uses actual `PositiveJets` and semantic `projectedClosure`, including the
higher output components of its low-degree inputs.

The integer matrix remains arbitrary. The only numerical assumption is its
identification modulo 31 with the committed descriptor hit matrix. The
geometric assumptions remain explicit: 403 actual positive-jet inputs,
zero first and second output blocks, and equality of their projected outputs
with the characteristic-zero columns of that same integer matrix. Neither
the construction of these inputs nor those column identities is asserted
here. Annihilation of the fifth symbol is needed for the separate vanishing
theorem, but is not needed for this rank bound.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.JProjection

open Module
open IntegrableSystems.Variational.VBKP.MinorTransfer

variable {K : Type*} [Field K]

/-- The immutable selected-row projection, ordered as 55 cubic coefficients,
311 quartic coefficients, and 37 test coordinates. -/
def P : ProjectedClosure.Output K →ₗ[K] (Fin 403 → K) where
  toFun z := Fin.append (JCoefficientRows.cubicRows z.2.2.1)
    (Fin.append (JCoefficientRows.quarticRows z.2.2.2.1) z.2.2.2.2)
  map_add' x y := by
    funext i
    refine Fin.addCases (m := 55) (n := 348) (fun j => ?_) (fun j => ?_) i
    · simp
    · refine Fin.addCases (m := 311) (n := 37) (fun k => ?_) (fun k => ?_) j <;> simp
  map_smul' a x := by
    funext i
    refine Fin.addCases (m := 55) (n := 348) (fun j => ?_) (fun j => ?_) i
    · simp
    · refine Fin.addCases (m := 311) (n := 37) (fun k => ?_) (fun k => ?_) j <;> simp

/-- Evaluation at an arbitrary selected row uses the fixed three-way split. -/
theorem P_apply (z : ProjectedClosure.Output K) (i : Fin 403) :
    P z i = Fin.append (JCoefficientRows.cubicRows z.2.2.1)
      (Fin.append (JCoefficientRows.quarticRows z.2.2.2.1) z.2.2.2.2) i := rfl

/-- The saved cubic selector reads the corresponding ordinary coefficient. -/
@[simp] theorem P_cubicRow (z : ProjectedClosure.Output K) (i : Fin 55) :
    P z (SelectedRankBounds.cubicRow i) =
      JCoefficientRows.cubicRows z.2.2.1 i := by
  simp [P, SelectedRankBounds.cubicRow]

/-- The saved quartic selector reads the corresponding ordinary coefficient. -/
@[simp] theorem P_quarticRow (z : ProjectedClosure.Output K) (i : Fin 311) :
    P z (SelectedRankBounds.quarticRow i) =
      JCoefficientRows.quarticRows z.2.2.2.1 i := by
  simp [P, SelectedRankBounds.quarticRow]

/-- The saved test selector reads the corresponding final output coordinate. -/
@[simp] theorem P_testRow (z : ProjectedClosure.Output K) (i : Fin 37) :
    P z (SelectedRankBounds.testRow i) = z.2.2.2.2 i := by
  simp [P, SelectedRankBounds.testRow]

omit [Field K] in
/-- Equality of all three row blocks determines a selected output vector. -/
theorem selected_ext {x y : Fin 403 → K}
    (hc : ∀ i, x (SelectedRankBounds.cubicRow i) = y (SelectedRankBounds.cubicRow i))
    (hq : ∀ i, x (SelectedRankBounds.quarticRow i) = y (SelectedRankBounds.quarticRow i))
    (ht : ∀ i, x (SelectedRankBounds.testRow i) = y (SelectedRankBounds.testRow i)) :
    x = y := by
  funext i
  refine Fin.addCases (m := 55) (n := 348) (fun j => hc j) (fun j => ?_) i
  exact Fin.addCases (m := 311) (n := 37) (fun k => hq k) (fun k => ht k) j

/-- A blockwise criterion for linkage with an arbitrary selected vector. -/
theorem P_eq_iff (z : ProjectedClosure.Output K) (v : Fin 403 → K) :
    P z = v ↔
      (∀ i, JCoefficientRows.cubicRows z.2.2.1 i = v (SelectedRankBounds.cubicRow i)) ∧
      (∀ i, JCoefficientRows.quarticRows z.2.2.2.1 i = v (SelectedRankBounds.quarticRow i)) ∧
      (∀ i, z.2.2.2.2 i = v (SelectedRankBounds.testRow i)) := by
  constructor
  · intro h
    exact ⟨fun i => (P_cubicRow z i).symm.trans (congrFun h _),
      fun i => (P_quarticRow z i).symm.trans (congrFun h _),
      fun i => (P_testRow z i).symm.trans (congrFun h _)⟩
  · rintro ⟨hc, hq, ht⟩
    exact selected_ext (fun i => (P_cubicRow z i).trans (hc i))
      (fun i => (P_quarticRow z i).trans (hq i))
      (fun i => (P_testRow z i).trans (ht i))

/-- The first two polynomial blocks have no effect on the projection. -/
theorem P_ignore_low (a b c d : ProjectedClosure.StarPolynomial K) (t : Fin 37 → K) :
    P (a, b, c, d, t) = P (0, 0, c, d, t) := rfl

/-- A pure cubic missing-span output has zero selected projection. -/
theorem P_pureCubic (p : LowerPivots.missingSpan (K := K) 3) :
    P (0, 0, p.val, 0, 0) = 0 := by
  apply selected_ext
  · intro i
    rw [P_cubicRow, JCoefficientRows.cubicRows_eq_zero_of_mem_missingSpan p.property]
    rfl
  · intro i
    simp
  · intro i
    simp

/-- A pure quartic missing-span output has zero selected projection. -/
theorem P_pureQuartic (p : LowerPivots.missingSpan (K := K) 4) :
    P (0, 0, 0, p.val, 0) = 0 := by
  apply selected_ext
  · intro i
    simp
  · intro i
    rw [P_quarticRow, JCoefficientRows.quarticRows_eq_zero_of_mem_missingSpan p.property]
    rfl
  · intro i
    simp

/-- The fixed projection kills the entire 880-dimensional pure output space. -/
theorem P_pureOutput (z : ProjectedClosure.Output K)
    (hz : z ∈ LinearMap.range ClosurePivots.pureOutput) : P z = 0 :=
  ClosurePivots.projection_pureOutput_eq_zero P P_pureCubic P_pureQuartic z hz

/-- The two pure lower-face blocks lie in the kernel of the fixed projection. -/
theorem pureOutput_le_ker :
    LinearMap.range (ClosurePivots.pureOutput (K := K)) ≤ (P (K := K)).ker :=
  fun z hz => P_pureOutput z hz

/-- On quartic-shaped outputs, only the quartic rows and test values remain. -/
theorem P_quarticOutput (q : ProjectedClosure.StarPolynomial K) (t : Fin 37 → K) :
    P (0, 0, 0, q, t) =
      Fin.append (0 : Fin 55 → K) (Fin.append (JCoefficientRows.quarticRows q) t) := by
  apply selected_ext <;> intro i <;>
    simp [P, SelectedRankBounds.cubicRow, SelectedRankBounds.quarticRow,
      SelectedRankBounds.testRow]

/-- Projecting an actual quartic input reads its symbol coefficients and
the tested first correction, with all selected cubic coefficients zero. -/
theorem P_projectedClosure_quartic
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) :
    P (ProjectedClosure.projectedClosure tests (ProjectedClosure.singleDegree 4 h)) =
      Fin.append (0 : Fin 55 → K)
        (Fin.append (JCoefficientRows.quarticRows (WebSymbols.s (fun f => (h f).val)))
          (tests (WebSymbols.c (fun f => (h f).val)))) := by
  rw [ProjectedClosure.projectedClosure_quartic, P_quarticOutput]

/-- The same quartic projection formula in literal positive-jet coordinates. -/
theorem P_projectedClosure_quartic_tuple
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) :
    P (ProjectedClosure.projectedClosure tests (0, 0, 0, h)) =
      Fin.append (0 : Fin 55 → K)
        (Fin.append (JCoefficientRows.quarticRows (WebSymbols.s (fun f => (h f).val)))
          (tests (WebSymbols.c (fun f => (h f).val)))) := by
  rw [← ProjectedClosure.singleDegree_four]
  exact P_projectedClosure_quartic tests h

/-- The cubic selected rows vanish on every actual quartic-only input. -/
@[simp] theorem quartic_cubicRow
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) (i : Fin 55) :
    P (ProjectedClosure.projectedClosure tests (0, 0, 0, h))
      (SelectedRankBounds.cubicRow i) = 0 := by
  rw [ProjectedClosure.projectedClosure_quartic_tuple, P_cubicRow]
  simp

/-- The quartic selected rows of a quartic input are its actual symbol rows. -/
@[simp] theorem quartic_quarticRow
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) (i : Fin 311) :
    P (ProjectedClosure.projectedClosure tests (0, 0, 0, h))
      (SelectedRankBounds.quarticRow i) =
        JCoefficientRows.quarticRows (WebSymbols.s (fun f => (h f).val)) i := by
  rw [ProjectedClosure.projectedClosure_quartic_tuple, P_quarticRow]

/-- The test selected rows of a quartic input are its actual tested correction. -/
@[simp] theorem quartic_testRow
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) (i : Fin 37) :
    P (ProjectedClosure.projectedClosure tests (0, 0, 0, h))
      (SelectedRankBounds.testRow i) = tests (WebSymbols.c (fun f => (h f).val)) i := by
  rw [ProjectedClosure.projectedClosure_quartic_tuple, P_testRow]

variable [CharZero K]

/-- The committed full-rank certificate makes the columns of any integer
matrix with the prescribed residue identification independent over K. -/
theorem selected_columns_independent
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors) :
    LinearIndependent K (castMatrix K M).col := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin 403) = finrank K (Submodule.span K (Set.range (castMatrix K M).col))
  rw [← Matrix.rank_eq_finrank_span_cols, JFullCheck.selected_full_rank K M hm]
  simp

/-- Actual selected closure outputs inherit independence from their identified
integer-matrix columns. This uses no assumption on the fifth-symbol tests. -/
theorem projected_columns_independent
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (inputs : Fin 403 → BaseDimension.PositiveJets K)
    (hcols : ∀ j, P (ProjectedClosure.projectedClosure tests (inputs j)) =
      (castMatrix K M).col j) :
    LinearIndependent K (fun j => P (ProjectedClosure.projectedClosure tests (inputs j))) := by
  have he : (fun j => P (ProjectedClosure.projectedClosure tests (inputs j))) =
      (castMatrix K M).col := funext hcols
  rw [he]
  exact selected_columns_independent M hm

/-- Rank at least 1360 of semantic projected closure, conditional only on the
selected integer-matrix identification and its 403 actual input columns with
vanishing first two blocks. All low and pure lower-face pivots are discharged. -/
theorem rank_projectedClosure
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (inputs : Fin 403 → BaseDimension.PositiveJets K)
    (hz1 : ∀ j, (ProjectedClosure.projectedClosure tests (inputs j)).1 = 0)
    (hz2 : ∀ j, (ProjectedClosure.projectedClosure tests (inputs j)).2.1 = 0)
    (hcols : ∀ j, P (ProjectedClosure.projectedClosure tests (inputs j)) =
      (castMatrix K M).col j) :
    1360 ≤ finrank K (LinearMap.range (ProjectedClosure.projectedClosure tests)) :=
  ClosurePivots.rank_projectedClosure tests LowSymbol.finrank_symbol_one_ge
    LowSymbol.finrank_symbol_two_ge P P_pureCubic P_pureQuartic inputs hz1 hz2
    (projected_columns_independent tests M hm inputs hcols)

end IntegrableSystems.Variational.VBKP.ConjH.JProjection
