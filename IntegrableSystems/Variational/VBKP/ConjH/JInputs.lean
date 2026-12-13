module

public import IntegrableSystems.Variational.VBKP.ConjH.JLocalShear
public import IntegrableSystems.Variational.VBKP.ConjH.JProductJet
public import IntegrableSystems.Variational.VBKP.ConjH.JTests
public import IntegrableSystems.Variational.VBKP.ConjH.FiniteReduction

/-!
# Actual positive face jets for the selected J columns

The saved columns are products of homogeneous linear forms in seven local
variables. Those forms are the actual local shears, and their centered
pullbacks agree through degree three with the committed integer factors.
The product error therefore has order at least six, including for cubics.

This module constructs all 403 inputs to semantic projected closure. The
first 335 are also constructed as quartic face blocks, with formulas for
their actual symbol and tested first correction. All formulas retain the
entire star polynomials, before any selection of coefficient rows.

Local slots have increasing decimal masks zero through six, omitting local
mask seven. Star coordinates have masks `0,1,2,3,4,5,6,8,9,10,12`.
The orientation sign is included in the face block and cancels the sign of
the closure. Only committed column data and chart identities are used.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JInputs

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Actual face of a selected column, with the saved face convention. -/
def columnFace (j : Fin 403) : Fin 8 :=
  JChartFactors.face (JDescriptors.column j.val).face

/-- Number of local factors in a selected column. -/
def columnDegree (j : Fin 403) : ℕ :=
  (JChartFactors.columnSlots j.val).length

/-- The local product length agrees with the saved input degree. -/
theorem columnDegree_eq (j : Fin 403) :
    columnDegree j = JDescriptors.inputDegree j.val :=
  JChartFactors.columnSlots_length j.val j.isLt

/-- Every selected column is cubic or quartic. -/
theorem columnDegree_three_or_four (j : Fin 403) :
    columnDegree j = 3 ∨ columnDegree j = 4 := by
  rw [columnDegree_eq, JDescriptors.inputDegree]
  split_ifs <;> omega

/-- The first 335 selected columns are quartic. -/
theorem columnDegree_quartic (j : Fin 335) :
    columnDegree (j.castLE (by decide)) = 4 := by
  rw [columnDegree_eq, JDescriptors.inputDegree]
  change (if j.val < 335 then 4 else if j.val < 403 then 3 else 0) = 4
  rw [ite_eq_left j.isLt]

/-- The remaining 68 selected columns are cubic. -/
theorem columnDegree_cubic (j : Fin 403) (hj : 335 ≤ j.val) :
    columnDegree j = 3 := by
  rw [columnDegree_eq, JDescriptors.inputDegree,
    ite_eq_right (by omega), ite_eq_left j.isLt]

/-- The integer chart approximation for each local sheared input. -/
def factors (K : Type*) [Field K] (f : Fin 8) (i : Fin 7) :
    MvPolynomial (Fin 11) K :=
  map (Int.castRingHom K)
    (JChartFactors.shearedJet f (MaskCharts.faceMask f i.castSucc))

/-- The factor approximation is derived from the actual centered chart.
Its error direction is the convention used by the product-jet API. -/
theorem factors_approximate (f : Fin 8) :
    JProductJet.Approximates f (JLocalShear.localShear (K := K) f) (factors K f) := by
  intro i
  have h := JLocalShear.localShear_sub_factor_order (K := K) f i
  have hn := h.trans_eq (MvPowerSeries.order_neg _).symm
  simpa only [neg_sub, factors, JProductJet.actualFactor,
    ChartEntries.series, ChartEntries.cast] using hn

/-- The cast saved integer column, with no homogeneous truncation. -/
def columnPolynomial (K : Type*) [Field K] (j : Fin 403) :
    MvPolynomial (Fin 11) K :=
  map (Int.castRingHom K) (JFactorEncoding.columnPolynomial j.val)

/-- The cast column is exactly the product of the local factor approximations. -/
theorem columnPolynomial_eq_product (j : Fin 403) :
    columnPolynomial K j = JProductJet.starProduct (factors K (columnFace j))
      (JChartFactors.columnSlots j.val) := by
  rw [columnPolynomial, JChartFactors.columnPolynomial_eq_local j.val j.isLt,
    map_list_prod]
  simp only [JProductJet.starProduct, List.map_map, Function.comp_def, columnFace]
  rfl

/-- The actual signed homogeneous block, in its native cubic or quartic degree. -/
def columnBlock (K : Type*) [Field K] (j : Fin 403) :
    BaseDimension.FaceBlock (K := K) (columnDegree j) :=
  JProductJet.productBlock (columnFace j) (JLocalShear.localShear (columnFace j))
    (JLocalShear.localShear_homogeneous (columnFace j)) (JChartFactors.columnSlots j.val)

/-- The selected block vanishes on every other face. -/
theorem columnBlock_away (j : Fin 403) (f : Fin 8) (hf : f ≠ columnFace j) :
    columnBlock K j f = 0 :=
  JProductJet.productBlock_away _ _ _ _ _ hf

/-- On its selected face the input is the signed product of actual local shears. -/
theorem columnBlock_at (j : Fin 403) :
    (columnBlock K j (columnFace j)).val =
      MaskCharts.faceSign (K := K) (columnFace j) •
        JProductJet.localProduct (JLocalShear.localShear (columnFace j))
          (JChartFactors.columnSlots j.val) :=
  JProductJet.productBlock_at _ _ _ _

/-- All 403 actual inputs to semantic projected closure. -/
def inputs (K : Type*) [Field K] : Fin 403 → BaseDimension.PositiveJets K :=
  fun j ↦ ProjectedClosure.singleDegree (columnDegree j) (columnBlock K j)

/-- The actual closure jets of a column agree with its saved polynomial
in every degree below the product error cutoff. -/
theorem closure_column_jet (j : Fin 403) {k : ℕ} (hk : k < columnDegree j + 3) :
    HomogeneousJets.jet k (WebSymbols.closure
      (ProjectedClosure.blockSeries (columnDegree j) (columnBlock K j))) =
        homogeneousComponent k (columnPolynomial K j) := by
  rw [columnPolynomial_eq_product]
  exact JProductJet.closure_product_jet _ _
    (JLocalShear.localShear_homogeneous _) _ (factors_approximate _) _ hk

/-- Full semantic output of every selected column. The last row uses the
actual fivefold ordinary tests on the entire integer polynomial. -/
theorem projectedClosure_inputs (j : Fin 403) :
    ProjectedClosure.projectedClosure (JTests.tests K) (inputs K j) =
      (0, 0, homogeneousComponent 3 (columnPolynomial K j),
        homogeneousComponent 4 (columnPolynomial K j),
        JTests.tests K (columnPolynomial K j)) := by
  have hd := columnDegree_three_or_four j
  have h := JProductJet.projectedClosure_product (JTests.tests K) (columnFace j)
    (JLocalShear.localShear (columnFace j)) (JLocalShear.localShear_homogeneous _)
    (factors K (columnFace j)) (factors_approximate _) (JChartFactors.columnSlots j.val)
    (by change 3 ≤ columnDegree j; omega)
    (by change columnDegree j ≤ 4; omega)
  rw [← columnPolynomial_eq_product, JTests.tests_fifthComponent] at h
  exact h

/-- The first 335 columns as actual homogeneous quartic face blocks.
Only the degree proof changes; their local polynomials are retained literally. -/
def quarticInputs (K : Type*) [Field K] (j : Fin 335) :
    BaseDimension.FaceBlock (K := K) 4 :=
  fun f ↦ ⟨(columnBlock K (j.castLE (by decide)) f).val, by
    change ((columnBlock K (j.castLE (by decide)) f).val).IsHomogeneous 4
    rw [← columnDegree_quartic j]
    exact (columnBlock K (j.castLE (by decide)) f).property⟩

/-- Forgetting homogeneity gives exactly the same polynomials as the native block. -/
theorem quarticInputs_val (j : Fin 335) (f : Fin 8) :
    (quarticInputs K j f).val = (columnBlock K (j.castLE (by decide)) f).val := rfl

private theorem singleDegree_redegree {d e : ℕ} (h : d = e)
    (b : BaseDimension.FaceBlock (K := K) d) :
    ProjectedClosure.singleDegree d b = ProjectedClosure.singleDegree e
      (fun f ↦ ⟨(b f).val, by
        change ((b f).val).IsHomogeneous e
        rw [← h]
        exact (b f).property⟩) := by
  subst e
  rfl

/-- The first 335 positive inputs are precisely the quartic insertions. -/
theorem inputs_quartic (j : Fin 335) :
    inputs K (j.castLE (by decide)) =
      ProjectedClosure.singleDegree 4 (quarticInputs K j) :=
  singleDegree_redegree (columnDegree_quartic j) _

/-- Literal positive-jet coordinates of every quartic selected input. -/
theorem inputs_quartic_tuple (j : Fin 335) :
    inputs K (j.castLE (by decide)) = (0, 0, 0, quarticInputs K j) := by
  rw [inputs_quartic, ProjectedClosure.singleDegree_four]

/-- The quartic symbol of each selected input is its polynomial fourth component. -/
theorem symbol_quarticInputs (j : Fin 335) :
    QuarticBase.symbol 4 (quarticInputs K j) =
      homogeneousComponent 4 (columnPolynomial K (j.castLE (by decide))) := by
  rw [columnPolynomial_eq_product]
  exact JProductJet.quartic_s _ _ (JLocalShear.localShear_homogeneous _) _
    (factors_approximate _) _ (columnDegree_quartic j)

/-- The actual first correction is the fifth polynomial component, including
the cubic chart terms used in the selected products. -/
theorem correction_quarticInputs (j : Fin 335) :
    WebSymbols.c (QuarticBase.faceCoe 4 (quarticInputs K j)) =
      homogeneousComponent 5 (columnPolynomial K (j.castLE (by decide))) := by
  rw [columnPolynomial_eq_product]
  exact JProductJet.quartic_c _ _ (JLocalShear.localShear_homogeneous _) _
    (factors_approximate _) _ (columnDegree_quartic j)

/-- Testing the first correction reads the entire saved polynomial. -/
theorem tests_correction_quarticInputs (j : Fin 335) :
    JTests.tests K (WebSymbols.c (QuarticBase.faceCoe 4 (quarticInputs K j))) =
      JTests.tests K (columnPolynomial K (j.castLE (by decide))) := by
  rw [correction_quarticInputs, JTests.tests_fifthComponent]

/-- The projected quartic map agrees with the two semantic polynomial outputs. -/
theorem projectedQuartic_quarticInputs (j : Fin 335) :
    FiniteReduction.projectedQuartic (JTests.tests K) (quarticInputs K j) =
      (homogeneousComponent 4 (columnPolynomial K (j.castLE (by decide))),
        JTests.tests K (columnPolynomial K (j.castLE (by decide)))) := by
  change (QuarticBase.symbol 4 (quarticInputs K j),
    JTests.tests K (WebSymbols.c (QuarticBase.faceCoe 4 (quarticInputs K j)))) = _
  rw [symbol_quarticInputs, tests_correction_quarticInputs]

end

end IntegrableSystems.Variational.VBKP.ConjH.JInputs
