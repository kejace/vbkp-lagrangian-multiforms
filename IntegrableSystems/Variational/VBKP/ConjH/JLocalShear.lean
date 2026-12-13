module

public import IntegrableSystems.Variational.VBKP.ConjH.JChartFactors

/-!
# Seven-variable inputs for the selected coordinate shears

The local inputs use slots `0,...,6` in increasing decimal-mask order.
Every independent star vertex on a face occurs in these slots: the omitted
local top is always dependent. Thus subtracting the linear contribution of
free face vertices is an actual homogeneous linear change of local inputs.

The pullback identity below concerns the full formal chart, including all its
higher terms. Its comparison with the integer sheared factor uses the proved
fourth-order remainder from `JChartFactors`, without a chart-jet assumption.
No products, selected matrix entries, or rank bounds are asserted here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JLocalShear

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The omitted top of every face is a dependent global vertex. -/
theorem face_top_not_free (f : Fin 8) :
    JChartFactors.isFree (MaskCharts.faceMask f 7) = false := by
  fin_cases f <;> decide

/-- Any free vertex of a face occurs strictly before its local top. -/
theorem free_face_slot_lt (f : Fin 8) (j : Fin 8)
    (h : JChartFactors.isFree (MaskCharts.faceMask f j) = true) : j.val < 7 := by
  have hj : j ≠ 7 := by
    intro he
    subst j
    rw [face_top_not_free] at h
    contradiction
  have : j.val ≠ 7 := fun he ↦ hj (Fin.ext he)
  omega

/-- Free star coordinates belonging to a face are represented among its seven inputs. -/
theorem free_vertex_on_face (f : Fin 8) (k : Fin 11) (j : Fin 8)
    (h : MaskCharts.faceMask f j = MaskCharts.starMask k) :
    ∃ i : Fin 7, i.castSucc = j := by
  have hf : JChartFactors.isFree (MaskCharts.faceMask f j) = true := by
    rw [h]
    exact (JChartFactors.isFree_iff _).mpr ⟨k, rfl⟩
  exact ⟨⟨j.val, free_face_slot_lt f j hf⟩, Fin.ext rfl⟩

/-- Membership in the saved face list is membership in the actual face. -/
theorem free_mem_face_iff (f : Fin 8) (k : Fin 11) :
    (JDescriptors.faceMasks f.val).contains (MaskCharts.starMask k).val = true ↔
      ∃ i : Fin 7, MaskCharts.faceMask f i.castSucc = MaskCharts.starMask k := by
  rw [List.contains_iff_mem, JChartFactors.faceMasks_eq]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have he : MaskCharts.faceMask f j = MaskCharts.starMask k := Fin.ext hj
    obtain ⟨i, hi⟩ := free_vertex_on_face f k j he
    exact ⟨i, hi ▸ he⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.castSucc, congrArg Fin.val hi⟩

/-- The local input index of a free star coordinate on a face.
Only indices with membership in that face are used in the correction. -/
def freeLocalSlot (f : Fin 8) (k : Fin 11) : Fin 7 :=
  JChartFactors.localSlot f.val (MaskCharts.starMask k).val

/-- On the membership branch the saved lookup recovers exactly the global mask. -/
theorem freeLocalSlot_spec : ∀ (f : Fin 8) (k : Fin 11),
    (JDescriptors.faceMasks f.val).contains (MaskCharts.starMask k).val = true →
      MaskCharts.faceMask f (freeLocalSlot f k).castSucc = MaskCharts.starMask k := by
  decide

/-- A free local coordinate is unchanged by the actual nonlinear chart. -/
theorem pi_freeLocalSlot (f : Fin 8) (k : Fin 11)
    (h : (JDescriptors.faceMasks f.val).contains (MaskCharts.starMask k).val = true) :
    MaskCharts.pi (K := K) f (freeLocalSlot f k) = MvPowerSeries.X k := by
  rw [MaskCharts.pi, freeLocalSlot_spec f k h, MaskCharts.x_free]

/-- Ordinary partial derivatives of the linear entry are scalar coefficients. -/
def linearCoeff (v : Fin 16) (k : Fin 11) : ℤ :=
  (ChartEntries.linear v).coeff (Finsupp.single k 1)

/-- The coefficient convention agrees with ordinary differentiation, not divided powers. -/
theorem pderiv_linearCoeff (v : Fin 16) (k : Fin 11) :
    pderiv k (ChartEntries.linear v) = C (linearCoeff v k) :=
  JChartFactors.pderiv_linear k v

/-- The correction is a linear combination solely of the free entries of this face. -/
def localCorrection (f : Fin 8) (v : Fin 16) : MvPolynomial (Fin 7) K :=
  ∑ k : Fin 11,
    if (JDescriptors.faceMasks f.val).contains (MaskCharts.starMask k).val
    then C (linearCoeff v k : K) * X (freeLocalSlot f k) else 0

/-- Every summand of the correction has homogeneous degree one. -/
theorem localCorrection_homogeneous (f : Fin 8) (v : Fin 16) :
    (localCorrection (K := K) f v).IsHomogeneous 1 := by
  classical
  apply IsHomogeneous.sum
  intro k _
  split_ifs
  · exact isHomogeneous_C_mul_X _ _
  · exact isHomogeneous_zero (Fin 7) K 1

/-- The actual seven-variable input: free entries stay fixed, and dependent
entries have only their free linear face contribution subtracted. -/
def localShear (f : Fin 8) (i : Fin 7) : MvPolynomial (Fin 7) K :=
  X i - if JChartFactors.isFree (MaskCharts.faceMask f i.castSucc)
    then 0 else localCorrection f (MaskCharts.faceMask f i.castSucc)

/-- A free input is exactly its original local variable. -/
theorem localShear_free (f : Fin 8) (i : Fin 7)
    (h : JChartFactors.isFree (MaskCharts.faceMask f i.castSucc) = true) :
    localShear (K := K) f i = X i := by
  simp [localShear, h]

/-- The dependent-input formula subtracts the displayed free linear combination. -/
theorem localShear_dependent (f : Fin 8) (i : Fin 7)
    (h : JChartFactors.isFree (MaskCharts.faceMask f i.castSucc) = false) :
    localShear (K := K) f i = X i - localCorrection f (MaskCharts.faceMask f i.castSucc) := by
  simp [localShear, h]

/-- Each selected local input is an actual homogeneous linear form. -/
theorem localShear_homogeneous (f : Fin 8) (i : Fin 7) :
    (localShear (K := K) f i).IsHomogeneous 1 := by
  unfold localShear
  apply IsHomogeneous.sub (isHomogeneous_X _ _)
  split_ifs
  · exact isHomogeneous_zero (Fin 7) K 1
  · exact localCorrection_homogeneous _ _

/-- The integer correction is explicitly a sum of coefficient times variable. -/
theorem freeCorrection_eq (f : Fin 8) (v : Fin 16) :
    JChartFactors.freeCorrection f v =
      ∑ k : Fin 11,
        if (JDescriptors.faceMasks f.val).contains (MaskCharts.starMask k).val
        then C (linearCoeff v k) * X k else 0 := by
  simp only [JChartFactors.freeCorrection, pderiv_linearCoeff]

/-- Casting the integer correction gives the same scalar linear combination. -/
theorem series_freeCorrection (f : Fin 8) (v : Fin 16) :
    ChartEntries.series (K := K) (JChartFactors.freeCorrection f v) =
      ∑ k : Fin 11,
        if (JDescriptors.faceMasks f.val).contains (MaskCharts.starMask k).val
        then MvPowerSeries.C (linearCoeff v k : K) * MvPowerSeries.X k else 0 := by
  rw [freeCorrection_eq]
  simp [ChartEntries.series, ChartEntries.cast,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, apply_ite]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

/-- Pulling a local polynomial back uses the centered polynomial evaluation. -/
theorem piPull_coe (f : Fin 8) (p : MvPolynomial (Fin 7) K) :
    MaskCharts.piPull f (p : MvPowerSeries (Fin 7) K) =
      aeval (MaskCharts.pi f) p :=
  MvPowerSeries.substAlgHom_coe (MaskCharts.pi_hasSubst f) p

/-- The local correction pulls back exactly to the committed global correction. -/
theorem piPull_localCorrection (f : Fin 8) (v : Fin 16) :
    MaskCharts.piPull f (localCorrection (K := K) f v : MvPowerSeries (Fin 7) K) =
      ChartEntries.series (JChartFactors.freeCorrection f v) := by
  rw [piPull_coe, localCorrection, map_sum, series_freeCorrection]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hk
  · simp only [map_mul, aeval_C, aeval_X, MvPowerSeries.algebraMap_apply]
    rw [pi_freeLocalSlot f k hk]
    simp only [Algebra.algebraMap_self_apply]
  · exact map_zero _

/-- The full pullback of the local linear form is exactly the sheared chart.
This identity includes every higher-order chart term. -/
theorem piPull_localShear (f : Fin 8) (i : Fin 7) :
    MaskCharts.piPull f (localShear (K := K) f i : MvPowerSeries (Fin 7) K) =
      JChartFactors.shearedChart f (MaskCharts.faceMask f i.castSucc) := by
  rw [piPull_coe, localShear, map_sub]
  unfold JChartFactors.shearedChart
  rw [aeval_X]
  change MaskCharts.pi f i - _ = MaskCharts.pi f i - _
  congr 1
  split_ifs
  · exact map_zero _
  · exact (piPull_coe f _).symm.trans (piPull_localCorrection f _)

/-- No chart agreement hypothesis is required: the pulled-back local shear and
the saved integer jet differ by a series of order at least four. -/
theorem localShear_sub_factor_order (f : Fin 8) (i : Fin 7) :
    (4 : ℕ∞) ≤
      (MaskCharts.piPull f (localShear (K := K) f i : MvPowerSeries (Fin 7) K) -
        ChartEntries.series (JChartFactors.shearedJet f
          (MaskCharts.faceMask f i.castSucc))).order := by
  rw [piPull_localShear]
  exact JChartFactors.shearedChart_sub_factor_order _ _

/-- The local linear input has no constant monomial. -/
theorem localShear_coeff_zero (f : Fin 8) (i : Fin 7) :
    (localShear (K := K) f i).coeff 0 = 0 :=
  (localShear_homogeneous f i).coeff_eq_zero (by simp)

/-- As a formal series the local input is centered. -/
theorem localShear_constantCoeff (f : Fin 8) (i : Fin 7) :
    MvPowerSeries.constantCoeff
      (localShear (K := K) f i : MvPowerSeries (Fin 7) K) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
  exact localShear_coeff_zero f i

/-- Centered substitution keeps the pulled-back shear centered. -/
theorem piPull_localShear_constantCoeff (f : Fin 8) (i : Fin 7) :
    MvPowerSeries.constantCoeff
      (MaskCharts.piPull f (localShear (K := K) f i : MvPowerSeries (Fin 7) K)) = 0 := by
  simpa only [MaskCharts.piPull, MvPowerSeries.substAlgHom_apply] using
    (MvPowerSeries.constantCoeff_subst_eq_zero (MaskCharts.pi_hasSubst (K := K) f)
      (MaskCharts.pi_constant f) (localShear_constantCoeff (K := K) f i))

/-- Each pulled-back local input has order at least one, as required for products. -/
theorem piPull_localShear_order (f : Fin 8) (i : Fin 7) :
    (1 : ℕ∞) ≤
      (MaskCharts.piPull f (localShear (K := K) f i : MvPowerSeries (Fin 7) K)).order :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (piPull_localShear_constantCoeff f i)

end

end IntegrableSystems.Variational.VBKP.ConjH.JLocalShear
