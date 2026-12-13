module

public import IntegrableSystems.Variational.VBKP.ConjH.LowerPivots
public import IntegrableSystems.Variational.VBKP.ConjH.ProjectedClosure
public import IntegrableSystems.Variational.VBKP.ConjH.FiniteReduction
public import IntegrableSystems.Variational.VBKP.ConjH.SelectedRankBounds

/-!
# Complementary quartic pivots in the actual closure maps

The lower faces give a 649-dimensional subspace of exact homogeneous
quartic closures. Their fifth jets vanish, so their tested first corrections
vanish for arbitrary tests. A linear map on star polynomials that kills the
missing-bit span therefore separates these pivots from selected upper inputs.

The selected inputs in this module are actual homogeneous seven-variable
face blocks. Their columns are evaluated using the committed symbol and
ordinary first correction. No row construction, column construction, numerical
witness, or identification with a stored integer matrix is asserted here.

A rank bound of 299 on the 311 selected symbol rows gives symbol rank at
least 948. Rank 335 on the combined symbol and correction-test rows gives
projected quartic rank at least 984. An alternative interface uses linear
independence of the 335 pairs, avoiding any convention for padding zero rows.
The only annihilation hypothesis concerns the missing-bit span; annihilation
of the fifth symbol is not needed for these rank lower bounds.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.QuarticPivots

open MvPolynomial Module

variable {K : Type*} [Field K]

/-- Star polynomials retain the eleven increasing decimal-mask coordinates. -/
abbrev StarPolynomial := MvPolynomial (Fin 11) K

/-- The actual homogeneous quartic face inputs, in increasing local mask order. -/
abbrev QuarticInputs := BaseDimension.FaceBlock (K := K) 4

/-- The polynomial embedding of an extracted single lower-face block is exact. -/
theorem blockSeries_faceJet_singleFace (d : ℕ) (l : Fin 4)
    (p : MvPolynomial (Fin 7) K) (hp : p.IsHomogeneous d) :
    ProjectedClosure.blockSeries d
      (BaseDimension.faceJet d (LowerPivots.singleFace l p)) =
        LowerPivots.singleFace l p := by
  classical
  funext f
  change (HomogeneousJets.jet d (LowerPivots.singleFace l p f) :
    MvPowerSeries (Fin 7) K) = _
  by_cases hf : f = LowerPivots.lowerFace l
  · simp only [LowerPivots.singleFace, ite_eq_left hf]
    rw [← MvPolynomial.coe_smul, HomogeneousJets.jet_coe
      ((homogeneousSubmodule (Fin 7) K d).smul_mem _ hp)]
  · simp only [LowerPivots.singleFace, ite_eq_right hf, map_zero, coe_zero]

/-- Lower homogeneous inputs stay unchanged under extraction and inclusion. -/
theorem blockSeries_faceJet_lowerSeries (d : ℕ)
    (q : LowerPivots.LowerInputs (K := K) d) :
    ProjectedClosure.blockSeries d
      (BaseDimension.faceJet d (LowerPivots.lowerSeries d q)) =
        LowerPivots.lowerSeries d q := by
  rw [LowerPivots.lowerSeries_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact blockSeries_faceJet_singleFace d l (q l).val (q l).property

/-- Every missing-bit polynomial has a genuine homogeneous face-block lift
whose full formal closure is exactly that polynomial. -/
theorem missingSpan_block_lift {d : ℕ} {p : StarPolynomial (K := K)}
    (hp : p ∈ LowerPivots.missingSpan d) :
    ∃ h : BaseDimension.FaceBlock (K := K) d,
      WebSymbols.closure (ProjectedClosure.blockSeries d h) =
        (p : MvPowerSeries (Fin 11) K) := by
  obtain ⟨q, hq⟩ := LowerPivots.missingSpan_actual_lift hp
  refine ⟨BaseDimension.faceJet d (LowerPivots.lowerSeries d q), ?_⟩
  rw [blockSeries_faceJet_lowerSeries, hq]

/-- The lower coordinate span lies in the actual homogeneous symbol image. -/
theorem missingSpan_le_range_symbol (d : ℕ) :
    LowerPivots.missingSpan (K := K) d ≤ (QuarticBase.symbol d).range := by
  intro p hp
  obtain ⟨h, hh⟩ := missingSpan_block_lift hp
  refine ⟨h, ?_⟩
  change WebSymbols.s (fun f ↦ (h f).val) = p
  rw [← ProjectedClosure.jet_closure_blockSeries, hh,
    HomogeneousJets.jet_coe (LowerPivots.missingSpan_homogeneous d hp)]

/-- Lower quartic pivots have zero tested correction for every choice of tests.
This is proved from exact formal closure, without a test-annihilation premise. -/
theorem missingSpan_projectedQuartic_lift
    (tests : StarPolynomial (K := K) →ₗ[K] (Fin 37 → K))
    {p : StarPolynomial (K := K)} (hp : p ∈ LowerPivots.missingSpan 4) :
    ∃ h : QuarticInputs (K := K),
      FiniteReduction.projectedQuartic tests h = (p, 0) := by
  obtain ⟨h, hh⟩ := missingSpan_block_lift hp
  refine ⟨h, Prod.ext ?_ ?_⟩
  · change WebSymbols.s (fun f ↦ (h f).val) = p
    rw [← ProjectedClosure.jet_closure_blockSeries, hh,
      HomogeneousJets.jet_coe (LowerPivots.missingSpan_homogeneous 4 hp)]
  · change tests (WebSymbols.c (fun f ↦ (h f).val)) = 0
    rw [← ProjectedClosure.jet_closure_blockSeries_next, hh,
      HomogeneousJets.jet_coe_of_ne
        (LowerPivots.missingSpan_homogeneous 4 hp) (by decide : 5 ≠ 4), map_zero]

/-! The dimension argument takes place inside the finite-dimensional range
of a face-block map. The ambient polynomial codomain need not be finite. -/

private theorem add_finrank_le_of_killed_lift
    {V W U S : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    [AddCommGroup S] [Module K S] [FiniteDimensional K V]
    (A : V →ₗ[K] W) (P : W →ₗ[K] U) (L : S →ₗ[K] W)
    (hi : Function.Injective L) (hr : ∀ s, L s ∈ A.range)
    (hz : ∀ s, P (L s) = 0) :
    finrank K S + finrank K (P.comp A).range ≤ finrank K A.range := by
  let Q : A.range →ₗ[K] U := P.comp A.range.subtype
  let I : S →ₗ[K] Q.ker :=
    (L.codRestrict A.range hr).codRestrict Q.ker (fun s ↦ hz s)
  have hI : Function.Injective I := by
    intro s t h
    exact hi (congrArg (fun x : Q.ker ↦ x.val.val) h)
  have hdim := LinearMap.finrank_le_finrank_of_injective hI
  have hnull := Q.finrank_range_add_finrank_ker
  have he : Q.range = (P.comp A).range := by
    ext u
    constructor
    · rintro ⟨⟨w, v, hv⟩, hu⟩
      change P w = u at hu
      exact ⟨v, by change P (A v) = u; rw [hv]; exact hu⟩
    · rintro ⟨v, hv⟩
      exact ⟨⟨A v, ⟨v, rfl⟩⟩, hv⟩
  rw [he] at hnull
  omega

private theorem columns_rank_le
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {m ι : Type*} [Fintype m] [Fintype ι]
    (A : V →ₗ[K] (m → K)) (inputs : ι → V) :
    (Matrix.of fun i j ↦ A (inputs j) i).rank ≤ finrank K A.range := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact ⟨inputs j, rfl⟩

/-- Selected actual quartic symbol columns after the arbitrary 311-row map. -/
def symbolColumns (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (inputs : Fin 335 → QuarticInputs (K := K)) : Matrix (Fin 311) (Fin 335) K :=
  fun i j ↦ quarticRows (QuarticBase.symbol 4 (inputs j)) i

/-- Combined selected symbol rows and tested first corrections, as pairs. -/
def projectedRows (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K)) :
    StarPolynomial (K := K) × (Fin 37 → K) →ₗ[K]
      (Fin 311 → K) × (Fin 37 → K) :=
  quarticRows.prodMap (LinearMap.id : (Fin 37 → K) →ₗ[K] (Fin 37 → K))

/-- The two selected row blocks packed without the 55 zero cubic rows. -/
def packedRows (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K)) :
    StarPolynomial (K := K) × (Fin 37 → K) →ₗ[K] (Fin 311 ⊕ Fin 37 → K) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 311) (Fin 37) K K).symm.toLinearMap.comp
    (projectedRows quarticRows)

/-- Actual selected quartic columns with their two row blocks. -/
def projectedColumns
    (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (tests : StarPolynomial (K := K) →ₗ[K] (Fin 37 → K))
    (inputs : Fin 335 → QuarticInputs (K := K)) :
    Matrix (Fin 311 ⊕ Fin 37) (Fin 335) K :=
  fun i j ↦ packedRows quarticRows (FiniteReduction.projectedQuartic tests (inputs j)) i

/-- Complementary missing-bit pivots add 649 to the selected symbol rank. -/
theorem symbol_rank_ge_add
    (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (hkill : ∀ p ∈ LowerPivots.missingSpan 4, quarticRows p = 0)
    (inputs : Fin 335 → QuarticInputs (K := K)) :
    649 + (symbolColumns quarticRows inputs).rank ≤
      finrank K (QuarticBase.symbol (K := K) 4).range := by
  have h := add_finrank_le_of_killed_lift (QuarticBase.symbol 4) quarticRows
    (LowerPivots.missingSpan (K := K) 4).subtype Subtype.val_injective
    (fun p ↦ missingSpan_le_range_symbol 4 p.property)
    (fun p ↦ hkill p.val p.property)
  rw [LowerPivots.finrank_missingSpan_four] at h
  have hc : (symbolColumns quarticRows inputs).rank ≤
      finrank K (quarticRows.comp (QuarticBase.symbol 4)).range :=
    columns_rank_le (quarticRows.comp (QuarticBase.symbol 4)) inputs
  omega

/-- The finite 299-rank symbol hypothesis gives the required rank 948. -/
theorem symbol_rank_ge
    (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (hkill : ∀ p ∈ LowerPivots.missingSpan 4, quarticRows p = 0)
    (inputs : Fin 335 → QuarticInputs (K := K))
    (hrank : 299 ≤ (symbolColumns quarticRows inputs).rank) :
    948 ≤ finrank K (QuarticBase.symbol (K := K) 4).range := by
  have h := symbol_rank_ge_add quarticRows hkill inputs
  omega

/-- Missing-bit quartics are complementary to every independent projected
family, even though the tests themselves need not kill the fifth symbol. -/
theorem projectedQuartic_rank_ge_add
    (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (hkill : ∀ p ∈ LowerPivots.missingSpan 4, quarticRows p = 0)
    (tests : StarPolynomial (K := K) →ₗ[K] (Fin 37 → K))
    (inputs : Fin 335 → QuarticInputs (K := K)) :
    649 + (projectedColumns quarticRows tests inputs).rank ≤
      finrank K (FiniteReduction.projectedQuartic tests).range := by
  let L : LowerPivots.missingSpan (K := K) 4 →ₗ[K]
      StarPolynomial (K := K) × (Fin 37 → K) :=
    (LinearMap.inl K _ _).comp (LowerPivots.missingSpan 4).subtype
  have hi : Function.Injective L := by
    intro p q he
    exact Subtype.ext (congrArg Prod.fst he)
  have hr : ∀ p, L p ∈ (FiniteReduction.projectedQuartic tests).range := by
    intro p
    exact missingSpan_projectedQuartic_lift tests p.property
  have hz : ∀ p, packedRows quarticRows (L p) = 0 := by
    intro p
    change (LinearEquiv.sumArrowLequivProdArrow (Fin 311) (Fin 37) K K).symm
      (quarticRows p.val, 0) = 0
    rw [hkill p.val p.property]
    exact map_zero _
  have h := add_finrank_le_of_killed_lift (FiniteReduction.projectedQuartic tests)
    (packedRows quarticRows) L hi hr hz
  rw [LowerPivots.finrank_missingSpan_four] at h
  have hc : (projectedColumns quarticRows tests inputs).rank ≤
      finrank K ((packedRows quarticRows).comp
        (FiniteReduction.projectedQuartic tests)).range :=
    columns_rank_le
      ((packedRows quarticRows).comp (FiniteReduction.projectedQuartic tests)) inputs
  omega

/-- Full rank of the 335 selected paired columns gives projected rank 984. -/
theorem projectedQuartic_rank_ge
    (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (hkill : ∀ p ∈ LowerPivots.missingSpan 4, quarticRows p = 0)
    (tests : StarPolynomial (K := K) →ₗ[K] (Fin 37 → K))
    (inputs : Fin 335 → QuarticInputs (K := K))
    (hrank : 335 ≤ (projectedColumns quarticRows tests inputs).rank) :
    984 ≤ finrank K (FiniteReduction.projectedQuartic tests).range := by
  have h := projectedQuartic_rank_ge_add quarticRows hkill tests inputs
  omega

/-- Independence of pairs is equivalent to full rank after packing the two
row blocks. This interface does not require choosing padded zero rows. -/
theorem projectedColumns_rank_of_independent
    (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (tests : StarPolynomial (K := K) →ₗ[K] (Fin 37 → K))
    (inputs : Fin 335 → QuarticInputs (K := K))
    (hi : LinearIndependent K (fun j ↦ projectedRows quarticRows
      (FiniteReduction.projectedQuartic tests (inputs j)))) :
    (projectedColumns quarticRows tests inputs).rank = 335 := by
  let E := LinearEquiv.sumArrowLequivProdArrow (Fin 311) (Fin 37) K K
  have hli := hi.map' E.symm.toLinearMap (LinearMap.ker_eq_bot.mpr E.symm.injective)
  have he : E.symm.toLinearMap ∘ (fun j ↦ projectedRows quarticRows
      (FiniteReduction.projectedQuartic tests (inputs j))) =
        (projectedColumns quarticRows tests inputs).col := by
    rfl
  rw [he] at hli
  rw [Matrix.rank_eq_finrank_span_cols]
  simpa only [Fintype.card_fin] using finrank_span_eq_card hli

/-- The 335 selected pairs can be supplied as an independent family instead
of a matrix rank hypothesis. All correction values are the actual ones. -/
theorem projectedQuartic_rank_ge_of_independent
    (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (hkill : ∀ p ∈ LowerPivots.missingSpan 4, quarticRows p = 0)
    (tests : StarPolynomial (K := K) →ₗ[K] (Fin 37 → K))
    (inputs : Fin 335 → QuarticInputs (K := K))
    (hi : LinearIndependent K (fun j ↦ projectedRows quarticRows
      (FiniteReduction.projectedQuartic tests (inputs j)))) :
    984 ≤ finrank K (FiniteReduction.projectedQuartic tests).range := by
  apply projectedQuartic_rank_ge quarticRows hkill tests inputs
  exact (projectedColumns_rank_of_independent quarticRows tests inputs hi).ge

/-- The two quartic bounds needed by the finite reduction, with exactly the
selected finite rank hypotheses and the lower-span annihilation premise. -/
theorem quartic_rank_bounds
    (quarticRows : StarPolynomial (K := K) →ₗ[K] (Fin 311 → K))
    (hkill : ∀ p ∈ LowerPivots.missingSpan 4, quarticRows p = 0)
    (tests : StarPolynomial (K := K) →ₗ[K] (Fin 37 → K))
    (inputs : Fin 335 → QuarticInputs (K := K))
    (hsymbol : 299 ≤ (symbolColumns quarticRows inputs).rank)
    (hprojected : 335 ≤ (projectedColumns quarticRows tests inputs).rank) :
    948 ≤ finrank K (QuarticBase.symbol (K := K) 4).range ∧
      984 ≤ finrank K (FiniteReduction.projectedQuartic tests).range :=
  ⟨symbol_rank_ge quarticRows hkill inputs hsymbol,
    projectedQuartic_rank_ge quarticRows hkill tests inputs hprojected⟩

end IntegrableSystems.Variational.VBKP.ConjH.QuarticPivots
