module

public import IntegrableSystems.Variational.VBKP.ConjH.LowerPivots
public import IntegrableSystems.Variational.VBKP.ConjH.ProjectedClosure
public import IntegrableSystems.Variational.VBKP.ConjH.QuarticBase

/-!
# The 1360 pivots of actual projected closure

The output filtration first removes its linear row, then its quadratic row.
Rank-nullity gives eleven and sixty-six pivots from the actual low symbols.
Inside the remaining output subspace, the exact lower-face construction gives
231 cubic and 649 quartic pivots. Their outputs have no other components.
A linear projection killing these two pure blocks detects 403 additional
independent outputs of actual positive jets. A third application of
rank-nullity adds these contributions, giving 1360 pivots in total.

All maps here use the committed formal substitution defining projected closure.
The tests may be arbitrary: annihilation of the fifth symbol belongs to the
separate argument that projected closure vanishes on closed inputs. This rank
argument requires neither that property nor a separate quartic symbol bound.
The only rank assumptions are the degree-one and degree-two actual symbol
bounds and independence of the projected images of the specified 403 inputs.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.ClosurePivots

open Module

variable {K : Type*} [Field K]

section RankNullity

variable {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A subspace killed by an observation contributes its whole dimension in
addition to the observed rank. Only the source subspace must be finite. -/
theorem observed_rank_add_kernel_subspace
    (S T : Submodule K V) [Module.Finite K S] [Module.Finite K T]
    (q : V →ₗ[K] W) (hTS : T ≤ S) (hz : ∀ t ∈ T, q t = 0) :
    finrank K (LinearMap.range (q.domRestrict S)) + finrank K T ≤ finrank K S := by
  let inclusion : T →ₗ[K] LinearMap.ker (q.domRestrict S) :=
    { toFun := fun t => ⟨⟨t.val, hTS t.property⟩, hz t.val t.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective inclusion := by
    intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.val) h)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  have hn := (q.domRestrict S).finrank_range_add_finrank_ker
  omega

/-- Independent values lying in an observed range give a numerical lower bound
without requiring a basis for the ambient, possibly infinite, output space. -/
theorem card_le_observed_rank {n : ℕ} (S : Submodule K V)
    [Module.Finite K S] (q : V →ₗ[K] W) (b : Fin n → V)
    (hb : ∀ i, b i ∈ S) (hi : LinearIndependent K (fun i => q (b i))) :
    n ≤ finrank K (LinearMap.range (q.domRestrict S)) := by
  have hle : Submodule.span K (Set.range (fun i => q (b i))) ≤
      LinearMap.range (q.domRestrict S) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨b i, hb i⟩, rfl⟩
  have hd := Submodule.finrank_mono hle
  simpa only [finrank_span_eq_card hi, Fintype.card_fin] using hd

end RankNullity

/-- Read the first ordinary homogeneous closure block. -/
def firstBlock : ProjectedClosure.Output K →ₗ[K] ProjectedClosure.StarPolynomial K :=
  LinearMap.fst K _ _

/-- Read the second ordinary homogeneous closure block. -/
def secondBlock : ProjectedClosure.Output K →ₗ[K] ProjectedClosure.StarPolynomial K :=
  (LinearMap.fst K _ _).comp (LinearMap.snd K _ _)

/-- The actual image, before removing any observed output. -/
abbrev closureRange (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K)) :=
  LinearMap.range (ProjectedClosure.projectedClosure tests)

/-- Actual outputs with zero first block. -/
def linearKernel (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    Submodule K (ProjectedClosure.Output K) :=
  closureRange tests ⊓ LinearMap.ker firstBlock

/-- Actual outputs with zero first and second blocks. -/
def quadraticKernel (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    Submodule K (ProjectedClosure.Output K) :=
  linearKernel tests ⊓ LinearMap.ker secondBlock

/-- The first filtered image is finite even though star polynomials are not. -/
instance linearKernelFinite
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    Module.Finite K (linearKernel tests) :=
  Module.Finite.of_injective
    (Submodule.inclusion (show linearKernel tests ≤ closureRange tests from inf_le_left))
    (Submodule.inclusion_injective _)

/-- The second filtered image is finite by its inclusion in the first. -/
instance quadraticKernelFinite
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    Module.Finite K (quadraticKernel tests) :=
  Module.Finite.of_injective
    (Submodule.inclusion (show quadraticKernel tests ≤ linearKernel tests from inf_le_left))
    (Submodule.inclusion_injective _)

/-- Missing-span polynomials form a finite subspace of one homogeneous block. -/
instance missingSpanFinite (d : ℕ) :
    Module.Finite K (LowerPivots.missingSpan (K := K) d) :=
  Module.Finite.of_injective
    (Submodule.inclusion (show LowerPivots.missingSpan (K := K) d ≤
      MvPolynomial.homogeneousSubmodule (Fin 11) K d from
        fun _ hp => LowerPivots.missingSpan_homogeneous d hp))
    (Submodule.inclusion_injective _)

/-- Pure cubic and quartic lower-face outputs, including their zero test block. -/
def pureOutput :
    (LowerPivots.missingSpan (K := K) 3 × LowerPivots.missingSpan (K := K) 4) →ₗ[K]
      ProjectedClosure.Output K where
  toFun p := (0, 0, p.1.val, p.2.val, 0)
  map_add' p q := by simp
  map_smul' a p := by simp

/-- The two polynomial components retain both lower-face inputs. -/
theorem pureOutput_injective : Function.Injective (pureOutput (K := K)) := by
  intro p q h
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun z => z.2.2.1) h)
  · exact Subtype.ext (congrArg (fun z => z.2.2.2.1) h)

/-- The pure lower-face output space has dimension 231 + 649. -/
theorem finrank_pureOutput :
    finrank K (LinearMap.range (pureOutput (K := K))) = 880 := by
  rw [LinearMap.finrank_range_of_inj pureOutput_injective, finrank_prod,
    LowerPivots.finrank_missingSpan_three, LowerPivots.finrank_missingSpan_four]

/-- Extracting and reinserting a homogeneous single lower-face input is exact. -/
theorem blockSeries_faceJet_singleFace (d : ℕ) (l : Fin 4)
    (p : AmbientBlocks.Homogeneous (K := K) 7 d) :
    ProjectedClosure.blockSeries d
      (BaseDimension.faceJet d (LowerPivots.singleFace l p.val)) =
        LowerPivots.singleFace l p.val := by
  ext f e
  change MvPowerSeries.coeff e
    (HomogeneousJets.jet d (LowerPivots.singleFace l p.val f) :
      MvPowerSeries (Fin 7) K) = _
  by_cases hf : f = LowerPivots.lowerFace l
  · simp [LowerPivots.singleFace, hf, map_smul, HomogeneousJets.jet_coe p.property]
  · simp [LowerPivots.singleFace, hf]

/-- The sum of lower-face homogeneous inputs is still exactly a single block. -/
theorem blockSeries_faceJet_lowerSeries (d : ℕ)
    (p : LowerPivots.LowerInputs (K := K) d) :
    ProjectedClosure.blockSeries d (BaseDimension.faceJet d (LowerPivots.lowerSeries d p)) =
      LowerPivots.lowerSeries d p := by
  rw [LowerPivots.lowerSeries_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact blockSeries_faceJet_singleFace d l (p l)

/-- Every lower-face polynomial of positive degree through four has an actual
positive-jet input whose projected output is read from that polynomial alone. -/
theorem missingSpan_projected_lift
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 4)
    (p : LowerPivots.missingSpan (K := K) d) :
    ∃ j : BaseDimension.PositiveJets K,
      ProjectedClosure.projectedClosure tests j =
        ProjectedClosure.readClosure tests (p.val : MvPowerSeries (Fin 11) K) := by
  obtain ⟨q, hq⟩ := LowerPivots.missingSpan_actual_lift p.property
  refine ⟨ProjectedClosure.singleDegree d (BaseDimension.faceJet d
    (LowerPivots.lowerSeries d q)), ?_⟩
  rw [ProjectedClosure.projectedClosure_singleDegree tests hd hd',
    blockSeries_faceJet_lowerSeries, hq]

/-- Cubic missing-span polynomials give pure cubic outputs, with zero tests. -/
theorem pureCubic_mem_range
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (p : LowerPivots.missingSpan (K := K) 3) :
    (0, 0, p.val, 0, 0) ∈ closureRange tests := by
  obtain ⟨j, hj⟩ := missingSpan_projected_lift tests (by omega : 1 ≤ 3)
    (by omega : 3 ≤ 4) p
  refine ⟨j, hj.trans ?_⟩
  rw [ProjectedClosure.readClosure_apply]
  have hp := LowerPivots.missingSpan_homogeneous 3 p.property
  simp [HomogeneousJets.jet_coe hp, HomogeneousJets.jet_coe_of_ne hp]

/-- Quartic missing-span polynomials give pure quartic outputs, with zero tests. -/
theorem pureQuartic_mem_range
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (p : LowerPivots.missingSpan (K := K) 4) :
    (0, 0, 0, p.val, 0) ∈ closureRange tests := by
  obtain ⟨j, hj⟩ := missingSpan_projected_lift tests (by omega : 1 ≤ 4)
    (by omega : 4 ≤ 4) p
  refine ⟨j, hj.trans ?_⟩
  rw [ProjectedClosure.readClosure_apply]
  have hp := LowerPivots.missingSpan_homogeneous 4 p.property
  simp [HomogeneousJets.jet_coe hp, HomogeneousJets.jet_coe_of_ne hp]

/-- Both pure lower-face spaces lie in the actual image with the low rows zero. -/
theorem pureOutput_le_quadraticKernel
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    LinearMap.range (pureOutput (K := K)) ≤ quadraticKernel tests := by
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change _ ∈ closureRange tests
    have h3 := pureCubic_mem_range tests p.1
    have h4 := pureQuartic_mem_range tests p.2
    convert (closureRange tests).add_mem h3 h4 using 1; simp [pureOutput]
  · change firstBlock (pureOutput p) = 0
    rfl
  · change secondBlock (pureOutput p) = 0
    rfl

/-- Killing the two pure blocks kills their whole 880-dimensional output space. -/
theorem projection_pureOutput_eq_zero
    (P : ProjectedClosure.Output K →ₗ[K] (Fin 403 → K))
    (h3 : ∀ p : LowerPivots.missingSpan (K := K) 3, P (0, 0, p.val, 0, 0) = 0)
    (h4 : ∀ p : LowerPivots.missingSpan (K := K) 4, P (0, 0, 0, p.val, 0) = 0)
    (z : ProjectedClosure.Output K) (hz : z ∈ LinearMap.range pureOutput) : P z = 0 := by
  obtain ⟨p, rfl⟩ := hz
  have he : pureOutput p = (0, 0, p.1.val, 0, 0) + (0, 0, 0, p.2.val, 0) := by
    simp [pureOutput]
  rw [he, map_add, h3, h4, add_zero]

/-- The linear symbol is contained in the first observed actual output range. -/
theorem symbol_one_le_first_range
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    LinearMap.range (QuarticBase.symbol (K := K) 1) ≤
      LinearMap.range (firstBlock.domRestrict (closureRange tests)) := by
  rintro _ ⟨h, rfl⟩
  refine ⟨⟨ProjectedClosure.projectedClosure tests (ProjectedClosure.singleDegree 1 h),
    ⟨ProjectedClosure.singleDegree 1 h, rfl⟩⟩, ?_⟩
  change (ProjectedClosure.projectedClosure tests (ProjectedClosure.singleDegree 1 h)).1 = _
  rw [ProjectedClosure.projectedClosure_linear]
  rfl

/-- Quadratic inputs have zero first row and expose their actual quadratic symbol. -/
theorem symbol_two_le_second_range
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    LinearMap.range (QuarticBase.symbol (K := K) 2) ≤
      LinearMap.range (secondBlock.domRestrict (linearKernel tests)) := by
  rintro _ ⟨h, rfl⟩
  have hz : firstBlock
      (ProjectedClosure.projectedClosure tests (ProjectedClosure.singleDegree 2 h)) = 0 := by
    rw [ProjectedClosure.projectedClosure_quadratic]
    rfl
  refine ⟨⟨ProjectedClosure.projectedClosure tests (ProjectedClosure.singleDegree 2 h),
    ⟨⟨ProjectedClosure.singleDegree 2 h, rfl⟩, hz⟩⟩, ?_⟩
  change (ProjectedClosure.projectedClosure tests (ProjectedClosure.singleDegree 2 h)).2.1 = _
  rw [ProjectedClosure.projectedClosure_quadratic]
  rfl

/-- The first two rank-nullity steps contribute all 77 low-degree pivots while
retaining the complete actual high-order output interactions. -/
theorem low_pivots_add_quadraticKernel_le
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h1 : 11 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 1)))
    (h2 : 66 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 2))) :
    77 + finrank K (quadraticKernel tests) ≤ finrank K (closureRange tests) := by
  have ho1 := h1.trans (Submodule.finrank_mono (symbol_one_le_first_range tests))
  have ho2 := h2.trans (Submodule.finrank_mono (symbol_two_le_second_range tests))
  have hn1 := observed_rank_add_kernel_subspace
    (closureRange tests) (linearKernel tests) firstBlock inf_le_left
    (fun _ hz => hz.2)
  have hn2 := observed_rank_add_kernel_subspace
    (linearKernel tests) (quadraticKernel tests) secondBlock inf_le_left
    (fun _ hz => hz.2)
  calc
    77 + finrank K (quadraticKernel tests) =
        11 + (66 + finrank K (quadraticKernel tests)) := by omega
    _ ≤ 11 + (finrank K (LinearMap.range (secondBlock.domRestrict (linearKernel tests))) +
        finrank K (quadraticKernel tests)) := Nat.add_le_add_left
          (Nat.add_le_add_right ho2 _) _
    _ ≤ 11 + finrank K (linearKernel tests) := Nat.add_le_add_left hn2 _
    _ ≤ finrank K (LinearMap.range (firstBlock.domRestrict (closureRange tests))) +
        finrank K (linearKernel tests) := Nat.add_le_add_right ho1 _
    _ ≤ finrank K (closureRange tests) := hn1

/-- The third rank-nullity step adds the 403 detected columns to all 880 pure
lower-face pivots. The inputs may contain arbitrary low-degree face blocks. -/
theorem high_pivots_le_quadraticKernel
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (P : ProjectedClosure.Output K →ₗ[K] (Fin 403 → K))
    (h3 : ∀ p : LowerPivots.missingSpan (K := K) 3, P (0, 0, p.val, 0, 0) = 0)
    (h4 : ∀ p : LowerPivots.missingSpan (K := K) 4, P (0, 0, 0, p.val, 0) = 0)
    (inputs : Fin 403 → BaseDimension.PositiveJets K)
    (hz1 : ∀ i, (ProjectedClosure.projectedClosure tests (inputs i)).1 = 0)
    (hz2 : ∀ i, (ProjectedClosure.projectedClosure tests (inputs i)).2.1 = 0)
    (hi : LinearIndependent K
      (fun i => P (ProjectedClosure.projectedClosure tests (inputs i)))) :
    1283 ≤ finrank K (quadraticKernel tests) := by
  have hm (i : Fin 403) :
      ProjectedClosure.projectedClosure tests (inputs i) ∈ quadraticKernel tests :=
    ⟨⟨⟨inputs i, rfl⟩, hz1 i⟩, hz2 i⟩
  have ho := card_le_observed_rank (quadraticKernel tests) P
    (fun i => ProjectedClosure.projectedClosure tests (inputs i)) hm hi
  have hn := observed_rank_add_kernel_subspace
    (quadraticKernel tests) (LinearMap.range pureOutput) P
    (pureOutput_le_quadraticKernel tests) (projection_pureOutput_eq_zero P h3 h4)
  rw [finrank_pureOutput] at hn
  omega

/-- Rank at least 1360 of actual projected closure, from precisely the two low
symbol bounds, the pure-block annihilation, and 403 independent detected inputs.
No annihilation assumption on the fifth-degree tests is needed for this bound. -/
theorem rank_projectedClosure
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h1 : 11 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 1)))
    (h2 : 66 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 2)))
    (P : ProjectedClosure.Output K →ₗ[K] (Fin 403 → K))
    (h3 : ∀ p : LowerPivots.missingSpan (K := K) 3, P (0, 0, p.val, 0, 0) = 0)
    (h4 : ∀ p : LowerPivots.missingSpan (K := K) 4, P (0, 0, 0, p.val, 0) = 0)
    (inputs : Fin 403 → BaseDimension.PositiveJets K)
    (hz1 : ∀ i, (ProjectedClosure.projectedClosure tests (inputs i)).1 = 0)
    (hz2 : ∀ i, (ProjectedClosure.projectedClosure tests (inputs i)).2.1 = 0)
    (hi : LinearIndependent K
      (fun i => P (ProjectedClosure.projectedClosure tests (inputs i)))) :
    1360 ≤ finrank K (LinearMap.range (ProjectedClosure.projectedClosure tests)) := by
  have hl := low_pivots_add_quadraticKernel_le tests h1 h2
  have hh := high_pivots_le_quadraticKernel tests P h3 h4 inputs hz1 hz2 hi
  calc
    1360 = 77 + 1283 := rfl
    _ ≤ 77 + finrank K (quadraticKernel tests) := Nat.add_le_add_left hh _
    _ ≤ finrank K (closureRange tests) := hl

end IntegrableSystems.Variational.VBKP.ConjH.ClosurePivots
