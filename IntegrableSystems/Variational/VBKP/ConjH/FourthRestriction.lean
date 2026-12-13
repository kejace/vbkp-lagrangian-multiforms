module

public import IntegrableSystems.Variational.VBKP.ConjH.BoundaryJetInjection
public import IntegrableSystems.Variational.VBKP.ConjH.WitnessBoundary

/-!
# Leading restriction of ambient boundaries in degree at least three

The homogeneous ambient kernel used for the dimension calculation has no
square-support hypothesis. Polynomial cubical exactness supplies that support:
every ambient cycle is an actual square differential. This identifies its
ordinary polynomial tuple with the cycles used by `WitnessBoundary`.

The local leading map first restricts along the nonlinear centered `rho`
chart and then extracts its homogeneous jet. Pulling this jet to the linear
star gives precisely the ambient linear restriction. The reconstruction
identity is inherited from `CubicRestriction`, where it is proved from the
actual identity `piPull_rhoPull` and homogeneous substitution.

Consequently the sole finite hypothesis needed for leading injectivity in
every degree at least three is injectivity of the semantic multiplier map
`JetRestriction.W`. In degree four this discharges the second input of
`BoundaryJetInjection.finrank_N4_ge`; the resulting bound still explicitly
retains W injectivity. No numerical certificate is imported or asserted here.

All face coordinates have increasing decimal mask order, and the seven free
coordinates exclude the local top mask seven. The ambient signs and square
incidences are those of the committed chart and square differential.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.FourthRestriction

noncomputable section

open MvPolynomial Finset
open FacePrimitiveSupport (InSquare SquareSupported)

variable {K : Type*} [Field K]

/-- Each of the six local slot embeddings has its image in a coordinate square. -/
theorem slotMask_inSquare (k : Fin 6) :
    InSquare (Finset.univ.image (SquarePullbacks.slotMask k)) := by
  fin_cases k <;> decide +kernel

/-- Renaming a polynomial on a square gives a square-supported face polynomial. -/
theorem squareSupported_rename (k : Fin 6) (p : MvPolynomial (Fin 4) K) :
    SquareSupported (rename (SquarePullbacks.slotMask k) p) := by
  classical
  intro e he
  apply (slotMask_inSquare k).mono
  intro v hv
  obtain ⟨i, hi⟩ := AmbientExact.polynomialSupported_rename
    (SquarePullbacks.slotMask k) p e he hv
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩

/-- The actual oriented ambient square differential has square support. -/
theorem squareSupported_D (m : AmbientExact.SquarePolynomials K) (f : Fin 8) :
    SquareSupported (AmbientExact.D m f) := by
  classical
  unfold AmbientExact.D
  apply BoundaryProlongation.squareSupported_sum
  intro q _
  apply BoundaryProlongation.squareSupported_add
  · split_ifs
    · exact BoundaryProlongation.squareSupported_smul
        (squareSupported_rename _ _) _
    · intro e he
      exact (he (by simp)).elim
  · split_ifs
    · exact BoundaryProlongation.squareSupported_smul
        (squareSupported_rename _ _) _
    · intro e he
      exact (he (by simp)).elim

/-- Homogeneous signed cancellation implies square support, without assuming
any tangent restriction or invoking a rank calculation. -/
theorem squareSupported_of_signedSum {d : ℕ} {P : AmbientExact.FacePolynomials K}
    (hh : ∀ f, (P f).IsHomogeneous d) (hs : AmbientExact.signedSum P = 0)
    (f : Fin 8) : SquareSupported (P f) := by
  obtain ⟨m, _, hm⟩ := AmbientExact.homogeneous_ambient_exact d P hh hs
  rw [← hm f]
  exact squareSupported_D m f

/-- Every homogeneous ambient kernel element is a cycle in the support-aware
representation required by the ambient injection theorem. -/
theorem blockPolynomials_cycle (d : ℕ)
    (p : AmbientBlocks.ambientKernel (K := K) d) :
    BoundaryProlongation.Cycle d (BoundaryJetInjection.blockPolynomials d p) := by
  have hh (f : Fin 8) :
      (BoundaryJetInjection.blockPolynomials d p f).IsHomogeneous d :=
    (p.val f).property
  have hs : AmbientExact.signedSum (BoundaryJetInjection.blockPolynomials d p) = 0 :=
    p.property
  exact BoundaryProlongation.cycle_of_signedSum hh
    (squareSupported_of_signedSum hh hs) hs

variable [CharZero K]

/-- Homogeneous local leading restriction in any degree, extracted after the
actual nonlinear local substitution. -/
def leadingRestriction (d : ℕ) : AmbientBlocks.ambientKernel (K := K) d →ₗ[K]
    BaseDimension.FaceBlock (K := K) d :=
  (BaseDimension.faceJet d).comp (BoundaryJetInjection.restrictBlock d)

/-- Each component is the ordinary homogeneous jet of the actual restriction. -/
theorem leadingRestriction_apply (d : ℕ)
    (p : AmbientBlocks.ambientKernel (K := K) d) (f : Fin 8) :
    (leadingRestriction d p f).val = HomogeneousJets.jet d
      (MaskCharts.rhoPull f ((p.val f).val : MvPowerSeries (Fin 8) K)) := rfl

/-- The same leading jet is evaluation on the linear local chart. -/
theorem leadingRestriction_eq_aeval (d : ℕ)
    (p : AmbientBlocks.ambientKernel (K := K) d) (f : Fin 8) :
    (leadingRestriction d p f).val =
      aeval (fun i ↦ HomogeneousJets.jet 1 (MaskCharts.rho f i)) (p.val f).val := by
  rw [leadingRestriction_apply, MaskCharts.rhoPull, MvPowerSeries.substAlgHom_apply]
  exact HomogeneousJets.jet_subst_homogeneous _ (MaskCharts.rho_constant f)
    (p.val f).property

/-- The fourth-degree map is exactly the committed map, with no change of
domain, target, coordinates, or normalization. -/
theorem leadingRestriction_four : leadingRestriction (K := K) 4 =
    BoundaryJetInjection.degreeFourLeading := rfl

/-- Pulling the leading local restriction to the common star gives the ambient
linear restriction of the original homogeneous polynomial. -/
theorem leadingRestriction_reconstruction (d : ℕ)
    (p : AmbientBlocks.ambientKernel (K := K) d) (f : Fin 8) :
    aeval (CubicRestriction.freeLinear
      (BoundaryProlongation.slopeMatrix (WitnessTangent.dx (K := K))) f)
      (leadingRestriction d p f).val =
    BoundaryProlongation.restriction WitnessTangent.dx
      (BoundaryJetInjection.blockPolynomials d p) f :=
  CubicRestriction.leading_rhoPull_reconstruction _
    WitnessBoundary.linearIdentification f (p.val f).property

/-- Local leading vanishing and ambient linear vanishing are equivalent.
The reverse implication uses the proved surjectivity of the free seven
coordinates at the actual witness. -/
theorem leadingRestriction_eq_zero_iff (d : ℕ)
    (p : AmbientBlocks.ambientKernel (K := K) d) :
    leadingRestriction d p = 0 ↔
      ∀ f, BoundaryProlongation.restriction WitnessTangent.dx
        (BoundaryJetInjection.blockPolynomials d p) f = 0 := by
  constructor
  · intro hp f
    rw [← leadingRestriction_reconstruction d p f, hp]
    exact map_zero _
  · intro hp
    funext f
    apply Subtype.ext
    change HomogeneousJets.jet d
      (MaskCharts.rhoPull f ((p.val f).val : MvPowerSeries (Fin 8) K)) = 0
    exact CubicRestriction.jet_rhoPull_eq_zero _ WitnessBoundary.linearIdentification
      WitnessBoundary.tangentSurjective f (p.val f).property (hp f)

/-- In every degree at least three, a zero local leading restriction forces
the entire ambient kernel element to vanish, assuming only W injectivity. -/
theorem eq_zero_of_leadingRestriction_eq_zero
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 3 ≤ d) (p : AmbientBlocks.ambientKernel (K := K) d)
    (hp : leadingRestriction d p = 0) : p = 0 := by
  have hz := WitnessBoundary.restriction_injective_tail hW hd
    (blockPolynomials_cycle d p) ((leadingRestriction_eq_zero_iff d p).mp hp)
  apply Subtype.ext
  funext f
  apply Subtype.ext
  exact congrFun hz f

/-- The leading local map on the genuine ambient kernel is injective in
every degree at least three, conditional only on the finite semantic W map. -/
theorem leadingRestriction_injective
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 3 ≤ d) : Function.Injective (leadingRestriction (K := K) d) := by
  intro p q hpq
  apply sub_eq_zero.mp
  apply eq_zero_of_leadingRestriction_eq_zero hW hd
  rw [map_sub, hpq, sub_self]

/-- The degree-four injectivity input of `BoundaryJetInjection` follows from
W injectivity; no separate fourth-degree assumption is required. -/
theorem degreeFourLeading_injective
    (hW : Function.Injective (JetRestriction.W (K := K))) :
    Function.Injective (BoundaryJetInjection.degreeFourLeading (K := K)) :=
  leadingRestriction_injective hW (d := 4) (by decide)

/-- The actual nonlinear positive-four-jet map is injective under W alone. -/
theorem boundaryJet_injective
    (hW : Function.Injective (JetRestriction.W (K := K))) :
    Function.Injective (BoundaryJetInjection.boundaryJet (K := K)) :=
  BoundaryJetInjection.boundaryJet_injective hW (degreeFourLeading_injective hW)

/-- The actual normalized boundary image receives an injection from all four
positive ambient blocks, with their original nonlinear restriction. -/
theorem boundaryJetToN4_injective
    (hW : Function.Injective (JetRestriction.W (K := K))) :
    Function.Injective (BoundaryJetInjection.boundaryJetToN4 (K := K)) :=
  BoundaryJetInjection.boundaryJetToN4_injective hW (degreeFourLeading_injective hW)

/-- The required lower bound on the actual nonlinear boundary four-jet image,
assuming only injectivity of the semantic W map. -/
theorem finrank_N4_ge
    (hW : Function.Injective (JetRestriction.W (K := K))) :
    1272 ≤ Module.finrank K (BaseDimension.N4 (K := K)) :=
  BoundaryJetInjection.finrank_N4_ge hW (degreeFourLeading_injective hW)

end

end IntegrableSystems.Variational.VBKP.ConjH.FourthRestriction
