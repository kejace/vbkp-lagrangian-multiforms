module

public import IntegrableSystems.Variational.VBKP.ConjH.BoundaryProlongation
public import IntegrableSystems.Variational.VBKP.ConjH.WitnessTangent
public import IntegrableSystems.Variational.VBKP.ConjH.CubicRestriction

/-!
# Boundary prolongation at the actual BKP witness

The tangent matrix, ordinary face normals and linear chart jets are identified
with the committed integer data. Consequently the sole finite input to
injectivity and unique boundary prolongation is injectivity of the semantic
map `JetRestriction.W`. No rank certificate is asserted in this module.

`B d` is the submodule of global eleven-variable polynomial tuples obtained
by simultaneous linear restriction of square-supported ambient cycles of
degree `d`. Its definition uses the actual witness differential. Membership
is stable under ordinary partial differentiation. In degrees at least five,
homogeneous membership follows from membership of all coordinate partials,
conditional only on the same finite injectivity input.

Faces, star coordinates, local free coordinates and orientations retain the
increasing-mask conventions of `MaskCharts`.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.WitnessBoundary

open MvPolynomial Finset
open BoundaryProlongation (Cycle FaceTuple)

noncomputable section

variable {K : Type*} [Field K]

/-- Tuples of polynomials in the eleven actual global star variables. -/
abbrev StarTuple (K : Type*) [CommSemiring K] := Fin 8 → MvPolynomial (Fin 11) K

/-- The actual tangent matrix is the transpose of the cast integer row table. -/
theorem slopeMatrix_eq_rowCoeff (a : Fin 11) (v : Fin 16) :
    BoundaryProlongation.slopeMatrix (WitnessTangent.dx (K := K)) a v =
      (WitnessTangent.rowCoeff v a : K) := by
  classical
  simp [BoundaryProlongation.slopeMatrix, WitnessTangent.dx_apply_sum,
    Pi.single_apply, mul_ite]

/-- Equality of matrices, with the star index first and the vertex index second. -/
theorem slopeMatrix_eq :
    BoundaryProlongation.slopeMatrix (WitnessTangent.dx (K := K)) =
      fun a v => (WitnessTangent.rowCoeff v a : K) := by
  funext a v
  exact slopeMatrix_eq_rowCoeff a v

/-- The ordinary normal in the restriction argument is the committed normal. -/
theorem faceNormal_eq_slope (f : Fin 8) :
    CubicRestriction.faceNormal (K := K) f = WitnessTangent.slope f := by
  funext i
  fin_cases i <;>
    simp [CubicRestriction.faceNormal, WitnessTangent.slope, ChartEntries.slope,
      ChartEntries.pointInt_cast]

/-- Each linear coordinate polynomial is exactly the cast committed chart row. -/
theorem linearCoordinates_eq_cast (v : Fin 16) :
    NormalPowers.linearCoordinates
        (BoundaryProlongation.slopeMatrix (WitnessTangent.dx (K := K))) v =
      ChartEntries.cast (ChartEntries.linear v) := by
  rw [WitnessTangent.cast_linear_eq_sum]
  simp only [NormalPowers.linearCoordinates, slopeMatrix_eq_rowCoeff]

/-- Linear jet identification at the actual rational witness. -/
theorem linearIdentification :
    CubicRestriction.LinearIdentification
      (BoundaryProlongation.slopeMatrix (WitnessTangent.dx (K := K))) := by
  intro v
  rw [linearCoordinates_eq_cast]
  apply MvPolynomial.coe_injective
  rw [HomogeneousJets.coe_jet, ChartEntries.x_component_one]
  rfl

variable [CharZero K]

/-- Every vector in an actual face tangent hyperplane lifts to the common star. -/
theorem tangentSurjective :
    CubicRestriction.TangentSurjective
      (BoundaryProlongation.slopeMatrix (WitnessTangent.dx (K := K))) := by
  intro f t ht
  have heq : ∑ i, WitnessTangent.slope f i * t i = 0 := by
    simpa only [NormalPowers.Tangent, faceNormal_eq_slope, mul_comm] using ht
  obtain ⟨s, hs⟩ := WitnessTangent.faceMap_lift f t heq
  refine ⟨s, fun i => ?_⟩
  rw [BoundaryProlongation.projectDirection_slopeMatrix]
  exact hs i

/-- Semantic W injectivity supplies the cubic base at the actual witness. -/
theorem injectiveThree (hW : Function.Injective (JetRestriction.W (K := K))) :
    BoundaryProlongation.InjectiveThree (WitnessTangent.dx (K := K)) := by
  intro P hP hr
  exact CubicRestriction.cubic_base hW _ linearIdentification tangentSurjective P hP hr

/-- All-degree ambient injection, with the geometry discharged at the witness. -/
theorem restriction_injective_tail
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 3 ≤ d) {P : FaceTuple K} (hP : Cycle d P)
    (hr : ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = 0) : P = 0 :=
  BoundaryProlongation.restriction_injective_tail WitnessTangent.dx
    WitnessTangent.dx_injective WitnessTangent.slope WitnessTangent.slope_ne_zero
    WitnessTangent.tangentEquations (injectiveThree hW) hd hP hr

/-- Restricted ambient cycles determine their unique ambient representatives. -/
theorem cycle_ext (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 3 ≤ d) {P Q : FaceTuple K} (hP : Cycle d P) (hQ : Cycle d Q)
    (hr : ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f =
      BoundaryProlongation.restriction WitnessTangent.dx Q f) : P = Q :=
  BoundaryProlongation.cycle_ext WitnessTangent.dx WitnessTangent.dx_injective
    WitnessTangent.slope WitnessTangent.slope_ne_zero WitnessTangent.tangentEquations
    (injectiveThree hW) hd hP hQ hr

/-- Unique ambient boundary prolongation at the actual witness. The hypotheses
on the input concern only its degree and actual lifts of its ordinary partials. -/
theorem boundaryProlongation
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 4 ≤ d) (w : StarTuple K)
    (hw : ∀ f, (w f).IsHomogeneous (d + 1))
    (hpartials : ∀ a : Fin 11, ∃ P : FaceTuple K,
      Cycle d P ∧ ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f =
        pderiv a (w f)) :
    ∃! P : FaceTuple K, Cycle (d + 1) P ∧
      ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = w f :=
  BoundaryProlongation.boundaryProlongation WitnessTangent.dx
    WitnessTangent.dx_injective WitnessTangent.slope WitnessTangent.slope_ne_zero
    WitnessTangent.tangentEquations (injectiveThree hW) hd w hw hpartials

omit [CharZero K] in
/-- The ambient zero tuple is a cycle in every homogeneous degree. -/
theorem cycle_zero (d : ℕ) : Cycle d (0 : FaceTuple K) := by
  refine BoundaryProlongation.cycle_of_signedSum (fun _ => isHomogeneous_zero (Fin 8) K d) ?_ ?_
  · intro f m hm
    exact (hm (by simp)).elim
  · simp [AmbientCancellation.signedSum]

omit [CharZero K] in
/-- Addition preserves ambient degree, square support and signed cancellation. -/
theorem cycle_add {d : ℕ} {P Q : FaceTuple K} (hP : Cycle d P) (hQ : Cycle d Q) :
    Cycle d (P + Q) := by
  refine BoundaryProlongation.cycle_of_signedSum
    (fun f => (hP.1 f).add (hQ.1 f))
    (fun f => BoundaryProlongation.squareSupported_add (hP.2.1 f) (hQ.2.1 f)) ?_
  have hp := BoundaryProlongation.cycle_signedSum hP
  have hq := BoundaryProlongation.cycle_signedSum hQ
  simpa only [AmbientCancellation.signedSum, Pi.add_apply, map_add, smul_add,
    sum_add_distrib, hp, hq, add_zero] using congrArg₂ (· + ·) hp hq

omit [CharZero K] in
/-- Scalar multiplication preserves actual ambient cycles. -/
theorem cycle_smul {d : ℕ} {P : FaceTuple K} (hP : Cycle d P) (c : K) :
    Cycle d (c • P) := by
  refine BoundaryProlongation.cycle_of_signedSum
    (fun f => by simpa only [Pi.smul_apply, smul_eq_C_mul] using (hP.1 f).C_mul c)
    (fun f => BoundaryProlongation.squareSupported_smul (hP.2.1 f) c) ?_
  have hp := congrArg (c • ·) (BoundaryProlongation.cycle_signedSum hP)
  simpa only [AmbientCancellation.signedSum, Pi.smul_apply, map_smul,
    Finset.smul_sum, smul_smul, mul_comm, smul_zero] using hp

/-- The actual degree-d boundary submodule of global polynomial tuples. -/
def B (d : ℕ) : Submodule K (StarTuple K) where
  carrier := {w | ∃ P : FaceTuple K, Cycle d P ∧
    ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = w f}
  zero_mem' := ⟨0, cycle_zero d, fun _ => map_zero _⟩
  add_mem' := by
    rintro w z ⟨P, hP, hrP⟩ ⟨Q, hQ, hrQ⟩
    refine ⟨P + Q, cycle_add hP hQ, fun f => ?_⟩
    simpa only [BoundaryProlongation.restriction, NormalPowers.ambientRestriction,
      Pi.add_apply, map_add] using congrArg₂ (· + ·) (hrP f) (hrQ f)
  smul_mem' := by
    rintro c w ⟨P, hP, hrP⟩
    refine ⟨c • P, cycle_smul hP c, fun f => ?_⟩
    simpa only [BoundaryProlongation.restriction, NormalPowers.ambientRestriction,
      Pi.smul_apply, map_smul] using congrArg (c • ·) (hrP f)

omit [CharZero K] in
/-- Membership is exactly an actual simultaneous ambient cycle lift. -/
theorem mem_B_iff {d : ℕ} {w : StarTuple K} : w ∈ B d ↔
    ∃ P : FaceTuple K, Cycle d P ∧
      ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = w f := Iff.rfl

omit [CharZero K] in
/-- Restriction of every actual ambient cycle belongs to the boundary module. -/
theorem restriction_mem_B {d : ℕ} {P : FaceTuple K} (hP : Cycle d P) :
    (fun f => BoundaryProlongation.restriction WitnessTangent.dx P f) ∈ B d :=
  ⟨P, hP, fun _ => rfl⟩

omit [CharZero K] in
/-- Every component of a degree-d boundary tuple is homogeneous of degree d. -/
theorem homogeneous_of_mem_B {d : ℕ} {w : StarTuple K} (hw : w ∈ B d) (f : Fin 8) :
    (w f).IsHomogeneous d := by
  obtain ⟨P, hP, hr⟩ := hw
  rw [← hr f]
  exact BoundaryProlongation.restriction_homogeneous WitnessTangent.dx hP.1 f

/-- Boundary membership is stable under differentiation in a common direction. -/
theorem derivative_mem_B {d : ℕ} {w : StarTuple K} (hw : w ∈ B d)
    (t : Fin 11 → K) :
    (fun f => NormalPowers.derivative t (w f)) ∈ B (d - 1) := by
  obtain ⟨P, hP, hr⟩ := hw
  refine ⟨NormalPowers.ambientDirectional MaskCharts.faceMask
    (BoundaryProlongation.slopeMatrix WitnessTangent.dx) t P,
    hP.directional _ t, fun f => ?_⟩
  rw [BoundaryProlongation.restriction_directional, hr f]

/-- Ordinary coordinate partials lower the boundary degree by one. -/
theorem pderiv_mem_B {d : ℕ} {w : StarTuple K} (hw : w ∈ B d) (a : Fin 11) :
    (fun f => pderiv a (w f)) ∈ B (d - 1) := by
  simpa only [BoundaryProlongation.derivative_coordinate] using
    derivative_mem_B hw (Pi.single a 1)

/-- Coordinate partials in degree d boundaries give a unique degree-(d+1)
ambient cycle, conditional only on semantic W injectivity. -/
theorem existsUnique_lift_of_partials_mem_B
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 4 ≤ d) (w : StarTuple K)
    (hw : ∀ f, (w f).IsHomogeneous (d + 1))
    (hpartials : ∀ a : Fin 11, (fun f => pderiv a (w f)) ∈ B d) :
    ∃! P : FaceTuple K, Cycle (d + 1) P ∧
      ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = w f :=
  boundaryProlongation hW hd w hw hpartials

/-- The witness boundary prolongation criterion as submodule membership. -/
theorem mem_B_of_partials
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 4 ≤ d) {w : StarTuple K}
    (hw : ∀ f, (w f).IsHomogeneous (d + 1))
    (hpartials : ∀ a : Fin 11, (fun f => pderiv a (w f)) ∈ B d) : w ∈ B (d + 1) := by
  obtain ⟨P, hP, _⟩ := existsUnique_lift_of_partials_mem_B hW hd w hw hpartials
  exact ⟨P, hP⟩

/-- A homogeneous tuple of degree at least five is a boundary exactly when
all its ordinary coordinate partials are boundaries of the preceding degree. -/
theorem mem_B_iff_partials
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 4 ≤ d) {w : StarTuple K}
    (hw : ∀ f, (w f).IsHomogeneous (d + 1)) :
    w ∈ B (d + 1) ↔ ∀ a : Fin 11, (fun f => pderiv a (w f)) ∈ B d := by
  constructor
  · intro hb a
    simpa only [Nat.add_sub_cancel] using pderiv_mem_B hb a
  · exact mem_B_of_partials hW hd hw

/-- Existing boundary members have unique ambient lifts in every degree at
least three; existence here follows directly from the definition of B. -/
theorem existsUnique_lift_of_mem_B
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 3 ≤ d) {w : StarTuple K} (hw : w ∈ B d) :
    ∃! P : FaceTuple K, Cycle d P ∧
      ∀ f, BoundaryProlongation.restriction WitnessTangent.dx P f = w f := by
  obtain ⟨P, hP, hr⟩ := hw
  refine ⟨P, ⟨hP, hr⟩, fun Q hQ => ?_⟩
  exact cycle_ext hW hd hQ.1 hP (fun f => (hQ.2 f).trans (hr f).symm)

end

end IntegrableSystems.Variational.VBKP.ConjH.WitnessBoundary
