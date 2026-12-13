module

public import IntegrableSystems.Variational.VBKP.ConjH.WitnessBoundary
public import IntegrableSystems.Variational.VBKP.ConjH.PowerBoundary

/-!
# The boundary and opposite intersection at the witness

The four opposite entries are repeated on the eight faces, in increasing mask
order. The restriction used by `PowerBoundary` agrees with the actual tangent
restriction used by `WitnessBoundary`. Thus its boundary space is precisely the
inverse image of the actual eight-face boundary module.

The opposite module `O` and the power module `D` below live in the same eight-face
representation as `WitnessBoundary.B`. Every power is both an opposite tuple and
an actual ambient boundary, in every degree. Homogeneity and ordinary partial
stability of the opposite module are proved here from its actual linear spans.

The sole additional input to the intersection theorem in degrees at least three
is cubic containment. The independence of the six squared directions is the
committed theorem in `SixDirections`, not an extra assumption. This module does
not establish the finite cubic containment certificate or formal Conjecture H.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.WitnessIntersection

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Repeat each opposite entry on its two faces, as a linear map. -/
def toFaces : OppositeIntersection.Tuple K →ₗ[K] WitnessBoundary.StarTuple K where
  toFun := OppositeIntersection.toFaces
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The bundled map has exactly the committed increasing-mask formula. -/
theorem toFaces_apply (p : OppositeIntersection.Tuple K) (f : Fin 8) :
    toFaces p f = OppositeIntersection.toFaces p f := rfl

/-- Repetition loses no information, since every lower face recovers its entry. -/
theorem toFaces_injective : Function.Injective (toFaces (K := K)) := by
  intro p q h
  funext l
  have he := congrFun h (OppositeIntersection.minusFace l)
  exact (OppositeIntersection.toFaces_pair p l).1.symm.trans
    (he.trans (OppositeIntersection.toFaces_pair q l).1)

/-- The coefficient matrix in the explicit boundary lifts is the actual slope matrix. -/
theorem dx_eq_slopeMatrix :
    PowerBoundary.dx (K := K) =
      BoundaryProlongation.slopeMatrix (WitnessTangent.dx (K := K)) :=
  WitnessBoundary.slopeMatrix_eq.symm

/-- Both boundary constructions restrict along exactly the same linear star. -/
theorem restriction_eq (P : BoundaryProlongation.FaceTuple K) :
    PowerBoundary.restriction P =
      fun f => BoundaryProlongation.restriction WitnessTangent.dx P f := by
  change NormalPowers.ambientRestriction MaskCharts.faceMask PowerBoundary.dx P = _
  rw [dx_eq_slopeMatrix]

/-- Actual four-slot boundary membership is actual eight-face boundary membership. -/
theorem mem_boundarySpace_iff {d : ℕ} {p : OppositeIntersection.Tuple K} :
    p ∈ PowerBoundary.boundarySpace d ↔ toFaces p ∈ WitnessBoundary.B d := by
  constructor
  · rintro ⟨P, hP, hr⟩
    refine ⟨P, hP, fun f => ?_⟩
    exact congrFun ((restriction_eq P).symm.trans hr) f
  · rintro ⟨P, hP, hr⟩
    exact ⟨P, hP, (restriction_eq P).trans (funext hr)⟩

/-- The explicit boundary space is the preimage of the actual boundary module. -/
theorem boundarySpace_eq_comap (d : ℕ) :
    PowerBoundary.boundarySpace (K := K) d = (WitnessBoundary.B d).comap toFaces := by
  ext p
  exact mem_boundarySpace_iff

/-- Partial differentiation commutes with repeating opposite slots. -/
theorem toFaces_tuplePderiv (i : Fin 11) (p : OppositeIntersection.Tuple K) :
    toFaces (OppositeIntersection.tuplePderiv i p) =
      fun f => pderiv i (toFaces p f) := rfl

/-- The concrete four-slot boundary space is stable under ordinary partials. -/
theorem pderiv_mem_boundarySpace [CharZero K] {d : ℕ} {p : OppositeIntersection.Tuple K}
    (hp : p ∈ PowerBoundary.boundarySpace d) (i : Fin 11) :
    OppositeIntersection.tuplePderiv i p ∈ PowerBoundary.boundarySpace (d - 1) := by
  apply mem_boundarySpace_iff.mpr
  exact WitnessBoundary.pderiv_mem_B (mem_boundarySpace_iff.mp hp) i

/-- The actual opposite cotangent intersections consist of linear forms. -/
theorem oppositeSpan_le_homogeneous (l : Fin 4) :
    DirectionLink.oppositeSpan (K := K) l ≤ homogeneousSubmodule (Fin 11) K 1 :=
  inf_le_left.trans (DirectionLink.faceSpan_le_homogeneous _)

/-- The actual homogeneous opposite module in the eight face slots. -/
def O (d : ℕ) : Submodule K (WitnessBoundary.StarTuple K) :=
  (OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d).map toFaces

/-- An opposite member is a repeated tuple from the actual cotangent intersections. -/
theorem mem_O_iff {d : ℕ} {w : WitnessBoundary.StarTuple K} :
    w ∈ O d ↔ ∃ p ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d,
      toFaces p = w := Iff.rfl

/-- Repeated tuples belong to `O` exactly when the four entries are opposite polynomials. -/
theorem toFaces_mem_O_iff {d : ℕ} {p : OppositeIntersection.Tuple K} :
    toFaces p ∈ O d ↔ p ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d := by
  constructor
  · rintro ⟨q, hq, he⟩
    exact toFaces_injective he ▸ hq
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- Every component of an actual opposite tuple has the specified homogeneous degree. -/
theorem homogeneous_of_mem_O {d : ℕ} {w : WitnessBoundary.StarTuple K}
    (hw : w ∈ O d) (f : Fin 8) : (w f).IsHomogeneous d := by
  obtain ⟨p, hp, rfl⟩ := hw
  exact (OppositeIntersection.mem_oppositeSpace.mp hp _).1

/-- Ordinary coordinate partials preserve actual opposite membership. -/
theorem pderiv_mem_O {d : ℕ} {w : WitnessBoundary.StarTuple K}
    (hw : w ∈ O d) (i : Fin 11) : (fun f => pderiv i (w f)) ∈ O (d - 1) := by
  obtain ⟨p, hp, rfl⟩ := hw
  exact ⟨OppositeIntersection.tuplePderiv i p,
    OppositeIntersection.partial_mem_oppositeSpace oppositeSpan_le_homogeneous hp i, rfl⟩

/-- Constant-coefficient directional differentiation preserves the opposite module. -/
theorem derivative_mem_O {d : ℕ} {w : WitnessBoundary.StarTuple K}
    (hw : w ∈ O d) (t : Fin 11 → K) :
    (fun f => NormalPowers.derivative t (w f)) ∈ O (d - 1) := by
  have hm : (∑ i : Fin 11, t i • (fun f => pderiv i (w f))) ∈ O (d - 1) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (pderiv_mem_O hw i))
  have he : (∑ i : Fin 11, t i • (fun f => pderiv i (w f))) =
      (fun f => NormalPowers.derivative t (w f)) := by
    funext f
    simp [NormalPowers.derivative_apply, smul_eq_C_mul]
  exact he ▸ hm

/-- A single opposite pure power, repeated in its two actual face slots. -/
def powers (l : Fin 4) (g : Fin 6) (d : ℕ) : WitnessBoundary.StarTuple K :=
  toFaces (Pi.single l (SixDirections.u l g ^ d))

/-- The power module in the actual eight face slots. -/
def D (d : ℕ) : Submodule K (WitnessBoundary.StarTuple K) :=
  (OppositeIntersection.powerTuples (SixDirections.u (K := K)) d).map toFaces

/-- Power membership means a repeated tuple of slotwise power combinations. -/
theorem mem_D_iff {d : ℕ} {w : WitnessBoundary.StarTuple K} :
    w ∈ D d ↔ ∃ p ∈ OppositeIntersection.powerTuples (SixDirections.u (K := K)) d,
      toFaces p = w := Iff.rfl

/-- A single-slot generator is a four-slot power tuple. -/
theorem single_power_mem_powerTuples (l : Fin 4) (g : Fin 6) (d : ℕ) :
    Pi.single l (SixDirections.u (K := K) l g ^ d) ∈
      OppositeIntersection.powerTuples SixDirections.u d := by
  classical
  apply OppositeIntersection.mem_powerTuples.mpr
  intro j
  by_cases h : j = l
  · subst j
    simp only [Pi.single_eq_same]
    exact Submodule.subset_span ⟨g, rfl⟩
  · simp [Pi.single_eq_of_ne h]

/-- Every repeated pure power lies in the power module. -/
theorem powers_mem_D (l : Fin 4) (g : Fin 6) (d : ℕ) : powers (K := K) l g d ∈ D d :=
  ⟨_, single_power_mem_powerTuples l g d, rfl⟩

/-- `D` is exactly the span of the twenty-four repeated powers. -/
theorem D_eq_span (d : ℕ) : D (K := K) d =
    Submodule.span K (Set.range (fun v : Fin 4 × Fin 6 => powers v.1 v.2 d)) := by
  classical
  apply le_antisymm
  · rintro w ⟨p, hp, rfl⟩
    let S := Submodule.span K (Set.range (fun v : Fin 4 × Fin 6 => powers (K := K) v.1 v.2 d))
    have hs : ∀ l, toFaces (Pi.single l (p l)) ∈ S := by
      intro l
      have hle : OppositePowers.powerSpan (SixDirections.u (K := K) l) d ≤
          S.comap (toFaces.comp (LinearMap.single K (fun _ : Fin 4 =>
            MvPolynomial (Fin 11) K) l)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨g, rfl⟩
        exact Submodule.subset_span ⟨(l, g), rfl⟩
      exact hle (OppositeIntersection.mem_powerTuples.mp hp l)
    have he : (∑ l : Fin 4, Pi.single l (p l)) = p := by ext l m; simp
    rw [← he, map_sum]
    exact Submodule.sum_mem _ (fun l _ => hs l)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨l, g⟩, rfl⟩
    exact powers_mem_D l g d

/-- All power combinations belong to the actual boundaries, in every degree. -/
theorem D_le_B (d : ℕ) : D (K := K) d ≤ WitnessBoundary.B d := by
  rintro w ⟨p, hp, rfl⟩
  exact mem_boundarySpace_iff.mp (PowerBoundary.powerTuples_le_boundarySpace d hp)

/-- All power combinations belong to the actual opposite space, in every degree. -/
theorem D_le_O (d : ℕ) : D (K := K) d ≤ O d := by
  rintro w ⟨p, hp, rfl⟩
  exact ⟨p, DirectionLink.powerTuples_le_oppositeSpace d hp, rfl⟩

/-- Every pure power is an actual boundary. -/
theorem powers_mem_B (l : Fin 4) (g : Fin 6) (d : ℕ) :
    powers (K := K) l g d ∈ WitnessBoundary.B d := D_le_B d (powers_mem_D l g d)

/-- Every pure power is an actual opposite polynomial tuple. -/
theorem powers_mem_O (l : Fin 4) (g : Fin 6) (d : ℕ) :
    powers (K := K) l g d ∈ O d := D_le_O d (powers_mem_D l g d)

variable [CharZero K]

/-- The cubic containment is the sole finite input to the four-slot tail equality. -/
theorem oppositeIntersection
    (hbase : OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan 3 ⊓
      PowerBoundary.boundarySpace (K := K) 3 ≤
        OppositeIntersection.powerTuples SixDirections.u 3)
    {d : ℕ} (hd : 3 ≤ d) :
    OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d ⊓
      PowerBoundary.boundarySpace (K := K) d =
        OppositeIntersection.powerTuples SixDirections.u d :=
  OppositeIntersection.oppositeIntersection oppositeSpan_le_homogeneous
    SixDirections.u_homogeneous DirectionLink.u_mem_oppositeSpan
    SixDirections.linearIndependent_squares hbase
    (fun _ _ _ hp i => pderiv_mem_boundarySpace hp i)
    (fun d _ => PowerBoundary.powerTuples_le_boundarySpace d) hd

/-- Eight-face boundary/opposite intersection equals the span of actual powers. -/
theorem B_inf_O_eq_D
    (hbase : OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan 3 ⊓
      PowerBoundary.boundarySpace (K := K) 3 ≤
        OppositeIntersection.powerTuples SixDirections.u 3)
    {d : ℕ} (hd : 3 ≤ d) : WitnessBoundary.B (K := K) d ⊓ O d = D d := by
  apply le_antisymm
  · rintro w ⟨hb, p, hp, rfl⟩
    refine ⟨p, ?_, rfl⟩
    rw [← oppositeIntersection hbase hd]
    exact ⟨hp, mem_boundarySpace_iff.mpr hb⟩
  · exact le_inf (D_le_B d) (D_le_O d)

/-- The intersection bound in the span form used by coordinate curl correction. -/
theorem intersection_le_span
    (hbase : OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan 3 ⊓
      PowerBoundary.boundarySpace (K := K) 3 ≤
        OppositeIntersection.powerTuples SixDirections.u 3)
    {d : ℕ} (hd : 3 ≤ d) : WitnessBoundary.B (K := K) d ⊓ O d ≤
      Submodule.span K (Set.range (fun v : Fin 4 × Fin 6 => powers v.1 v.2 d)) := by
  rw [B_inf_O_eq_D hbase hd, D_eq_span]

/-- Cubic containment can equivalently be supplied directly in eight face slots. -/
theorem cubic_containment_iff :
    (OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan 3 ⊓
      PowerBoundary.boundarySpace (K := K) 3 ≤
        OppositeIntersection.powerTuples SixDirections.u 3) ↔
      WitnessBoundary.B (K := K) 3 ⊓ O 3 ≤ D 3 := by
  constructor
  · intro hbase
    exact le_of_eq (B_inf_O_eq_D hbase (by omega))
  · intro hbase p hp
    have hm : toFaces p ∈ D 3 := hbase
      ⟨mem_boundarySpace_iff.mp hp.2, toFaces_mem_O_iff.mpr hp.1⟩
    obtain ⟨q, hq, he⟩ := hm
    exact toFaces_injective he ▸ hq

/-- The all-degree intersection theorem with only an eight-face cubic input. -/
theorem B_inf_O_eq_D_of_cubic
    (hbase : WitnessBoundary.B (K := K) 3 ⊓ O 3 ≤ D 3)
    {d : ℕ} (hd : 3 ≤ d) : WitnessBoundary.B (K := K) d ⊓ O d = D d :=
  B_inf_O_eq_D (cubic_containment_iff.mpr hbase) hd

/-- Ordinary partial differentiation on eight global polynomial entries. -/
def facePartial (i : Fin 11) : WitnessBoundary.StarTuple K →ₗ[K]
    WitnessBoundary.StarTuple K where
  toFun w f := pderiv i (w f)
  map_add' w z := by ext f m; simp
  map_smul' c w := by ext f m; simp

omit [CharZero K] in
/-- The bundled derivative is the ordinary coordinate partial in every face slot. -/
theorem partial_apply (i : Fin 11) (w : WitnessBoundary.StarTuple K) (f : Fin 8) :
    facePartial i w f = pderiv i (w f) := rfl

omit [CharZero K] in
/-- The derivatives used for coordinate curl correction commute. -/
theorem partial_commute (i j : Fin 11) (w : WitnessBoundary.StarTuple K) :
    facePartial i (facePartial j w) = facePartial j (facePartial i w) := by
  funext f
  exact pderiv_comm i j (w f)

/-- Boundary stability in the argument order of `degree_curl_correction`. -/
theorem partial_mem_B (d : ℕ) (i : Fin 11) (w : WitnessBoundary.StarTuple K)
    (hw : w ∈ WitnessBoundary.B d) : facePartial i w ∈ WitnessBoundary.B (d - 1) :=
  WitnessBoundary.pderiv_mem_B hw i

omit [CharZero K] in
/-- Opposite stability in the argument order of `degree_curl_correction`. -/
theorem partial_mem_O (d : ℕ) (i : Fin 11) (w : WitnessBoundary.StarTuple K)
    (hw : w ∈ O d) : facePartial i w ∈ O (d - 1) := pderiv_mem_O hw i

end IntegrableSystems.Variational.VBKP.ConjH.WitnessIntersection
