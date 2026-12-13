module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import IntegrableSystems.Variational.VBKP.ConjH.WitnessIntersection
public import IntegrableSystems.Variational.VBKP.ConjH.TuplePowers
public import IntegrableSystems.Variational.VBKP.ConjH.TangentPrimitive

/-!
# Integration in the actual opposite-face polynomial spaces

This completes the integration step of design §5.1 after curl correction.
The input is a symmetric coordinate Jacobian with values in the actual
opposite module. Positive degree is essential: symmetry and the annihilator
of a linear subspace force the contraction of the one-form with every
annihilating direction to vanish.

The algebra membership of the primitive is proved explicitly. A linear
projection onto the generating subspace gives projected coordinates `b i`.
The coefficients of `X i - b i` are annihilating directions. Adjoin induction
shows that their derivatives kill every input component; the positive-degree
annihilation theorem then gives `∑ i, (X i - b i) * a i = 0`. Consequently
the ordinary Euler radial sum equals the projected radial sum, whose factors
all belong to the generated algebra.

The final construction repeats the four integrated entries on their two
actual faces. No boundary intersection, finite rank certificate, adapted
coordinate theorem, or further integrability hypothesis is assumed here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeIntegration

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The ordinary polynomial representation in the eleven ordered star coordinates. -/
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 11) K

/-- A linear projection onto a polynomial subspace, with values in that subspace. -/
def projection (U : Submodule K (Poly K)) : Poly K →ₗ[K] U :=
  U.subtype.leftInverse

/-- The projection fixes every element of its target subspace. -/
theorem projection_fixed (U : Submodule K (Poly K)) (u : U) :
    projection U (u : Poly K) = u :=
  LinearMap.leftInverse_apply_of_inj U.ker_subtype u

/-- Coordinates projected onto the generating linear subspace. -/
def projectedCoordinate (U : Submodule K (Poly K)) (i : Fin 11) : Poly K :=
  projection U (X i)

/-- Each projected coordinate belongs to the generating subspace. -/
theorem projectedCoordinate_mem (U : Submodule K (Poly K)) (i : Fin 11) :
    projectedCoordinate U i ∈ U := (projection U (X i)).property

/-- The coordinate error of the projection. -/
def coordinateDefect (U : Submodule K (Poly K)) (i : Fin 11) : Poly K :=
  X i - projectedCoordinate U i

/-- Every coordinate error is still a homogeneous linear form. -/
theorem coordinateDefect_homogeneous {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) (i : Fin 11) :
    (coordinateDefect U i).IsHomogeneous 1 :=
  (isHomogeneous_X K i).sub (hU (projectedCoordinate_mem U i))

/-- Expanding a fixed linear form gives a relation among the coordinate errors. -/
theorem defect_relation {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) {u : Poly K} (hu : u ∈ U) :
    ∑ i, OppositePowers.slope u i • coordinateDefect U i = 0 := by
  let P : Poly K →ₗ[K] Poly K := U.subtype.comp (projection U)
  have hfix : P u = u := congrArg Subtype.val (projection_fixed U ⟨u, hu⟩)
  have he := congrArg P (OppositePowers.linear_eq_sum (hU hu))
  simp only [map_sum, map_smul] at he
  change ∑ i, OppositePowers.slope u i • (X i - P (X i)) = 0
  rw [Finset.sum_congr rfl (fun i _ => smul_sub _ _ _), Finset.sum_sub_distrib,
    ← OppositePowers.linear_eq_sum (hU hu), ← he, hfix, sub_self]

/-- Every coefficient row of the coordinate errors annihilates the generating subspace. -/
theorem defect_coeff_annihilates {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) (k : Fin 11)
    {u : Poly K} (hu : u ∈ U) :
    ∑ i, OppositePowers.slope (coordinateDefect U i) k *
      OppositePowers.slope u i = 0 := by
  have he := congrArg (fun p : Poly K => p.coeff (Finsupp.single k 1))
    (defect_relation hU hu)
  simpa only [coeff_sum, coeff_smul, smul_eq_mul, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply,
    OppositePowers.slope, mul_comm] using he

/-- An annihilating direction differentiates every polynomial of the generated algebra to zero. -/
theorem derivative_eq_zero_of_mem_adjoin {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) (t : Fin 11 → K)
    (ht : ∀ u ∈ U, ∑ i, t i * OppositePowers.slope u i = 0)
    {p : Poly K} (hp : p ∈ Algebra.adjoin K (U : Set (Poly K))) :
    NormalPowers.derivative t p = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem u hu =>
    rw [NormalPowers.derivative_apply]
    simp_rw [OppositePowers.pderiv_linear (hU hu), ← map_mul]
    rw [← map_sum, ht u hu, map_zero]
  | algebraMap c =>
    exact derivation_C _ c
  | add p q _ _ hp hq =>
    rw [map_add, hp, hq, add_zero]
  | mul p q _ _ hp hq =>
    rw [Derivation.leibniz, hp, hq]
    simp

variable [CharZero K]

/-- Symmetry kills the contraction with each coefficient row of the projection errors. -/
theorem defect_contraction_eq_zero {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) {n : ℕ} (hn : 0 < n)
    (a : Fin 11 → Poly K) (ha : ∀ i, (a i).IsHomogeneous n)
    (hmem : ∀ i, a i ∈ Algebra.adjoin K (U : Set (Poly K)))
    (hsym : ∀ i j, pderiv i (a j) = pderiv j (a i)) (k : Fin 11) :
    ∑ i, OppositePowers.slope (coordinateDefect U i) k • a i = 0 := by
  apply OppositeCurl.polynomial_annihilation a ha hn hsym
  intro j
  have he := derivative_eq_zero_of_mem_adjoin hU
    (fun i => OppositePowers.slope (coordinateDefect U i) k)
    (fun u hu => defect_coeff_annihilates hU k hu) (hmem j)
  simpa only [NormalPowers.derivative_apply, smul_eq_C_mul] using he

/-- The projection errors contribute nothing to the Euler radial sum. -/
theorem defect_radial_eq_zero {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) {n : ℕ} (hn : 0 < n)
    (a : Fin 11 → Poly K) (ha : ∀ i, (a i).IsHomogeneous n)
    (hmem : ∀ i, a i ∈ Algebra.adjoin K (U : Set (Poly K)))
    (hsym : ∀ i j, pderiv i (a j) = pderiv j (a i)) :
    ∑ i, coordinateDefect U i * a i = 0 := by
  calc
    _ = ∑ i, (∑ k, OppositePowers.slope (coordinateDefect U i) k • X k) * a i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← OppositePowers.linear_eq_sum (coordinateDefect_homogeneous hU i)]
    _ = ∑ k, X k * ∑ i, OppositePowers.slope (coordinateDefect U i) k • a i := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_eq_C_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      simp only [defect_contraction_eq_zero hU hn a ha hmem hsym, mul_zero,
        Finset.sum_const_zero]

/-- Euler's radial sum can be written using only projected coordinates. -/
theorem radial_eq_projected {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) {n : ℕ} (hn : 0 < n)
    (a : Fin 11 → Poly K) (ha : ∀ i, (a i).IsHomogeneous n)
    (hmem : ∀ i, a i ∈ Algebra.adjoin K (U : Set (Poly K)))
    (hsym : ∀ i j, pderiv i (a j) = pderiv j (a i)) :
    TangentPrimitive.radial Finset.univ a = ∑ i, projectedCoordinate U i * a i := by
  have he := defect_radial_eq_zero hU hn a ha hmem hsym
  simp only [coordinateDefect, sub_mul, Finset.sum_sub_distrib] at he
  simpa only [TangentPrimitive.radial] using sub_eq_zero.mp he

/-- The nontrivial algebra membership of the full Euler primitive. -/
theorem fullPrimitive_mem_adjoin {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) {n : ℕ} (hn : 0 < n)
    (a : Fin 11 → Poly K) (ha : ∀ i, (a i).IsHomogeneous n)
    (hmem : ∀ i, a i ∈ Algebra.adjoin K (U : Set (Poly K)))
    (hsym : ∀ i j, pderiv i (a j) = pderiv j (a i)) :
    TangentPrimitive.fullPrimitive n a ∈ Algebra.adjoin K (U : Set (Poly K)) := by
  rw [TangentPrimitive.fullPrimitive, radial_eq_projected hU hn a ha hmem hsym]
  apply mul_mem ((Algebra.adjoin K (U : Set (Poly K))).algebraMap_mem _)
  exact Subalgebra.sum_mem _ fun i _ =>
    mul_mem (Algebra.subset_adjoin (projectedCoordinate_mem U i)) (hmem i)

/-- Positive-degree symmetric data in a linear polynomial algebra integrate within it. -/
theorem exists_adjoin_primitive {U : Submodule K (Poly K)}
    (hU : U ≤ homogeneousSubmodule (Fin 11) K 1) {n : ℕ} (hn : 0 < n)
    (a : Fin 11 → Poly K) (ha : ∀ i, (a i).IsHomogeneous n)
    (hmem : ∀ i, a i ∈ Algebra.adjoin K (U : Set (Poly K)))
    (hsym : ∀ i j, pderiv i (a j) = pderiv j (a i)) :
    ∃ p : Poly K, p.IsHomogeneous (n + 1) ∧
      p ∈ Algebra.adjoin K (U : Set (Poly K)) ∧ ∀ i, pderiv i p = a i :=
  ⟨TangentPrimitive.fullPrimitive n a, TangentPrimitive.homogeneous_fullPrimitive ha,
    fullPrimitive_mem_adjoin hU hn a ha hmem hsym,
    TangentPrimitive.pderiv_fullPrimitive ha hsym⟩

/-- Recover the four pair entries from the lower slots of an actual opposite tuple. -/
def pairEntries (w : WitnessBoundary.StarTuple K) : OppositeIntersection.Tuple K :=
  fun l => w (OppositeIntersection.minusFace l)

omit [CharZero K] in
/-- Repeating the recovered entries reproduces every actual opposite tuple. -/
theorem toFaces_pairEntries {d : ℕ} {w : WitnessBoundary.StarTuple K}
    (hw : w ∈ WitnessIntersection.O d) : WitnessIntersection.toFaces (pairEntries w) = w := by
  obtain ⟨p, _, rfl⟩ := WitnessIntersection.mem_O_iff.mp hw
  have he : pairEntries (WitnessIntersection.toFaces p) = p := by
    funext l
    exact (OppositeIntersection.toFaces_pair p l).1
  rw [he]

omit [CharZero K] in
/-- Recovered entries belong to the actual four-slot opposite space. -/
theorem pairEntries_mem {d : ℕ} {w : WitnessBoundary.StarTuple K}
    (hw : w ∈ WitnessIntersection.O d) :
    pairEntries w ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d := by
  apply WitnessIntersection.toFaces_mem_O_iff.mp
  rw [toFaces_pairEntries hw]
  exact hw

/-- The concrete primitive integrates the four pair entries and repeats their values. -/
def primitive (n : ℕ) (a : Fin 11 → WitnessBoundary.StarTuple K) :
    WitnessBoundary.StarTuple K :=
  WitnessIntersection.toFaces (fun l =>
    TangentPrimitive.fullPrimitive n (fun i => pairEntries (a i) l))

/-- The constructed primitive belongs to the next actual opposite module. -/
theorem primitive_mem_O {n : ℕ} (hn : 0 < n)
    (a : Fin 11 → WitnessBoundary.StarTuple K) (ha : ∀ i, a i ∈ WitnessIntersection.O n)
    (hsym : ∀ i j, TuplePowers.facePartial i (a j) = TuplePowers.facePartial j (a i)) :
    primitive n a ∈ WitnessIntersection.O (n + 1) := by
  apply WitnessIntersection.mem_O_iff.mpr
  refine ⟨_, OppositeIntersection.mem_oppositeSpace.mpr (fun l => ?_), rfl⟩
  have hm := fun i => OppositeIntersection.mem_oppositeSpace.mp (pairEntries_mem (ha i)) l
  have hs : ∀ i j, pderiv i (pairEntries (a j) l) = pderiv j (pairEntries (a i) l) :=
    fun i j => congrFun (hsym i j) (OppositeIntersection.minusFace l)
  exact ⟨TangentPrimitive.homogeneous_fullPrimitive (fun i => (hm i).1),
    fullPrimitive_mem_adjoin (WitnessIntersection.oppositeSpan_le_homogeneous l) hn _
      (fun i => (hm i).1) (fun i => (hm i).2) hs⟩

/-- Every ordinary coordinate partial of the primitive is the prescribed actual tuple. -/
theorem partial_primitive {n : ℕ}
    (a : Fin 11 → WitnessBoundary.StarTuple K) (ha : ∀ i, a i ∈ WitnessIntersection.O n)
    (hsym : ∀ i j, TuplePowers.facePartial i (a j) = TuplePowers.facePartial j (a i))
    (i : Fin 11) : TuplePowers.facePartial i (primitive n a) = a i := by
  rw [primitive, ← toFaces_pairEntries (ha i)]
  change WitnessIntersection.toFaces (fun l =>
    pderiv i (TangentPrimitive.fullPrimitive n (fun j => pairEntries (a j) l))) = _
  apply congrArg WitnessIntersection.toFaces
  funext l
  apply TangentPrimitive.pderiv_fullPrimitive
  · intro j
    exact (OppositeIntersection.mem_oppositeSpace.mp (pairEntries_mem (ha j)) l).1
  · intro j k
    exact congrFun (hsym j k) (OppositeIntersection.minusFace l)

/-- Design §5.1 after curl correction, with no remaining geometric or algebraic input. -/
theorem exists_opposite_primitive {n : ℕ} (hn : 0 < n)
    (a : Fin 11 → WitnessBoundary.StarTuple K) (ha : ∀ i, a i ∈ WitnessIntersection.O n)
    (hsym : ∀ i j, TuplePowers.facePartial i (a j) = TuplePowers.facePartial j (a i)) :
    ∃ p ∈ WitnessIntersection.O (n + 1), ∀ i, TuplePowers.facePartial i p = a i :=
  ⟨primitive n a, primitive_mem_O hn a ha hsym, partial_primitive a ha hsym⟩

end IntegrableSystems.Variational.VBKP.ConjH.OppositeIntegration
