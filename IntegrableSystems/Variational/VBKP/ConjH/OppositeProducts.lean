module

public import IntegrableSystems.Variational.VBKP.ConjH.WitnessIntersection
public import IntegrableSystems.Variational.VBKP.ConjH.NormalDivisibility

/-!
# Cubic opposite products and their ambient normal relation

For any three of the six transverse directions, with repetition and in any
order, the two split-normal products lift the repeated opposite tuple. Only
the two opposite face slots are used. Their signed ambient sum is the lower
incidence sign times the lower product minus the upper product. The upper
split includes its minus sign in each factor, as in `extract.py points`.

The global differences are defined over the integers and their casts agree
with the explicit products over any characteristic-zero field. An arbitrary
finite linear combination belonging to the actual cubic boundary module
therefore gives a signed sum of face normals times homogeneous quadratics.
No selected-column ordering, independence certificate, or basis assumption
on the three transverse directions is required by this API.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeProducts

open MvPolynomial Finset
open scoped BigOperators

variable {K : Type*} [Field K]

/-- A split transverse normal in global increasing-mask coordinates. The
upper square carries the negative normal coefficients. -/
def splitNormal {R : Type*} [CommRing R] (l : Fin 4) (g : Fin 6) (s : Fin 2) :
    MvPolynomial (Fin 16) R :=
  ∑ q : Fin 4,
    C (((if s = 0 then 1 else -1 : ℤ) *
      SixDirections.normal (SixDirections.transverse l g)
        (DirectionLink.squareLocal l g s q) : ℤ) : R) *
      X (DirectionLink.squareMask l g s q)

/-- The integer polynomial used for one global split normal. -/
def splitNormalZ (l : Fin 4) (g : Fin 6) (s : Fin 2) : MvPolynomial (Fin 16) ℤ :=
  splitNormal l g s

/-- The lower split is the positive part of the transverse normal on the
lower opposite face, exactly the first dictionary in `extract.py points`. -/
theorem splitNormal_lower {R : Type*} [CommRing R] (l : Fin 4) (g : Fin 6) :
    splitNormal (R := R) l g 0 =
      ∑ i : Fin 8, if SixDirections.lowerSide l
          (MaskCharts.faceMask (SixDirections.transverse l g) i) then
        C (SixDirections.normal (SixDirections.transverse l g) i : R) *
          X (MaskCharts.faceMask (SixDirections.transverse l g) i) else 0 := by
  fin_cases l <;> fin_cases g <;>
    norm_num [splitNormal, DirectionLink.squareMask, DirectionLink.squareLocal,
      DirectionLink.localAxis, SixDirections.lowerSide, SixDirections.transverse,
      MaskCharts.faceMask, Nat.testBit, Fin.sum_univ_succ]

/-- The upper split is the negative of the remaining part, exactly the
second dictionary in `extract.py points`. -/
theorem splitNormal_upper {R : Type*} [CommRing R] (l : Fin 4) (g : Fin 6) :
    splitNormal (R := R) l g 1 =
      -∑ i : Fin 8, if SixDirections.lowerSide l
          (MaskCharts.faceMask (SixDirections.transverse l g) i) then 0 else
        C (SixDirections.normal (SixDirections.transverse l g) i : R) *
          X (MaskCharts.faceMask (SixDirections.transverse l g) i) := by
  fin_cases l <;> fin_cases g <;>
    norm_num [splitNormal, DirectionLink.squareMask, DirectionLink.squareLocal,
      DirectionLink.localAxis, SixDirections.lowerSide, SixDirections.transverse,
      MaskCharts.faceMask, Nat.testBit, Fin.sum_univ_succ]

/-- The integer split normal casts to the displayed global polynomial. -/
theorem cast_splitNormalZ (l : Fin 4) (g : Fin 6) (s : Fin 2) :
    map (Int.castRingHom K) (splitNormalZ l g s) = splitNormal l g s := by
  simp only [splitNormalZ, splitNormal, map_sum, map_mul, map_X, map_intCast]

/-- One split normal, expressed in the local variables of its opposite face. -/
def localNormal (l : Fin 4) (g : Fin 6) (s : Fin 2) : MvPolynomial (Fin 8) K :=
  rename (PowerBoundary.oppositeLocal l g s) (DirectionLink.squarePolynomial l g s)

/-- Embedding the local split into sixteen variables gives the explicit
global split, with no permutation of the square vertices. -/
theorem rename_localNormal (l : Fin 4) (g : Fin 6) (s : Fin 2) :
    rename (MaskCharts.faceMask (DirectionLink.pairFace l s)) (localNormal l g s) =
      splitNormal (R := K) l g s := by
  simp only [localNormal, DirectionLink.squarePolynomial, map_sum, map_mul,
    rename_C, rename_X, PowerBoundary.oppositeLocal_mask]
  fin_cases s <;> simp [splitNormal]

/-- Restricting either local split to the actual linear star gives `u`. -/
theorem localNormal_pull (l : Fin 4) (g : Fin 6) (s : Fin 2) :
    aeval (fun i => SixDirections.tangent (K := K)
      (MaskCharts.faceMask (DirectionLink.pairFace l s) i)) (localNormal (K := K) l g s) =
        SixDirections.u l g := by
  rw [localNormal, PowerBoundary.opposite_square_pull, ← DirectionLink.u_eq_square]

/-- A cubic product in one local opposite face, for an arbitrary triple. -/
def localProduct (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2) :
    MvPolynomial (Fin 8) K := ∏ i, localNormal l (g i) s

/-- The global lower product minus the global negative-upper product. -/
def difference {R : Type*} [CommRing R] (l : Fin 4) (g : Fin 3 → Fin 6) :
    MvPolynomial (Fin 16) R :=
  (∏ i, splitNormal l (g i) 0) - ∏ i, splitNormal l (g i) 1

/-- Integer columns before any modular reduction or selected minor. -/
def differenceZ (l : Fin 4) (g : Fin 3 → Fin 6) : MvPolynomial (Fin 16) ℤ :=
  (∏ i, splitNormalZ l (g i) 0) - ∏ i, splitNormalZ l (g i) 1

/-- Cast linkage for every integer opposite column, independently of order. -/
theorem cast_differenceZ (l : Fin 4) (g : Fin 3 → Fin 6) :
    map (Int.castRingHom K) (differenceZ l g) = difference (R := K) l g := by
  simp only [differenceZ, difference, map_sub, map_prod, cast_splitNormalZ]

/-- The local product embeds to the corresponding global product. -/
theorem rename_localProduct (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2) :
    rename (MaskCharts.faceMask (DirectionLink.pairFace l s)) (localProduct l g s) =
      ∏ i, splitNormal (R := K) l (g i) s := by
  simp only [localProduct, map_prod, rename_localNormal]

/-- Either local product restricts to the same product of transverse forms. -/
theorem localProduct_pull (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2) :
    aeval (fun i => SixDirections.tangent (K := K)
      (MaskCharts.faceMask (DirectionLink.pairFace l s) i)) (localProduct (K := K) l g s) =
        ∏ i, SixDirections.u l (g i) := by
  simp only [localProduct, map_prod, localNormal_pull]

/-- The two-slot ambient lift; no cancellation or square support is asserted. -/
def ambientLift (l : Fin 4) (g : Fin 3 → Fin 6) : BoundaryProlongation.FaceTuple K :=
  Pi.single (DirectionLink.pairFace l 0) (localProduct l g 0) +
    Pi.single (DirectionLink.pairFace l 1) (localProduct l g 1)

/-- The actual repeated opposite tuple of the arbitrary product. -/
def oppositeTuple (l : Fin 4) (g : Fin 3 → Fin 6) : WitnessBoundary.StarTuple K :=
  WitnessIntersection.toFaces (Pi.single l (∏ i, SixDirections.u l (g i)))

/-- Each local split is a homogeneous linear polynomial. -/
theorem localNormal_homogeneous (l : Fin 4) (g : Fin 6) (s : Fin 2) :
    (localNormal (K := K) l g s).IsHomogeneous 1 :=
  (PowerBoundary.squarePolynomial_homogeneous l g s).rename_isHomogeneous

/-- Every local product is cubic, including triples with repeated factors. -/
theorem localProduct_homogeneous (l : Fin 4) (g : Fin 3 → Fin 6) (s : Fin 2) :
    (localProduct (K := K) l g s).IsHomogeneous 3 := by
  simpa only [localProduct, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    IsHomogeneous.prod univ (fun i => localNormal (K := K) l (g i) s) (fun _ => 1)
      (fun _ _ => localNormal_homogeneous l _ s)

/-- The ambient lift has cubic homogeneous entries in all eight slots. -/
theorem ambientLift_homogeneous (l : Fin 4) (g : Fin 3 → Fin 6) (f : Fin 8) :
    (ambientLift (K := K) l g f).IsHomogeneous 3 :=
  (PowerBoundary.single_homogeneous _ (localProduct_homogeneous l g 0) f).add
    (PowerBoundary.single_homogeneous _ (localProduct_homogeneous l g 1) f)

/-- Restriction through the committed witness differential is exactly the
repeated opposite tuple, with no unspecified tangent map. -/
theorem restriction_ambientLift (l : Fin 4) (g : Fin 3 → Fin 6) :
    (fun f => BoundaryProlongation.restriction WitnessTangent.dx (ambientLift l g) f) =
      oppositeTuple (K := K) l g := by
  rw [← WitnessIntersection.restriction_eq]
  simp only [ambientLift, map_add, PowerBoundary.restriction_single, localProduct_pull]
  exact (PowerBoundary.toFaces_single l (∏ i, SixDirections.u l (g i))).symm

/-- The product lies in the actual cubic opposite space. There is no
assumption that the selected transverse forms are linearly independent. -/
theorem oppositeTuple_mem_O (l : Fin 4) (g : Fin 3 → Fin 6) :
    oppositeTuple (K := K) l g ∈ WitnessIntersection.O 3 := by
  classical
  apply WitnessIntersection.toFaces_mem_O_iff.mpr
  apply OppositeIntersection.mem_oppositeSpace.mpr
  intro j
  by_cases h : j = l
  · subst j
    simp only [Pi.single_eq_same]
    constructor
    · simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
        IsHomogeneous.prod univ (fun i => SixDirections.u (K := K) l (g i)) (fun _ => 1)
          (fun _ _ => SixDirections.u_homogeneous l _)
    · exact prod_mem fun i _ => Algebra.subset_adjoin (DirectionLink.u_mem_oppositeSpan l (g i))
  · simp only [Pi.single_eq_of_ne h]
    exact ⟨isHomogeneous_zero _ _ _, zero_mem _⟩

/-- Signed ambient summation is linear on arbitrary face tuples. -/
def signedSumLinear : BoundaryProlongation.FaceTuple K →ₗ[K] MvPolynomial (Fin 16) K where
  toFun := AmbientCancellation.signedSum
  map_add' P Q := by
    simp [AmbientCancellation.signedSum, smul_add, sum_add_distrib]
  map_smul' c P := by
    simp only [AmbientCancellation.signedSum, Pi.smul_apply, map_smul,
      Finset.smul_sum, smul_smul, RingHom.id_apply, mul_comm]

/-- Signed ambient summation of the lift is the exact global difference
times the lower face sign. This is the invertible column sign in design §3. -/
theorem signedSum_ambientLift (l : Fin 4) (g : Fin 3 → Fin 6) :
    AmbientCancellation.signedSum (ambientLift (K := K) l g) =
      MaskCharts.faceSign (K := K) (DirectionLink.pairFace l 0) • difference (R := K) l g := by
  change signedSumLinear (ambientLift l g) = _
  rw [ambientLift, map_add]
  change AmbientCancellation.signedSum (Pi.single _ _) +
    AmbientCancellation.signedSum (Pi.single _ _) = _
  simp only [AmbientCancellation.signedSum, smul_eq_C_mul,
    PowerBoundary.signedSum_single, rename_localProduct, PowerBoundary.pairFace_sign,
    map_neg, difference]
  ring

variable [CharZero K]

/-- A boundary combination of arbitrary opposite cubics produces a signed
linear combination of the global differences in the normal-multiple span.
Boundary membership is the only mathematical input beyond characteristic zero. -/
theorem combination_eq_normal_multiples {ι : Type*} (t : Finset ι)
    (l : ι → Fin 4) (g : ι → Fin 3 → Fin 6) (c : ι → K)
    (hB : (∑ a ∈ t, c a • oppositeTuple (K := K) (l a) (g a)) ∈ WitnessBoundary.B 3) :
    ∃ q : BoundaryProlongation.FaceTuple K,
      (∀ f, (q f).IsHomogeneous 2) ∧
      (∑ a ∈ t, (c a * MaskCharts.faceSign (DirectionLink.pairFace (l a) 0)) •
        difference (l a) (g a)) = AmbientCancellation.signedSum
          (fun f => FacePrimitiveSupport.normal (WitnessTangent.slope f) * q f) := by
  classical
  let P : BoundaryProlongation.FaceTuple K := ∑ a ∈ t, c a • ambientLift (l a) (g a)
  have hP (f : Fin 8) : (P f).IsHomogeneous 3 := by
    simpa only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul] using
      IsHomogeneous.sum t (fun a => C (c a) * ambientLift (l a) (g a) f) 3
        (fun a _ => (ambientLift_homogeneous (l a) (g a) f).C_mul _)
  have hr : PowerBoundary.restriction P = ∑ a ∈ t, c a • oppositeTuple (l a) (g a) := by
    simp only [P, map_sum, map_smul]
    apply sum_congr rfl
    intro a _
    rw [WitnessIntersection.restriction_eq, restriction_ambientLift]
  have hPB : (fun f => BoundaryProlongation.restriction WitnessTangent.dx P f) ∈
      WitnessBoundary.B 3 := by
    rw [← WitnessIntersection.restriction_eq, hr]
    exact hB
  obtain ⟨q, hq, he⟩ := NormalDivisibility.cubic_signedSum_eq_normal_multiples P hP hPB
  refine ⟨q, hq, ?_⟩
  rw [← he]
  change _ = signedSumLinear P
  simp only [P, map_sum, map_smul]
  apply sum_congr rfl
  intro a _
  change _ = c a • AmbientCancellation.signedSum (ambientLift (l a) (g a))
  rw [signedSum_ambientLift, smul_smul]

/-- The same relation stated with casts of the integer columns, ready for
coefficient extraction against any selected cubic row order. -/
theorem combination_cast_eq_normal_multiples {ι : Type*} (t : Finset ι)
    (l : ι → Fin 4) (g : ι → Fin 3 → Fin 6) (c : ι → K)
    (hB : (∑ a ∈ t, c a • oppositeTuple (K := K) (l a) (g a)) ∈ WitnessBoundary.B 3) :
    ∃ q : BoundaryProlongation.FaceTuple K,
      (∀ f, (q f).IsHomogeneous 2) ∧
      (∑ a ∈ t, (c a * MaskCharts.faceSign (DirectionLink.pairFace (l a) 0)) •
        map (Int.castRingHom K) (differenceZ (l a) (g a))) =
          AmbientCancellation.signedSum
            (fun f => FacePrimitiveSupport.normal (WitnessTangent.slope f) * q f) := by
  simpa only [cast_differenceZ] using combination_eq_normal_multiples t l g c hB

end IntegrableSystems.Variational.VBKP.ConjH.OppositeProducts
