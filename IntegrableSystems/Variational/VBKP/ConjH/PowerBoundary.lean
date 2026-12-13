module

public import IntegrableSystems.Variational.VBKP.ConjH.DirectionLink
public import IntegrableSystems.Variational.VBKP.ConjH.WitnessTangent
public import IntegrableSystems.Variational.VBKP.ConjH.NormalPowers
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Opposite powers are actual ambient boundaries

At the committed rational witness, every opposite power tuple has a homogeneous,
square-supported ambient lift whose signed sum vanishes. Two common squares
supply the lower and upper entries. Their compensating contributions on the
transverse face cancel after restriction to the actual linear star.

The upper square polynomial includes the negative upper normal, exactly as in
`DirectionLink.u_eq_square`. All face slots and square vertices use increasing
decimal masks. The construction works in every degree, including zero.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.PowerBoundary

open MvPolynomial Finset
open FacePrimitiveSupport (SquareSupported InSquare)

variable {K : Type*} [Field K]

/-- The matrix of the actual linear star, with star index first. -/
def dx (i : Fin 11) (v : Fin 16) : K := WitnessTangent.rowCoeff v i

/-- Restriction of an ambient face tuple to the actual linear star. -/
def restriction : (Fin 8 → MvPolynomial (Fin 8) K) →ₗ[K]
    (Fin 8 → MvPolynomial (Fin 11) K) where
  toFun := NormalPowers.ambientRestriction MaskCharts.faceMask dx
  map_add' p q := by
    funext f
    exact map_add _ _ _
  map_smul' c p := by
    funext f
    change aeval (NormalPowers.linearCoordinates
      (fun a i => dx (K := K) a (MaskCharts.faceMask f i))) (c • p f) = _
    simp [NormalPowers.ambientRestriction, smul_eq_C_mul]

/-- Each substituted coordinate is the committed tangent polynomial. -/
theorem linearCoordinate_eq (f i : Fin 8) :
    NormalPowers.linearCoordinates (fun a j => dx (K := K) a (MaskCharts.faceMask f j)) i =
      SixDirections.tangent (MaskCharts.faceMask f i) := by
  rw [DirectionLink.tangent_eq_cast_linear, WitnessTangent.cast_linear_eq_sum]
  rfl

/-- The restriction is polynomial evaluation along the displayed tangent rows. -/
theorem restriction_apply (p : Fin 8 → MvPolynomial (Fin 8) K) (f : Fin 8) :
    restriction p f = aeval (fun i => SixDirections.tangent (MaskCharts.faceMask f i)) (p f) := by
  change aeval _ _ = _
  exact congrArg (fun e => aeval e (p f)) (funext (linearCoordinate_eq f))

/-- Restricting a single face contribution preserves its face slot. -/
theorem restriction_single (f : Fin 8) (p : MvPolynomial (Fin 8) K) :
    restriction (Pi.single f p) = Pi.single f
      (aeval (fun i => SixDirections.tangent (MaskCharts.faceMask f i)) p) := by
  funext j
  rw [restriction_apply]
  by_cases h : j = f
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Remove one global bit, producing the increasing local face index. -/
def eraseAxis (l : Fin 4) (v : Fin 16) : Fin 8 :=
  ![⟨v.val / 2, by omega⟩, ⟨v.val % 2 + 2 * (v.val / 4), by omega⟩,
    ⟨v.val % 4 + 4 * (v.val / 8), by omega⟩, ⟨v.val % 8, by omega⟩] l

/-- The common square, expressed in the local coordinates of the opposite face. -/
def oppositeLocal (l : Fin 4) (g : Fin 6) (s : Fin 2) (q : Fin 4) : Fin 8 :=
  eraseAxis l (DirectionLink.squareMask l g s q)

/-- The opposite and transverse embeddings use precisely the same global masks. -/
theorem oppositeLocal_mask : ∀ (l : Fin 4) (g : Fin 6) (s : Fin 2) (q : Fin 4),
    MaskCharts.faceMask (DirectionLink.pairFace l s) (oppositeLocal l g s q) =
      DirectionLink.squareMask l g s q := by decide

/-- Each common square is a coordinate square in the opposite local cube. -/
theorem oppositeLocal_inSquare : ∀ (l : Fin 4) (g : Fin 6) (s : Fin 2),
    InSquare (univ.image (oppositeLocal l g s)) := by decide

/-- Each common square is a coordinate square in the transverse local cube. -/
theorem transverseLocal_inSquare : ∀ (l : Fin 4) (g : Fin 6) (s : Fin 2),
    InSquare (univ.image (DirectionLink.squareLocal l g s)) := by decide

/-- A polynomial in four square variables has square support after renaming. -/
theorem squareSupported_rename (a : Fin 4 → Fin 8)
    (ha : InSquare (univ.image a)) (p : MvPolynomial (Fin 4) K) :
    SquareSupported (rename a p) := by
  intro m hm
  apply ha.mono
  intro i hi
  have hv : i ∈ (rename a p).vars :=
    (mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩
  obtain ⟨q, _, hq⟩ := mem_vars_rename a p hv
  exact mem_image.mpr ⟨q, mem_univ q, hq⟩

/-- Square support is closed under addition. -/
theorem squareSupported_add {p q : MvPolynomial (Fin 8) K}
    (hp : SquareSupported p) (hq : SquareSupported q) : SquareSupported (p + q) := by
  intro m hm
  by_cases h : p.coeff m = 0
  · apply hq m
    intro hz
    exact hm (by simp [h, hz])
  · exact hp m h

/-- Square support is closed under scalar multiplication. -/
theorem squareSupported_smul (c : K) {p : MvPolynomial (Fin 8) K}
    (hp : SquareSupported p) : SquareSupported (c • p) := by
  intro m hm
  apply hp m
  intro hz
  apply hm
  simp [hz]

/-- The zero polynomial has square support. -/
theorem squareSupported_zero : SquareSupported (0 : MvPolynomial (Fin 8) K) := by
  intro m hm
  exact (hm (by simp)).elim

/-- Homogeneous signed ambient cycles are closed under addition. -/
theorem cycle_add {d : ℕ} {p q : Fin 8 → MvPolynomial (Fin 8) K}
    (hp : NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d p)
    (hq : NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d q) :
    NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d (p + q) := by
  refine ⟨fun f => (hp.1 f).add (hq.1 f),
    fun f => squareSupported_add (hp.2.1 f) (hq.2.1 f), ?_⟩
  simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib, hp.2.2, hq.2.2, add_zero]

/-- Homogeneous signed ambient cycles are closed under scalar multiplication. -/
theorem cycle_smul (c : K) {d : ℕ} {p : Fin 8 → MvPolynomial (Fin 8) K}
    (hp : NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d p) :
    NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d (c • p) := by
  refine ⟨fun f => (homogeneousSubmodule (Fin 8) K d).smul_mem c (hp.1 f),
    fun f => squareSupported_smul c (hp.2.1 f), ?_⟩
  simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← smul_sum, hp.2.2, smul_zero]

/-- The zero tuple is a homogeneous cycle in every degree. -/
theorem cycle_zero (d : ℕ) : NormalPowers.AmbientCycle MaskCharts.faceMask
    MaskCharts.faceSign d (0 : Fin 8 → MvPolynomial (Fin 8) K) := by
  exact ⟨fun _ => isHomogeneous_zero (Fin 8) K d, fun _ => squareSupported_zero, by simp⟩

/-- A contribution supported on one face before imposing cancellation. -/
theorem single_homogeneous {d : ℕ} (f : Fin 8) {p : MvPolynomial (Fin 8) K}
    (hp : p.IsHomogeneous d) :
    ∀ j : Fin 8, ((Pi.single f p : Fin 8 → MvPolynomial (Fin 8) K) j).IsHomogeneous d := by
  intro j
  by_cases h : j = f
  · subst j
    simpa using hp
  · simpa [Pi.single_eq_of_ne h] using
      (isHomogeneous_zero (Fin 8) K d)

/-- A contribution supported on one face retains its square support. -/
theorem single_squareSupported (f : Fin 8) {p : MvPolynomial (Fin 8) K}
    (hp : SquareSupported p) :
    ∀ j : Fin 8, SquareSupported ((Pi.single f p : Fin 8 → MvPolynomial (Fin 8) K) j) := by
  intro j
  by_cases h : j = f
  · subst j
    simpa using hp
  · simpa [Pi.single_eq_of_ne h] using (squareSupported_zero (K := K))

/-- Signed ambient summation of one face contribution. -/
theorem signedSum_single (f : Fin 8) (p : MvPolynomial (Fin 8) K) :
    (∑ j, C (MaskCharts.faceSign (K := K) j) *
      rename (MaskCharts.faceMask j) ((Pi.single f p : Fin 8 → MvPolynomial (Fin 8) K) j)) =
      C (MaskCharts.faceSign f) * rename (MaskCharts.faceMask f) p := by
  simp [Pi.single_apply, apply_ite]

/-- A square contribution and its signed compensation on the transverse face. -/
def squareCycle (l : Fin 4) (g : Fin 6) (s : Fin 2)
    (p : MvPolynomial (Fin 4) K) : Fin 8 → MvPolynomial (Fin 8) K :=
  Pi.single (DirectionLink.pairFace l s) (rename (oppositeLocal l g s) p) +
    (-(MaskCharts.faceSign (DirectionLink.pairFace l s) *
      MaskCharts.faceSign (SixDirections.transverse l g)) : K) •
      (Pi.single (SixDirections.transverse l g) (rename (DirectionLink.squareLocal l g s) p) :
        Fin 8 → MvPolynomial (Fin 8) K)

/-- The two renamed copies of a square agree in sixteen ambient coordinates. -/
theorem square_ambient_eq (l : Fin 4) (g : Fin 6) (s : Fin 2)
    (p : MvPolynomial (Fin 4) K) :
    rename (MaskCharts.faceMask (DirectionLink.pairFace l s))
        (rename (oppositeLocal l g s) p) =
      rename (MaskCharts.faceMask (SixDirections.transverse l g))
        (rename (DirectionLink.squareLocal l g s) p) := by
  rw [rename_rename, rename_rename]
  apply congrArg (fun e => rename e p)
  funext q
  exact oppositeLocal_mask l g s q

/-- A homogeneous square polynomial gives an actual signed ambient cycle. -/
theorem squareCycle_isCycle (l : Fin 4) (g : Fin 6) (s : Fin 2)
    {d : ℕ} {p : MvPolynomial (Fin 4) K} (hp : p.IsHomogeneous d) :
    NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d
      (squareCycle l g s p) := by
  have ho := hp.rename_isHomogeneous (f := oppositeLocal l g s)
  have ht := hp.rename_isHomogeneous (f := DirectionLink.squareLocal l g s)
  refine ⟨fun f => (single_homogeneous _ ho f).add
    ((homogeneousSubmodule (Fin 8) K d).smul_mem _ (single_homogeneous _ ht f)),
    fun f => squareSupported_add
      (single_squareSupported _ (squareSupported_rename _ (oppositeLocal_inSquare l g s) p) f)
      (squareSupported_smul _ (single_squareSupported _
        (squareSupported_rename _ (transverseLocal_inSquare l g s) p) f)), ?_⟩
  simp only [squareCycle, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    mul_add, mul_smul_comm, sum_add_distrib, ← smul_sum, signedSum_single]
  rw [square_ambient_eq]
  simp only [smul_eq_C_mul, map_neg, map_mul]
  have he := congrArg (C (R := K) (σ := Fin 16))
    (MaskCharts.faceSign_sq (K := K) (SixDirections.transverse l g))
  simp only [map_mul, map_one] at he
  linear_combination -(C (MaskCharts.faceSign (DirectionLink.pairFace l s)) *
    rename (MaskCharts.faceMask (SixDirections.transverse l g))
      (rename (DirectionLink.squareLocal l g s) p)) * he

/-- Renaming a common square into the opposite face gives the specified square pullback. -/
theorem opposite_square_pull (l : Fin 4) (g : Fin 6) (s : Fin 2)
    (p : MvPolynomial (Fin 4) K) :
    aeval (fun i => SixDirections.tangent
      (MaskCharts.faceMask (DirectionLink.pairFace l s) i))
      (rename (oppositeLocal l g s) p) = DirectionLink.squarePull l g s p := by
  rw [aeval_rename]
  change aeval _ p = aeval _ p
  apply congrArg (fun e => aeval e p)
  funext q
  exact congrArg SixDirections.tangent (oppositeLocal_mask l g s q)

/-- The transverse local square has the same square pullback. -/
theorem transverse_square_pull (l : Fin 4) (g : Fin 6) (s : Fin 2)
    (p : MvPolynomial (Fin 4) K) :
    aeval (fun i => SixDirections.tangent
      (MaskCharts.faceMask (SixDirections.transverse l g) i))
      (rename (DirectionLink.squareLocal l g s) p) = DirectionLink.squarePull l g s p := by
  rw [aeval_rename]
  rfl

/-- Restriction of the square cycle, with the compensation sign explicit. -/
theorem restriction_squareCycle (l : Fin 4) (g : Fin 6) (s : Fin 2)
    (p : MvPolynomial (Fin 4) K) :
    restriction (squareCycle l g s p) =
      Pi.single (DirectionLink.pairFace l s) (DirectionLink.squarePull l g s p) +
      (-(MaskCharts.faceSign (DirectionLink.pairFace l s) *
        MaskCharts.faceSign (SixDirections.transverse l g)) : K) •
        (Pi.single (SixDirections.transverse l g) (DirectionLink.squarePull l g s p) :
          Fin 8 → MvPolynomial (Fin 11) K) := by
  simp only [squareCycle, map_add, map_smul, restriction_single,
    opposite_square_pull, transverse_square_pull]

/-- The lower and upper pair faces have opposite incidence signs. -/
theorem pairFace_sign (l : Fin 4) :
    MaskCharts.faceSign (K := K) (DirectionLink.pairFace l 1) =
      -MaskCharts.faceSign (DirectionLink.pairFace l 0) := by
  fin_cases l <;> norm_num [MaskCharts.faceSign, DirectionLink.pairFace]

/-- The two opposite face slots reproduce one opposite entry. -/
theorem toFaces_single (l : Fin 4) (p : MvPolynomial (Fin 11) K) :
    OppositeIntersection.toFaces (Pi.single l p) =
      Pi.single (DirectionLink.pairFace l 0) p + Pi.single (DirectionLink.pairFace l 1) p := by
  funext f
  fin_cases l <;> fin_cases f <;>
    simp [OppositeIntersection.toFaces, DirectionLink.pairFace]

/-- An explicit ambient lift of one opposite pure power. -/
def powerCycle (l : Fin 4) (g : Fin 6) (d : ℕ) :
    Fin 8 → MvPolynomial (Fin 8) K :=
  squareCycle l g 0 (DirectionLink.squarePolynomial l g 0 ^ d) +
    squareCycle l g 1 (DirectionLink.squarePolynomial l g 1 ^ d)

/-- Both four-variable split normal polynomials are homogeneous linear forms. -/
theorem squarePolynomial_homogeneous (l : Fin 4) (g : Fin 6) (s : Fin 2) :
    (DirectionLink.squarePolynomial (K := K) l g s).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro q _
  exact (isHomogeneous_X K q).C_mul _

/-- Every single opposite pure power has a homogeneous square-supported ambient cycle. -/
theorem powerCycle_isCycle (l : Fin 4) (g : Fin 6) (d : ℕ) :
    NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d
      (powerCycle (K := K) l g d) := by
  apply cycle_add
  all_goals
    apply squareCycle_isCycle
    simpa using (squarePolynomial_homogeneous (K := K) l g _).pow d

/-- The transverse compensations cancel on the actual linear star, leaving
exactly the repeated opposite power, with no residual face signs. -/
theorem restriction_powerCycle (l : Fin 4) (g : Fin 6) (d : ℕ) :
    restriction (powerCycle (K := K) l g d) =
      OppositeIntersection.toFaces (Pi.single l (SixDirections.u l g ^ d)) := by
  simp only [powerCycle, map_add, restriction_squareCycle, map_pow,
    ← DirectionLink.u_eq_square]
  rw [toFaces_single, pairFace_sign]
  simp only [neg_mul, neg_neg, neg_smul]
  abel

/-- Opposite tuples whose repeated face tuples lift to actual ambient cycles. -/
def boundarySpace (d : ℕ) : Submodule K (OppositeIntersection.Tuple K) where
  carrier := {p | ∃ P, NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d P ∧
    restriction P = OppositeIntersection.toFaces p}
  zero_mem' := ⟨0, cycle_zero d, by ext f m; simp [OppositeIntersection.toFaces]⟩
  add_mem' := by
    rintro p q ⟨P, hP, heP⟩ ⟨Q, hQ, heQ⟩
    refine ⟨P + Q, cycle_add hP hQ, ?_⟩
    rw [map_add, heP, heQ]
    rfl
  smul_mem' := by
    rintro c p ⟨P, hP, heP⟩
    refine ⟨c • P, cycle_smul c hP, ?_⟩
    rw [map_smul, heP]
    rfl

/-- A single generator belongs to the actual boundary space. -/
theorem single_power_mem_boundarySpace (l : Fin 4) (g : Fin 6) (d : ℕ) :
    Pi.single l (SixDirections.u (K := K) l g ^ d) ∈ boundarySpace d :=
  ⟨powerCycle l g d, powerCycle_isCycle l g d, restriction_powerCycle l g d⟩

/-- All powers in any one opposite slot extend linearly to actual boundaries. -/
theorem single_mem_boundarySpace (l : Fin 4) (d : ℕ)
    {p : MvPolynomial (Fin 11) K} (hp : p ∈ OppositePowers.powerSpan (SixDirections.u l) d) :
    Pi.single l p ∈ boundarySpace d := by
  have hle : OppositePowers.powerSpan (SixDirections.u (K := K) l) d ≤
      (boundarySpace d).comap (LinearMap.single K (fun _ : Fin 4 =>
        MvPolynomial (Fin 11) K) l) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact single_power_mem_boundarySpace l g d
  exact hle hp

/-- The all-degree inclusion `D_d ⊆ B_d` at the actual rational witness. -/
theorem powerTuples_le_boundarySpace (d : ℕ) :
    OppositeIntersection.powerTuples (SixDirections.u (K := K)) d ≤ boundarySpace d := by
  intro p hp
  have he : (∑ l : Fin 4, Pi.single l (p l)) = p := by
    funext l
    simp
  rw [← he]
  apply Submodule.sum_mem
  intro l _
  exact single_mem_boundarySpace l d (OppositeIntersection.mem_powerTuples.mp hp l)

/-- The diagonal power space lies in both the actual opposite polynomial space
and the actual ambient boundary space, in every degree. -/
theorem powerTuples_le_opposite_inf_boundary (d : ℕ) :
    OppositeIntersection.powerTuples (SixDirections.u (K := K)) d ≤
      OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d ⊓ boundarySpace d :=
  le_inf (DirectionLink.powerTuples_le_oppositeSpace d) (powerTuples_le_boundarySpace d)

/-- Every power tuple has an actual homogeneous square-supported ambient lift,
with restriction along the prescribed coefficient matrix and the exact face signs. -/
theorem exists_ambientCycle_of_mem_powerTuples {d : ℕ} {p : OppositeIntersection.Tuple K}
    (hp : p ∈ OppositeIntersection.powerTuples (SixDirections.u (K := K)) d) :
    ∃ P : Fin 8 → MvPolynomial (Fin 8) K,
      NormalPowers.AmbientCycle MaskCharts.faceMask MaskCharts.faceSign d P ∧
      NormalPowers.ambientRestriction MaskCharts.faceMask
        (fun i v => (WitnessTangent.rowCoeff v i : K)) P = OppositeIntersection.toFaces p :=
  powerTuples_le_boundarySpace d hp

end IntegrableSystems.Variational.VBKP.ConjH.PowerBoundary
