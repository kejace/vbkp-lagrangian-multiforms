module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianCompletion

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Reflection and uniqueness for rational Schwarzian completion

Reflection in any subset of the four coordinate directions preserves the
actual cleared equation up to sign. Consequently the rational completion
provides eleven free radius-two values at any of the sixteen centres.

Uniqueness is proved separately from existence. It requires the actual
last-slot coefficients of the relevant faces to be nonzero. No regularity
hypothesis in this module assumes a face equation or a consistency identity.
These are rational statements over fields, not formal series chart or gluing
constructions.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianConsistency

open FormalSchwarzianCell (cleared)
open FormalSchwarzianEight (face Solution)
open FormalSchwarzianCompletion
open FormalBKPCharts (flipIndex vertex)

variable {K : Type*} [Field K]

/-- Bit reflection is its own inverse, including at nonzero centres. -/
theorem flip_involutive : ∀ n m : Fin 16,
    flipIndex n (flipIndex n m) = m := by
  decide +kernel

/-- A reflection changes the side of a facet precisely when its fixed
coordinate is reflected. -/
def reflectedFacet (n : Fin 16) (f : Fin 8) : Fin 8 :=
  ⟨(f.val ^^^ (if vertex n (FormalCorner.facet f).1 then 1 else 0)) % 8,
    Nat.mod_lt _ (by decide)⟩

/-- The Schwarzian polynomial changes sign once for each reflected direction
inside the three-face. This differs from the BKP quadratic sign convention. -/
def reflectionSign {R : Type*} [CommRing R] (n : Fin 16) (l : Fin 4) : R :=
  if Bool.xor (vertex n (![1, 0, 0, 0] l))
      (Bool.xor (vertex n (![2, 2, 1, 1] l)) (vertex n (![3, 3, 3, 2] l)))
    then -1 else 1

set_option maxHeartbeats 800000 in
/-- Universal polynomial reflection identity in the actual `faceVerts`
slot order, valid even before passing to a field. -/
theorem reflection_equation {R : Type*} [CommRing R]
    (x : Fin 16 → R) (n : Fin 16) (f : Fin 8) :
    cleared (fun i ↦ x (flipIndex n (faceVerts f i))) =
      reflectionSign n (FormalCorner.facet f).1 *
        cleared (fun i ↦ x (faceVerts (reflectedFacet n f) i)) := by
  fin_cases n <;> fin_cases f <;>
    norm_num [cleared, flipIndex, faceVerts, reflectionSign, vertex,
      FormalCorner.facet, reflectedFacet, Nat.testBit_eq_decide_div_mod_eq] <;> ring

/-- Reflect the sixteen values while retaining their original bitmask labels. -/
def reflectValues (n : Fin 16) (x : Fin 16 → K) : Fin 16 → K :=
  fun m ↦ x (flipIndex n m)

omit [Field K] in
/-- Reflection is an involution on entire value configurations. -/
theorem reflectValues_involutive (n : Fin 16) (x : Fin 16 → K) :
    reflectValues n (reflectValues n x) = x := by
  funext m
  simp only [reflectValues, flip_involutive]

/-- Every one of the sixteen reflected configurations satisfies all eight
original equations whenever the original configuration does. -/
theorem reflection_solution {x : Fin 16 → K} (hx : Solution x) (n : Fin 16) :
    Solution (reflectValues n x) := by
  intro f
  change cleared (fun i ↦ x (flipIndex n (faceVerts f i))) = 0
  rw [reflection_equation]
  change reflectionSign n (FormalCorner.facet f).1 *
    cleared (face x (reflectedFacet n f)) = 0
  rw [hx, mul_zero]

/-- Reflection gives an equivalence of the full eight-equation solution set. -/
theorem reflection_solution_iff (x : Fin 16 → K) (n : Fin 16) :
    Solution (reflectValues n x) ↔ Solution x := by
  constructor
  · intro h
    simpa only [reflectValues_involutive] using reflection_solution h n
  · exact fun h ↦ reflection_solution h n

/-- The radius-two free vertex at centre `n`, in the same eleven-slot order. -/
def reflectedStar (n : Fin 16) (i : Fin 11) : Fin 16 :=
  flipIndex n (bkpStarVertex i)

/-- The reflected free vertex labels remain distinct. -/
theorem reflectedStar_injective (n : Fin 16) : Function.Injective (reflectedStar n) := by
  intro i j hij
  have h := congrArg (flipIndex n) hij
  simp only [reflectedStar, flip_involutive] at h
  exact bkpStarVertex_injective h

/-- The completion reflected into an arbitrary rational star. -/
def reflectedCompletion (n : Fin 16) (x : Fin 11 → K) : Fin 16 → K :=
  reflectValues n (completion x)

/-- Every reflected completion solves the original ordered equations. -/
theorem reflectedCompletion_solution (n : Fin 16) {x : Fin 11 → K}
    (h : Admissible x) : Solution (reflectedCompletion n x) :=
  reflection_solution (completion_solution h) n

/-- The eleven prescribed values are fixed at every reflected centre. -/
theorem reflectedCompletion_free (n : Fin 16) {x : Fin 11 → K}
    (h : Admissible x) (i : Fin 11) :
    reflectedCompletion n x (reflectedStar n i) = x i := by
  simp only [reflectedCompletion, reflectValues, reflectedStar, flip_involutive]
  exact completion_free h i

/-- Existence for any of the sixteen independent rational stars. -/
theorem reflected_exists_solution (n : Fin 16) {x : Fin 11 → K}
    (h : Admissible x) :
    ∃ y : Fin 16 → K, Solution y ∧ ∀ i, y (reflectedStar n i) = x i :=
  ⟨reflectedCompletion n x, reflectedCompletion_solution n h, reflectedCompletion_free n h⟩

/-- The reflected completion preserves independence of all eleven inputs. -/
theorem reflectedCompletion_injective (n : Fin 16) {x y : Fin 11 → K}
    (hx : Admissible x) (hy : Admissible y)
    (hxy : reflectedCompletion n x = reflectedCompletion n y) : x = y := by
  funext i
  rw [← reflectedCompletion_free n hx i, ← reflectedCompletion_free n hy i, hxy]

/-- Uniqueness of the last slot when all other slots are prescribed. -/
theorem cell_unique {x y : Fin 8 → K} (hx : cleared x = 0) (hy : cleared y = 0)
    (hfree : ∀ i, i ≠ 7 → y i = x i)
    (hs : FormalSchwarzianEight.factoredSlope x 7 ≠ 0) : y 7 = x 7 := by
  have hu : Function.update x 7 (y 7) = y := by
    funext i
    by_cases hi : i = 7
    · subst i
      simp
    · simp [Function.update, hi, hfree i hi]
  exact last_unique x (y 7) hx (by rw [hu]; exact hy) hs

/-- The four lower faces in order of their fixed coordinate. -/
def lowerFace : Fin 4 → Fin 8 := ![0, 2, 4, 6]

/-- Every nonlast lower-face slot is an originally prescribed star vertex. -/
theorem lower_nonlast_free : ∀ l : Fin 4, ∀ i : Fin 8, i ≠ 7 →
    ∃ j : Fin 11, faceVerts (lowerFace l) i = bkpStarVertex j := by
  decide +kernel

/-- The nonlast slots of the first upper face are either initial vertices
or triple vertices already solved on a lower face. -/
theorem upper_nonlast_covered : ∀ i : Fin 8, i ≠ 7 →
    (∃ j : Fin 11, faceVerts 1 i = bkpStarVertex j) ∨
    (∃ l : Fin 4, faceVerts 1 i = faceVerts (lowerFace l) 7) := by
  decide +kernel

/-- Eleven initial, four triple, and one final vertex cover the cube. -/
theorem vertices_covered : ∀ v : Fin 16,
    (∃ j : Fin 11, v = bkpStarVertex j) ∨
    (∃ l : Fin 4, v = faceVerts (lowerFace l) 7) ∨ v = 15 := by
  decide +kernel

/-- Only the four lower last-slot coefficients and one upper coefficient
are needed to establish uniqueness of completion. -/
structure SolvingRegular (x : Fin 16 → K) : Prop where
  lower : ∀ l, FormalSchwarzianEight.factoredSlope (face x (lowerFace l)) 7 ≠ 0
  upper : FormalSchwarzianEight.factoredSlope (face x 1) 7 ≠ 0

/-- Four lower solves followed by one upper solve determine all sixteen
values. This uses the actual cleared polynomial, with no rational ansatz. -/
theorem solution_unique {x y : Fin 16 → K} (hx : Solution x) (hy : Solution y)
    (hr : SolvingRegular x) (hstar : ∀ i, y (bkpStarVertex i) = x (bkpStarVertex i)) :
    y = x := by
  have hl (l : Fin 4) : y (faceVerts (lowerFace l) 7) = x (faceVerts (lowerFace l) 7) := by
    apply cell_unique (hx (lowerFace l)) (hy (lowerFace l)) _ (hr.lower l)
    intro i hi
    obtain ⟨j, hj⟩ := lower_nonlast_free l i hi
    change y (faceVerts (lowerFace l) i) = x (faceVerts (lowerFace l) i)
    rw [hj]
    exact hstar j
  have ht : y 15 = x 15 := by
    apply cell_unique (hx 1) (hy 1) _ hr.upper
    intro i hi
    change y (faceVerts 1 i) = x (faceVerts 1 i)
    obtain ⟨j, hj⟩ | ⟨l, hj⟩ := upper_nonlast_covered i hi
    · rw [hj]
      exact hstar j
    · rw [hj]
      exact hl l
  funext v
  obtain ⟨j, hj⟩ | ⟨l, hj⟩ | hj := vertices_covered v
  · rw [hj]
    exact hstar j
  · rw [hj]
    exact hl l
  · rw [hj]
    exact ht

/-- A solution with prescribed admissible star data agrees with the explicit
rational completion whenever its five solving coefficients are nonzero. -/
theorem completion_unique {x : Fin 11 → K} (h : Admissible x)
    (hr : SolvingRegular (completion x)) {y : Fin 16 → K} (hy : Solution y)
    (hfree : ∀ i, y (bkpStarVertex i) = x i) : y = completion x := by
  apply solution_unique (completion_solution h) hy hr
  intro i
  rw [completion_free h i]
  exact hfree i

/-- The simultaneous cell-rigidity locus supplies the five actual solving
coefficients. This lemma adds no new nonvanishing assumption to that locus. -/
theorem locus_solvingRegular {x : Fin 16 → K} (h : FormalSchwarzianEight.Locus x) :
    SolvingRegular x := by
  constructor
  · intro l
    rw [← FormalSchwarzianEight.slope_factored]
    exact FormalSchwarzianEight.regular h (lowerFace l) 7
  · rw [← FormalSchwarzianEight.slope_factored]
    exact FormalSchwarzianEight.regular h 1 7

/-- Uniqueness transports to all sixteen reflected stars using the same five
local solving coefficients, before reflection. -/
theorem reflectedCompletion_unique (n : Fin 16) {x : Fin 11 → K}
    (h : Admissible x) (hr : SolvingRegular (completion x))
    {y : Fin 16 → K} (hy : Solution y)
    (hfree : ∀ i, y (reflectedStar n i) = x i) : y = reflectedCompletion n x := by
  have hs (i : Fin 11) : reflectValues n y (bkpStarVertex i) = x i := hfree i
  have he := completion_unique h hr (reflection_solution hy n) hs
  have ht := congrArg (reflectValues n) he
  simpa only [reflectedCompletion, reflectValues_involutive] using ht

/-- Existence and uniqueness of the rational solution at each centre under
explicit denominator conditions and five nonzero solving coefficients. -/
theorem reflected_exists_unique_solution (n : Fin 16) {x : Fin 11 → K}
    (h : Admissible x) (hr : SolvingRegular (completion x)) :
    ∃! y : Fin 16 → K, Solution y ∧ ∀ i, y (reflectedStar n i) = x i := by
  refine ⟨reflectedCompletion n x,
    ⟨reflectedCompletion_solution n h, reflectedCompletion_free n h⟩, ?_⟩
  intro y hy
  exact reflectedCompletion_unique n h hr hy.1 hy.2

section CharacteristicZero

variable [CharZero K]

/-- The characteristic-zero witness satisfies all solving-coefficient
conditions as well as all explicit denominator conditions. -/
theorem witness_solvingRegular : SolvingRegular (completion (witness (K := K))) :=
  locus_solvingRegular witness_locus

/-- Each reflected rational star has a nonempty domain on which the full
ordered equation system is uniquely solvable. -/
theorem witness_reflected_unique (n : Fin 16) :
    ∃! y : Fin 16 → K, Solution y ∧ ∀ i, y (reflectedStar n i) = witness i :=
  reflected_exists_unique_solution n witness_admissible witness_solvingRegular

end CharacteristicZero

end IntegrableSystems.Variational.VBKP.FormalSchwarzianConsistency
