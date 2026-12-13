module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianConsistency
public import Mathlib.RingTheory.Localization.FractionRing

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Centered formal Schwarzian solution stars at zero

The eleven translated independent series have no polynomial relations. We
prove this by undoing the translation in the polynomial ring, before passing
to formal series and their fraction field. Nonzero numerator certificates can
therefore be checked at the already established integer witness. In particular,
the Moutard denominators are nonzero in the fraction field even when some of
their constant terms vanish at the chosen base point.

Four lower affine solves and one upper affine solve have unit coefficients
at every point of the simultaneous locus. Their formal solution agrees with
the committed rational completion in the fraction field. Injectivity then
descends all eight equations to formal series. The centered output fixes all
eleven independent series and has zero constant terms at all sixteen vertices.
No consistency equation is assumed, and no reflection or analytic convergence
is asserted.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianFraction

open MvPowerSeries
open FormalSchwarzianCompletion

variable {K : Type*} [Field K]

abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 11) K
abbrev Frac (K : Type*) [Field K] := FractionRing (FormalCorner.Star K)

/-- The canonical inclusion into the fraction field. -/
def inclusion : FormalCorner.Star K →+* Frac K := algebraMap _ _

/-- No formal series is lost on passage to the fraction field. -/
theorem inclusion_injective : Function.Injective (inclusion (K := K)) :=
  IsFractionRing.injective _ _

/-- Independent physical values, with arbitrary prescribed constant terms. -/
def initial (x : Fin 11 → K) (i : Fin 11) : FormalCorner.Star K := C (x i) + X i

@[simp] theorem initial_constant (x : Fin 11 → K) (i : Fin 11) :
    constantCoeff (initial x i) = x i := by simp [initial]

/-- Translation as an endomorphism of the polynomial ring. -/
def translate (x : Fin 11 → K) : Poly K →+* Poly K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ MvPolynomial.C (x i) + MvPolynomial.X i)

/-- Translation has the expected polynomial inverse. -/
theorem translate_leftInverse (x : Fin 11 → K) :
    (translate (fun i ↦ -x i)).comp (translate x) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [translate]
  · intro i
    simp [translate]

/-- Translation preserves polynomial independence. -/
theorem translate_injective (x : Fin 11 → K) : Function.Injective (translate x) := by
  intro p q h
  have h' := congrArg (translate (fun i ↦ -x i)) h
  simpa only [← RingHom.comp_apply, translate_leftInverse, RingHom.id_apply] using h'

/-- Evaluate a polynomial on the translated independent formal series. -/
def seriesEval (x : Fin 11 → K) : Poly K →+* FormalCorner.Star K :=
  MvPolynomial.eval₂Hom C (initial x)

/-- Polynomial evaluation on the independent series is polynomial translation
followed by the faithful inclusion of polynomials in formal series. -/
theorem seriesEval_eq (x : Fin 11 → K) :
    seriesEval x = MvPolynomial.coeToMvPowerSeries.ringHom.comp (translate x) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [seriesEval, translate, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · intro i
    simp [seriesEval, translate, initial, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- Arbitrary translation of the free star variables introduces no relation. -/
theorem seriesEval_injective (x : Fin 11 → K) : Function.Injective (seriesEval x) := by
  rw [seriesEval_eq]
  exact (MvPolynomial.coe_injective _ _).comp (translate_injective x)

/-- Polynomial evaluation on the same free data in the fraction field. -/
def fractionEval (x : Fin 11 → K) : Poly K →+* Frac K :=
  inclusion.comp (seriesEval x)

@[simp] theorem fractionEval_X (x : Fin 11 → K) (i : Fin 11) :
    fractionEval x (MvPolynomial.X i) = inclusion (initial x i) := by
  simp [fractionEval, seriesEval]

/-- A polynomial nonzero at any one specialization remains nonzero on the
translated independent formal inputs. -/
theorem fractionEval_ne (x w : Fin 11 → K) (p : Poly K)
    (hp : MvPolynomial.eval w p ≠ 0) : fractionEval x p ≠ 0 := by
  intro h
  have hi := inclusion_injective.comp (seriesEval_injective x)
  have hz : p = 0 := hi (by simpa [fractionEval] using h)
  exact hp (by simp [hz])

section Certificates

variable {F : Type*} [Field F]
variable (e : Poly K →+* F)

/-- Clear the three denominators of a triple parameter combination. -/
theorem tri_ne (a b c d f g : Poly K)
    (hd : e d ≠ 0) (hf : e f ≠ 0) (hg : e g ≠ 0)
    (hn : e (a*f*g-b*d*g+c*d*f) ≠ 0) :
    triDen (e a / e d) (e b / e f) (e c / e g) ≠ 0 := by
  intro h
  apply hn
  simp only [map_add, map_sub, map_mul]
  unfold triDen at h
  field_simp at h
  linear_combination h

/-- Clear the six denominators of the Pfaffian, keeping the certificate
factored so that specialization remains cheap. -/
theorem pf_ne (a b c d f g u v w r s t : Poly K)
    (hu : e u ≠ 0) (hv : e v ≠ 0) (hw : e w ≠ 0)
    (hr : e r ≠ 0) (hs : e s ≠ 0) (ht : e t ≠ 0)
    (hn : e (a*g*v*w*r*s-b*f*u*w*r*t+c*d*u*v*s*t) ≠ 0) :
    pf (e a/e u) (e b/e v) (e c/e w) (e d/e r) (e f/e s) (e g/e t) ≠ 0 := by
  intro h
  apply hn
  simp only [map_add, map_sub, map_mul]
  unfold pf at h
  field_simp at h
  linear_combination h

end Certificates

variable [CharZero K]

/-- Every translated independent formal star is in the rational admissible
domain over its fraction field. No condition on its constant terms is needed. -/
theorem initial_admissible (x : Fin 11 → K) :
    Admissible (fun i ↦ inclusion (initial x i)) := by
  let e := fractionEval x
  let P : Fin 11 → Poly K := MvPolynomial.X
  have cert (p : Poly K) (hp : MvPolynomial.eval (witness (K := K)) p ≠ 0) :
      e p ≠ 0 := fractionEval_ne x witness p hp
  have hd5 : e (P 5-P 0) ≠ 0 := cert _ (by norm_num [P, witness])
  have hd6 : e (P 6-P 0) ≠ 0 := cert _ (by norm_num [P, witness])
  have hd7 : e (P 7-P 0) ≠ 0 := cert _ (by norm_num [P, witness])
  have hd8 : e (P 8-P 0) ≠ 0 := cert _ (by norm_num [P, witness])
  have hd9 : e (P 9-P 0) ≠ 0 := cert _ (by norm_num [P, witness])
  have hd10 : e (P 10-P 0) ≠ 0 := cert _ (by norm_num [P, witness])
  have hp : e (P 1-P 2) ≠ 0 := cert _ (by norm_num [P, witness])
  have hq : e (P 1-P 3) ≠ 0 := cert _ (by norm_num [P, witness])
  have hr : e (P 1-P 4) ≠ 0 := cert _ (by norm_num [P, witness])
  have hs : e (P 2-P 3) ≠ 0 := cert _ (by norm_num [P, witness])
  have ht : e (P 2-P 4) ≠ 0 := cert _ (by norm_num [P, witness])
  have hu : e (P 3-P 4) ≠ 0 := cert _ (by norm_num [P, witness])
  change Regular (parameters (fun i ↦ inclusion (initial x i)))
  have hx (i : Fin 11) : inclusion (initial x i) = e (P i) := (fractionEval_X x i).symm
  simp only [parameters, hx, ← map_sub]
  refine ⟨div_ne_zero hp hd5, div_ne_zero hq hd6, div_ne_zero hr hd7,
    div_ne_zero hs hd8, div_ne_zero ht hd9, div_ne_zero hu hd10, ?_, ?_, ?_, ?_, ?_⟩
  · apply tri_ne e _ _ _ _ _ _ hd5 hd6 hd8
    exact cert _ (by norm_num [P, witness])
  · apply tri_ne e _ _ _ _ _ _ hd5 hd7 hd9
    exact cert _ (by norm_num [P, witness])
  · apply tri_ne e _ _ _ _ _ _ hd6 hd7 hd10
    exact cert _ (by norm_num [P, witness])
  · apply tri_ne e _ _ _ _ _ _ hd8 hd9 hd10
    exact cert _ (by norm_num [P, witness])
  · apply pf_ne e _ _ _ _ _ _ _ _ _ _ _ _ hd5 hd6 hd7 hd8 hd9 hd10
    exact cert _ (by norm_num [P, witness])

/-- Rational existence on the independent translated formal star. The
subsequent origin module proves that this solution has regular formal entries. -/
theorem fraction_solution (x : Fin 11 → K) :
    FormalSchwarzianEight.Solution
      (completion (fun i ↦ inclusion (initial x i))) :=
  completion_solution (initial_admissible x)

/-- The rational solution retains exactly the eleven independent inputs. -/
theorem fraction_free (x : Fin 11 → K) (i : Fin 11) :
    completion (fun j ↦ inclusion (initial x j)) (bkpStarVertex i) =
      inclusion (initial x i) :=
  completion_free (initial_admissible x) i

end IntegrableSystems.Variational.VBKP.FormalSchwarzianFraction

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianOrigin

open MvPowerSeries
open FormalSchwarzianCell (cleared)
open FormalSchwarzianEight (face factoredSlope)
open FormalSchwarzianConsistency (lowerFace)
open FormalSchwarzianFraction (initial inclusion Frac)

variable {K : Type*} [Field K]

/-- Last-slot solving coefficient, as a polynomial over any commutative ring. -/
def pivot {R : Type*} [CommRing R] (u : Fin 8 → R) : R := factoredSlope u 7

/-- Ring homomorphisms preserve the actual cleared equation. -/
theorem map_cleared {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (u : Fin 8 → R) :
    e (cleared u) = cleared (fun i ↦ e (u i)) := by
  simp [cleared]

/-- Ring homomorphisms preserve the last-slot coefficient. -/
theorem map_pivot {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (u : Fin 8 → R) :
    e (pivot u) = pivot (fun i ↦ e (u i)) := by
  simp [pivot, factoredSlope]

/-- The cleared equation is affine in its last slot over every commutative ring. -/
theorem affine {R : Type*} [CommRing R] (u : Fin 8 → R) (t : R) :
    cleared (Function.update u 7 t) = cleared u + (t-u 7) * pivot u := by
  simp [cleared, pivot, factoredSlope, Function.update]
  ring

/-- The coefficient does not depend on the value being solved for. -/
theorem pivot_update {R : Type*} [CommRing R] (u : Fin 8 → R) (t : R) :
    pivot (Function.update u 7 t) = pivot u := by
  simp [pivot, factoredSlope, Function.update]

/-- Affine solve using the formal inverse of the last-slot coefficient. -/
def solve (u : Fin 8 → FormalCorner.Star K) : FormalCorner.Star K :=
  u 7 - cleared u * (pivot u)⁻¹

/-- A unit coefficient makes the affine formula an actual formal solution. -/
theorem solve_equation (u : Fin 8 → FormalCorner.Star K)
    (hu : constantCoeff (pivot u) ≠ 0) :
    cleared (Function.update u 7 (solve u)) = 0 := by
  rw [affine]
  have hi := MvPowerSeries.inv_mul_cancel (pivot u) hu
  unfold solve
  calc
    cleared u + (u 7-cleared u*(pivot u)⁻¹-u 7)*pivot u =
      cleared u-cleared u*((pivot u)⁻¹*pivot u) := by ring
    _ = 0 := by rw [hi]; ring

/-- Solving at a scalar solution preserves the prescribed base value. -/
theorem solve_constant (u : Fin 8 → FormalCorner.Star K) (b : Fin 8 → K)
    (hb : ∀ i, constantCoeff (u i) = b i) (he : cleared b = 0) :
    constantCoeff (solve u) = b 7 := by
  have hc : constantCoeff (cleared u) = 0 := by
    rw [map_cleared]
    simpa only [hb] using he
  simp [solve, hc, hb]

/-- A generic table with eleven initial values, four lower solved values,
and one top value. The order of the four lower values is `lowerFace`. -/
def table {R : Type*} (s : Fin 11 → R) (t : Fin 4 → R) (v : R) : Fin 16 → R :=
  ![s 0, s 1, s 2, s 5, s 3, s 6, s 8, t 3,
    s 4, s 7, s 9, t 2, s 10, t 1, t 0, v]

/-- The table fixes all eleven prescribed slots. -/
theorem table_free {R : Type*} (s : Fin 11 → R) (t : Fin 4 → R) (v : R)
    (i : Fin 11) : table s t v (bkpStarVertex i) = s i := by
  fin_cases i <;> rfl

/-- Last slots of the four lower faces are the four triple vertices. -/
theorem table_lower {R : Type*} (s : Fin 11 → R) (t : Fin 4 → R) (v : R)
    (l : Fin 4) : table s t v (faceVerts (lowerFace l) 7) = t l := by
  fin_cases l <;> rfl

/-- The unsolved seed already has the correct constants at every vertex. -/
def seed (x : Fin 16 → K) : Fin 16 → FormalCorner.Star K :=
  table (initial (fun i ↦ x (bkpStarVertex i)))
    (fun l ↦ C (x (faceVerts (lowerFace l) 7))) (C (x 15))

/-- Constant terms of the seed are the specified sixteen base values. -/
theorem seed_constant (x : Fin 16 → K) (v : Fin 16) :
    constantCoeff (seed x v) = x v := by
  fin_cases v <;> simp [seed, table, initial, bkpStarVertex, lowerFace, faceVerts]

/-- Four independent lower affine solves inside the formal series ring. -/
def lowerValues (x : Fin 16 → K) : Fin 16 → FormalCorner.Star K :=
  table (initial (fun i ↦ x (bkpStarVertex i)))
    (fun l ↦ solve (fun j ↦ seed x (faceVerts (lowerFace l) j))) (C (x 15))

/-- Lower solving does not alter any initial coordinate. -/
theorem lowerValues_free (x : Fin 16 → K) (i : Fin 11) :
    lowerValues x (bkpStarVertex i) = initial (fun j ↦ x (bkpStarVertex j)) i :=
  table_free _ _ _ i

/-- Each lower face differs from its seed precisely at the last slot. -/
theorem lowerValues_face (x : Fin 16 → K) (l : Fin 4) :
    (fun j ↦ lowerValues x (faceVerts (lowerFace l) j)) =
      Function.update (fun j ↦ seed x (faceVerts (lowerFace l) j)) 7
        (solve (fun j ↦ seed x (faceVerts (lowerFace l) j))) := by
  funext j
  fin_cases l <;> fin_cases j <;>
    simp [lowerValues, seed, table, lowerFace, faceVerts, Function.update]

/-- The seed's four solving coefficients are units on the simultaneous locus. -/
theorem seed_pivot_ne {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x)
    (l : Fin 4) :
    constantCoeff (pivot (fun j ↦ seed x (faceVerts (lowerFace l) j))) ≠ 0 := by
  rw [map_pivot]
  simp only [seed_constant]
  exact (FormalSchwarzianConsistency.locus_solvingRegular hx).lower l

/-- The four lower solved equations hold before the top solve. -/
theorem lowerValues_equation {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x)
    (l : Fin 4) : cleared (fun j ↦ lowerValues x (faceVerts (lowerFace l) j)) = 0 := by
  rw [lowerValues_face]
  exact solve_equation _ (seed_pivot_ne hx l)

/-- The lower solves preserve every constant term. -/
theorem lowerValues_constant {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x)
    (v : Fin 16) : constantCoeff (lowerValues x v) = x v := by
  have hc (l : Fin 4) := solve_constant
    (fun j ↦ seed x (faceVerts (lowerFace l) j))
    (fun j ↦ x (faceVerts (lowerFace l) j))
    (fun j ↦ seed_constant x _) (FormalSchwarzianEight.solution hx (lowerFace l))
  fin_cases v <;> simp [lowerValues, table, initial, bkpStarVertex] <;>
    first | exact hc 3 | exact hc 2 | exact hc 1 | exact hc 0

/-- The fifth affine solve completes the top vertex using the first upper face. -/
def tau (x : Fin 16 → K) : Fin 16 → FormalCorner.Star K :=
  Function.update (lowerValues x) 15 (solve (fun j ↦ lowerValues x (faceVerts 1 j)))

/-- The top solve preserves the eleven independent initial coordinates. -/
theorem tau_free (x : Fin 16 → K) (i : Fin 11) :
    tau x (bkpStarVertex i) = initial (fun j ↦ x (bkpStarVertex j)) i := by
  have hi : bkpStarVertex i ≠ 15 := by fin_cases i <;> decide
  simp only [tau, Function.update_of_ne hi, lowerValues_free]

/-- The final formal series have exactly the prescribed scalar base point. -/
theorem tau_constant {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x)
    (v : Fin 16) : constantCoeff (tau x v) = x v := by
  by_cases hv : v = 15
  · subst v
    simp only [tau, Function.update_self]
    exact solve_constant _ (fun j ↦ x (faceVerts 1 j))
      (fun j ↦ lowerValues_constant hx _) (FormalSchwarzianEight.solution hx 1)
  · simpa only [tau, Function.update_of_ne hv] using lowerValues_constant hx v

/-- Updating the top vertex leaves all lower faces unchanged. -/
theorem tau_lower (x : Fin 16 → K) (l : Fin 4) :
    (fun j ↦ tau x (faceVerts (lowerFace l) j)) =
      (fun j ↦ lowerValues x (faceVerts (lowerFace l) j)) := by
  funext j
  have hi : faceVerts (lowerFace l) j ≠ 15 := by
    fin_cases l <;> fin_cases j <;> decide
  simp only [tau, Function.update_of_ne hi]

/-- The first upper face is the fifth solved affine equation. -/
theorem tau_upper (x : Fin 16 → K) :
    (fun j ↦ tau x (faceVerts 1 j)) =
      Function.update (fun j ↦ lowerValues x (faceVerts 1 j)) 7
        (solve (fun j ↦ lowerValues x (faceVerts 1 j))) := by
  funext j
  fin_cases j <;> simp [tau, faceVerts, Function.update]

/-- Exactly the four lower equations and the first upper equation have so far
been solved directly by unit affine solves. -/
theorem tau_five {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x) :
    (∀ l, cleared (fun j ↦ tau x (faceVerts (lowerFace l) j)) = 0) ∧
      cleared (fun j ↦ tau x (faceVerts 1 j)) = 0 := by
  constructor
  · intro l
    rw [tau_lower]
    exact lowerValues_equation hx l
  · rw [tau_upper]
    apply solve_equation
    rw [map_pivot]
    simp only [lowerValues_constant hx]
    exact (FormalSchwarzianConsistency.locus_solvingRegular hx).upper

section FieldComparison

variable {F : Type*} [Field F]

/-- Five solved equations suffice for comparison with a full rational
solution. This statement does not assume the remaining three equations for
its reference configuration. -/
theorem five_unique {u v : Fin 16 → F}
    (hl : ∀ l, cleared (face u (lowerFace l)) = 0)
    (ht : cleared (face u 1) = 0) (hv : FormalSchwarzianEight.Solution v)
    (hr : FormalSchwarzianConsistency.SolvingRegular u)
    (hs : ∀ i, v (bkpStarVertex i) = u (bkpStarVertex i)) : v = u := by
  have hlow (l : Fin 4) : v (faceVerts (lowerFace l) 7) =
      u (faceVerts (lowerFace l) 7) := by
    apply FormalSchwarzianConsistency.cell_unique (hl l) (hv (lowerFace l)) _ (hr.lower l)
    intro i hi
    obtain ⟨j, hj⟩ := FormalSchwarzianConsistency.lower_nonlast_free l i hi
    change v (faceVerts (lowerFace l) i) = u (faceVerts (lowerFace l) i)
    rw [hj]
    exact hs j
  have htop : v 15 = u 15 := by
    apply FormalSchwarzianConsistency.cell_unique ht (hv 1) _ hr.upper
    intro i hi
    change v (faceVerts 1 i) = u (faceVerts 1 i)
    obtain ⟨j, hj⟩ | ⟨l, hj⟩ := FormalSchwarzianConsistency.upper_nonlast_covered i hi
    · rw [hj]
      exact hs j
    · rw [hj]
      exact hlow l
  funext n
  obtain ⟨j, hj⟩ | ⟨l, hj⟩ | hj := FormalSchwarzianConsistency.vertices_covered n
  · rw [hj]
    exact hs j
  · rw [hj]
    exact hlow l
  · rw [hj]
    exact htop

end FieldComparison

/-- A formal unit remains nonzero in the fraction field. -/
theorem inclusion_ne {s : FormalCorner.Star K} (hs : constantCoeff s ≠ 0) :
    inclusion s ≠ 0 := by
  intro h
  have hz : s = 0 := FormalSchwarzianFraction.inclusion_injective (by simpa using h)
  exact hs (by simp [hz])

/-- The five solving coefficients of our constructed formal solution remain
nonzero in the fraction field, since their constants are the original slopes. -/
theorem tau_solvingRegular {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x) :
    FormalSchwarzianConsistency.SolvingRegular (fun v ↦ inclusion (tau x v)) := by
  have hp (f : Fin 8) (h : pivot (face x f) ≠ 0) :
      pivot (fun j ↦ inclusion (tau x (faceVerts f j))) ≠ 0 := by
    rw [← map_pivot]
    apply inclusion_ne
    rw [map_pivot]
    change pivot (fun j ↦ x (faceVerts f j)) ≠ 0 at h
    simpa only [tau_constant hx] using h
  constructor
  · intro l
    exact hp (lowerFace l) ((FormalSchwarzianConsistency.locus_solvingRegular hx).lower l)
  · exact hp 1 (FormalSchwarzianConsistency.locus_solvingRegular hx).upper

variable [CharZero K]

/-- The unit-affine formal construction agrees with the committed rational
completion. Admissibility comes from polynomial independence; solving
regularity comes from the constructed series rather than from the ansatz. -/
theorem tau_eq_fraction_completion {x : Fin 16 → K}
    (hx : FormalSchwarzianEight.Locus x) :
    (fun v ↦ inclusion (tau x v)) =
      FormalSchwarzianCompletion.completion
        (fun i ↦ inclusion (initial (fun j ↦ x (bkpStarVertex j)) i)) := by
  apply Eq.symm
  apply five_unique (u := fun v ↦ inclusion (tau x v))
  · intro l
    change cleared (fun j ↦ inclusion (tau x (faceVerts (lowerFace l) j))) = 0
    rw [← map_cleared, (tau_five hx).1 l, map_zero]
  · change cleared (fun j ↦ inclusion (tau x (faceVerts 1 j))) = 0
    rw [← map_cleared, (tau_five hx).2, map_zero]
  · exact FormalSchwarzianFraction.fraction_solution _
  · exact tau_solvingRegular hx
  · intro i
    rw [tau_free]
    exact FormalSchwarzianFraction.fraction_free _ i

/-- All eight original ordered Schwarzian equations hold for the formal
construction, by injective descent from the rational completion. -/
theorem tau_solution {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x)
    (f : Fin 8) : cleared (fun j ↦ tau x (faceVerts f j)) = 0 := by
  apply FormalSchwarzianFraction.inclusion_injective
  rw [map_zero, map_cleared]
  have he := tau_eq_fraction_completion hx
  have hf := FormalSchwarzianFraction.fraction_solution (fun i ↦ x (bkpStarVertex i)) f
  change cleared (fun j ↦ FormalSchwarzianCompletion.completion
    (fun i ↦ inclusion (initial (fun k ↦ x (bkpStarVertex k)) i)) (faceVerts f j)) = 0 at hf
  rw [← he] at hf
  exact hf

/-- Centered formal variables at the zero vertex star. -/
def chartVariables (x : Fin 16 → K) (v : Fin 16) : FormalCorner.Star K :=
  tau x v - C (x v)

omit [CharZero K] in
/-- All sixteen chart variables vanish at the origin. -/
theorem chartVariables_constant {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x)
    (v : Fin 16) : constantCoeff (chartVariables x v) = 0 := by
  simp [chartVariables, tau_constant hx]

omit [CharZero K] in
/-- The eleven independent centered coordinates are exactly the free series. -/
theorem chartVariables_free (x : Fin 16 → K) (i : Fin 11) :
    chartVariables x (bkpStarVertex i) = X i := by
  simp [chartVariables, tau_free, initial]

/-- The centered origin chart annihilates all eight translated cleared
Schwarzian equations, with the original ordered face table. -/
theorem chartVariables_solution {x : Fin 16 → K} (hx : FormalSchwarzianEight.Locus x)
    (f : Fin 8) :
    cleared (fun j ↦ C (FormalSchwarzianEight.face x f j) +
      chartVariables x (faceVerts f j)) = 0 := by
  have he : (fun j ↦ C (face x f j) + chartVariables x (faceVerts f j)) =
      (fun j ↦ tau x (faceVerts f j)) := by
    funext j
    dsimp [chartVariables, face]
    ring
  rw [he]
  exact tau_solution hx f

/-- A centered formal solution star at zero exists at every point of the
simultaneous regular Schwarzian locus over any characteristic-zero field. -/
theorem exists_solution_star (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x) :
    ∃ a : Fin 16 → FormalCorner.Star K,
      (∀ n, constantCoeff (a n) = 0) ∧
      (∀ i, a (bkpStarVertex i) = X i) ∧
      (∀ f, cleared (fun j ↦ C (FormalSchwarzianEight.face x f j) +
        a (faceVerts f j)) = 0) :=
  ⟨chartVariables x, chartVariables_constant hx, chartVariables_free x,
    chartVariables_solution hx⟩

/-- In particular the previously committed rational witness has a centered
formal solution star with all eight equations, without extra assumptions. -/
theorem witness_solution_star :
    ∃ a : Fin 16 → FormalCorner.Star K,
      (∀ n, constantCoeff (a n) = 0) ∧
      (∀ i, a (bkpStarVertex i) = X i) ∧
      (∀ f, cleared (fun j ↦ C (FormalSchwarzianEight.face
        (FormalSchwarzianEight.point (K := K)) f j) + a (faceVerts f j)) = 0) :=
  exists_solution_star _ FormalSchwarzianEight.point_mem

end IntegrableSystems.Variational.VBKP.FormalSchwarzianOrigin
