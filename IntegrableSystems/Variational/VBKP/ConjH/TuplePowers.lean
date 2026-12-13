module

public import IntegrableSystems.Variational.VBKP.ConjH.SixDirections
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeIntersection
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeCurl

/-!
# The twenty-four opposite powers as actual face tuples

The four opposite pairs occupy slots `2*l, 2*l+1`. A power in one pair is
the same polynomial in its two slots and zero elsewhere. The polynomial
coordinates are the eleven star masks in increasing decimal order. Thus
the independent family here lives in eight-tuples, even though powers
belonging to different pairs need not be independent in one polynomial ring.

All derivatives below are ordinary coordinate partial derivatives of the
actual tuple entries. Independence and nonzero coordinate slopes are proved
from the committed six-direction results, rather than supplied by callers.
The last theorem specializes the curl correction to this representation.
Its remaining inputs concern abstract boundary and opposite submodules:
derivative stability, containment of the top powers, and the lower-degree
intersection bound. This module defines neither of those submodules and
does not assert a geometric intersection or a formal exactness theorem.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.TuplePowers

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Polynomials in the star coordinates in increasing mask order. -/
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 11) K

/-- Eight face slots in the order `f = 2*l+s`. -/
abbrev FaceTuple (K : Type*) [Field K] := Fin 8 → Poly K

/-- Four opposite pairs, with six transverse directions in each pair. -/
abbrev PowerIndex := Fin 4 × Fin 6

/-- The actual degree power supported on precisely one opposite pair. -/
def power (d : ℕ) (v : PowerIndex) : FaceTuple K :=
  OppositeIntersection.toFaces
    (Pi.single v.1 (SixDirections.u (K := K) v.1 v.2 ^ d))

/-- The coordinate coefficient of the split-normal linear form. -/
def uCoeff (v : PowerIndex) (i : Fin 11) : K :=
  OppositePowers.slope (SixDirections.u (K := K) v.1 v.2) i

/-- These coefficients are exactly the integer split-normal slopes. -/
theorem uCoeff_eq_directionRow (v : PowerIndex) (i : Fin 11) :
    uCoeff (K := K) v i = (SixDirections.directionRow v.1 v.2 i : K) := by
  classical
  apply C_injective
  rw [uCoeff, ← OppositePowers.pderiv_linear (SixDirections.u_homogeneous v.1 v.2)]
  simp [SixDirections.u, Pi.single_apply]

/-- Differentiation is performed separately in each of the eight face slots. -/
def facePartial (i : Fin 11) : FaceTuple K →ₗ[K] FaceTuple K where
  toFun p f := pderiv i (p f)
  map_add' p q := by
    funext f
    exact map_add (pderiv i) (p f) (q f)
  map_smul' c p := by
    funext f
    exact Derivation.map_smul (pderiv i) c (p f)

/-- Evaluation of the tuple partial is the ordinary polynomial partial. -/
@[simp] theorem partial_apply (i : Fin 11) (p : FaceTuple K) (f : Fin 8) :
    facePartial i p f = pderiv i (p f) := rfl

/-- Repeating opposite entries commutes with coordinate differentiation. -/
theorem partial_toFaces (i : Fin 11) (p : OppositeIntersection.Tuple K) :
    facePartial i (OppositeIntersection.toFaces p) =
      OppositeIntersection.toFaces (OppositeIntersection.tuplePderiv i p) := rfl

/-- Ordinary mixed partials commute in every face slot. -/
theorem partial_comm (i j : Fin 11) (p : FaceTuple K) :
    facePartial i (facePartial j p) = facePartial j (facePartial i p) := by
  funext f
  exact pderiv_comm i j (p f)

/-- Commutation also holds as an equality of composed linear maps. -/
theorem partial_comp (i j : Fin 11) :
    (facePartial (K := K) i).comp (facePartial j) = (facePartial j).comp (facePartial i) := by
  apply LinearMap.ext
  intro p
  exact partial_comm i j p

/-- The lower slot detects the power belonging to its own pair. -/
@[simp] theorem power_minusFace (d : ℕ) (v : PowerIndex) (l : Fin 4) :
    power (K := K) d v (OppositeIntersection.minusFace l) =
      Pi.single (M := fun _ : Fin 4 => Poly K) v.1 (SixDirections.u v.1 v.2 ^ d) l :=
  (OppositeIntersection.toFaces_pair _ l).1

/-- The upper slot has exactly the same value as the lower slot. -/
@[simp] theorem power_plusFace (d : ℕ) (v : PowerIndex) (l : Fin 4) :
    power (K := K) d v (OppositeIntersection.plusFace l) =
      Pi.single (M := fun _ : Fin 4 => Poly K) v.1 (SixDirections.u v.1 v.2 ^ d) l :=
  (OppositeIntersection.toFaces_pair _ l).2

/-- In its own lower face slot a tuple contains the indicated polynomial power. -/
theorem power_own_minusFace (d : ℕ) (v : PowerIndex) :
    power (K := K) d v (OppositeIntersection.minusFace v.1) =
      SixDirections.u v.1 v.2 ^ d := by
  simp

/-- In its own upper face slot a tuple contains the same polynomial power. -/
theorem power_own_plusFace (d : ℕ) (v : PowerIndex) :
    power (K := K) d v (OppositeIntersection.plusFace v.1) =
      SixDirections.u v.1 v.2 ^ d := by
  simp

/-- Every entry of a power tuple is homogeneous of the claimed degree. -/
theorem power_homogeneous (d : ℕ) (v : PowerIndex) (f : Fin 8) :
    (power (K := K) d v f).IsHomogeneous d := by
  classical
  unfold power OppositeIntersection.toFaces
  rw [Pi.single_apply]
  split_ifs
  · simpa using (SixDirections.u_homogeneous (K := K) v.1 v.2).pow d
  · exact isHomogeneous_zero (Fin 11) K d

/-- Opposite pairs cancel with the actual eight incidence signs. -/
theorem signedSum_power (d : ℕ) (v : PowerIndex) :
    ∑ f, OppositeIntersection.faceSign (K := K) f • power (K := K) d v f = 0 :=
  OppositeIntersection.signedSum_toFaces _

/-- A partial of a power is the coefficient times the preceding power tuple.
The formula includes degree zero, whose derivative is zero. -/
theorem partial_power (d : ℕ) (i : Fin 11) (v : PowerIndex) :
    facePartial i (power (K := K) d v) =
      ((d : K) * uCoeff v i) • power (d - 1) v := by
  classical
  funext f
  simp only [partial_apply, power, OppositeIntersection.toFaces, Pi.smul_apply]
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs
  · exact OppositePowers.pderiv_power (SixDirections.u_homogeneous v.1 v.2) d i
  · simp

/-- Finite linear combinations can be differentiated without changing the index set. -/
theorem partial_power_sum (d : ℕ) (i : Fin 11) (c : PowerIndex → K) :
    facePartial i (∑ v, c v • power (K := K) d v) =
      ∑ v, (c v * ((d : K) * uCoeff v i)) • power (d - 1) v := by
  simp only [map_sum, map_smul, partial_power, smul_smul]

variable [CharZero K]

/-- The twenty-four actual face tuples are independent in every degree at least two.
Projection to one lower face reduces a relation to the six-power theorem. -/
theorem linearIndependent_power {d : ℕ} (hd : 2 ≤ d) :
    LinearIndependent K (power (K := K) d) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc v
  have hl := congrFun hc (OppositeIntersection.minusFace v.1)
  have hs : ∑ g : Fin 6, c (v.1, g) • SixDirections.u (K := K) v.1 g ^ d = 0 := by
    simpa [Fintype.sum_prod_type, Finset.sum_apply, power_minusFace,
      Pi.single_apply, eq_comm] using hl
  exact Fintype.linearIndependent_iff.mp
    (SixDirections.linearIndependent_powers v.1 hd) (fun g => c (v.1, g)) hs v.2

/-- Coefficients of a tuple-power expansion are unique. -/
theorem coefficients_unique {d : ℕ} (hd : 2 ≤ d) (c e : PowerIndex → K)
    (h : ∑ v, c v • power (K := K) d v = ∑ v, e v • power d v) : c = e :=
  OppositeCurl.coefficients_unique _ (linearIndependent_power hd) c e h

/-- Each actual split normal is nonzero, by the independent-square result. -/
theorem u_ne_zero (v : PowerIndex) : SixDirections.u (K := K) v.1 v.2 ≠ 0 := by
  intro h
  exact (SixDirections.linearIndependent_squares (K := K) v.1).ne_zero v.2
    (by simp [h])

/-- Every split normal has a usable coordinate pivot; no pivot hypothesis is needed. -/
theorem exists_uCoeff_ne_zero (v : PowerIndex) : ∃ i, uCoeff (K := K) v i ≠ 0 :=
  OppositePowers.exists_slope_ne_zero (SixDirections.u_homogeneous v.1 v.2) (u_ne_zero v)

/-- Every tuple power of degree at least two is nonzero. -/
theorem power_ne_zero {d : ℕ} (hd : 2 ≤ d) (v : PowerIndex) :
    power (K := K) d v ≠ 0 := (linearIndependent_power hd).ne_zero v

/-- Specialization of design §5.1 to the actual twenty-four tuple powers.
Only boundary/opposite submodule facts and the original symmetric gradient
remain assumptions. All derivative, independence and pivot facts are proved above. -/
theorem degree_curl_correction (n : ℕ) (degree : 4 ≤ n)
    (B O B₁ O₁ : Submodule K (FaceTuple K))
    (boundary_deriv : ∀ i x, x ∈ B → facePartial i x ∈ B₁)
    (opposite_deriv : ∀ i x, x ∈ O → facePartial i x ∈ O₁)
    (h a : Fin 11 → FaceTuple K)
    (symmetric : ∀ i j, facePartial i (h j) = facePartial j (h i))
    (ha : ∀ i, a i ∈ O) (remainder : ∀ i, h i - a i ∈ B)
    (powers_boundary : ∀ v, power n v ∈ B)
    (powers_opposite : ∀ v, power n v ∈ O)
    (intersection : B₁ ⊓ O₁ ≤ Submodule.span K (Set.range (power (n - 1)))) :
    ∃ a' : Fin 11 → FaceTuple K, (∀ i, a' i ∈ O) ∧
      (∀ i, h i - a' i ∈ B) ∧
      (∀ i j, facePartial i (a' j) = facePartial j (a' i)) := by
  obtain ⟨a', hO, hB, hcurl⟩ := OppositeCurl.degree_curl_correction n degree
    facePartial facePartial partial_comm B O B₁ O₁ boundary_deriv opposite_deriv
    h a symmetric ha remainder (power n) (power (n - 1)) (power (n - 2))
    powers_boundary powers_opposite intersection
    (linearIndependent_power (by omega)) (linearIndependent_power (by omega))
    uCoeff (partial_power n) (by
      intro i v
      simpa only [show n - 1 - 1 = n - 2 by omega] using partial_power (K := K) (n - 1) i v)
    exists_uCoeff_ne_zero
  refine ⟨a', hO, hB, fun i j => ?_⟩
  exact sub_eq_zero.mp (hcurl i j)

end IntegrableSystems.Variational.VBKP.ConjH.TuplePowers
