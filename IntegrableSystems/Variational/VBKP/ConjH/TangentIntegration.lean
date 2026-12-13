module

public import IntegrableSystems.Variational.VBKP.ConjH.TangentPrimitive
public import IntegrableSystems.Variational.VBKP.ConjH.FacePrimitiveSupport

/-!
# Homogeneous tangent integration in the original face coordinates

The local vertices are `Fin 8` in increasing decimal mask order. Replacing
coordinate 7 by the linear normal straightens its kernel. The other seven
coordinates remain unchanged. Polynomial substitution and its inverse preserve
homogeneous degree. Their directional chain rule transports the committed
passive-coordinate integration theorem back to the original coordinates.

Only symmetry on the tangent kernel is used. In particular no derivative in
the normal direction is prescribed. This module supplies the integration part
of design §5.2 step 2, independently of square support and normal-power
classification.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.TangentIntegration

open MvPolynomial Finset
open FacePrimitiveSupport (normal directional)

variable {K : Type*} [Field K]

/-- Eight face coordinates in increasing decimal mask order. -/
abbrev Vertex := Fin 8

/-- The linear functional defining the face tangent hyperplane. -/
def normalLinear (n : Vertex → K) : (Vertex → K) →ₗ[K] K where
  toFun t := ∑ i, t i * n i
  map_add' s t := by simp [add_mul, sum_add_distrib]
  map_smul' c t := by simp [mul_assoc, mul_sum]

/-- The actual kernel of the normal functional, with its inherited vector space. -/
abbrev Tangent (n : Vertex → K) := LinearMap.ker (normalLinear n)

/-- Membership in the tangent space is the usual scalar equation. -/
theorem tangent_equation {n : Vertex → K} (t : Tangent n) :
    ∑ i, t.val i * n i = 0 := t.property

/-- Directional differentiation preserves addition of polynomials. -/
theorem directional_add (t : Vertex → K) (p q : MvPolynomial Vertex K) :
    directional t (p + q) = directional t p + directional t q := by
  simp [directional, mul_add, sum_add_distrib]

/-- The constant-coefficient directional operator satisfies the product rule. -/
theorem directional_mul (t : Vertex → K) (p q : MvPolynomial Vertex K) :
    directional t (p * q) = directional t p * q + p * directional t q := by
  simp only [directional, pderiv_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · apply sum_congr rfl
    intro i _
    ring

/-- Constants have zero directional derivative. -/
@[simp] theorem directional_C (t : Vertex → K) (c : K) :
    directional t (C c) = 0 := by simp [directional]

/-- A coordinate differentiates to the corresponding scalar component. -/
@[simp] theorem directional_X (t : Vertex → K) (i : Vertex) :
    directional t (X i) = C (t i) := by
  simp [directional, pderiv_X, Pi.single_apply, mul_ite]

/-- Directional differentiation is linear in the direction. -/
def directionalLinear (p : MvPolynomial Vertex K) :
    (Vertex → K) →ₗ[K] MvPolynomial Vertex K where
  toFun t := directional t p
  map_add' s t := by simp [directional, map_add, add_mul, sum_add_distrib]
  map_smul' c t := by
    simp only [directional, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
      ← C_mul', mul_sum, mul_assoc]

/-- The part of the normal not involving the final slot. -/
def normalFront (n : Vertex → K) : MvPolynomial Vertex K :=
  ∑ i ∈ univ.erase 7, C (n i) * X i

/-- Splitting the normal into its first seven coordinates and its final one. -/
theorem normal_split (n : Vertex → K) :
    normal n = normalFront n + C (n 7) * X 7 := by
  exact (sum_erase_add _ _ (mem_univ (7 : Vertex))).symm

/-- New coordinates expressed in the original coordinates. -/
def coordinates (n : Vertex → K) (i : Vertex) : MvPolynomial Vertex K :=
  if i = 7 then normal n else X i

/-- The inverse coordinate expressions; only the last slot changes. -/
def inverseCoordinates (n : Vertex → K) (i : Vertex) : MvPolynomial Vertex K :=
  if i = 7 then C (n 7)⁻¹ * (X 7 - normalFront n) else X i

/-- Pull a polynomial in straightened coordinates back to original coordinates. -/
def toOriginal (n : Vertex → K) :
    MvPolynomial Vertex K →ₐ[K] MvPolynomial Vertex K := aeval (coordinates n)

/-- Express an original polynomial in the straightened coordinates. -/
def toStraight (n : Vertex → K) :
    MvPolynomial Vertex K →ₐ[K] MvPolynomial Vertex K := aeval (inverseCoordinates n)

/-- Polynomial substitution fixes scalar coefficients. -/
@[simp] theorem toOriginal_C (n : Vertex → K) (c : K) :
    toOriginal n (C c) = C c := aeval_C _ _

/-- Inverse substitution fixes scalar coefficients. -/
@[simp] theorem toStraight_C (n : Vertex → K) (c : K) :
    toStraight n (C c) = C c := aeval_C _ _

/-- The final inverse coordinate. -/
@[simp] theorem toStraight_X_last (n : Vertex → K) :
    toStraight n (X 7) = C ((n 7)⁻¹) * (X 7 - normalFront n) := by
  simp [toStraight, inverseCoordinates]

/-- Both substitutions fix the first seven coordinate variables. -/
@[simp] theorem toOriginal_X_front (n : Vertex → K) {i : Vertex} (hi : i ≠ 7) :
    toOriginal n (X i) = X i := by simp [toOriginal, coordinates, hi]

/-- Inverse substitution fixes every active coordinate. -/
@[simp] theorem toStraight_X_front (n : Vertex → K) {i : Vertex} (hi : i ≠ 7) :
    toStraight n (X i) = X i := by simp [toStraight, inverseCoordinates, hi]

/-- The last straightened coordinate pulls back to the actual linear normal. -/
@[simp] theorem toOriginal_X_last (n : Vertex → K) :
    toOriginal n (X 7) = normal n := by simp [toOriginal, coordinates]

/-- Substitution fixes the first-seven part of the normal. -/
@[simp] theorem toOriginal_normalFront (n : Vertex → K) :
    toOriginal n (normalFront n) = normalFront n := by
  simp only [normalFront, map_sum, map_mul, toOriginal_C]
  apply sum_congr rfl
  intro i hi
  rw [toOriginal_X_front n (mem_erase.mp hi).1]

/-- Inverse substitution also fixes that part of the normal. -/
@[simp] theorem toStraight_normalFront (n : Vertex → K) :
    toStraight n (normalFront n) = normalFront n := by
  simp only [normalFront, map_sum, map_mul, toStraight_C]
  apply sum_congr rfl
  intro i hi
  rw [toStraight_X_front n (mem_erase.mp hi).1]

/-- The two polynomial coordinate substitutions cancel in the original ring. -/
theorem toOriginal_toStraight (n : Vertex → K) (hn : n 7 ≠ 0)
    (p : MvPolynomial Vertex K) : toOriginal n (toStraight n p) = p := by
  have h : (toOriginal n).comp (toStraight n) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change toOriginal n (toStraight n (X i)) = X i
    by_cases hi : i = 7
    · subst i
      rw [toStraight_X_last, map_mul, toOriginal_C, map_sub,
        toOriginal_X_last, toOriginal_normalFront, normal_split, add_sub_cancel_left,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
    · simp [hi]
  exact AlgHom.congr_fun h p

/-- Cancellation in the straightened ring. -/
theorem toStraight_toOriginal (n : Vertex → K) (hn : n 7 ≠ 0)
    (p : MvPolynomial Vertex K) : toStraight n (toOriginal n p) = p := by
  have h : (toStraight n).comp (toOriginal n) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change toStraight n (toOriginal n (X i)) = X i
    by_cases hi : i = 7
    · subst i
      rw [toOriginal_X_last, normal_split, map_add, map_mul,
        toStraight_normalFront, toStraight_C, toStraight_X_last,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]
      ring
    · simp [hi]
  exact AlgHom.congr_fun h p

/-- Straightened coordinate substitution is injective. -/
theorem toOriginal_injective (n : Vertex → K) (hn : n 7 ≠ 0) :
    Function.Injective (toOriginal n) :=
  Function.LeftInverse.injective (toStraight_toOriginal n hn)

/-- Original coordinate substitution preserves homogeneous degree. -/
theorem homogeneous_toOriginal {n : Vertex → K} {p : MvPolynomial Vertex K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (toOriginal n p).IsHomogeneous d := by
  have hc : ∀ i, (coordinates n i).IsHomogeneous 1 := by
    intro i
    by_cases hi : i = 7
    · simpa [coordinates, hi] using FacePrimitiveSupport.normal_homogeneous n
    · simpa [coordinates, hi] using isHomogeneous_X K i
  simpa only [one_mul, toOriginal] using hp.aeval (coordinates n) hc

/-- The inverse linear substitution preserves homogeneous degree as well. -/
theorem homogeneous_toStraight {n : Vertex → K} {p : MvPolynomial Vertex K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (toStraight n p).IsHomogeneous d := by
  have hf : (normalFront n).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i _
    exact (isHomogeneous_X K i).C_mul _
  have hc : ∀ i, (inverseCoordinates n i).IsHomogeneous 1 := by
    intro i
    by_cases hi : i = 7
    · simpa [inverseCoordinates, hi] using ((isHomogeneous_X K (7 : Vertex)).sub hf).C_mul (n 7)⁻¹
    · simpa [inverseCoordinates, hi] using isHomogeneous_X K i
  simpa only [one_mul, toStraight] using hp.aeval (inverseCoordinates n) hc

/-- A single coordinate direction is the ordinary partial derivative. -/
@[simp] theorem directional_single (i : Vertex) (p : MvPolynomial Vertex K) :
    directional (Pi.single i 1) p = pderiv i p := by
  simp [directional, Pi.single_apply, ite_mul]

/-- Tangent directions annihilate the actual linear normal. -/
@[simp] theorem directional_normal (n : Vertex → K) (t : Tangent n) :
    directional t.val (normal n) = 0 := by
  simp only [directional, FacePrimitiveSupport.pderiv_normal, ← map_mul, ← map_sum]
  rw [tangent_equation t, map_zero]

/-- Coordinate units evaluate under the normal functional to its coefficients. -/
@[simp] theorem normalLinear_single (n : Vertex → K) (i : Vertex) :
    normalLinear n (Pi.single i 1) = n i := by
  simp [normalLinear, Pi.single_apply, ite_mul]

/-- The active coordinate vector corrected in slot 7 to be tangent. -/
def tangentVector (n : Vertex → K) (i : Vertex) : Vertex → K :=
  Pi.single i 1 - (n i / n 7) • Pi.single 7 1

/-- The corrected coordinate vector belongs to the actual normal kernel. -/
theorem tangentVector_mem (n : Vertex → K) (hn : n 7 ≠ 0) (i : Vertex) :
    tangentVector n i ∈ Tangent n := by
  change normalLinear n (Pi.single i 1 - (n i / n 7) • Pi.single 7 1) = 0
  simp [div_mul_cancel₀ _ hn]

/-- Tangent basis indexed by the eight local slots; its last member is zero. -/
def tangentBasis (n : Vertex → K) (hn : n 7 ≠ 0) (i : Vertex) : Tangent n :=
  ⟨tangentVector n i, tangentVector_mem n hn i⟩

/-- The redundant final basis member is zero. -/
@[simp] theorem tangentBasis_last (n : Vertex → K) (hn : n 7 ≠ 0) :
    tangentBasis n hn 7 = 0 := by
  apply Subtype.ext
  simp [tangentBasis, tangentVector, div_self hn]

/-- In every active coordinate the tangent vector is the coordinate unit. -/
theorem tangentVector_front (n : Vertex → K) (i : Vertex) {j : Vertex} (hj : j ≠ 7) :
    tangentVector n i j = (Pi.single i (1 : K) : Vertex → K) j := by
  simp [tangentVector, Pi.single_apply, hj]

/-- A polynomial chain rule expressed using constant directional derivatives.
The coordinate expressions can be arbitrary polynomials if their directional
Jacobian has the indicated constant entries. -/
theorem directional_aeval (u : Vertex → MvPolynomial Vertex K) (s t : Vertex → K)
    (hu : ∀ i, directional s (u i) = C (t i)) (p : MvPolynomial Vertex K) :
    directional s (aeval u p) = aeval u (directional t p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, directional_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, directional_mul, hu, hp, directional_X, map_add,
      aeval_C, algebraMap_eq]

/-- The active coordinate chain rule for substitution back to the original face. -/
theorem directional_toOriginal (n : Vertex → K) (hn : n 7 ≠ 0)
    {i : Vertex} (hi : i ≠ 7) (p : MvPolynomial Vertex K) :
    directional (tangentBasis n hn i).val (toOriginal n p) =
      toOriginal n (pderiv i p) := by
  have hu : ∀ j, directional (tangentBasis n hn i).val (coordinates n j) =
      C ((Pi.single i (1 : K) : Vertex → K) j) := by
    intro j
    by_cases hj : j = 7
    · subst j
      simp [coordinates, directional_normal, Ne.symm hi]
    · rw [coordinates, ite_eq_right hj, directional_X]
      exact congrArg C (tangentVector_front n i hj)
  simpa only [directional_single, toOriginal] using
    directional_aeval (coordinates n) (tangentBasis n hn i).val (Pi.single i 1) hu p

/-- The inverse active chain rule transports original tangent derivatives. -/
theorem pderiv_toStraight (n : Vertex → K) (hn : n 7 ≠ 0)
    {i : Vertex} (hi : i ≠ 7) (p : MvPolynomial Vertex K) :
    pderiv i (toStraight n p) =
      toStraight n (directional (tangentBasis n hn i).val p) := by
  apply toOriginal_injective n hn
  rw [← directional_toOriginal n hn hi, toOriginal_toStraight n hn,
    toOriginal_toStraight n hn]

/-- Every actual tangent vector is the linear combination of the corrected
coordinate units with its own original coordinate coefficients. -/
theorem tangentBasis_decomposition (n : Vertex → K) (hn : n 7 ≠ 0)
    (t : Tangent n) : ∑ i, t.val i • tangentBasis n hn i = t := by
  apply Subtype.ext
  change (∑ i, t.val i • tangentVector n i) = t.val
  have hz : ∑ i, t.val i * (n i / n 7) = 0 := by
    simp only [← mul_div_assoc]
    rw [← sum_div, tangent_equation t, zero_div]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, tangentVector, Pi.sub_apply,
    smul_eq_mul, mul_sub, sum_sub_distrib]
  simp [Pi.single_apply, mul_ite, hz]

variable [CharZero K]

/-- Homogeneous tangent Poincare integration in the original eight face
coordinates. Only the final normal coefficient needs to be nonzero. The data
are a linear map on the actual tangent kernel, homogeneous in degree `d`, with
symmetric tangent derivatives. No normal derivative condition is required. -/
theorem exists_primitive (n : Vertex → K) (hn : n 7 ≠ 0) {d : ℕ}
    (b : Tangent n →ₗ[K] MvPolynomial Vertex K)
    (hb : ∀ t, (b t).IsHomogeneous d)
    (hsym : ∀ s t : Tangent n,
      directional s.val (b t) = directional t.val (b s)) :
    ∃ p : MvPolynomial Vertex K, p.IsHomogeneous (d + 1) ∧
      ∀ t : Tangent n, directional t.val p = b t := by
  let c : Vertex → MvPolynomial Vertex K :=
    fun i => toStraight n (b (tangentBasis n hn i))
  have hc : ∀ i, i ≠ 7 → (c i).IsHomogeneous d := by
    intro i _
    exact homogeneous_toStraight (hb (tangentBasis n hn i))
  have hcsym : ∀ i, i ≠ 7 → ∀ j, j ≠ 7 → pderiv i (c j) = pderiv j (c i) := by
    intro i hi j hj
    dsimp only [c]
    rw [pderiv_toStraight n hn hi, pderiv_toStraight n hn hj,
      hsym (tangentBasis n hn i) (tangentBasis n hn j)]
  obtain ⟨q, hq, hgrad⟩ := TangentPrimitive.exists_primitive (7 : Vertex) c hc hcsym
  refine ⟨toOriginal n q, homogeneous_toOriginal hq, ?_⟩
  let D : Tangent n →ₗ[K] MvPolynomial Vertex K :=
    (directionalLinear (toOriginal n q)).comp (Submodule.subtype (Tangent n))
  have hD : ∀ i, D (tangentBasis n hn i) = b (tangentBasis n hn i) := by
    intro i
    by_cases hi : i = 7
    · subst i
      simp
    · change directional (tangentBasis n hn i).val (toOriginal n q) = _
      rw [directional_toOriginal n hn hi, hgrad i hi]
      exact toOriginal_toStraight n hn _
  intro t
  change D t = b t
  have ht := tangentBasis_decomposition n hn t
  calc
    D t = D (∑ i, t.val i • tangentBasis n hn i) := congrArg D ht.symm
    _ = b (∑ i, t.val i • tangentBasis n hn i) := by
      simp only [map_sum, map_smul, hD]
    _ = b t := congrArg b ht

/-- The all-slopes-nonzero form used by a regular face of the four-cube. -/
theorem exists_primitive_of_nonzero_coefficients (n : Vertex → K)
    (hn : ∀ i, n i ≠ 0) {d : ℕ}
    (b : Tangent n →ₗ[K] MvPolynomial Vertex K)
    (hb : ∀ t, (b t).IsHomogeneous d)
    (hsym : ∀ s t : Tangent n,
      directional s.val (b t) = directional t.val (b s)) :
    ∃ p : MvPolynomial Vertex K, p.IsHomogeneous (d + 1) ∧
      ∀ t : Tangent n, directional t.val p = b t :=
  exists_primitive n (hn 7) b hb hsym

end IntegrableSystems.Variational.VBKP.ConjH.TangentIntegration
