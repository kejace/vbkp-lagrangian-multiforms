module

public import IntegrableSystems.Variational.VBKP.ObstructionMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
-- Access the original matrix's unexposed body only inside proofs of its concrete rows.
import all IntegrableSystems.Variational.VBKP.ObstructionMatrix

/-!
# Supported polynomial forms and the triple obstruction

All vertices in this file use the local slot order `0,1,2,4,3,5,6,7`
of decimal cube masks. The octahedron is embedded by deleting slots 0 and 7.
The cube obstruction equation means equality modulo the polynomial ideal `(s)`
on tangent arguments, where `s = ∑ tᵢ`. For the embedded octahedron the ideal is
`(s,t₀,t₇)`, and tangent arguments also have zero inactive entries. Thus both the
base variable and the covector arguments are restricted to the correct hyperplane.

We prove necessary triple tests directly from this equation and face support.
The passage from jets of actual cell solutions to this polynomial equation,
the higher order injectivity theorem, and analytic realizations remain the
paper-proof bridge of Proposition "Universal first-order obstruction".
In particular no assertion here identifies all surviving jets with solutions.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The polynomial ring of the eight local slots, also used for the embedded octahedron. -/
abbrev TriplePoly (K : Type*) [Field K] := MvPolynomial (Fin 8) K

/-- Constant coefficient directional differentiation, expressed by partial derivatives. -/
def tripleD (u : Fin 8 → K) (p : TriplePoly K) : TriplePoly K :=
  ∑ i, C (u i) * pderiv i p

/-- Evaluation of a covector on a constant vector. -/
def triplePair (a u : Fin 8 → K) : K := ∑ i, a i * u i

/-- The linear polynomial with the indicated covector. -/
def tripleLinear (a : Fin 8 → K) : TriplePoly K := ∑ i, C (a i) * X i

/-- Tangency to the uniform-normal hyperplane. -/
def TripleTangent (u : Fin 8 → K) : Prop := ∑ i, u i = 0

/-- Antisymmetrized partials, evaluated on two constant vectors. -/
def tripleExterior (p : Fin 8 → TriplePoly K) (v w : Fin 8 → K) : TriplePoly K :=
  ∑ i, (C (w i) * tripleD v (p i) - C (v i) * tripleD w (p i))

/-- The bilinear form with matrix `H`, with no hidden normalization. -/
def tripleBilinear (H : Fin 8 → Fin 8 → K) (u v : Fin 8 → K) : K :=
  ∑ i, ∑ j, H i j * u i * v j

/-- The quadratic Taylor term `½ tᵀ H t`. -/
def tripleQuadratic (H : Fin 8 → Fin 8 → K) : TriplePoly K :=
  C (2⁻¹ : K) * ∑ i, ∑ j, C (H i j) * X i * X j

/-- Constant polynomials have zero directional derivative. -/
@[simp] theorem tripleD_C (u : Fin 8 → K) (c : K) : tripleD u (C c) = 0 := by
  simp [tripleD]

/-- A coordinate polynomial differentiates to the corresponding vector component. -/
@[simp] theorem tripleD_X (u : Fin 8 → K) (i : Fin 8) :
    tripleD u (X i) = C (u i) := by
  classical
  simp [tripleD, pderiv_X, Pi.single_apply]

/-- Directional differentiation preserves addition. -/
theorem tripleD_add (u : Fin 8 → K) (p q : TriplePoly K) :
    tripleD u (p + q) = tripleD u p + tripleD u q := by
  simp [tripleD, map_add, mul_add, sum_add_distrib]

/-- Directional differentiation preserves subtraction. -/
theorem tripleD_sub (u : Fin 8 → K) (p q : TriplePoly K) :
    tripleD u (p - q) = tripleD u p - tripleD u q := by
  simp [tripleD, map_sub, mul_sub, sum_sub_distrib]

/-- Directional differentiation commutes with finite polynomial sums. -/
theorem tripleD_sum {ι : Type*} (u : Fin 8 → K) (s : Finset ι)
    (p : ι → TriplePoly K) : tripleD u (∑ i ∈ s, p i) = ∑ i ∈ s, tripleD u (p i) := by
  simp only [tripleD, map_sum, mul_sum]
  exact sum_comm

/-- Scalar constants factor out of directional differentiation. -/
theorem tripleD_C_mul (u : Fin 8 → K) (c : K) (p : TriplePoly K) :
    tripleD u (C c * p) = C c * tripleD u p := by
  simp only [tripleD, pderiv_C_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- The polynomial directional derivative satisfies the product rule. -/
theorem tripleD_mul (u : Fin 8 → K) (p q : TriplePoly K) :
    tripleD u (p * q) = tripleD u p * q + p * tripleD u q := by
  simp only [tripleD, pderiv_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

/-- Constant coefficient directional derivatives commute on polynomials. -/
theorem tripleD_comm (u v : Fin 8 → K) (p : TriplePoly K) :
    tripleD u (tripleD v p) = tripleD v (tripleD u p) := by
  simp only [tripleD, map_sum, pderiv_C_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pderiv_comm]
  ring

/-- The derivative of a linear polynomial is its covector evaluated on the direction. -/
@[simp] theorem tripleD_linear (u a : Fin 8 → K) :
    tripleD u (tripleLinear a) = C (triplePair a u) := by
  simp [tripleLinear, tripleD_sum, tripleD_C_mul, triplePair, map_sum, map_mul]

/-- The Hessian of the displayed quadratic is `H` when `H` is symmetric and `2 ≠ 0`. -/
theorem tripleD_quadratic [CharZero K] (H : Fin 8 → Fin 8 → K)
    (hH : ∀ i j, H i j = H j i) (u v : Fin 8 → K) :
    tripleD u (tripleD v (tripleQuadratic H)) = C (tripleBilinear H u v) := by
  simp only [tripleQuadratic, tripleD_sum, tripleD_mul,
    tripleD_X, tripleD_C, tripleD_add, mul_zero, zero_mul, add_zero, zero_add]
  have hs : (∑ i : Fin 8, ∑ j : Fin 8,
      (C (H i j) * C (v i) * C (u j) + C (H i j) * C (u i) * C (v j))) =
      (2 : TriplePoly K) * C (tripleBilinear H u v) := by
    simp only [sum_add_distrib, tripleBilinear, map_sum, map_mul]
    rw [sum_comm]
    have he : (∑ j : Fin 8, ∑ i : Fin 8, C (H i j) * C (v i) * C (u j)) =
        ∑ i : Fin 8, ∑ j : Fin 8, (C (H i j) * C (u i) * C (v j) : TriplePoly K) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [hH j i]
      ring
    rw [he]
    ring
  rw [hs]
  rw [show (2 : TriplePoly K) = C (2 : K) from rfl, ← map_mul, ← map_mul]
  congr 1
  field_simp

/-- A face-supported summand has its coefficient variables and its differential slot on the face. -/
def TripleFaceSupported (F : Finset (Fin 8)) (p : Fin 8 → TriplePoly K) : Prop :=
  ∀ i, (p i).vars ⊆ F ∧ (i ∉ F → p i = 0)

/-- No face meets all three vector supports; zero restrictions express missing intersections. -/
def TripleSeparated (faces : Finset (Finset (Fin 8))) (u v w : Fin 8 → K) : Prop :=
  ∀ F ∈ faces, (∀ i ∈ F, u i = 0) ∨ (∀ i ∈ F, v i = 0) ∨ (∀ i ∈ F, w i = 0)

/-- Differentiating in a direction absent from a polynomial's variables gives zero. -/
theorem tripleD_supported_zero (F : Finset (Fin 8)) (p : TriplePoly K)
    (hp : p.vars ⊆ F) (u : Fin 8 → K) (hu : ∀ i ∈ F, u i = 0) :
    tripleD u p = 0 := by
  classical
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ F
  · simp [hu i hi]
  · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hi (hp h)), mul_zero]

/-- Every face summand of the differentiated exterior derivative vanishes separately. -/
theorem triple_face_killed (F : Finset (Fin 8)) (p : Fin 8 → TriplePoly K)
    (hp : TripleFaceSupported F p) (u v w : Fin 8 → K)
    (hsep : (∀ i ∈ F, u i = 0) ∨ (∀ i ∈ F, v i = 0) ∨ (∀ i ∈ F, w i = 0)) :
    tripleD u (tripleExterior p v w) = 0 := by
  classical
  simp only [tripleExterior, tripleD_sum, tripleD_sub, tripleD_C_mul]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ F
  · rcases hsep with hu | hv | hw
    · rw [tripleD_comm u v, tripleD_comm u w,
        tripleD_supported_zero F (p i) (hp i).1 u hu]
      simp [tripleD]
    · rw [tripleD_supported_zero F (p i) (hp i).1 v hv, hv i hi]
      simp [tripleD]
    · rw [tripleD_supported_zero F (p i) (hp i).1 w hw, hw i hi]
      simp [tripleD]
  · simp [(hp i).2 hi, tripleD]

/-- A supported form is a sum over allowed faces; each coefficient may be any polynomial.
The quadratic one-forms of the obstruction are the homogeneous degree-two special case. -/
def TripleSupported (faces : Finset (Finset (Fin 8)))
    (p : Fin 8 → TriplePoly K) : Prop :=
  ∃ q : Finset (Fin 8) → Fin 8 → TriplePoly K,
    (∀ i, p i = ∑ F ∈ faces, q F i) ∧ ∀ F ∈ faces, TripleFaceSupported F (q F)

/-- Face support alone kills the differentiated exterior derivative, in every polynomial degree. -/
theorem triple_supported_killed (faces : Finset (Finset (Fin 8)))
    (p : Fin 8 → TriplePoly K) (hp : TripleSupported faces p)
    (u v w : Fin 8 → K) (hsep : TripleSeparated faces u v w) :
    tripleD u (tripleExterior p v w) = 0 := by
  obtain ⟨q, hq, hs⟩ := hp
  have he : tripleExterior p v w = ∑ F ∈ faces, tripleExterior (q F) v w := by
    simp only [tripleExterior, hq, tripleD_sum, mul_sum, ← sum_sub_distrib]
    exact sum_comm
  rw [he, tripleD_sum]
  exact sum_eq_zero (fun F hF ↦ triple_face_killed F (q F) (hs F hF) u v w (hsep F hF))

/-- The concrete degree-two obstruction equation, on tangent arguments and modulo `(s)`.
For a quadratic form `p`, this is precisely the polynomial restriction in (ob-2).
No existence of a cell solution or identification of its jets is assumed implicitly. -/
def TripleObstruction (p : Fin 8 → TriplePoly K) (H : Fin 8 → Fin 8 → K)
    (rho : Fin 8 → K) : Prop :=
  ∀ v w, TripleTangent v → TripleTangent w → ∃ r : TriplePoly K,
    tripleExterior p v w -
      (tripleD v (tripleQuadratic H) * C (triplePair rho w) -
       tripleD w (tripleQuadratic H) * C (triplePair rho v)) = tripleLinear (fun _ ↦ 1) * r

/-- A symmetric matrix defines a symmetric bilinear form. -/
theorem tripleBilinear_symm (H : Fin 8 → Fin 8 → K)
    (hH : ∀ i j, H i j = H j i) (u v : Fin 8 → K) :
    tripleBilinear H u v = tripleBilinear H v u := by
  unfold tripleBilinear
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hH j i]
  ring

/-- Differentiation along a tangent vector kills the normal-ideal error at the origin.
Together with face support, (ob-2) therefore gives the first triple equality. -/
theorem triple_obstruction_equality [CharZero K]
    (faces : Finset (Finset (Fin 8))) (p : Fin 8 → TriplePoly K)
    (H : Fin 8 → Fin 8 → K) (rho : Fin 8 → K)
    (hp : TripleSupported faces p) (hH : ∀ i j, H i j = H j i)
    (hob : TripleObstruction p H rho) (u v w : Fin 8 → K)
    (hu : TripleTangent u) (hv : TripleTangent v) (hw : TripleTangent w)
    (hsep : TripleSeparated faces u v w) :
    tripleBilinear H u v * triplePair rho w = tripleBilinear H u w * triplePair rho v := by
  obtain ⟨r, hr⟩ := hob v w hv hw
  have hn : tripleD u (tripleLinear (fun _ ↦ (1 : K))) = 0 := by
    simpa [triplePair, TripleTangent] using congrArg (C : K → TriplePoly K) hu
  have hh := congrArg (fun q ↦ eval (fun _ ↦ (0 : K)) (tripleD u q)) hr
  simp only [tripleD_sub, tripleD_mul, tripleD_C, tripleD_quadratic H hH,
    triple_supported_killed faces p hp u v w hsep, hn, zero_mul, mul_zero,
    add_zero, zero_add] at hh
  simp [tripleLinear] at hh
  linear_combination -hh

/-- The triple test: a supported polynomial form satisfying (ob-2) forces all three
mixed Hessian/covector products to agree for separated tangent vectors and symmetric `H`.
The proof applies in particular to homogeneous quadratic one-forms. -/
theorem triple_test [CharZero K]
    (faces : Finset (Finset (Fin 8))) (p : Fin 8 → TriplePoly K)
    (H : Fin 8 → Fin 8 → K) (rho : Fin 8 → K)
    (hp : TripleSupported faces p) (hH : ∀ i j, H i j = H j i)
    (hob : TripleObstruction p H rho) (u v w : Fin 8 → K)
    (hu : TripleTangent u) (hv : TripleTangent v) (hw : TripleTangent w)
    (hsep : TripleSeparated faces u v w) :
    tripleBilinear H u v * triplePair rho w = tripleBilinear H u w * triplePair rho v ∧
    tripleBilinear H u w * triplePair rho v = tripleBilinear H v w * triplePair rho u := by
  have he := triple_obstruction_equality faces p H rho hp hH hob u v w hu hv hw hsep
  have hs : TripleSeparated faces v u w := by
    intro F hF
    rcases hsep F hF with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hf := triple_obstruction_equality faces p H rho hp hH hob v u w hv hu hw hs
  rw [tripleBilinear_symm H hH v u] at hf
  exact ⟨he, he.symm.trans hf⟩

/-- A coordinate difference `e_a - e_b`. -/
def tripleDiff (a b : Fin 8) (i : Fin 8) : K :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

/-- Every coordinate difference is tangent to the uniform-normal hyperplane. -/
@[simp] theorem tripleDiff_tangent (a b : Fin 8) :
    TripleTangent (tripleDiff a b : Fin 8 → K) := by
  simp [TripleTangent, tripleDiff, sum_sub_distrib]

/-- A covector on a coordinate difference is the difference of its two entries. -/
@[simp] theorem triplePair_diff (rho : Fin 8 → K) (a b : Fin 8) :
    triplePair rho (tripleDiff a b) = rho a - rho b := by
  simp [triplePair, tripleDiff, mul_sub, mul_ite, sum_sub_distrib]

/-- Evaluating the bilinear form on coordinate differences uses exactly four entries. -/
theorem tripleBilinear_diff (H : Fin 8 → Fin 8 → K) (a b c d : Fin 8) :
    tripleBilinear H (tripleDiff a b) (tripleDiff c d) =
      H a c - H a d - H b c + H b d := by
  simp [tripleBilinear, tripleDiff, mul_sub, mul_ite, sum_sub_distrib]
  ring

/-- A finite support certificate for three coordinate differences. -/
def TripleBlocked (faces : Finset (Finset (Fin 8))) (a b c d e f : Fin 8) : Prop :=
  ∀ F ∈ faces, (a ∉ F ∧ b ∉ F) ∨ (c ∉ F ∧ d ∉ F) ∨ (e ∉ F ∧ f ∉ F)

private theorem tripleDiff_absent (F : Finset (Fin 8)) (a b : Fin 8)
    (h : a ∉ F ∧ b ∉ F) : ∀ i ∈ F, (tripleDiff a b i : K) = 0 := by
  intro i hi
  have ha : i ≠ a := fun he ↦ h.1 (he ▸ hi)
  have hb : i ≠ b := fun he ↦ h.2 (he ▸ hi)
  simp [tripleDiff, ha, hb]

/-- A finite missing-face certificate implies separation over every field. -/
theorem tripleBlocked_separated (faces : Finset (Finset (Fin 8))) (a b c d e f : Fin 8)
    (h : TripleBlocked faces a b c d e f) :
    TripleSeparated faces (tripleDiff a b : Fin 8 → K) (tripleDiff c d) (tripleDiff e f) := by
  intro F hF
  rcases h F hF with h | h | h
  · exact Or.inl (tripleDiff_absent F a b h)
  · exact Or.inr (Or.inl (tripleDiff_absent F c d h))
  · exact Or.inr (Or.inr (tripleDiff_absent F e f h))

/-- Coordinate version of the triple test, requiring only a finite support certificate. -/
theorem triple_test_indices [CharZero K]
    (faces : Finset (Finset (Fin 8))) (p : Fin 8 → TriplePoly K)
    (H : Fin 8 → Fin 8 → K) (rho : Fin 8 → K)
    (hp : TripleSupported faces p) (hH : ∀ i j, H i j = H j i)
    (hob : TripleObstruction p H rho) (a b c d e f : Fin 8)
    (hs : TripleBlocked faces a b c d e f) :
    (H a c - H a d - H b c + H b d) * (rho e - rho f) =
      (H a e - H a f - H b e + H b f) * (rho c - rho d) ∧
    (H a e - H a f - H b e + H b f) * (rho c - rho d) =
      (H c e - H c f - H d e + H d f) * (rho a - rho b) := by
  simpa only [tripleBilinear_diff, triplePair_diff] using
    triple_test faces p H rho hp hH hob (tripleDiff a b) (tripleDiff c d) (tripleDiff e f)
      (tripleDiff_tangent a b) (tripleDiff_tangent c d) (tripleDiff_tangent e f)
      (tripleBlocked_separated faces a b c d e f hs)

/-- The six square faces in local slot order. -/
def tripleCubeFaces : Finset (Finset (Fin 8)) :=
  {{0, 2, 3, 6}, {1, 4, 5, 7}, {0, 1, 3, 5},
   {2, 4, 6, 7}, {0, 1, 2, 4}, {3, 5, 6, 7}}

/-- The six allowed triangles, obtained by deleting the cube's two inactive vertices. -/
def tripleOctFaces : Finset (Finset (Fin 8)) :=
  {{2, 3, 6}, {1, 4, 5}, {1, 3, 5}, {2, 4, 6}, {1, 2, 4}, {3, 5, 6}}

/-- Antipodal-pair labels `(07,16,25,34)`. -/
def triplePairIndex : Fin 8 → Fin 4 := ![0, 1, 2, 3, 3, 2, 1, 0]

/-- The antipodal involution in local slots. -/
def tripleAntipode : Fin 8 → Fin 8 := ![7, 6, 5, 4, 3, 2, 1, 0]

/-- Normalized Miwa Hessian: only antipodal entries are nonzero. -/
def tripleMiwaH (k : Fin 4 → K) (i j : Fin 8) : K :=
  if j = tripleAntipode i then k (triplePairIndex i) else 0

/-- The specified normalized Miwa Hessian is symmetric for arbitrary parameters. -/
theorem tripleMiwaH_symm (k : Fin 4 → K) (i j : Fin 8) :
    tripleMiwaH k i j = tripleMiwaH k j i := by
  fin_cases i <;> fin_cases j <;> simp [tripleMiwaH, tripleAntipode, triplePairIndex]

/-- Four cube relabellings of the referee's test, one for each omitted body diagonal. -/
def tripleMiwaTests : Fin 4 → Fin 6 → Fin 8 :=
  ![![0, 1, 7, 5, 2, 6], ![0, 1, 7, 4, 3, 6],
    ![0, 2, 7, 4, 3, 5], ![1, 5, 6, 3, 4, 2]]

/-- Pair labels carried along by those relabellings. -/
def tripleMiwaLabels : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]

/-- None of the six squares meets all three supports in any of the four tests. -/
theorem tripleMiwaTests_blocked (t : Fin 4) :
    TripleBlocked tripleCubeFaces (tripleMiwaTests t 0) (tripleMiwaTests t 1)
      (tripleMiwaTests t 2) (tripleMiwaTests t 3)
      (tripleMiwaTests t 4) (tripleMiwaTests t 5) := by
  fin_cases t <;> norm_num [TripleBlocked, tripleCubeFaces, tripleMiwaTests]

/-- The cyclic pair relation furnished by a Miwa triple test. -/
def TriplePairRelation (k rho : Fin 4 → K) (a b c : Fin 4) : Prop :=
  k a * (rho c - rho b) = k b * (rho a - rho c) ∧
  k b * (rho a - rho c) = k c * (rho b - rho a)

/-- The concrete polynomial obstruction implies all four cyclic pair relations.
This derives the necessary rows from supported forms, without identifying a precomputed matrix. -/
theorem triple_miwa_relations [CharZero K] (p : Fin 8 → TriplePoly K) (k rho : Fin 4 → K)
    (hp : TripleSupported tripleCubeFaces p)
    (hob : TripleObstruction p (tripleMiwaH k) (rho ∘ triplePairIndex)) (t : Fin 4) :
    TriplePairRelation k rho (tripleMiwaLabels t 0) (tripleMiwaLabels t 1)
      (tripleMiwaLabels t 2) := by
  have h := triple_test_indices tripleCubeFaces p (tripleMiwaH k) (rho ∘ triplePairIndex)
    hp (tripleMiwaH_symm k) hob
    (tripleMiwaTests t 0) (tripleMiwaTests t 1) (tripleMiwaTests t 2)
    (tripleMiwaTests t 3) (tripleMiwaTests t 4) (tripleMiwaTests t 5)
    (tripleMiwaTests_blocked t)
  fin_cases t <;>
    simp [TriplePairRelation, tripleMiwaLabels, tripleMiwaTests, tripleMiwaH,
      tripleAntipode, triplePairIndex] at h ⊢ <;>
    exact ⟨h.1, by linear_combination h.2⟩

private theorem triple_relation_reciprocal (k rho : Fin 4 → K) (a b c : Fin 4)
    (hk : ∀ i, k i ≠ 0) (h : TriplePairRelation k rho a b c) (hne : rho a ≠ rho b) :
    (k a)⁻¹ + (k b)⁻¹ + (k c)⁻¹ = 0 := by
  have he : (k a * k b + k a * k c + k b * k c) * (rho a - rho b) = 0 := by
    linear_combination (k a + k b) * h.2 + k b * h.1
  have hs := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)
  field_simp [hk a, hk b, hk c]
  linear_combination hs

/-- Four cyclic triple relations with nonzero parameters force a constant pair vector.
The only characteristic restriction used in the final contradiction is `3 ≠ 0`. -/
theorem triple_four_pairs_constant [CharZero K] (k rho : Fin 4 → K)
    (hk : ∀ i, k i ≠ 0)
    (h012 : TriplePairRelation k rho 0 1 2) (h013 : TriplePairRelation k rho 0 1 3)
    (h023 : TriplePairRelation k rho 0 2 3) (h123 : TriplePairRelation k rho 1 2 3) :
    ∀ i, rho i = rho 0 := by
  by_cases h01 : rho 0 = rho 1
  · have h02 : rho 0 = rho 2 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show k 1 * (rho 0 - rho 2) = 0 from ?_)).resolve_left (hk 1)
      linear_combination h012.2 - k 2 * h01
    have h03 : rho 0 = rho 3 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show k 1 * (rho 0 - rho 3) = 0 from ?_)).resolve_left (hk 1)
      linear_combination h013.2 - k 3 * h01
    intro i
    fin_cases i
    · rfl
    · exact h01.symm
    · exact h02.symm
    · exact h03.symm
  · have h02 : rho 0 ≠ rho 2 := by
      intro he
      apply h01
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show k 0 * (rho 0 - rho 1) = 0 from ?_)).resolve_left (hk 0)
      linear_combination h012.1 + (k 0 + k 1) * he
    have h12 : rho 1 ≠ rho 2 := by
      intro he
      apply h01
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show k 1 * (rho 0 - rho 1) = 0 from ?_)).resolve_left (hk 1)
      linear_combination -h012.1 - (k 0 + k 1) * he
    have s0 := triple_relation_reciprocal k rho 0 1 2 hk h012 h01
    have s1 := triple_relation_reciprocal k rho 0 1 3 hk h013 h01
    have s2 := triple_relation_reciprocal k rho 0 2 3 hk h023 h02
    have s3 := triple_relation_reciprocal k rho 1 2 3 hk h123 h12
    have hz : (3 : K) * (k 0)⁻¹ = 0 := by linear_combination s0 + s1 + s2 - 2 * s3
    exact False.elim ((mul_ne_zero (by norm_num : (3 : K) ≠ 0) (inv_ne_zero (hk 0))) hz)

/-- Miwa rigidity for the concrete obstruction equation at every nonzero parameter tuple:
the first-order pair covector is constant, hence zero modulo the normal covector.
This is a statement about polynomial obstructions, conditional on the explicit supported form. -/
theorem triple_miwa_rigidity [CharZero K] (p : Fin 8 → TriplePoly K) (k rho : Fin 4 → K)
    (hk : ∀ i, k i ≠ 0) (hp : TripleSupported tripleCubeFaces p)
    (hob : TripleObstruction p (tripleMiwaH k) (rho ∘ triplePairIndex)) :
    ∀ i, rho i = rho 0 := by
  apply triple_four_pairs_constant k rho hk
  · simpa [tripleMiwaLabels] using triple_miwa_relations p k rho hp hob 0
  · simpa [tripleMiwaLabels] using triple_miwa_relations p k rho hp hob 1
  · simpa [tripleMiwaLabels] using triple_miwa_relations p k rho hp hob 2
  · simpa [tripleMiwaLabels] using triple_miwa_relations p k rho hp hob 3

/-- Embedding of the three active octahedron pair parameters in the cube notation. -/
def tripleOctEmbed (k : Fin 3 → K) : Fin 4 → K := ![0, k 0, k 1, k 2]

/-- The tangent space of the six active slots, embedded with inactive entries zero. -/
def TripleOctTangent (u : Fin 8 → K) : Prop := TripleTangent u ∧ u 0 = 0 ∧ u 7 = 0

/-- The octahedron version of (ob-2), with base restriction modulo `(s,t₀,t₇)`
and arguments tangent to the six-variable hyperplane. Inactive directions are not tested. -/
def TripleOctObstruction (p : Fin 8 → TriplePoly K) (H : Fin 8 → Fin 8 → K)
    (rho : Fin 8 → K) : Prop :=
  ∀ v w, TripleOctTangent v → TripleOctTangent w → ∃ r r0 r7 : TriplePoly K,
    tripleExterior p v w -
      (tripleD v (tripleQuadratic H) * C (triplePair rho w) -
       tripleD w (tripleQuadratic H) * C (triplePair rho v)) =
      tripleLinear (fun _ ↦ 1) * r + X 0 * r0 + X 7 * r7

/-- For supported octahedron forms, separated six-variable tangent directions kill
the differentiated exterior derivative and every error in `(s,t₀,t₇)` at the origin. -/
theorem triple_oct_obstruction_equality [CharZero K] (p : Fin 8 → TriplePoly K)
    (H : Fin 8 → Fin 8 → K) (rho : Fin 8 → K)
    (hp : TripleSupported tripleOctFaces p) (hH : ∀ i j, H i j = H j i)
    (hob : TripleOctObstruction p H rho) (u v w : Fin 8 → K)
    (hu : TripleOctTangent u) (hv : TripleOctTangent v) (hw : TripleOctTangent w)
    (hsep : TripleSeparated tripleOctFaces u v w) :
    tripleBilinear H u v * triplePair rho w = tripleBilinear H u w * triplePair rho v := by
  obtain ⟨r, r0, r7, hr⟩ := hob v w hv hw
  have hn : tripleD u (tripleLinear (fun _ ↦ (1 : K))) = 0 := by
    simpa [triplePair, TripleTangent] using congrArg (C : K → TriplePoly K) hu.1
  have hh := congrArg (fun q ↦ eval (fun _ ↦ (0 : K)) (tripleD u q)) hr
  simp only [tripleD_sub, tripleD_add, tripleD_mul, tripleD_C, tripleD_X,
    tripleD_quadratic H hH, triple_supported_killed tripleOctFaces p hp u v w hsep,
    hn, hu.2.1, hu.2.2, map_zero, zero_mul, mul_zero, add_zero, zero_add] at hh
  simp [tripleLinear] at hh
  linear_combination -hh

/-- The full cyclic triple test on the six-triangle stencil. The form is face-supported,
`H` is symmetric, and (ob-2) is restricted to the six active variables in both its
base and its separated tangent arguments. Quadratic forms are included. -/
theorem triple_oct_test [CharZero K] (p : Fin 8 → TriplePoly K)
    (H : Fin 8 → Fin 8 → K) (rho : Fin 8 → K)
    (hp : TripleSupported tripleOctFaces p) (hH : ∀ i j, H i j = H j i)
    (hob : TripleOctObstruction p H rho) (u v w : Fin 8 → K)
    (hu : TripleOctTangent u) (hv : TripleOctTangent v) (hw : TripleOctTangent w)
    (hsep : TripleSeparated tripleOctFaces u v w) :
    tripleBilinear H u v * triplePair rho w = tripleBilinear H u w * triplePair rho v ∧
    tripleBilinear H u w * triplePair rho v = tripleBilinear H v w * triplePair rho u := by
  have he := triple_oct_obstruction_equality p H rho hp hH hob u v w hu hv hw hsep
  have hs : TripleSeparated tripleOctFaces v u w := by
    intro F hF
    rcases hsep F hF with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hf := triple_oct_obstruction_equality p H rho hp hH hob v u w hv hu hw hs
  rw [tripleBilinear_symm H hH v u] at hf
  exact ⟨he, he.symm.trans hf⟩

/-- The flipped triple test misses one support in every allowed triangle. -/
theorem tripleOctTest_blocked : TripleBlocked tripleOctFaces 3 5 4 1 6 2 := by
  norm_num [TripleBlocked, tripleOctFaces]

/-- On the six-triangle stencil, (ob-2) implies the two necessary rows of `octOb`
on `(rho₀-rho₂,rho₀-rho₁)`. This does not assert that every vector in its kernel extends. -/
theorem triple_octahedron_rows [CharZero K] (p : Fin 8 → TriplePoly K) (k rho : Fin 3 → K)
    (hp : TripleSupported tripleOctFaces p)
    (hob : TripleOctObstruction p (tripleMiwaH (tripleOctEmbed k))
      (tripleOctEmbed rho ∘ triplePairIndex)) :
    (octOb (k 0) (k 1) (k 2)).mulVec ![rho 0 - rho 2, rho 0 - rho 1] = 0 := by
  have hu : TripleOctTangent (tripleDiff 3 5 : Fin 8 → K) :=
    ⟨tripleDiff_tangent _ _, by norm_num [tripleDiff], by norm_num [tripleDiff]⟩
  have hv : TripleOctTangent (tripleDiff 4 1 : Fin 8 → K) :=
    ⟨tripleDiff_tangent _ _, by norm_num [tripleDiff], by norm_num [tripleDiff]⟩
  have hw : TripleOctTangent (tripleDiff 6 2 : Fin 8 → K) :=
    ⟨tripleDiff_tangent _ _, by norm_num [tripleDiff], by norm_num [tripleDiff]⟩
  have hs := tripleBlocked_separated (K := K) tripleOctFaces 3 5 4 1 6 2 tripleOctTest_blocked
  have h := triple_oct_test p _ _ hp (tripleMiwaH_symm _) hob _ _ _ hu hv hw hs
  simp [tripleBilinear_diff, triplePair_diff, tripleMiwaH, tripleAntipode,
    triplePairIndex, tripleOctEmbed] at h
  ext i
  fin_cases i <;> simp [octOb, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination -h.1
  · linear_combination h.1 + h.2

/-- For nonzero normalized pair parameters with reciprocal sum `c`, the necessary
octahedron matrix has determinant `-c κ₀ κ₁ κ₂`. -/
theorem triple_octahedron_det (k : Fin 3 → K) (c : K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = c) :
    (octOb (k 0) (k 1) (k 2)).det = -c * k 0 * k 1 * k 2 := by
  simpa only [inv_inv] using det_octOb_inv (k 0)⁻¹ (k 1)⁻¹ (k 2)⁻¹ c
    (inv_ne_zero (hk 0)) (inv_ne_zero (hk 1)) (inv_ne_zero (hk 2)) hc

/-- The necessary octahedron matrix has rank one at level zero and two otherwise.
This gives an upper bound on surviving classes, without supplying the dilogarithm realization. -/
theorem triple_octahedron_rank [DecidableEq K] (k : Fin 3 → K) (c : K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = c) :
    (octOb (k 0) (k 1) (k 2)).rank = if c = 0 then 1 else 2 := by
  classical
  simpa only [inv_inv] using rank_octOb_inv (k 0)⁻¹ (k 1)⁻¹ (k 2)⁻¹ c
    (inv_ne_zero (hk 0)) (inv_ne_zero (hk 1)) (inv_ne_zero (hk 2)) hc

/-- At nonzero level and nonzero parameters, every pair covector satisfying the
polynomial octahedron obstruction is constant. The jet-to-solution bridge is separate. -/
theorem triple_octahedron_inhomogeneous [CharZero K] (p : Fin 8 → TriplePoly K)
    (k rho : Fin 3 → K) (c : K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = c) (hne : c ≠ 0)
    (hp : TripleSupported tripleOctFaces p)
    (hob : TripleOctObstruction p (tripleMiwaH (tripleOctEmbed k))
      (tripleOctEmbed rho ∘ triplePairIndex)) : ∀ i, rho i = rho 0 := by
  have hinj : Function.Injective (octOb (k 0) (k 1) (k 2)).mulVec := by
    simpa only [inv_inv] using octOb_inv_injective (k 0)⁻¹ (k 1)⁻¹ (k 2)⁻¹ c
      (inv_ne_zero (hk 0)) (inv_ne_zero (hk 1)) (inv_ne_zero (hk 2)) hc hne
  have hx := hinj ((triple_octahedron_rows p k rho hp hob).trans (Matrix.mulVec_zero _).symm)
  have h02 : rho 0 = rho 2 := sub_eq_zero.mp (by simpa using congrFun hx 0)
  have h01 : rho 0 = rho 1 := sub_eq_zero.mp (by simpa using congrFun hx 1)
  intro i
  fin_cases i
  · rfl
  · exact h01.symm
  · exact h02.symm

/-- At level zero with nonzero parameters, the necessary pair differences lie on
the explicit line `(-κ₂,κ₁)`. This is an upper bound, without an extension assertion. -/
theorem triple_octahedron_homogeneous_line [CharZero K] (p : Fin 8 → TriplePoly K)
    (k rho : Fin 3 → K) (hk : ∀ i, k i ≠ 0)
    (hc : (k 0)⁻¹ + (k 1)⁻¹ + (k 2)⁻¹ = 0)
    (hp : TripleSupported tripleOctFaces p)
    (hob : TripleOctObstruction p (tripleMiwaH (tripleOctEmbed k))
      (tripleOctEmbed rho ∘ triplePairIndex)) :
    ∃ t : K, ![rho 0 - rho 2, rho 0 - rho 1] = t • ![-k 2, k 1] := by
  have hd : (octOb (k 0) (k 1) (k 2)).det = 0 := by
    rw [triple_octahedron_det k 0 hk hc]
    ring
  simpa only [octKernelVector] using
    (octOb_kernel_param (k 0) (k 1) (k 2) (hk 1) hd _).mp
      (triple_octahedron_rows p k rho hp hob)

/-- The four linear groups `A,B,C,D` of an edge quadric `AD-BC`. -/
def tripleEdgeGroup : Fin 8 → Fin 4 := ![0, 1, 0, 2, 1, 3, 2, 3]

/-- Normalized edge Hessian: `+1/k` on `A-D`, `-1/k` on `B-C`, symmetrically. -/
def tripleEdgeH (k : K) (i j : Fin 8) : K :=
  if (tripleEdgeGroup i = 0 ∧ tripleEdgeGroup j = 3) ∨
      (tripleEdgeGroup i = 3 ∧ tripleEdgeGroup j = 0) then k⁻¹
  else if (tripleEdgeGroup i = 1 ∧ tripleEdgeGroup j = 2) ∨
      (tripleEdgeGroup i = 2 ∧ tripleEdgeGroup j = 1) then -k⁻¹ else 0

/-- The edge Hessian is symmetric, including at the algebraic value `k=0`. -/
theorem tripleEdgeH_symm (k : K) (i j : Fin 8) :
    tripleEdgeH k i j = tripleEdgeH k j i := by
  fin_cases i <;> fin_cases j <;> simp [tripleEdgeH, tripleEdgeGroup]

/-- Both edge-quadric test triples satisfy the missing-square condition. -/
theorem tripleEdgeTests_blocked :
    TripleBlocked tripleCubeFaces 4 7 1 0 6 3 ∧
    TripleBlocked tripleCubeFaces 2 6 1 0 7 5 := by
  norm_num [TripleBlocked, tripleCubeFaces]

/-- For a nonzero edge level `k`, the two specified triple tests force
`rho₁=rho₃` and `rho₀=rho₂`. Constants have not yet been quotiented out. -/
theorem triple_edge_pair_equalities [CharZero K] (p : Fin 8 → TriplePoly K) (k : K)
    (rho : Fin 4 → K) (hk : k ≠ 0) (hp : TripleSupported tripleCubeFaces p)
    (hob : TripleObstruction p (tripleEdgeH k) (rho ∘ triplePairIndex)) :
    rho 1 = rho 3 ∧ rho 0 = rho 2 := by
  have h1 := (triple_test_indices tripleCubeFaces p (tripleEdgeH k) (rho ∘ triplePairIndex)
    hp (tripleEdgeH_symm k) hob 4 7 1 0 6 3 tripleEdgeTests_blocked.1).1
  have h2 := (triple_test_indices tripleCubeFaces p (tripleEdgeH k) (rho ∘ triplePairIndex)
    hp (tripleEdgeH_symm k) hob 2 6 1 0 7 5 tripleEdgeTests_blocked.2).1
  simp [tripleEdgeH, tripleEdgeGroup, triplePairIndex] at h1 h2
  exact ⟨sub_eq_zero.mp (h1.resolve_left hk), sub_eq_zero.mp (h2.resolve_left hk)⟩

/-- The alternating edge direction in pair order `(07,16,25,34)`. -/
def tripleEdgeDirection : Fin 4 → K := ![-1, 1, -1, 1]

/-- The two edge equalities describe exactly constants plus the alternating line.
Quotienting by constants leaves the indicated single parameter. -/
theorem triple_edge_line_iff [CharZero K] (rho : Fin 4 → K) :
    (rho 1 = rho 3 ∧ rho 0 = rho 2) ↔
      ∃ c t : K, ∀ i, rho i = c + t * tripleEdgeDirection i := by
  constructor
  · rintro ⟨h13, h02⟩
    refine ⟨(rho 0 + rho 1) / 2, (rho 1 - rho 0) / 2, ?_⟩
    intro i
    fin_cases i <;> simp [tripleEdgeDirection, ← h13, ← h02] <;> field_simp <;> ring
  · rintro ⟨c, t, h⟩
    constructor <;> simp [h, tripleEdgeDirection]

/-- Every polynomial edge obstruction has its pair vector on the alternating line
modulo constants. Realization by analytic logarithms is not asserted here. -/
theorem triple_edge_line [CharZero K] (p : Fin 8 → TriplePoly K) (k : K)
    (rho : Fin 4 → K) (hk : k ≠ 0) (hp : TripleSupported tripleCubeFaces p)
    (hob : TripleObstruction p (tripleEdgeH k) (rho ∘ triplePairIndex)) :
    ∃ c t : K, ∀ i, rho i = c + t * tripleEdgeDirection i :=
  (triple_edge_line_iff rho).mp (triple_edge_pair_equalities p k rho hk hp hob)

/-- After fixing the constant ambiguity by `rho₀+rho₁=0`, the necessary edge
pair vector is literally a scalar multiple of `(-1,1,-1,1)`. -/
theorem triple_edge_normalized_line [CharZero K] (p : Fin 8 → TriplePoly K) (k : K)
    (rho : Fin 4 → K) (hk : k ≠ 0) (hp : TripleSupported tripleCubeFaces p)
    (hob : TripleObstruction p (tripleEdgeH k) (rho ∘ triplePairIndex))
    (hn : rho 0 + rho 1 = 0) : ∃ t : K, rho = t • tripleEdgeDirection := by
  obtain ⟨h13, h02⟩ := triple_edge_pair_equalities p k rho hk hp hob
  refine ⟨rho 1, ?_⟩
  ext i
  fin_cases i
  · change rho 0 = rho 1 * (-1)
    linear_combination hn
  · change rho 1 = rho 1 * 1
    ring
  · change rho 2 = rho 1 * (-1)
    linear_combination hn - h02
  · change rho 3 = rho 1 * 1
    linear_combination -h13

/-- The ambient polynomial one-form `2 Q dP - 2 P dQ`; `P,Q` need not contain logarithms. -/
def triplePQForm (P Q : TriplePoly K) (i : Fin 8) : TriplePoly K :=
  C (2 : K) * Q * pderiv i P - C (2 : K) * P * pderiv i Q

/-- Exact algebraic realization identity: `d(2Q dP-2P dQ)=-4 dP∧dQ`.
It holds for arbitrary polynomials, hence in particular independent linear `P,Q`. -/
theorem triplePQ_exterior (P Q : TriplePoly K) (i j : Fin 8) :
    pderiv i (triplePQForm P Q j) - pderiv j (triplePQForm P Q i) =
      C (-4 : K) * (pderiv i P * pderiv j Q - pderiv j P * pderiv i Q) := by
  simp only [triplePQForm, map_sub, pderiv_mul, pderiv_C, pderiv_comm i j,
    zero_mul, zero_add]
  rw [show C (2 : K) = (2 : TriplePoly K) from rfl,
    show C (-4 : K) = (-4 : TriplePoly K) by rw [map_neg]; rfl]
  ring

/-- Independent coordinate linear forms have nonzero ambient curl in characteristic zero.
This is the polynomial, log-free nontriviality witness; it makes no analytic jet bridge claim. -/
theorem triplePQ_nonzero [CharZero K] :
    pderiv 0 (triplePQForm (X 0 : TriplePoly K) (X 1) 1) -
      pderiv 1 (triplePQForm (X 0 : TriplePoly K) (X 1) 0) ≠ 0 := by
  rw [triplePQ_exterior]
  norm_num [pderiv_X, Pi.single_apply]

end

end IntegrableSystems.Variational.VBKP
