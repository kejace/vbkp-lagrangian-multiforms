module

public import IntegrableSystems.Variational.VBKP.ConjH.MaskCharts
public import IntegrableSystems.Variational.VBKP.ConjH.OppositePowers
public import IntegrableSystems.ForMathlib.MinorTransfer

/-!
# The six concrete opposite-face directions at the BKP witness

The tangent coordinates are the increasing decimal masks
`0,1,2,3,4,5,6,8,9,10,12`. Rows are integer derivatives of the Pfaffian
numerators, with the central denominator correction at dependent vertices.
The six forms for a pair are the lower-square parts of the six transverse
face normals. Their upper-square representatives have the opposite sign.

Independence is tested by evaluating squares on six vectors in the three
coordinate directions specified in design §3. The determinants are checked
in Lean over the integers, then transported to every characteristic-zero
field. No external calculation or face-chart linkage hypothesis is used.
The exports concerning higher powers use the committed `OppositePowers` API.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.SixDirections

open MvPolynomial
open scoped BigOperators

noncomputable section

/-- Integer witness in global decimal-mask order. -/
def a : Fin 16 → ℤ :=
  ![1, 2, 3, 5, 7, 11, 13, 28, 17, 19, 23, 74, 29, 112, 147, 139]

/-- The five vertices whose Pfaffian formula has a central denominator. -/
def dependent (v : Fin 16) : Bool := ![false, false, false, false, false,
  false, false, true, false, false, false, true, false, true, true, true] v

/-- The un-divided coordinate polynomial, using precisely `completion`. -/
def numerator (v : Fin 16) : MvPolynomial (Fin 11) ℤ :=
  MaskCharts.completion (fun i => X i) 1 v

/-- Exact integer tangent rows. Each dependent row includes `-aᵥ dz₀`. -/
def tangentRow : Fin 16 → Fin 11 → ℤ :=
  ![![1,0,0,0,0,0,0,0,0,0,0], ![0,1,0,0,0,0,0,0,0,0,0],
    ![0,0,1,0,0,0,0,0,0,0,0], ![0,0,0,1,0,0,0,0,0,0,0],
    ![0,0,0,0,1,0,0,0,0,0,0], ![0,0,0,0,0,1,0,0,0,0,0],
    ![0,0,0,0,0,0,1,0,0,0,0], ![-28,13,-11,7,5,-3,2,0,0,0,0],
    ![0,0,0,0,0,0,0,1,0,0,0], ![0,0,0,0,0,0,0,0,1,0,0],
    ![0,0,0,0,0,0,0,0,0,1,0], ![-74,23,-19,17,0,0,0,5,-3,2,0],
    ![0,0,0,0,0,0,0,0,0,0,1], ![-112,29,0,0,-19,17,0,11,-7,0,2],
    ![-147,0,29,0,-23,0,17,13,0,-7,3],
    ![-139,0,0,29,0,-23,19,0,13,-11,5]]

set_option maxHeartbeats 1500000 in
/-- The table is the ordinary partial derivative of the actual numerator,
minus the derivative of the central denominator times the base value. -/
theorem tangentRow_eq_derivative (v : Fin 16) (j : Fin 11) :
    tangentRow v j = eval (fun i => a (MaskCharts.starMask i)) (pderiv j (numerator v)) -
      (if dependent v && decide (j = 0) then a v else 0) := by
  fin_cases v <;> fin_cases j <;>
    norm_num [tangentRow, numerator, MaskCharts.completion, MaskCharts.starMask,
      dependent, a, pderiv_mul, pderiv_X]

/-- The free rows are exactly the eleven coordinate covectors. -/
theorem tangentRow_free (i j : Fin 11) :
    tangentRow (MaskCharts.starMask i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Coefficients of the ordinary linearization of an ordered face quadric. -/
def normal (f : Fin 8) : Fin 8 → ℤ :=
  let b := fun i => a (MaskCharts.faceMask f i)
  ![b 7, -b 6, b 5, -b 4, -b 3, b 2, -b 1, b 0]

/-- The displayed normal is the ordinary partial derivative of the face quadric. -/
theorem normal_eq_derivative (f : Fin 8) (i : Fin 8) :
    normal f i = eval (fun j => a (MaskCharts.faceMask f j))
      (pderiv i (MaskCharts.quadric (X : Fin 8 → MvPolynomial (Fin 8) ℤ))) := by
  fin_cases i <;> simp [normal, MaskCharts.quadric, pderiv_X]

/-- The six transverse faces, in increasing face-number order. -/
def transverse : Fin 4 → Fin 6 → Fin 8 :=
  ![![2,3,4,5,6,7], ![0,1,4,5,6,7], ![0,1,2,3,6,7], ![0,1,2,3,4,5]]

/-- A vertex belongs to the lower face of opposite pair `l`. -/
def lowerSide (l : Fin 4) (v : Fin 16) : Bool := !v.val.testBit l.val

/-- The transverse-face table omits exactly the chosen opposite pair. -/
theorem transverse_range : ∀ l f,
    (∃ g, transverse l g = f) ↔ f.val / 2 ≠ l.val := by decide

/-- Every face normal annihilates the explicitly linearized tangent rows. -/
theorem normal_tangent (f : Fin 8) (j : Fin 11) :
    ∑ i, normal f i * tangentRow (MaskCharts.faceMask f i) j = 0 := by
  revert f j
  decide

/-- Lower-square split normal after restriction to the star tangent space. -/
def directionRow (l : Fin 4) (g : Fin 6) (j : Fin 11) : ℤ :=
  ∑ i, if lowerSide l (MaskCharts.faceMask (transverse l g) i) then
    normal (transverse l g) i * tangentRow (MaskCharts.faceMask (transverse l g) i) j
    else 0

/-- The negative of the remaining, upper-square part of the normal. -/
def upperDirectionRow (l : Fin 4) (g : Fin 6) (j : Fin 11) : ℤ :=
  -∑ i, if lowerSide l (MaskCharts.faceMask (transverse l g) i) then 0 else
    normal (transverse l g) i * tangentRow (MaskCharts.faceMask (transverse l g) i) j

/-- The two square representatives restrict to the same covector. -/
theorem directionRow_eq_upper (l : Fin 4) (g : Fin 6) (j : Fin 11) :
    directionRow l g j = upperDirectionRow l g j := by
  apply eq_neg_of_add_eq_zero_left
  unfold directionRow
  rw [← Finset.sum_add_distrib]
  have hs := normal_tangent (transverse l g) j
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

variable {K : Type*} [Field K]

/-- The concrete linear tangent polynomial attached to a global vertex. -/
def tangent (v : Fin 16) : MvPolynomial (Fin 11) K :=
  ∑ j, C (tangentRow v j : K) * X j

/-- The six actual transverse forms for each opposite pair. -/
def u (l : Fin 4) (g : Fin 6) : MvPolynomial (Fin 11) K :=
  ∑ j, C (directionRow l g j : K) * X j

/-- Integer base values agree with the formal chart's witness. -/
theorem a_cast (v : Fin 16) : (a v : K) = MaskCharts.point v := by
  fin_cases v <;> norm_num [a, MaskCharts.point]

/-- The transverse forms are homogeneous linear polynomials. -/
theorem u_homogeneous (l : Fin 4) (g : Fin 6) : (u (K := K) l g).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_X K j).C_mul _

/-- The upper-square expression of the same form. -/
theorem u_eq_upper (l : Fin 4) (g : Fin 6) :
    u (K := K) l g = ∑ j, C (upperDirectionRow l g j : K) * X j := by
  simp only [u, directionRow_eq_upper]

/-- The same polynomial written directly as a split-normal pullback. -/
theorem u_eq_lower_split (l : Fin 4) (g : Fin 6) :
    u (K := K) l g = ∑ i, if lowerSide l (MaskCharts.faceMask (transverse l g) i) then
      (normal (transverse l g) i : K) • tangent (MaskCharts.faceMask (transverse l g) i)
      else 0 := by
  simp only [u, tangent, ← smul_eq_C_mul, directionRow, Int.cast_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  split
  · simp only [Int.cast_mul, mul_smul, Finset.smul_sum]
  · simp only [Int.cast_zero, zero_smul, Finset.sum_const_zero]

/-- Three projected coordinate slots: masks `(0,2,4)`, `(0,1,4)`,
`(0,1,2)`, and `(0,1,2)`, respectively. -/
def projection : Fin 4 → Fin 3 → Fin 11 :=
  ![![0,2,4], ![0,1,4], ![0,1,2], ![0,1,2]]

/-- Six probes: three coordinate vectors and their three pairwise sums. -/
def probe (l : Fin 4) (q : Fin 6) (j : Fin 11) : ℤ :=
  let b := fun k => if j = projection l k then (1 : ℤ) else 0
  ![b 0, b 1, b 2, b 0 + b 1, b 0 + b 2, b 1 + b 2] q

/-- Integer quadratic evaluations, with transverse forms indexing rows. -/
def squareMatrix (l : Fin 4) : Matrix (Fin 6) (Fin 6) ℤ :=
  fun g q => (∑ j, directionRow l g j * probe l q j) ^ 2

/-- The projected covectors in the prescribed coordinate order. These entries
are checked against the split normals, rather than assumed as certificates. -/
def projected : Fin 4 → Fin 6 → Fin 3 → ℤ :=
  ![![![112,0,19], ![735,-6,115], ![74,19,0], ![1617,-319,392],
      ![28,11,-5], ![2793,-551,437]],
    ![![147,0,23], ![560,-6,95], ![74,-23,0], ![-1456,377,-108],
      ![28,-13,-5], ![-2576,667,-437]],
    ![![147,0,-29], ![-814,392,-209], ![112,-29,0], ![-962,299,-108],
      ![28,-13,11], ![2146,-667,551]],
    ![![147,0,-29], ![532,-108,209], ![112,-29,0], ![644,-299,392],
      ![74,-23,19], ![812,-377,319]]]

/-- Every displayed projected entry is the corresponding actual slope. -/
theorem projected_eq : ∀ l g k,
    projected l g k = directionRow l g (projection l k) := by decide

/-- Quadratic evaluations using the three checked coordinates. -/
def projectedMatrix (l : Fin 4) : Matrix (Fin 6) (Fin 6) ℤ :=
  fun g => let v := projected l g
    ![v 0 ^ 2, v 1 ^ 2, v 2 ^ 2, (v 0 + v 1) ^ 2,
      (v 0 + v 2) ^ 2, (v 1 + v 2) ^ 2]

/-- The small matrix has exactly the entries of actual probe evaluation. -/
theorem squareMatrix_eq_projected (l : Fin 4) : squareMatrix l = projectedMatrix l := by
  revert l
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Each of the four concrete evaluation matrices has nonzero determinant. -/
theorem squareMatrix_det_ne_zero (l : Fin 4) : (squareMatrix l).det ≠ 0 := by
  rw [squareMatrix_eq_projected]
  fin_cases l <;>
    norm_num [projectedMatrix, projected, Matrix.det_succ_row_zero,
      Matrix.det_fin_one, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.succAbove]

/-- Evaluation at the six probes, as a linear map on star polynomials. -/
def probeEvaluation (l : Fin 4) : MvPolynomial (Fin 11) K →ₗ[K] (Fin 6 → K) :=
  LinearMap.pi fun q => (aeval (fun j => (probe l q j : K))).toLinearMap

/-- The integer certificate entries are evaluations of the actual forms. -/
theorem probeEvaluation_square (l : Fin 4) (g : Fin 6) :
    probeEvaluation (K := K) l (u l g ^ 2) =
      fun q => (squareMatrix l g q : K) := by
  funext q
  simp [probeEvaluation, u, squareMatrix, Int.cast_sum, Int.cast_mul, Int.cast_pow]

/-- The six squared split normals are independent over any characteristic-zero field. -/
theorem linearIndependent_squares [CharZero K] (l : Fin 4) :
    LinearIndependent K (fun g : Fin 6 => u (K := K) l g ^ 2) := by
  apply LinearIndependent.of_comp (probeEvaluation l)
  have hd : (MinorTransfer.castMatrix K (squareMatrix l)).det ≠ 0 := by
    rw [MinorTransfer.det_castMatrix]
    exact Int.cast_ne_zero.mpr (squareMatrix_det_ne_zero l)
  have hr : LinearIndependent K (fun g q => (squareMatrix l g q : K)) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hd
  simpa only [Function.comp_def, probeEvaluation_square] using hr

/-- Every power family from degree two on is independent. -/
theorem linearIndependent_powers [CharZero K] (l : Fin 4) {d : ℕ} (hd : 2 ≤ d) :
    LinearIndependent K (fun g : Fin 6 => u (K := K) l g ^ d) :=
  OppositePowers.linearIndependent_powers (u_homogeneous l) (linearIndependent_squares l) hd

/-- The concrete higher-degree criterion used by the opposite-face induction. -/
theorem mem_powerSpan_iff_partials [CharZero K] (l : Fin 4)
    {P : MvPolynomial (Fin 11) K} {d : ℕ} (hd : 4 ≤ d) (hP : P.IsHomogeneous d) :
    P ∈ OppositePowers.powerSpan (u l) d ↔
      ∀ i, pderiv i P ∈ OppositePowers.powerSpan (u l) (d - 1) :=
  OppositePowers.mem_powerSpan_iff_partials (u_homogeneous l)
    (linearIndependent_squares l) hd hP

end

end IntegrableSystems.Variational.VBKP.ConjH.SixDirections
