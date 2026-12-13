module

public import IntegrableSystems.Variational.VBKP.ConjH.MaskCharts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Integer homogeneous entries of the mask-ordered chart

The variables are the eleven star slots in increasing decimal-mask order
`0,1,2,3,4,5,6,8,9,10,12`. All entries below are integer polynomials;
`cast` changes their coefficients to the chosen field. The quadratic numerator
for a free vertex is artificially multiplied by the central variable, so that
one denominator-clearing formula applies to all sixteen vertices. Its quadratic
chart component is consequently zero. For a dependent vertex the numerator is
exactly the quadratic Pfaffian numerator used by `tier1/extract.py`.

The proof uses the actual inverse in `MaskCharts`, with an explicit remainder
of order at least four. There is no finite approximation hypothesis on the
chart and no modular computation in this module.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.ChartEntries

open MvPolynomial

noncomputable section

/-- The integer coefficient ring for reflected chart entries. -/
abbrev IntPoly := MvPolynomial (Fin 11) ℤ

/-- First homogeneous chart entries, indexed by global decimal masks. -/
def linear : Fin 16 → IntPoly :=
  ![X 0, X 1, X 2, X 3, X 4, X 5, X 6,
    -C 28 * X 0 + C 13 * X 1 - C 11 * X 2 + C 7 * X 3 +
      C 5 * X 4 - C 3 * X 5 + C 2 * X 6,
    X 7, X 8, X 9,
    -C 74 * X 0 + C 23 * X 1 - C 19 * X 2 + C 17 * X 3 +
      C 5 * X 7 - C 3 * X 8 + C 2 * X 9,
    X 10,
    -C 112 * X 0 + C 29 * X 1 - C 19 * X 4 + C 17 * X 5 +
      C 11 * X 7 - C 7 * X 8 + C 2 * X 10,
    -C 147 * X 0 + C 29 * X 2 - C 23 * X 4 + C 17 * X 6 +
      C 13 * X 7 - C 7 * X 9 + C 3 * X 10,
    -C 139 * X 0 + C 29 * X 3 - C 23 * X 5 + C 19 * X 6 +
      C 13 * X 8 - C 11 * X 9 + C 5 * X 10]

/-- Degree-two numerator after clearing the common central denominator. -/
def numerator2 : Fin 16 → IntPoly :=
  ![X 0 * X 0, X 0 * X 1, X 0 * X 2, X 0 * X 3,
    X 0 * X 4, X 0 * X 5, X 0 * X 6,
    X 1 * X 6 - X 2 * X 5 + X 4 * X 3,
    X 0 * X 7, X 0 * X 8, X 0 * X 9,
    X 1 * X 9 - X 2 * X 8 + X 7 * X 3,
    X 0 * X 10,
    X 1 * X 10 - X 4 * X 8 + X 7 * X 5,
    X 2 * X 10 - X 4 * X 9 + X 7 * X 6,
    X 3 * X 10 - X 5 * X 9 + X 8 * X 6]

/-- Second homogeneous chart entry: numerator correction from division by `1+X₀`. -/
def quadratic (v : Fin 16) : IntPoly := numerator2 v - X 0 * linear v

/-- Third homogeneous chart entry; it is zero at free vertices. -/
def cubic (v : Fin 16) : IntPoly := -X 0 * quadratic v

/-- Changing integer coefficients to the field does not change variable slots. -/
def cast {K : Type*} [Field K] (p : IntPoly) : MvPolynomial (Fin 11) K :=
  MvPolynomial.map (Int.castRingHom K) p

/-- Inclusion of a cast integer polynomial in the formal series ring. -/
def series {K : Type*} [Field K] (p : IntPoly) : MvPowerSeries (Fin 11) K :=
  (cast (K := K) p : MvPolynomial (Fin 11) K)

/-- The first entry of every free vertex is its corresponding variable. -/
theorem linear_free (i : Fin 11) : linear (MaskCharts.starMask i) = X i := by
  fin_cases i <;> rfl

/-- The artificial numerator at free vertices cancels the denominator correction. -/
theorem numerator2_free (i : Fin 11) :
    numerator2 (MaskCharts.starMask i) = X 0 * X i := by
  fin_cases i <;> rfl

/-- A free coordinate has no quadratic term. -/
theorem quadratic_free (i : Fin 11) : quadratic (MaskCharts.starMask i) = 0 := by
  simp [quadratic, numerator2_free, linear_free]

/-- A free coordinate has no cubic term. -/
theorem cubic_free (i : Fin 11) : cubic (MaskCharts.starMask i) = 0 := by
  simp [cubic, quadratic_free]

private theorem homogeneous_sub {p q : IntPoly} {d : ℕ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) : (p - q).IsHomogeneous d :=
  MvPolynomial.IsWeightedHomogeneous.sub hp hq

private theorem homogeneous_neg {p : IntPoly} {d : ℕ}
    (hp : p.IsHomogeneous d) : (-p).IsHomogeneous d :=
  MvPolynomial.IsWeightedHomogeneous.neg hp

/-- The explicit linear polynomials are homogeneous of degree one. -/
theorem linear_homogeneous (v : Fin 16) : (linear v).IsHomogeneous 1 := by
  fin_cases v <;> simp only [linear]
  all_goals
    repeat first
    | apply MvPolynomial.IsHomogeneous.add
    | apply homogeneous_sub
    | apply MvPolynomial.IsHomogeneous.C_mul
    | exact MvPolynomial.isHomogeneous_X _ _
    | rw [neg_mul]; apply homogeneous_neg

/-- The cleared numerators are homogeneous of degree two. -/
theorem numerator2_homogeneous (v : Fin 16) : (numerator2 v).IsHomogeneous 2 := by
  fin_cases v <;> simp only [numerator2]
  all_goals
    repeat first
    | apply MvPolynomial.IsHomogeneous.add
    | apply homogeneous_sub
    | exact (MvPolynomial.isHomogeneous_X ℤ _).mul (MvPolynomial.isHomogeneous_X ℤ _)

/-- The denominator correction has exactly the required homogeneous degree. -/
theorem quadratic_homogeneous (v : Fin 16) : (quadratic v).IsHomogeneous 2 :=
  homogeneous_sub (numerator2_homogeneous v)
    ((MvPolynomial.isHomogeneous_X ℤ 0).mul (linear_homogeneous v))

/-- The cubic recurrence preserves homogeneous degree. -/
theorem cubic_homogeneous (v : Fin 16) : (cubic v).IsHomogeneous 3 := by
  unfold cubic
  rw [neg_mul]
  exact homogeneous_neg ((MvPolynomial.isHomogeneous_X ℤ 0).mul (quadratic_homogeneous v))

variable {K : Type*} [Field K]

@[simp] private theorem coe_sub (p q : MvPolynomial (Fin 11) K) :
    ((p - q : MvPolynomial (Fin 11) K) : MvPowerSeries (Fin 11) K) =
      (p : MvPowerSeries (Fin 11) K) - q :=
  MvPolynomial.coeToMvPowerSeries.ringHom.map_sub p q

@[simp] private theorem coe_neg (p : MvPolynomial (Fin 11) K) :
    ((-p : MvPolynomial (Fin 11) K) : MvPowerSeries (Fin 11) K) =
      -(p : MvPowerSeries (Fin 11) K) :=
  MvPolynomial.coeToMvPowerSeries.ringHom.map_neg p

@[simp] private theorem coe_natCast (n : ℕ) :
    ((n : MvPolynomial (Fin 11) K) : MvPowerSeries (Fin 11) K) = n :=
  map_natCast (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 11) (R := K)) n

@[simp] private theorem coe_intCast (n : ℤ) :
    ((n : MvPolynomial (Fin 11) K) : MvPowerSeries (Fin 11) K) = n :=
  map_intCast (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 11) (R := K)) n

@[simp] private theorem coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : MvPolynomial (Fin 11) K) : MvPowerSeries (Fin 11) K) =
      OfNat.ofNat n :=
  map_ofNat (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 11) (R := K)) n

/-- The cleared actual chart equation, valid at both free and dependent vertices. -/
theorem x_clear (v : Fin 16) :
    (1 + MvPowerSeries.X 0) * MaskCharts.x (K := K) v =
      (series (linear v) : MvPowerSeries (Fin 11) K) + series (numerator2 v) := by
  have hu := MaskCharts.centralInverse_mul (K := K)
  have hv := congrArg (fun t : MvPowerSeries (Fin 11) K ↦
    MaskCharts.completion MaskCharts.initial 1 v * t) hu
  fin_cases v <;>
    norm_num [MaskCharts.x, MaskCharts.tau, MaskCharts.completion,
      MaskCharts.initial, MaskCharts.starMask, MaskCharts.point, series, cast,
      linear, numerator2, map_ofNat] at hv ⊢ <;>
    (try simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_ofNat]) <;>
      first | ring1 | linear_combination hv

/-- The exact fourth-order remainder, expressed using the actual formal inverse. -/
theorem x_expansion (v : Fin 16) :
    MaskCharts.x (K := K) v =
      (series (linear v) : MvPowerSeries (Fin 11) K) + series (quadratic v) + series (cubic v) +
      MvPowerSeries.X 0 ^ 2 * series (quadratic v) * MaskCharts.centralInverse := by
  have hx := x_clear (K := K) v
  have hu := MaskCharts.centralInverse_mul (K := K)
  have hq : (series (quadratic v) : MvPowerSeries (Fin 11) K) =
      series (numerator2 v) - MvPowerSeries.X 0 * series (linear v) := by
    simp [quadratic, series, cast]
  have hc : (series (cubic v) : MvPowerSeries (Fin 11) K) =
      -MvPowerSeries.X 0 * series (quadratic v) := by
    simp [cubic, series, cast]
  rw [hc, hq]
  simp only [MaskCharts.initial, MaskCharts.point, MaskCharts.starMask,
    Matrix.cons_val_zero, map_one] at hu
  linear_combination MaskCharts.centralInverse * hx -
    (MaskCharts.x v - series (linear v) -
      (series (numerator2 v) - MvPowerSeries.X 0 * series (linear v)) +
      MvPowerSeries.X 0 * (series (numerator2 v) - MvPowerSeries.X 0 * series (linear v))) * hu

private theorem order_coe {p : MvPolynomial (Fin 11) K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (d : ℕ∞) ≤ (p : MvPowerSeries (Fin 11) K).order := by
  apply MvPowerSeries.nat_le_order
  intro e he
  simpa using hp.coeff_eq_zero (Nat.ne_of_lt he)

/-- The omitted exact remainder has order at least four. -/
theorem remainder_order (v : Fin 16) : (4 : ℕ∞) ≤
    (MvPowerSeries.X 0 ^ 2 * (series (quadratic v) : MvPowerSeries (Fin 11) K) *
      MaskCharts.centralInverse).order := by
  have hX : (2 : ℕ∞) ≤ (MvPowerSeries.X (R := K) (0 : Fin 11) ^ 2).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 2 (by simp)
  have hq := order_coe ((quadratic_homogeneous v).map (Int.castRingHom K))
  have hab : (4 : ℕ∞) ≤
      (MvPowerSeries.X 0 ^ 2 * (series (quadratic v) : MvPowerSeries (Fin 11) K)).order :=
    (add_le_add hX hq).trans MvPowerSeries.order_mul_ge
  exact (le_add_of_le_left hab).trans MvPowerSeries.order_mul_ge

private theorem component_coe {p : MvPolynomial (Fin 11) K} {d : ℕ}
    (hp : p.IsHomogeneous d) (k : ℕ) :
    MvPowerSeries.homogeneousComponent k (p : MvPowerSeries (Fin 11) K) =
      if k = d then (p : MvPowerSeries (Fin 11) K) else 0 := by
  classical
  ext e
  by_cases hkd : k = d
  · subst k
    by_cases he : e.degree = d
    · simp [MvPowerSeries.coeff_homogeneousComponent, he]
    · simp [MvPowerSeries.coeff_homogeneousComponent, he, hp.coeff_eq_zero he]
  · simp only [hkd, ite_false, map_zero, MvPowerSeries.coeff_homogeneousComponent]
    split_ifs with he
    · exact hp.coeff_eq_zero (he ▸ hkd)
    · rfl

private theorem component_series {p : IntPoly} {d : ℕ}
    (hp : p.IsHomogeneous d) (k : ℕ) :
    MvPowerSeries.homogeneousComponent k (series (K := K) p) =
      if k = d then series p else 0 :=
  component_coe (hp.map (Int.castRingHom K)) k

/-- Semantic identification of the integer linear table with the actual chart. -/
theorem x_component_one (v : Fin 16) :
    (MaskCharts.x (K := K) v).homogeneousComponent 1 = series (linear v) := by
  rw [x_expansion]
  simp only [map_add]
  rw [component_series (linear_homogeneous v) 1,
    component_series (quadratic_homogeneous v) 1,
    component_series (cubic_homogeneous v) 1,
    MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero
      (lt_of_lt_of_le (by norm_num) (remainder_order v))]
  simp

/-- Semantic identification of the integer quadratic table with the actual chart. -/
theorem x_component_two (v : Fin 16) :
    (MaskCharts.x (K := K) v).homogeneousComponent 2 = series (quadratic v) := by
  rw [x_expansion]
  simp only [map_add]
  rw [component_series (linear_homogeneous v) 2,
    component_series (quadratic_homogeneous v) 2,
    component_series (cubic_homogeneous v) 2,
    MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero
      (lt_of_lt_of_le (by norm_num) (remainder_order v))]
  simp

/-- Semantic identification of the integer cubic table with the actual chart. -/
theorem x_component_three (v : Fin 16) :
    (MaskCharts.x (K := K) v).homogeneousComponent 3 = series (cubic v) := by
  rw [x_expansion]
  simp only [map_add]
  rw [component_series (linear_homogeneous v) 3,
    component_series (quadratic_homogeneous v) 3,
    component_series (cubic_homogeneous v) 3,
    MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero
      (lt_of_lt_of_le (by norm_num) (remainder_order v))]
  simp

/-- First homogeneous entries of the seven-variable face projection. -/
theorem pi_component_one (f : Fin 8) (i : Fin 7) :
    (MaskCharts.pi (K := K) f i).homogeneousComponent 1 =
      series (linear (MaskCharts.faceMask f i.castSucc)) := x_component_one _

/-- Second homogeneous entries of the seven-variable face projection. -/
theorem pi_component_two (f : Fin 8) (i : Fin 7) :
    (MaskCharts.pi (K := K) f i).homogeneousComponent 2 =
      series (quadratic (MaskCharts.faceMask f i.castSucc)) := x_component_two _

/-- Third homogeneous entries of the seven-variable face projection. -/
theorem pi_component_three (f : Fin 8) (i : Fin 7) :
    (MaskCharts.pi (K := K) f i).homogeneousComponent 3 =
      series (cubic (MaskCharts.faceMask f i.castSucc)) := x_component_three _

/-- The same witness as an integer table, before any coefficient cast. -/
def pointInt : Fin 16 → ℤ :=
  ![1, 2, 3, 5, 7, 11, 13, 28, 17, 19, 23, 74, 29, 112, 147, 139]

/-- The integer table casts to exactly the chart's witness. -/
theorem pointInt_cast (v : Fin 16) : (pointInt v : K) = MaskCharts.point v := by
  fin_cases v <;> norm_num [pointInt, MaskCharts.point]

/-- Normal slopes in increasing local-mask order, with the signs of `quadric`. -/
def slope (f : Fin 8) : Fin 8 → ℤ :=
  ![pointInt (MaskCharts.faceMask f 7), -pointInt (MaskCharts.faceMask f 6),
    pointInt (MaskCharts.faceMask f 5), -pointInt (MaskCharts.faceMask f 4),
    -pointInt (MaskCharts.faceMask f 3), pointInt (MaskCharts.faceMask f 2),
    -pointInt (MaskCharts.faceMask f 1), pointInt (MaskCharts.faceMask f 0)]

/-- Every one of the sixty-four integer slopes is nonzero. -/
theorem slope_ne_zero_int (f : Fin 8) (i : Fin 8) : slope f i ≠ 0 := by
  fin_cases f <;> fin_cases i <;> norm_num [slope, pointInt, MaskCharts.faceMask]

/-- The actual normal slopes are nonzero over every characteristic-zero field. -/
theorem slope_ne_zero [CharZero K] (f : Fin 8) (i : Fin 8) : (slope f i : K) ≠ 0 := by
  exact_mod_cast slope_ne_zero_int f i

/-- Exact centered expansion: the slope table is the linearization of the face
quadric, while its quadratic part is the original homogeneous quadric. -/
theorem centered_quadric {R : Type*} [CommRing R] (f : Fin 8) (z : Fin 8 → R) :
    MaskCharts.quadric (fun i ↦ (pointInt (MaskCharts.faceMask f i) : R) + z i) =
      (∑ i, (slope f i : R) * z i) + MaskCharts.quadric z := by
  fin_cases f <;>
    norm_num [MaskCharts.quadric, pointInt, slope, MaskCharts.faceMask,
      Fin.sum_univ_succ] <;> ring

/-- The same exact expansion at the actual formal chart witness. -/
theorem centered_quadric_point (f : Fin 8) (z : Fin 8 → K) :
    MaskCharts.quadric (fun i ↦ MaskCharts.point (MaskCharts.faceMask f i) + z i) =
      (∑ i, (slope f i : K) * z i) + MaskCharts.quadric z := by
  simpa only [pointInt_cast] using centered_quadric f z

/-- All eight face tangent relations hold already as integer polynomials. -/
theorem tangent_relation_int (f : Fin 8) :
    (∑ i, C (slope f i) * linear (MaskCharts.faceMask f i)) = 0 := by
  fin_cases f <;>
    norm_num [slope, pointInt, MaskCharts.faceMask, linear, Fin.sum_univ_succ] <;> ring

/-- The differential of the completed star chart lies in every face tangent
hyperplane, in the same coefficient and mask conventions as the extractor. -/
theorem tangent_relation (f : Fin 8) :
    (∑ i, C (slope f i : K) * cast (K := K) (linear (MaskCharts.faceMask f i))) = 0 := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom K)) (tangent_relation_int f)
  simpa [cast] using h

/-- Tangent relations expressed directly in actual homogeneous chart components. -/
theorem x_tangent_relation (f : Fin 8) :
    (∑ i, MvPowerSeries.C (slope f i : K) *
      (MaskCharts.x (K := K) (MaskCharts.faceMask f i)).homogeneousComponent 1) = 0 := by
  simp only [x_component_one]
  have h := congrArg (MvPolynomial.coeToMvPowerSeries.ringHom
    (σ := Fin 11) (R := K)) (tangent_relation (K := K) f)
  simpa [series] using h

end

end IntegrableSystems.Variational.VBKP.ConjH.ChartEntries
