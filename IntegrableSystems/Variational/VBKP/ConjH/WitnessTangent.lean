module

public import IntegrableSystems.Variational.VBKP.ConjH.ChartEntries
public import IntegrableSystems.Variational.VBKP.ConjH.TangentStars

/-!
# Tangent geometry of the actual rational BKP star

The differential below evaluates the integer linear entries of the committed
formal chart at an arbitrary eleven-component tangent vector. Its original
free coordinates give injectivity. The eight integer face relations and the
nonzero slopes then discharge all the hypotheses of `TangentStars`, over any
characteristic-zero field.

The coefficient expansion identifies the pulled-back coordinate functionals
with the same integer polynomials used by the chart certificates. Face slots
are increasing local masks; deleting slot seven retains slots zero through six.
No formal inverse-function theorem or additional rank assumption is used.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.WitnessTangent

open Finset MvPolynomial

noncomputable section

/-- Integer coefficients of the actual first-order chart rows. -/
def rowCoeff (v : Fin 16) (i : Fin 11) : ℤ :=
  (ChartEntries.linear v).coeff (Finsupp.single i 1)

private theorem expand_linear (p : ChartEntries.IntPoly) (hp : p.IsHomogeneous 1) :
    p = ∑ i : Fin 11, C (p.coeff (Finsupp.single i 1)) * X i := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_sum]
  simp_rw [coeff_C_mul, coeff_X]
  by_cases he : e.degree = 1
  · have hr : e ∈ Set.range (fun i : Fin 11 => Finsupp.single i 1) := by
      rw [Finsupp.range_single_one]
      exact he
    obtain ⟨i, rfl⟩ := hr
    simp [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), mul_ite]
  · have hs (i : Fin 11) : Finsupp.single i 1 ≠ e := by
      intro h
      apply he
      rw [← h]
      simp
    simp only [hs, ite_false, mul_zero, sum_const_zero]
    exact hp.coeff_eq_zero he

/-- Explicit coefficient expansion of each integer chart row. -/
theorem linear_eq_sum (v : Fin 16) :
    ChartEntries.linear v = ∑ i : Fin 11, C (rowCoeff v i) * X i :=
  expand_linear _ (ChartEntries.linear_homogeneous v)

/-- The two committed geometric modules use exactly the same face masks. -/
theorem faceVertex_eq (f : Fin 8) (i : Fin 8) :
    TangentStars.faceVertex f i = MaskCharts.faceMask f i := rfl

/-- The eleven free slots agree in both committed modules. -/
theorem starMask_eq (i : Fin 11) :
    TangentStars.starMask i = MaskCharts.starMask i := rfl

variable {K : Type*} [Field K]

/-- Evaluation of a first-order chart entry is an ordinary matrix-row sum. -/
theorem eval_linear (v : Fin 16) (t : Fin 11 → K) :
    eval₂ (Int.castRingHom K) t (ChartEntries.linear v) =
      ∑ i : Fin 11, (rowCoeff v i : K) * t i := by
  rw [linear_eq_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom]

/-- The differential of the actual centered chart at the rational witness. -/
def dx : (Fin 11 → K) →ₗ[K] (Fin 16 → K) where
  toFun t v := eval₂ (Int.castRingHom K) t (ChartEntries.linear v)
  map_add' s t := by
    funext v
    simp only [eval_linear, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a t := by
    funext v
    simp only [eval_linear, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [← mul_assoc, mul_comm _ a, mul_assoc]
    rw [mul_sum]

/-- The differential is defined by evaluation, for arbitrary tangent vectors. -/
theorem dx_apply (t : Fin 11 → K) (v : Fin 16) :
    dx t v = eval₂ (Int.castRingHom K) t (ChartEntries.linear v) := rfl

/-- The coefficients of the tangent matrix are the committed integer coefficients. -/
theorem dx_apply_sum (t : Fin 11 → K) (v : Fin 16) :
    dx t v = ∑ i : Fin 11, (rowCoeff v i : K) * t i := eval_linear v t

/-- The differential fixes each original free coordinate. -/
@[simp] theorem dx_free (t : Fin 11 → K) (i : Fin 11) :
    dx t (MaskCharts.starMask i) = t i := by
  simp [dx_apply, ChartEntries.linear_free]

/-- Injectivity follows from the eleven original free coordinates. -/
theorem dx_injective : Function.Injective (dx (K := K)) := by
  intro s t h
  funext i
  have hi := congrFun h (MaskCharts.starMask i)
  simpa only [dx_free] using hi

/-- Coefficient casting commutes with the explicit linear row expansion. -/
theorem cast_linear_eq_sum (v : Fin 16) :
    ChartEntries.cast (K := K) (ChartEntries.linear v) =
      ∑ i : Fin 11, C (rowCoeff v i : K) * X i := by
  rw [linear_eq_sum]
  simp [ChartEntries.cast]

/-- Evaluating the cast polynomial gives precisely the tangent coordinate. -/
theorem eval_cast_linear (t : Fin 11 → K) (v : Fin 16) :
    eval t (ChartEntries.cast (K := K) (ChartEntries.linear v)) = dx t v := by
  rw [cast_linear_eq_sum, dx_apply_sum]
  simp

/-- The cast coefficient is the coefficient of the actual linear chart polynomial. -/
theorem coeff_cast_linear (v : Fin 16) (i : Fin 11) :
    (ChartEntries.cast (K := K) (ChartEntries.linear v)).coeff (Finsupp.single i 1) =
      (rowCoeff v i : K) := by
  simp [ChartEntries.cast, coeff_map, rowCoeff]

/-- A pulled-back ambient coordinate, as a cotangent vector. -/
abbrev row (v : Fin 16) : Module.Dual K (Fin 11 → K) :=
  TangentStars.row (dx (K := K)) v

/-- Evaluation of each coordinate functional is the same matrix-row sum. -/
theorem row_apply (v : Fin 16) (t : Fin 11 → K) :
    row v t = ∑ i : Fin 11, (rowCoeff v i : K) * t i := dx_apply_sum t v

/-- The row expansion as an equality in the dual tangent space. -/
theorem row_eq_sum (v : Fin 16) :
    row (K := K) v =
      ∑ i : Fin 11, (rowCoeff v i : K) • (LinearMap.proj i) := by
  ext t
  simp [row_apply]

/-- Free rows are exactly the coordinate projections. -/
@[simp] theorem row_free (i : Fin 11) :
    row (K := K) (MaskCharts.starMask i) = LinearMap.proj i := by
  apply LinearMap.ext
  intro t
  exact dx_free t i

/-- The normal slopes, cast from the committed integer table. -/
def slope (f : Fin 8) (i : Fin 8) : K := ChartEntries.slope f i

/-- The eight tangent equations hold for every tangent vector. -/
theorem tangent_relation (f : Fin 8) (t : Fin 11 → K) :
    (∑ i : Fin 8, slope f i * dx t (MaskCharts.faceMask f i)) = 0 := by
  have h := congrArg (eval₂ (Int.castRingHom K) t)
    (ChartEntries.tangent_relation_int f)
  simpa only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_zero, Int.coe_castRingHom,
    slope, dx_apply] using h

/-- The concrete differential satisfies the abstract tangent-equation interface. -/
theorem tangentEquations :
    TangentStars.TangentEquations (dx (K := K)) slope := by
  intro f t
  simpa only [faceVertex_eq] using tangent_relation f t

variable [CharZero K]

/-- None of the sixty-four actual normal slopes vanishes. -/
theorem slope_ne_zero (f : Fin 8) (i : Fin 8) : slope (K := K) f i ≠ 0 :=
  ChartEntries.slope_ne_zero f i

/-- Every radius-two star projection is bijective at the actual witness. -/
theorem starMap_bijective (c : Fin 16) :
    Function.Bijective (TangentStars.starMap (dx (K := K)) c) :=
  TangentStars.starMap_bijective dx dx_injective slope slope_ne_zero tangentEquations c

/-- Each of the sixteen star projections as a linear coordinate equivalence. -/
def starEquiv (c : Fin 16) : (Fin 11 → K) ≃ₗ[K] (Fin 11 → K) :=
  LinearEquiv.ofBijective (TangentStars.starMap dx c) (starMap_bijective c)

/-- The star equivalence selects the actual radius-two coordinates. -/
theorem starEquiv_apply (c : Fin 16) (t : Fin 11 → K) (i : Fin 11) :
    starEquiv c t i = dx t (TangentStars.ballVertex c i) := rfl

/-- Every star's eleven coordinate rows are linearly independent. -/
theorem star_rows_independent (c : Fin 16) :
    LinearIndependent K (fun i => row (K := K) (TangentStars.ballVertex c i)) :=
  TangentStars.star_rows_independent dx dx_injective slope slope_ne_zero tangentEquations c

/-- The face differential has exactly the actual normal hyperplane as its image. -/
theorem faceMap_range (f : Fin 8) :
    LinearMap.range (TangentStars.faceMap (dx (K := K)) f) =
      LinearMap.ker (TangentStars.faceNormal (slope f)) :=
  TangentStars.faceMap_range dx dx_injective slope slope_ne_zero tangentEquations f

/-- Every vector satisfying the actual eight-variable face equation lifts. -/
theorem faceMap_lift (f : Fin 8) (y : Fin 8 → K)
    (hy : ∑ i, slope f i * y i = 0) :
    ∃ t, ∀ i, dx t (MaskCharts.faceMask f i) = y i := by
  simpa only [faceVertex_eq] using
    TangentStars.faceMap_lift dx dx_injective slope slope_ne_zero tangentEquations f y hy

/-- The seven-coordinate differential of the actual local chart projection. -/
def localSeven (f : Fin 8) : (Fin 11 → K) →ₗ[K] (Fin 7 → K) :=
  LinearMap.pi fun i => row (MaskCharts.faceMask f i.castSucc)

omit [CharZero K] in
/-- The local projection retains exactly the first seven local-mask rows. -/
theorem localSeven_apply (f : Fin 8) (t : Fin 11 → K) (i : Fin 7) :
    localSeven f t i = dx t (MaskCharts.faceMask f i.castSucc) := rfl

omit [CharZero K] in
/-- Deleting the top local mask gives the abstract free-face projection. -/
theorem localSeven_eq_faceFreeMap (f : Fin 8) :
    localSeven (K := K) f = TangentStars.faceFreeMap dx f (Fin.last 7) := by
  apply LinearMap.ext
  intro t
  funext i
  change dx t (MaskCharts.faceMask f i.castSucc) =
    dx t (TangentStars.faceVertex f ((Fin.last 7).succAbove i))
  rw [Fin.succAbove_last, faceVertex_eq]

/-- The actual local seven-coordinate differential is onto. -/
theorem localSeven_surjective (f : Fin 8) :
    Function.Surjective (localSeven (K := K) f) := by
  rw [localSeven_eq_faceFreeMap]
  exact TangentStars.faceFreeMap_surjective dx dx_injective slope slope_ne_zero tangentEquations
    f (Fin.last 7)

/-- The full face cotangent space is generated by the actual seven local rows. -/
theorem faceSpace_eq_localSeven (f : Fin 8) :
    TangentStars.faceSpace (dx (K := K)) f = Submodule.span K (Set.range
      (fun i : Fin 7 => row (MaskCharts.faceMask f i.castSucc))) := by
  simpa only [faceVertex_eq] using
    TangentStars.faceSpace_eq_localSeven dx dx_injective slope slope_ne_zero tangentEquations f

/-- Each actual face cotangent space has dimension seven. -/
theorem faceSpace_finrank (f : Fin 8) :
    Module.finrank K (TangentStars.faceSpace (dx (K := K)) f) = 7 :=
  TangentStars.faceSpace_finrank dx dx_injective slope slope_ne_zero tangentEquations f

/-- Opposite faces span the whole cotangent space at the witness. -/
theorem opposite_sup (f : Fin 8) :
    TangentStars.faceSpace (dx (K := K)) f ⊔
      TangentStars.faceSpace dx (TangentStars.opposite f) = ⊤ :=
  TangentStars.opposite_sup dx dx_injective slope slope_ne_zero tangentEquations f

/-- The actual opposite-face intersection is three-dimensional. -/
theorem opposite_intersection_finrank (f : Fin 8) :
    Module.finrank K ↥(TangentStars.faceSpace (dx (K := K)) f ⊓
      TangentStars.faceSpace dx (TangentStars.opposite f)) = 3 :=
  TangentStars.opposite_intersection_finrank dx dx_injective slope slope_ne_zero tangentEquations f

/-- Adjacent face spaces intersect precisely in the rows on their common square. -/
theorem adjacent_intersection (f g : Fin 8) (hfg : TangentStars.Adjacent f g) :
    TangentStars.faceSpace (dx (K := K)) f ⊓ TangentStars.faceSpace dx g =
      TangentStars.rowSpan dx (TangentStars.faceSet f ∩ TangentStars.faceSet g) :=
  TangentStars.adjacent_intersection dx dx_injective slope slope_ne_zero tangentEquations f g hfg

/-- The actual common-square cotangent space has dimension four. -/
theorem adjacent_intersection_finrank (f g : Fin 8) (hfg : TangentStars.Adjacent f g) :
    Module.finrank K ↥(TangentStars.faceSpace (dx (K := K)) f ⊓
      TangentStars.faceSpace dx g) = 4 :=
  TangentStars.adjacent_intersection_finrank dx dx_injective slope slope_ne_zero tangentEquations
    f g hfg

end

end IntegrableSystems.Variational.VBKP.ConjH.WitnessTangent
