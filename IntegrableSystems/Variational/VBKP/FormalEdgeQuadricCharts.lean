module

public import IntegrableSystems.Variational.VBKP.FormalEdgeQuadricNoGo
public import Mathlib.RingTheory.Localization.FractionRing

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Concrete formal edge-quadric charts

Headline: `formal_edge_quadric_corner_no_go_concrete`.

Two explicit cases are treated: `E(1,1,0)` and `E(1,-1,1)`, at the constant
sixteen-vertex torus point one. The Boolean parameter selects the exceptional
case when true. An additive shift removes its affine offset. A rational
homogeneous completion solves the four distance-three vertices and the common
distance-four vertex. Reflections then give all sixteen star charts. The
restriction kernel is proved by transverse formal straightening, and coefficient
restriction gives square descent and the derivative-extension bridge for arbitrary
densities. The only hypothesis on a density in the headline is its sixteen corner
equations. Other homogeneous parameters are not covered. All series are formal;
no convergence is asserted.
-/

@[expose] public section


namespace IntegrableSystems.Variational.VBKP
namespace FormalEdgeQuadricCharts

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (vertex vertexEquiv reflect free slot slotEmbedding)
open scoped MvPowerSeries.WithPiTopology

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The two parameters covered here, `1` and `-1`. -/
def parameter {R : Type*} [CommRing R] (b : Bool) : R := if b then -1 else 1

/-- Only the exceptional family has an affine offset. -/
def offset {R : Type*} [CommRing R] (b : Bool) : R := if b then 1 else 0

/-- The nonzero product level at the constant point one. -/
def level (b : Bool) : K := if b then 1 else 4

/-- Actual original partial derivatives at the constant point one. -/
def slope (b : Bool) (i : Fin 8) : K :=
  if b then ![1, -1, -1, -1, 1, 1, 1, -1] i
  else 2 * FormalBKPCharts.slope i

/-- All eight original partial derivatives are nonzero in characteristic zero. -/
theorem slope_ne (b : Bool) (i : Fin 8) : slope (K := K) b i ≠ 0 := by
  cases b <;> fin_cases i <;> norm_num [slope, FormalBKPCharts.slope]

/-- Embed normalized coordinates into actual ambient deviations. -/
def embed (b : Bool) (f : Fin 8) : FormalCell.Series K →ₐ[K] Ambient K :=
  (rename (slotEmbedding f)).comp (rescaleAlgHom (slope b))

/-- The substitution variables of the diagonal face normalization. -/
def faceVariables (b : Bool) (f i : Fin 8) : Ambient K := C (slope b i) * X (slot f i)

omit [CharZero K] in
/-- Embedding is substitution by the recorded normalized variables. -/
theorem embed_eq_subst (b : Bool) (f : Fin 8) (R : FormalCell.Series K) :
    embed b f R = subst (faceVariables b f) R := by
  rw [embed, AlgHom.comp_apply, rescaleAlgHom_apply, rescale_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X (slope b)) (HasSubst.X_comp (slotEmbedding f))]
  congr 1
  funext i
  change subst (X (R := K) ∘ slotEmbedding f)
    (slope (K := K) b i • (X i : FormalCell.Series K)) = _
  rw [subst_smul (HasSubst.X_comp (slotEmbedding f)),
    subst_X (HasSubst.X_comp (slotEmbedding f)), smul_eq_C_mul]
  rfl

/-- The inverse diagonal scaling followed by coefficient restriction. -/
def retract (b : Bool) (f : Fin 8) : Ambient K →ₐ[K] FormalCell.Series K :=
  (rescaleAlgHom (fun i ↦ (slope b i)⁻¹)).comp (killCompl (slotEmbedding f))

/-- Retraction recovers every formal density. -/
theorem retract_embed (b : Bool) (f : Fin 8) (R : FormalCell.Series K) :
    retract b f (embed b f R) = R := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [killCompl_rename_app, rescale_rescale]
  have h : slope (K := K) b * (fun i ↦ (slope b i)⁻¹) = 1 := by
    funext i
    exact mul_inv_cancel₀ (slope_ne b i)
  rw [h, rescale_one, RingHom.id_apply]

/-- Normalization and geometric face restriction define faithful face coordinates. -/
def coordinates (b : Bool) : FaceCoordinates K where
  embed := embed b
  injective f := Function.LeftInverse.injective (retract_embed b f)
  slot := slot
  slots := FormalBKPCharts.slots
  slope _ := slope b
  slope_ne _ := slope_ne b
  variable_eq f i := by
    rw [embed_eq_subst, subst_X (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))]
    rfl
  local_series f R := by
    intro d hd
    rw [← (FormalBKPCharts.slots f).2]
    exact FormalBKPCharts.rename_support (slotEmbedding f) _ d hd
  derivative f R v := by
    classical
    simp_rw [embed_eq_subst]
    rw [FormalBKPCharts.substitution_chain_rule _ (by simp [faceVariables])]
    apply sum_congr rfl
    intro i _
    by_cases hi : slot f i = v
    · simp [faceVariables, Derivation.leibniz, hi, smul_eq_mul, smul_eq_C_mul, mul_comm]
    · simp [faceVariables, Derivation.leibniz, pderiv_X_of_ne hi, hi]

/-- A local coordinate embeds with its actual normalization slope. -/
theorem embed_X (b : Bool) (f i : Fin 8) :
    embed (K := K) b f (X i) = C (slope b i) * X (slot f i) :=
  (coordinates (K := K) b).variable_eq f i

/-- The diagonal chain rule for arbitrary formal densities. -/
theorem embed_derivative (b : Bool) (f : Fin 8) (R : FormalCell.Series K) (v : CubeVertex) :
    pderiv v (embed b f R) =
      ∑ i, if slot f i = v then slope (K := K) b i • embed b f (pderiv i R) else 0 :=
  (coordinates (K := K) b).derivative f R v

/-- The actual normalized face equation at one. -/
def equation (b : Bool) : FormalCell.Series K := FormalEdgeQuadric.canonicalEquation (level b)

/-- The full normalized equation is the original edge polynomial after inverse scaling. -/
theorem equation_expansion (b : Bool) : equation (K := K) b =
    FormalEdgeQuadric.polynomial (C (parameter b)) (C (offset b))
      (fun i ↦ 1 + C ((slope b i)⁻¹) * X i) := by
  have h2 : (C (1 / 2 : K) : FormalCell.Series K) * 2 = 1 := by
    calc
      _ = C ((1 / 2 : K) * 2) := by rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  cases b <;>
    norm_num [equation, FormalEdgeQuadric.canonicalEquation, FormalEdgeQuadric.groupShift,
      FormalEdgeQuadric.polynomial, parameter, offset, level, slope, FormalBKPCharts.slope,
      map_mul, map_neg] <;>
    ring_nf <;> simp only [← map_pow, ← map_mul] <;> norm_num
  have h := h2
  linear_combination -(X 0 + X 1 + X 2 + X 3 + X 4 + X 5 + X 6 + X 7) * h

omit [CharZero K] in
private theorem jet_monomial (d : Fin 8 →₀ ℕ) (a : K) (n : ℕ) :
    FormalCell.jet n (monomial d a) =
      if d.degree = n then MvPolynomial.monomial d a else 0 := by
  classical
  split_ifs with hn
  · ext e
    by_cases he : e = d
    · subst e; simp [FormalCell.coeff_jet, hn]
    · simp [FormalCell.coeff_jet, coeff_monomial, MvPolynomial.coeff_monomial,
        he, Ne.symm he]
  · ext e
    by_cases he : e = d
    · subst e; simp [FormalCell.coeff_jet, hn]
    · simp [FormalCell.coeff_jet, coeff_monomial, he]

/-- The quadratic part in normalized group coordinates. -/
def quadratic {R : Type*} [CommRing R] (x : Fin 8 → R) : R :=
  (x 0 + x 2) * (x 5 + x 7) - (x 1 + x 4) * (x 3 + x 6)

/-- Complete Taylor expansion, including the unit linear part. -/
theorem equation_series (b : Bool) : equation (K := K) b =
    (∑ i : Fin 8, X i) + C ((level b)⁻¹) * quadratic X := by
  have hk : level (K := K) b ≠ 0 := by cases b <;> norm_num [level]
  have h : (C (level b) : FormalCell.Series K) * C ((level b)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hk, map_one]
  simp [equation, FormalEdgeQuadric.canonicalEquation, FormalEdgeQuadric.groupShift,
    quadratic, Fin.sum_univ_succ]
  linear_combination (X 0 + X 1 + X 2 + X 3 + X 4 + X 5 + X 6 + X 7 +
    C ((level b)⁻¹) * ((X 0 + X 2) * (X 5 + X 7) -
      (X 1 + X 4) * (X 3 + X 6))) * h

/-- The edge Hessian has exactly the stated eight quadratic mixed terms. -/
theorem quadratic_eq (k : K) : tripleQuadratic (tripleEdgeH k) =
    MvPolynomial.C k⁻¹ * quadratic (MvPolynomial.X : Fin 8 → TriplePoly K) := by
  have ht : (MvPolynomial.C (2⁻¹ : K) : TriplePoly K) * 2 = 1 := by
    calc
      _ = MvPolynomial.C ((2⁻¹ : K) * 2) := by rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  simp [tripleQuadratic, tripleEdgeH, tripleEdgeGroup, Fin.sum_univ_succ, quadratic]
  linear_combination MvPolynomial.C k⁻¹ *
    ((MvPolynomial.X 0 + MvPolynomial.X 2) * (MvPolynomial.X 5 + MvPolynomial.X 7) -
      (MvPolynomial.X 1 + MvPolynomial.X 4) * (MvPolynomial.X 3 + MvPolynomial.X 6)) * ht

/-- Its constant coefficient, slopes, and quadratic jet are exactly the edge normal form. -/
theorem equation_normalized (b : Bool) :
    FormalCell.Normalized (equation (K := K) b) (tripleEdgeH (level b)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases b <;> simp [equation, FormalEdgeQuadric.canonicalEquation,
      FormalEdgeQuadric.groupShift]
  · intro i
    cases b <;> fin_cases i <;>
      norm_num [equation, FormalEdgeQuadric.canonicalEquation,
        FormalEdgeQuadric.groupShift, level, Derivation.leibniz, smul_eq_mul]
  · rw [equation_series, quadratic_eq]
    simp only [quadratic, Fin.sum_univ_succ, add_mul, mul_add, mul_sub,
      map_add, map_sub]
    simp only [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial,
      zero_add, mul_one, map_add, jet_monomial]
    simp [Finsupp.degree_single, MvPolynomial.X,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial]

/-- Concrete edge data at the shared constant torus point one, for the two stated cases. -/
def data (b : Bool) : FormalEdgeQuadric.Data (coordinates (K := K) b) where
  r := parameter b
  offset := offset b
  parameters := by cases b <;> simp [FormalEdgeQuadric.CensusParameters, parameter, offset]
  point _ := 1
  level _ := level b
  level_ne _ := by cases b <;> norm_num [level]
  normalized _ := equation_normalized b
  original _ := equation_expansion b

/-- Remove the exceptional affine offset by an explicit additive vertex shift. -/
def shift {R : Type*} [CommRing R] (b : Bool) (n : Fin 16) : R :=
  if b then -(if (vertex n) 1 then 1 else 0) - (if (vertex n) 2 then 1 else 0) else 0

/-- The shifted base point used by the homogeneous completion. -/
def base (b : Bool) (n : Fin 16) : K := 1 + shift b n

/-- Bit reflection agrees with geometric reflection, including both shift directions. -/
theorem vertex_flip : ∀ n m : Fin 16,
    vertex (FormalBKPCharts.flipIndex n m) = reflect (vertex n) (vertex m) := by
  intro n m
  change vertexEquiv (FormalBKPCharts.flipIndex n m) = reflect (vertex n) (vertex m)
  rw [← FormalBKPCharts.flipIndex_vertex, Equiv.apply_symm_apply]

omit [CharZero K] in
/-- The shifted scalar solution depends only on the two middle Boolean coordinates. -/
theorem base_flip (b : Bool) (n m : Fin 16) :
    base (K := K) b (FormalBKPCharts.flipIndex n m) =
      if b then 1 - (if Bool.xor (vertex n 1) (vertex m 1) then 1 else 0) -
        (if Bool.xor (vertex n 2) (vertex m 2) then 1 else 0) else 1 := by
  cases b <;> simp [base, shift, vertex_flip, FormalBKPCharts.reflect] <;> ring

set_option maxHeartbeats 800000 in
/-- The additive shift identifies each affine face with its homogeneous edge equation. -/
theorem shift_equation {R : Type*} [CommRing R] (b : Bool) (f : Fin 8) (x : Fin 16 → R) :
    FormalEdgeQuadric.polynomial (parameter b) (offset b) (fun i ↦ x (faceVerts f i)) =
      FormalEdgeQuadric.polynomial (parameter b) 0
        (fun i ↦ x (faceVerts f i) + shift b (faceVerts f i)) := by
  cases b <;> fin_cases f <;>
    norm_num [FormalEdgeQuadric.polynomial, parameter, offset, shift, faceVerts,
      FormalBKPCharts.vertex, Nat.testBit_eq_decide_div_mod_eq] <;> ring

/-- Polynomial completion with specified inverses of the two central edge groups and of `r`.
The four lower faces determine weight-three vertices; an upper face determines weight four. -/
def completion {R : Type*} [CommRing R] (r : R) (x : Fin 11 → R) (a d t : R) : Fin 16 → R :=
  let p := ((x 1 + r * x 5) * (x 3 + r * x 8) * a - x 6) * t
  let q := ((x 1 + r * x 5) * (x 4 + r * x 9) * a - x 7) * t
  let s := ((x 1 + r * x 6) * (x 4 + r * x 10) * d - x 7) * t
  let u := ((x 2 + r * x 8) * (x 4 + r * x 10) * d - x 9) * t
  ![x 0, x 1, x 2, x 5, x 3, x 6, x 8, p,
    x 4, x 7, x 9, q, x 10, s, u,
    ((x 5 + r * p) * (x 4 + r * x 10) * d - q) * t]

/-- All eleven chosen variables are fixed, before imposing any equation. -/
theorem completion_free {R : Type*} [CommRing R] (r : R) (x : Fin 11 → R)
    (a d t : R) (i : Fin 11) : completion r x a d t (bkpStarVertex i) = x i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 1600000 in
private theorem completion_solution_field {F : Type*} [Field F]
    (r : F) (x : Fin 11 → F) (a d t : F)
    (ha : (x 0 + r * x 2) * a = 1) (hd : (x 0 + r * x 3) * d = 1)
    (ht : r * t = 1) (f : Fin 8) :
    FormalEdgeQuadric.polynomial r 0 (fun i ↦ completion r x a d t (faceVerts f i)) = 0 := by
  have hA := left_ne_zero_of_mul_eq_one ha
  have hD := left_ne_zero_of_mul_eq_one hd
  have hR := left_ne_zero_of_mul_eq_one ht
  have hD' : x 3 * r + x 0 ≠ 0 := by simpa [add_comm, mul_comm] using hD
  have hA' : x 2 * r + x 0 ≠ 0 := by simpa [add_comm, mul_comm] using hA
  have hia : a = 1 / (x 0 + r * x 2) := (eq_div_iff hA).mpr (by simpa [mul_comm] using ha)
  have hid : d = 1 / (x 0 + r * x 3) := (eq_div_iff hD).mpr (by simpa [mul_comm] using hd)
  have hit : t = 1 / r := (eq_div_iff hR).mpr (by simpa [mul_comm] using ht)
  rw [hia, hid, hit]
  fin_cases f <;> simp [completion, faceVerts, FormalEdgeQuadric.polynomial] <;>
    field_simp [hA, hD, hR, hA', hD'] <;> ring_nf <;>
    field_simp [hA, hD, hR, hA', hD'] <;> ring

/-- Polynomial completion commutes with every ring homomorphism. -/
theorem completion_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : R) (x : Fin 11 → R) (a d t : R) (m : Fin 16) :
    φ (completion r x a d t m) =
      completion (φ r) (fun i ↦ φ (x i)) (φ a) (φ d) (φ t) m := by
  fin_cases m <;> simp [completion]

/-- All eight equations vanish in any integral domain with the three supplied inverses.
In particular the four upper candidates agree wherever their solving slopes are units. -/
theorem completion_solution {R : Type*} [CommRing R] [IsDomain R]
    (r : R) (x : Fin 11 → R) (a d t : R)
    (ha : (x 0 + r * x 2) * a = 1) (hd : (x 0 + r * x 3) * d = 1)
    (ht : r * t = 1) (f : Fin 8) :
    FormalEdgeQuadric.polynomial r 0 (fun i ↦ completion r x a d t (faceVerts f i)) = 0 := by
  let φ := algebraMap R (FractionRing R)
  apply IsFractionRing.injective R (FractionRing R)
  have h := completion_solution_field (φ r) (fun i ↦ φ (x i)) (φ a) (φ d) (φ t)
    (by simpa only [map_mul, map_add, map_one] using congrArg φ ha)
    (by simpa only [map_mul, map_add, map_one] using congrArg φ hd)
    (by simpa only [map_mul, map_one] using congrArg φ ht) f
  simpa only [FormalEdgeQuadric.polynomial, map_sub, map_mul, map_add,
    map_zero, completion_map] using h

/-- Independent homogeneous tau values, centred at the reflected shifted base point. -/
def initial (b : Bool) (n : Fin 16) (i : Fin 11) : FormalCorner.Star K :=
  C (base b (FormalBKPCharts.flipIndex n (bkpStarVertex i))) + X i

/-- The two central edge groups whose inverses occur in the completion. -/
def pivot (b : Bool) (n : Fin 16) (j : Bool) : FormalCorner.Star K :=
  initial b n 0 + C (parameter b) * initial b n (if j then 3 else 2)

set_option maxHeartbeats 800000 in
/-- Both pivots are units at all sixteen centres: constants are `2` or `±1`. -/
theorem pivot_constant_ne (b : Bool) (n : Fin 16) (j : Bool) :
    constantCoeff (pivot (K := K) b n j) ≠ 0 := by
  simp only [pivot, initial, map_add, map_mul, constantCoeff_C, constantCoeff_X, add_zero,
    base_flip]
  generalize vertex n 1 = p
  generalize vertex n 2 = q
  cases b <;> cases p <;> cases q <;> cases j <;>
    norm_num [parameter, bkpStarVertex, FormalBKPCharts.vertex,
      Nat.testBit_eq_decide_div_mod_eq]

/-- The complete sixteen homogeneous tau series at each star centre. -/
def tau (b : Bool) (n : Fin 16) : Fin 16 → FormalCorner.Star K :=
  completion (C (parameter b)) (initial b n) (pivot b n false)⁻¹
    (pivot b n true)⁻¹ (C ((parameter b)⁻¹))

set_option maxHeartbeats 1600000 in
/-- The completion preserves the explicit shifted scalar solution at every centre. -/
theorem tau_constant (b : Bool) (n m : Fin 16) :
    constantCoeff (tau (K := K) b n m) = base b (FormalBKPCharts.flipIndex n m) := by
  rw [tau, completion_map]
  simp only [map_add, constantCoeff_C, constantCoeff_X, add_zero, constantCoeff_inv,
    pivot, initial, map_mul]
  simp only [base_flip]
  generalize vertex n 1 = p
  generalize vertex n 2 = q
  cases b <;> cases p <;> cases q <;> fin_cases m <;>
    norm_num [completion, parameter, bkpStarVertex, FormalBKPCharts.vertex,
      Nat.testBit_eq_decide_div_mod_eq]

/-- The completion solves all eight homogeneous faces, in all sixteen charts. -/
theorem tau_solution (b : Bool) (n : Fin 16) (f : Fin 8) :
    FormalEdgeQuadric.polynomial (C (parameter b)) 0
      (fun i ↦ tau (K := K) b n (faceVerts f i)) = 0 := by
  have : IsDomain (FormalCorner.Star K) := NoZeroDivisors.to_isDomain _
  apply completion_solution
  · exact MvPowerSeries.mul_inv_cancel _ (pivot_constant_ne b n false)
  · exact MvPowerSeries.mul_inv_cancel _ (pivot_constant_ne b n true)
  · rw [← map_mul]
    cases b <;> norm_num [parameter]

/-- The four explicit upper-face labels. -/
def upperFacet (l : Fin 4) : Fin 8 := ⟨2 * l.val + 1, by omega⟩

/-- The distance-four vertex is the top local slot of every upper face. -/
theorem upper_top (l : Fin 4) : faceVerts (upperFacet l) 7 = 15 := by
  fin_cases l <;> rfl

/-- Each upper face supplies its own candidate for the distance-four vertex. -/
def upperCandidate (b : Bool) (n : Fin 16) (l : Fin 4) : FormalCorner.Star K :=
  let x := fun i ↦ tau b n (faceVerts (upperFacet l) i)
  ((x 1 + C (parameter b) * x 4) * (x 3 + C (parameter b) * x 6) *
    (x 0 + C (parameter b) * x 2)⁻¹ - x 5) * C ((parameter b)⁻¹)

set_option maxHeartbeats 1000000 in
/-- All four upper solving slopes are units at every reflected formal origin. -/
theorem upper_pivot_ne (b : Bool) (n : Fin 16) (l : Fin 4) :
    constantCoeff (tau (K := K) b n (faceVerts (upperFacet l) 0) +
      C (parameter b) * tau b n (faceVerts (upperFacet l) 2)) ≠ 0 := by
  simp only [map_add, map_mul, tau_constant, constantCoeff_C]
  simp only [base_flip]
  generalize vertex n 1 = p
  generalize vertex n 2 = q
  cases b <;> cases p <;> cases q <;> fin_cases l <;>
    norm_num [parameter, upperFacet, faceVerts, FormalBKPCharts.vertex,
      Nat.testBit_eq_decide_div_mod_eq]

private theorem solve_upper {R : Type*} [CommRing R] (r a B C d z u t : R)
    (hq : a * (d + r * z) - B * C = 0) (ha : a * u = 1) (hr : r * t = 1) :
    (B * C * u - d) * t = z := by
  linear_combination -u * t * hq + (d + r * z) * t * ha + z * hr

/-- Each upper-face candidate equals the same completed distance-four coordinate. -/
theorem upperCandidate_eq (b : Bool) (n : Fin 16) (l : Fin 4) :
    upperCandidate (K := K) b n l = tau b n 15 := by
  apply solve_upper
  · simpa only [FormalEdgeQuadric.polynomial, add_zero, upper_top] using
      tau_solution (K := K) b n (upperFacet l)
  · exact MvPowerSeries.mul_inv_cancel _ (upper_pivot_ne b n l)
  · rw [← map_mul]
    cases b <;> norm_num [parameter]

/-- The four upper candidates agree as actual formal power series, at every centre. -/
theorem upper_candidates_agree (b : Bool) (n : Fin 16) (l m : Fin 4) :
    upperCandidate (K := K) b n l = upperCandidate b n m :=
  (upperCandidate_eq b n l).trans (upperCandidate_eq b n m).symm

/-- Reflect the fixed side of a geometric facet. -/
def reflectedFacet (n : Fin 16) (f : Fin 8) : Fin 8 :=
  ⟨(f.val ^^^ (if vertex n (facet f).1 then 1 else 0)) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1600000 in
/-- For `r=±1`, reflection preserves the homogeneous equation up to an overall sign. -/
theorem reflection_equation {R : Type*} [CommRing R] (b : Bool)
    (x : Fin 16 → R) (n : Fin 16) (f : Fin 8) :
    FormalEdgeQuadric.polynomial (parameter b) 0
      (fun i ↦ x (FormalBKPCharts.flipIndex n (faceVerts f i))) =
      FormalBKPCharts.reflectionSign n (facet f).1 *
        FormalEdgeQuadric.polynomial (parameter b) 0
          (fun i ↦ x (faceVerts (reflectedFacet n f) i)) := by
  cases b <;> fin_cases n <;> fin_cases f <;>
    norm_num [FormalEdgeQuadric.polynomial, parameter, FormalBKPCharts.flipIndex,
      faceVerts, FormalBKPCharts.reflectionSign, FormalBKPCharts.vertex, facet,
      reflectedFacet, Nat.testBit_eq_decide_div_mod_eq] <;> ring

/-- The coordinate series of the actual affine system, after reflecting and undoing the shift. -/
def chartVariables (b : Bool) (v w : CubeVertex) : FormalCorner.Star K :=
  tau b (vertexEquiv.symm v) (vertexEquiv.symm (reflect v w)) - C (base b (vertexEquiv.symm w))

/-- Explicit bit labels are recovered by the geometric inverse equivalence. -/
@[simp] theorem vertex_symm (n : Fin 16) : vertexEquiv.symm (vertex n) = n :=
  vertexEquiv.symm_apply_apply n

/-- Every actual coordinate deviation has zero constant coefficient. -/
theorem chartVariables_constant (b : Bool) (v w : CubeVertex) :
    constantCoeff (chartVariables (K := K) b v w) = 0 := by
  obtain ⟨n, rfl⟩ := FormalBKPCharts.vertex_bijective.2 v
  obtain ⟨m, rfl⟩ := FormalBKPCharts.vertex_bijective.2 w
  simp only [chartVariables, map_sub, tau_constant, constantCoeff_C,
    FormalBKPCharts.flipIndex_vertex]
  have h : FormalBKPCharts.flipIndex n (FormalBKPCharts.flipIndex n m) = m := by
    apply FormalBKPCharts.vertex_bijective.1
    rw [vertex_flip, vertex_flip, FormalBKPCharts.reflect_involutive]
  simp only [vertex_symm, h, sub_self]

/-- The concrete pullback on arbitrary formal ambient series. -/
def pull (b : Bool) (v : CubeVertex) : Ambient K →ₐ[K] FormalCorner.Star K :=
  substAlgHom (hasSubst_of_constantCoeff_zero (chartVariables_constant b v))

/-- Pullback of a coordinate is its displayed rational completion. -/
theorem pull_X (b : Bool) (v w : CubeVertex) :
    pull (K := K) b v (X w) = chartVariables b v w := substAlgHom_X _ w

omit [CharZero K] in
/-- Every free deviation is fixed exactly, at every star centre. -/
theorem chartVariables_free (b : Bool) (v : CubeVertex) (i : Fin 11) :
    chartVariables (K := K) b v (free v i) = X i := by
  obtain ⟨n, rfl⟩ := FormalBKPCharts.vertex_bijective.2 v
  change tau b (vertexEquiv.symm (vertex n))
    (vertexEquiv.symm (reflect (vertex n) (reflect (vertex n) (vertex (bkpStarVertex i))))) -
      C (base b (vertexEquiv.symm (reflect (vertex n) (vertex (bkpStarVertex i))))) = _
  rw [FormalBKPCharts.reflect_involutive]
  simp [tau, completion_free, initial, FormalBKPCharts.flipIndex_vertex]

/-- Pullback fixes arbitrary series in the eleven free variables. -/
theorem free_identity (b : Bool) (v : CubeVertex) (R : FormalCorner.Star K) :
    pull b v (rename (free v) R) = R := by
  change substAlgHom _ (rename (free v) R) = R
  rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply
    (HasSubst.X_comp (free v)) (hasSubst_of_constantCoeff_zero (chartVariables_constant b v))]
  simp only [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero
    (chartVariables_constant b v)), chartVariables_free, subst_self, id_eq]

/-- Local slots agree exactly with the edge gluing certificate labels. -/
theorem slots_eq : ∀ f i, slot f i = FormalEdgeQuadric.vertex (faceVerts f i) := by
  have h : ∀ f i, sm (facet f) (FormalBKPCharts.binarySlot i) = faceVerts f i := by
    unfold faceVerts sm facet FormalBKPCharts.binarySlot
    decide +kernel
  intro f i
  change vertex (sm (facet f) (FormalBKPCharts.binarySlot i)) = vertex (faceVerts f i)
  exact congrArg vertex (h f i)

/-- Embedding recovers the original, unnormalized equation in ambient tau values. -/
theorem embed_equation (b : Bool) (f : Fin 8) : embed (K := K) b f (equation (K := K) b) =
    FormalEdgeQuadric.polynomial (C (parameter b)) (C (offset b))
      (fun i ↦ 1 + X (slot f i)) := by
  have h (i : Fin 8) : embed (K := K) b f (1 + C ((slope b i)⁻¹) * X i) =
      (1 + X (slot f i) : Ambient K) := by
    have hC : embed (K := K) b f (C ((slope b i)⁻¹)) = C ((slope b i)⁻¹) :=
      (embed b f).commutes _
    rw [map_add, map_one, map_mul, hC, embed_X,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (slope_ne b i), map_one, one_mul]
  have hC (a : K) : embed b f (C a) = C a := (embed b f).commutes a
  rw [equation_expansion]
  simp only [FormalEdgeQuadric.polynomial, map_sub, map_add, map_mul, h, hC]

/-- Every completed chart solves every original affine face equation. -/
theorem pull_solution (b : Bool) (v : CubeVertex) (f : Fin 8) :
    pull (K := K) b v (embed b f (equation (K := K) b)) = 0 := by
  obtain ⟨n, rfl⟩ := FormalBKPCharts.vertex_bijective.2 v
  have href := reflection_equation b (tau (K := K) b n) n f
  have hpull : (parameter b : FormalCorner.Star K) = C (parameter b : K) := by
    cases b <;> simp [parameter]
  simp only [hpull] at href
  rw [tau_solution, mul_zero] at href
  have hgeom (i : Fin 8) : slot f i = vertex (faceVerts f i) := slots_eq f i
  have hx (m : Fin 16) :
      1 + chartVariables (K := K) b (vertex n) (vertex m) + C (shift b m) =
        tau b n (FormalBKPCharts.flipIndex n m) := by
    simp [chartVariables, FormalBKPCharts.flipIndex_vertex, base, map_add,
      show vertexEquiv.symm (vertex n) = n from vertexEquiv.symm_apply_apply n,
      show vertexEquiv.symm (vertex m) = m from vertexEquiv.symm_apply_apply m]
    ring
  rw [embed_equation]
  have hs := shift_equation (R := Ambient K) b f (fun m ↦ 1 + X (vertex m))
  have hp : (C (parameter b) : Ambient K) = parameter b := by cases b <;> simp [parameter]
  have hc : (C (offset b) : Ambient K) = offset b := by cases b <;> simp [offset]
  simp_rw [hgeom]
  rw [hp, hc, hs]
  have hr : pull (K := K) b (vertex n) (parameter b) = C (parameter b) := by
    cases b <;> simp [parameter]
  have hshift (m : Fin 16) : pull (K := K) b (vertex n) (shift b m) = C (shift b m) := by
    cases b <;> cases h₁ : vertex m 1 <;> cases h₂ : vertex m 2 <;>
      norm_num [shift, h₁, h₂, map_ofNat]
  simpa only [FormalEdgeQuadric.polynomial, map_sub, map_add, map_mul,
    map_one, map_zero, pull_X, hr, hshift, hx] using href

/-- Re-embedding the coefficient restriction recovers every series supported on a facet. -/
theorem embed_retract (b : Bool) (f : Fin 8) (R : Ambient K)
    (hR : StencilExactnessSeries.Supported (threeFaceVertices (facet f)) R) :
    embed b f (retract b f R) = R := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [rescale_rescale]
  have h : (fun i ↦ (slope (K := K) b i)⁻¹) * slope b = 1 := by
    funext i; exact inv_mul_cancel₀ (slope_ne b i)
  rw [h, rescale_one, RingHom.id_apply]
  apply rename_killCompl_of_support (slotEmbedding f) R
  intro d hd
  rw [FormalBKPCharts.slotEmbedding_coe, (FormalBKPCharts.slots f).2]
  exact hR d hd

omit [CharZero K] in
/-- Embedded square series retain their actual square support. -/
theorem embed_square_supported (b : Bool) (f : Fin 8) (F : FormalCell.Face)
    (R : FormalCell.Series K) (hR : FormalCell.OnFace F R) :
    FormalSupported (F.val.image (slot f)) (embed b f R) := by
  simpa only [embed, AlgHom.comp_apply, rescaleAlgHom_apply,
    FormalBKPCharts.slotEmbedding_coe] using
    FormalBKPCharts.rename_supported (slotEmbedding f) _ _
      (FormalBKPCharts.rescale_supported F.val (slope b) R hR)

/-- Every square through a slot lies in that slot's free star. -/
theorem square_local (b : Bool) (f : Fin 8) (F : FormalCell.Face) (i : Fin 8)
    (hi : i ∈ F.val) (R : FormalCell.Series K) (hR : FormalCell.OnFace F R) :
    ∃ S : FormalCorner.Star K, embed b f R = rename (free (slot f i)) S := by
  refine ⟨killCompl (free (slot f i)) (embed b f R), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact FormalBKPCharts.square_in_star f F _ w (mem_image.mpr ⟨i, hi, rfl⟩)
    (embed_square_supported b f F R hR d hd hw)

/-- All sixteen concrete solution charts, with explicit free variables and square locality. -/
def charts (b : Bool) : FormalEdgeQuadric.Charts (coordinates (K := K) b) (data b) where
  slots_eq := slots_eq
  constant_embed f R := by
    change constantCoeff (embed b f R) = constantCoeff R
    simp only [embed, AlgHom.comp_apply, rescaleAlgHom_apply, constantCoeff_rename]
    calc
      _ = coeff 0 (rescale (slope b) R) := (coeff_zero_eq_constantCoeff_apply _).symm
      _ = coeff 0 R := by simp only [coeff_rescale, Finsupp.prod_zero_index, one_mul]
      _ = constantCoeff R := coeff_zero_eq_constantCoeff_apply R
  free := free
  free_range := FormalBKPCharts.free_range
  pull := pull b
  free_identity := free_identity b
  solution := pull_solution b
  square_local := square_local b

omit [CharZero K] in
/-- Retraction preserves each embedded square's coefficient support. -/
theorem retract_square_supported (b : Bool) (f : Fin 8) (F : FormalCell.Face)
    (R : Ambient K) (hR : FormalSupported (F.val.image (slot f)) R) :
    FormalCell.OnFace F (retract b f R) := by
  intro d hd i hi
  change coeff d (rescaleAlgHom (fun j ↦ (slope b j)⁻¹)
    (killCompl (slotEmbedding f) R)) ≠ 0 at hd
  rw [rescaleAlgHom_apply, coeff_rescale, coeff_killCompl] at hd
  have hc := (mul_ne_zero_iff.mp hd).2
  have hmem : slot f i ∈ F.val.image (slot f) := by
    apply hR _ hc
    rw [Finsupp.support_embDomain]
    exact mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨k, hk, he⟩ := mem_image.mp hmem
  exact (FormalBKPCharts.slots f).1 he ▸ hk

/-- Concrete square descent: every separated star-square series has a local square lift. -/
theorem squareChartDescent (b : Bool) (f i : Fin 8) (j : Fin 3) :
    ∃ F : FormalCell.Face, i ∈ F.val ∧
      ∀ g : FormalCorner.Star K, FormalSupported (formalBKPLowerFace (facet f).1 j) g →
        ∃ R : FormalCell.Series K, FormalCell.OnFace F R ∧
          pull b (slot f i) (embed b f R) = g := by
  obtain ⟨F, hi, hF⟩ := FormalBKPCharts.square_geometry f i j
  refine ⟨F, hi, ?_⟩
  intro g hg
  have hs : FormalSupported (F.val.image (slot f)) (rename (free (slot f i)) g) := by
    rw [hF]
    exact FormalBKPCharts.rename_supported _ _ g hg
  have hf : StencilExactnessSeries.Supported (threeFaceVertices (facet f))
      (rename (free (slot f i)) g) := by
    intro d hd w hw
    obtain ⟨k, _, rfl⟩ := mem_image.mp (hs d hd hw)
    rw [← (FormalBKPCharts.slots f).2]
    exact ⟨k, rfl⟩
  exact ⟨retract b f (rename (free (slot f i)) g), retract_square_supported b f F _ hs,
    (congrArg (pull b (slot f i)) (embed_retract b f _ hf)).trans (free_identity b _ g)⟩

set_option maxHeartbeats 1000000 in
/-- A lower-face completion uses precisely that face's seven independent coordinates. -/
theorem tau_lower_supported (b : Bool) (n : Fin 16) (l : Fin 4) (i : Fin 8) :
    FormalSupported (bkpLowerStencil l)
      (tau (K := K) b n (sm (l, false) (FormalBKPCharts.binarySlot i))) := by
  apply (formalSupported_iff_pderiv _ _).mpr
  intro w hw
  fin_cases l <;> fin_cases i <;> fin_cases w <;>
    simp_all [tau, completion, sm, FormalBKPCharts.binarySlot, initial, pivot,
      Derivation.leibniz, smul_eq_mul, bkpLowerStencil, bkpLowerSlot, Fin.forall_fin_succ]

/-- Each normalized variable of an incident face depends on its seven-variable stencil. -/
theorem incident_variable_supported (b : Bool) (v : CubeVertex) (l : Fin 4) (i : Fin 8) :
    FormalSupported (bkpLowerStencil l)
      (C (slope (K := K) b i) * chartVariables (K := K) b v (slot (incident v l) i)) := by
  obtain ⟨k, hk⟩ := FormalBKPCharts.incident_reflection v l i
  rw [chartVariables, hk, ← smul_eq_C_mul]
  apply formalSupported_smul
  apply (formalSupported_iff_pderiv _ _).mpr
  intro w hw
  rw [map_sub, formalSupported_pderiv_eq_zero (tau_lower_supported b _ l k) hw,
    pderiv_C, sub_self]

/-- Pullback of a normalized density is substitution by its explicit chart coordinates. -/
theorem pull_embed_subst (b : Bool) (v : CubeVertex) (f : Fin 8) (R : FormalCell.Series K) :
    pull b v (embed b f R) =
      subst (fun i ↦ C (slope (K := K) b i) * chartVariables b v (slot f i)) R := by
  change substAlgHom _ (embed b f R) = _
  rw [substAlgHom_apply, embed_eq_subst, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))
    (hasSubst_of_constantCoeff_zero (chartVariables_constant b v))]
  congr 1
  funext i
  simp [faceVariables, subst_mul (hasSubst_of_constantCoeff_zero
    (chartVariables_constant b v)), subst_C,
    subst_X (hasSubst_of_constantCoeff_zero (chartVariables_constant b v))]

/-- Arbitrary formal densities satisfy corner locality; no corner equation is used. -/
theorem cornerLocality (b : Bool) (L : Fin 8 → FormalCell.Series K) :
    FormalEdgeQuadric.CornerLocality (coordinates (K := K) b) (data b) (charts b) L := by
  intro v l
  apply formalSupported_smul
  apply formalSupported_smul
  change FormalSupported _ (pull b v (pderiv v (embed b (incident v l) (L (incident v l)))))
  rw [embed_derivative, map_sum]
  apply FormalBKPCharts.sum_supported
  intro i
  split_ifs
  · rw [map_smul]
    apply formalSupported_smul
    rw [pull_embed_subst]
    exact FormalBKPCharts.substitution_supported _ _
      (by intro i; simp [chartVariables_constant]) (incident_variable_supported b v l) _
  · simp only [map_zero]
    intro d hd
    exact False.elim (hd (map_zero _))

/-- Straightening any one local slot gives a tangential remainder modulo the actual equation.
Only the proved zero constant and unit slopes of the equation are used. -/
theorem tangential_remainder (b : Bool) (a : Fin 8) (R : FormalCell.Series K) :
    ∃ S : FormalCell.Series K, pderiv a S = 0 ∧ equation b ∣ R - S := by
  classical
  let : UniformSpace K := ⊥
  let e := formalStraightening a (equation (K := K) b) (equation_normalized (K := K) b).constant
    (FormalCell.normalized_unit (equation_normalized (K := K) b) a)
  let B := formalCoefficientPart (fun d ↦ d a = 0) (e.symm R)
  have hB : pderiv a B = 0 := by
    ext d
    simp [coeff_pderiv, B, coeff_formalCoefficientPart, Finsupp.add_apply]
  have hdiv : (X a : FormalCell.Series K) ∣ e.symm R - B := by
    apply X_dvd_iff.mpr
    intro d hd
    simp [B, coeff_formalCoefficientPart, hd]
  refine ⟨e B, ?_, ?_⟩
  · change pderiv a (e.toAlgHom B) = 0
    rw [continuous_endomorphism_chain_rule e.toAlgHom
      (formalStraightening_continuous a (equation (K := K) b) (equation_normalized (K := K) b).constant
        (FormalCell.normalized_unit (equation_normalized (K := K) b) a)).1 B a]
    apply sum_eq_zero
    intro j _
    by_cases hj : j = a
    · subst j
      rw [hB, map_zero, zero_mul]
    · change e (pderiv j B) * pderiv a (e (X j)) = 0
      rw [show e (X j) = X j from formalStraightening_X_of_ne _ _ _ _ j hj,
        pderiv_X_of_ne hj, mul_zero]
  · obtain ⟨b, hb⟩ := hdiv
    refine ⟨e b, ?_⟩
    have he := congrArg e hb
    simpa only [map_sub, AlgEquiv.apply_symm_apply, map_mul,
      e, formalStraightening_X] using he

/-- A local series independent of the transverse slot uses only free-star coordinates. -/
theorem tangential_free (b : Bool) (f i a : Fin 8)
    (ha : ∀ j, j ≠ a → slot f j ∈ starVertices (slot f i))
    (S : FormalCell.Series K) (hS : pderiv a S = 0) :
    ∃ U : FormalCorner.Star K, embed b f S = rename (free (slot f i)) U := by
  classical
  let s : Finset CubeVertex := univ.filter (fun w ↦ w ∈ starVertices (slot f i))
  have hs : FormalSupported s (embed b f S) := by
    apply (formalSupported_iff_pderiv s _).mpr
    intro w hw
    have hw' : w ∉ starVertices (slot f i) := by simpa [s] using hw
    rw [embed_derivative]
    apply sum_eq_zero
    intro j _
    split_ifs with hj
    · have hja : j = a := by
        by_contra h
        exact hw' (hj ▸ ha j h)
      subst j
      rw [hS, map_zero, smul_zero]
    · rfl
  refine ⟨killCompl (free (slot f i)) (embed b f S), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact (mem_filter.mp (hs d hd hw)).2

/-- Restriction to a slot-centred chart has exactly the principal face equation as kernel. -/
theorem face_restriction_kernel (b : Bool) (f i : Fin 8) (R : FormalCell.Series K)
    (hR : pull b (slot f i) (embed b f R) = 0) : equation b ∣ R := by
  obtain ⟨a, ha⟩ := FormalCorner.exists_transverse_slot (coordinates (K := K) b) f i
  obtain ⟨S, hS, hd⟩ := tangential_remainder b a R
  have hz : pull b (slot f i) (embed b f (R - S)) = 0 := by
    obtain ⟨q, hq⟩ := hd
    rw [hq, map_mul, map_mul, pull_solution, zero_mul]
  rw [map_sub, map_sub, hR, zero_sub, neg_eq_zero] at hz
  obtain ⟨U, hU⟩ := tangential_free b f i a ha S hS
  rw [hU, free_identity] at hz
  have hamb : embed b f S = 0 := by rw [hU, hz, map_zero]
  have hSz : S = 0 := (coordinates (K := K) b).injective f (hamb.trans (map_zero _).symm)
  simpa only [hSz, sub_zero] using hd

/-- Square descent extends each separated normalized derivative modulo its face equation. -/
theorem separated_slot_lift (b : Bool) (L : Fin 8 → FormalCell.Series K)
    (hs : FormalEdgeQuadric.Separated (coordinates (K := K) b) (data b) (charts b) L) (f i : Fin 8) :
    ∃ (F : Fin 3 → FormalCell.Face) (R : Fin 3 → FormalCell.Series K),
      (∀ j, i ∈ (F j).val ∧ FormalCell.OnFace (F j) (R j)) ∧
      equation b ∣ pderiv i (L f) - ∑ j, R j := by
  classical
  let l := (facet f).1
  have hl : incident (slot f i) l = f := FormalCorner.slot_incident (coordinates (K := K) b) f i
  obtain ⟨g, hg, hgs⟩ := hs (slot f i) l
  have hdesc (j : Fin 3) : ∃ (F : FormalCell.Face) (R : FormalCell.Series K),
      i ∈ F.val ∧ FormalCell.OnFace F R ∧ pull b (slot f i) (embed b f R) = g j := by
    obtain ⟨F, hi, hf⟩ := squareChartDescent (K := K) b f i j
    obtain ⟨R, hR, he⟩ := hf (g j) (hgs j)
    exact ⟨F, R, hi, hR, he⟩
  choose F R hi hR he using hdesc
  let c := derivativeScale (coordinates (K := K) b) f i l
  have hc : c ≠ 0 := derivativeScale_ne (coordinates (K := K) b) f i l
  refine ⟨F, fun j ↦ c⁻¹ • R j, fun j ↦ ⟨hi j, formalSupported_smul (hR j) c⁻¹⟩, ?_⟩
  apply face_restriction_kernel b f i
  rw [map_sub, map_sub, map_sum, map_sum]
  simp only [map_smul, he]
  apply sub_eq_zero.mpr
  have hg' : c • pull b (slot f i) (embed b f (pderiv i (L f))) = ∑ j, g j := by
    have hterm : FormalEdgeQuadric.starTerm (coordinates (K := K) b) (data b) (charts b) L
        (slot f i) l = c • pull b (slot f i) (embed b f (pderiv i (L f))) := by
      change bkpFaceSign (K := K) (l, false) • (faceSign (K := K) (l, slot f i l) •
        pull b (slot f i) (pderiv (slot f i) (embed b (incident (slot f i) l)
          (L (incident (slot f i) l))))) = _
      rw [hl]
      have hder : pderiv (slot f i) (embed b f (L f)) =
          slope (K := K) b i • embed b f (pderiv i (L f)) :=
        FormalCorner.slot_derivative (coordinates (K := K) b) f i (L f)
      rw [hder, map_smul, smul_smul, smul_smul]
      rfl
    rw [← hterm]
    exact hg
  have hscaled := congrArg (fun x : FormalCorner.Star K ↦ c⁻¹ • x) hg'
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_sum] using hscaled

/-- The derivative-extension bridge is a theorem for both concrete systems and all densities. -/
theorem separationLift (b : Bool) (L : Fin 8 → FormalCell.Series K) :
    FormalEdgeQuadric.SeparationLift (coordinates (K := K) b) (data b) (charts b) L := by
  classical
  intro hs
  choose F R hR hd using separated_slot_lift b L hs
  refine ⟨fun f i ↦ ∑ j, R f i j, fun f ↦ ⟨?_, hd f⟩⟩
  exact FormalCorner.supported_slot_sum (F f) (R f) (fun i j ↦ (hR f i j).1)
    (fun i j ↦ (hR f i j).2)

omit [CharZero K] in
/-- The recorded slopes are the actual eight partial derivatives of each original polynomial
at the constant torus point one; `slope_ne` therefore proves full face regularity. -/
theorem original_slopes (b : Bool) (i : Fin 8) :
    constantCoeff (pderiv i (FormalEdgeQuadric.polynomial
      (C (parameter b)) (C (offset b)) (fun j ↦ 1 + X j) : FormalCell.Series K)) =
        slope b i := by
  cases b <;> fin_cases i <;>
    norm_num [FormalEdgeQuadric.polynomial, parameter, offset, slope,
      FormalBKPCharts.slope, Derivation.leibniz, smul_eq_mul]

/-- The explicitly chosen common base point is in the sixteen-dimensional torus. -/
theorem point_torus (b : Bool) (n : Fin 16) : (data (K := K) b).point n ≠ 0 := one_ne_zero

end
end FormalEdgeQuadricCharts

open FormalEdgeQuadricCharts FormalCorner MvPowerSeries in
/-- **Concrete formal corner no-go for `E(1,1,0)` and `E(1,-1,1)` at the constant point one.**
Over a characteristic-zero field, `b=false` selects `E(1,1,0)` and `b=true` selects
`E(1,-1,1)`. For either case, the only density hypothesis is the sixteen corner
equations in the displayed concrete charts. Arbitrary formal densities then
have one common square-supported two-cochain decomposition, face constants,
and multiples of squares of their actual normalized equations. Charts, nonzero
slopes, eight-face consistency, locality, and derivative extension are proved here.
No claim for other values of `r` or for analytic convergence is made. -/
theorem formal_edge_quadric_corner_no_go_concrete {K : Type*} [Field K] [CharZero K]
    (b : Bool) (L : Fin 8 → FormalCell.Series K)
    (hcorner : FormalEdgeQuadric.CornerEquations (coordinates (K := K) b) (data b) (charts b) L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, embed b f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (embed b f (equation (K := K) b)) ^ 2 * embed b f (g f) := by
  exact formal_edge_quadric_corner_no_go (coordinates (K := K) b) (data b) (charts b) L
    (cornerLocality b L) hcorner (separationLift b L)

end IntegrableSystems.Variational.VBKP
