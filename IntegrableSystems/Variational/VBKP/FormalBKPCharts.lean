module

public import IntegrableSystems.Variational.VBKP.FormalRigidityUnconditional

/-!
# Formal BKP coordinates at the constant torus point

The local slot order is `∅, 1, 2, 3, 12, 13, 23, 123`, as required by
`tripleCubeFaces`. The diagonal signs normalize all eight first derivatives to one.
All variables below are deviations from the constant solution with value one.
The formal inverses in the Pfaffian completion have constant coefficient one.

Square descent uses finite identities of the actual embedded vertex sets and coefficient
restriction. The final corner theorem assumes only the sixteen corner equations on
the densities. It concerns this single formal point and
makes no analytic convergence assertion.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace FormalBKPCharts

open Finset MvPowerSeries FormalCorner
open scoped MvPowerSeries.WithPiTopology

noncomputable section

variable {K : Type*} [Field K]

/-- Interpret a bitmask as a geometric four-cube vertex. -/
def vertex (n : Fin 16) : CubeVertex := fun d ↦ n.val.testBit d.val

/-- Bitmask labels enumerate every geometric vertex exactly once. -/
theorem vertex_bijective : Function.Bijective vertex := by decide +kernel

/-- Recover the bitmask label directly from its four Boolean coordinates. -/
def vertexIndex (v : CubeVertex) : Fin 16 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
    (if v 2 then 4 else 0) + (if v 3 then 8 else 0), by
      split_ifs <;> omega⟩

/-- The equivalence between bitmask labels and Boolean coordinate vertices.
Its inverse is explicit, so finite geometric checks require no choice computation. -/
def vertexEquiv : Fin 16 ≃ CubeVertex where
  toFun := vertex
  invFun := vertexIndex
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Reflect the cube in the coordinates selected by the centre. -/
def reflect (v w : CubeVertex) : CubeVertex := fun d ↦ Bool.xor (v d) (w d)

/-- Reflection at a fixed centre is an involution. -/
theorem reflect_involutive (v : CubeVertex) : Function.Involutive (reflect v) := by
  intro w
  funext d
  change Bool.xor (v d) (Bool.xor (v d) (w d)) = w d
  cases v d <;> cases w d <;> rfl

/-- The eleven free vertices are the radius-two vertices relative to the centre. -/
def free (v : CubeVertex) : Fin 11 ↪ CubeVertex where
  toFun i := reflect v (vertex (bkpStarVertex i))
  inj' := (reflect_involutive v).injective.comp
    (vertex_bijective.1.comp bkpStarVertex_injective)

/-- The chosen eleven vertices are exactly the radius-two star, at every centre. -/
theorem free_range : ∀ v : CubeVertex, Set.range (free v) = starVertices v := by
  have h : ∀ v w : CubeVertex, (∃ i, free v i = w) ↔
      (univ.filter fun d : Fin 4 ↦ v d ≠ w d).card ≤ 2 := by
    unfold free reflect vertex bkpStarVertex
    decide +kernel
  intro v
  ext w
  exact h v w

/-- Convert the cell-rigidity slot order to binary order. -/
def binarySlot : Fin 8 → Fin 8 := ![0, 1, 2, 4, 3, 5, 6, 7]

/-- Each local slot is embedded into its geometric facet. -/
def slot (f : Fin 8) (i : Fin 8) : CubeVertex :=
  vertex (sm (facet f) (binarySlot i))

/-- Local slots are distinct and cover precisely their facet. -/
theorem slots : ∀ f, Function.Injective (slot f) ∧
    Set.range (slot f) = threeFaceVertices (facet f) := by
  have h : ∀ f, Function.Injective (slot f) ∧ ∀ w : CubeVertex,
      (∃ i, slot f i = w) ↔ w (facet f).1 = (facet f).2 := by
    unfold slot vertex sm facet binarySlot
    decide +kernel
  intro f
  refine ⟨(h f).1, ?_⟩
  ext w
  exact (h f).2 w

/-- The facet slot injection, retained as an embedding for the formal renaming API. -/
def slotEmbedding (f : Fin 8) : Fin 8 ↪ CubeVertex := ⟨slot f, (slots f).1⟩

/-- Forgetting the embedding proof recovers the explicit geometric slot map. -/
theorem slotEmbedding_coe (f : Fin 8) : (slotEmbedding f : Fin 8 → CubeVertex) = slot f := rfl

/-- At the constant point, these are both the original slopes and their inverses. -/
def slope (i : Fin 8) : K := ![1, -1, 1, -1, -1, 1, -1, 1] i

/-- Every normalization slope is nonzero, over every field. -/
theorem slope_ne (i : Fin 8) : slope (K := K) i ≠ 0 := by
  fin_cases i <;> simp [slope]

/-- The diagonal normalization is its own inverse. -/
theorem slope_sq (i : Fin 8) : slope (K := K) i * slope i = 1 := by
  fin_cases i <;> simp [slope]

/-- The four nonzero normalized antipodal Hessian entries. -/
def kappa : Fin 4 → K := ![1, -1, 1, -1]

/-- The BKP polynomial, in the local cell-rigidity slot order. -/
def quadric {R : Type*} [CommRing R] (x : Fin 8 → R) : R :=
  x 0 * x 7 - x 1 * x 6 + x 2 * x 5 - x 3 * x 4

/-- The local equation is exactly the library's lattice BKP equation on the geometric facet.
The permutation from cell slots to binary slots only exchanges two factors of one product. -/
theorem original_face_equation (x : CubeVertex → K) (f : Fin 8) :
    quadric (fun i ↦ x (slot f i)) =
      Q_BKP (fun i ↦ x (vertex (sm (facet f) i))) := by
  simp [quadric, Q_BKP, slot, binarySlot]
  ring

/-- The normalized, centred BKP face polynomial. -/
def equationPoly : TriplePoly K :=
  (∑ i : Fin 8, MvPolynomial.X i) +
    (MvPolynomial.X 0 * MvPolynomial.X 7 - MvPolynomial.X 1 * MvPolynomial.X 6 +
      MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4)

/-- The actual eight-variable formal equation, with no terms above degree two. -/
def equation : FormalCell.Series K := (equationPoly : TriplePoly K)

/-- The complete formal Taylor expansion, with all eight variables and four quadratic terms. -/
theorem equation_series : equation (K := K) =
    (∑ i : Fin 8, X i) + (X 0 * X 7 - X 1 * X 6 + X 2 * X 5 - X 3 * X 4) := by
  change MvPolynomial.coeToMvPowerSeries.ringHom (equationPoly (K := K)) = _
  simp only [equationPoly, map_add, map_sub, map_sum, map_mul]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

/-- Expanding BKP at one with the diagonal normalization gives the stated equation. -/
theorem equation_expansion : equation (K := K) =
    quadric (fun i ↦ 1 + C (slope i) * X i) := by
  rw [equation_series]
  simp [quadric, slope, Fin.sum_univ_succ]
  ring

/-- The quadratic part is exactly the Miwa Hessian, including its factor one half. -/
theorem quadratic_eq [CharZero K] :
    tripleQuadratic (tripleMiwaH (kappa (K := K))) =
      MvPolynomial.X 0 * MvPolynomial.X 7 - MvPolynomial.X 1 * MvPolynomial.X 6 +
        MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4 := by
  simp [tripleQuadratic, tripleMiwaH, tripleAntipode, triplePairIndex, kappa,
    Fin.sum_univ_succ]
  have htwo : (MvPolynomial.C (2⁻¹ : K) : TriplePoly K) * 2 = 1 := by
    calc
      _ = MvPolynomial.C ((2⁻¹ : K) * 2) := by rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  linear_combination
    (MvPolynomial.X 0 * MvPolynomial.X 7 - MvPolynomial.X 1 * MvPolynomial.X 6 +
      MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4) * htwo

/-- The face equation has precisely the prescribed linear and quadratic parts. -/
theorem equation_eq [CharZero K] : equation (K := K) =
    ((tripleLinear (fun _ ↦ (1 : K)) + tripleQuadratic (tripleMiwaH kappa) :
      TriplePoly K) : FormalCell.Series K) := by
  rw [quadratic_eq]
  simp [equation, equationPoly, tripleLinear]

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

/-- The centred face equation has zero constant, unit slopes, and the Miwa quadratic jet. -/
theorem equation_normalized [CharZero K] :
    FormalCell.Normalized (equation (K := K)) (tripleMiwaH kappa) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [equation_series]
  · intro i
    fin_cases i <;>
      simp [equation_series, Fin.sum_univ_succ, Derivation.leibniz, smul_eq_mul]
  · rw [quadratic_eq]
    rw [equation_series]
    simp only [map_add, map_sub, map_sum]
    simp only [X_def, monomial_mul_monomial]
    simp [jet_monomial, map_add, Finsupp.degree_single,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.X]

/-- Concrete normalized Miwa data at the single torus point `τ ≡ 1`. -/
def data [CharZero K] : MiwaData K where
  point _ := 1
  torus _ := one_ne_zero
  equation _ := equation
  kappa _ := kappa
  kappa_ne _ i := by fin_cases i <;> simp [kappa]
  normalized _ := equation_normalized
  quadric _ := equation_eq

section SeriesMaps

variable {σ τ : Type*}

/-- A renaming cannot introduce a variable outside the range of its embedding. -/
theorem rename_support (e : σ ↪ τ) (p : MvPowerSeries σ K) :
    ∀ d, coeff d (rename e p) ≠ 0 → (↑d.support : Set τ) ⊆ Set.range e := by
  intro d hd
  apply (Finsupp.mem_range_embDomain_iff e d).mp
  by_contra h
  apply hd
  apply coeff_rename_eq_zero
  rintro ⟨a, ha⟩
  exact h ⟨a, (Finsupp.embDomain_eq_mapDomain e a).trans ha⟩

end SeriesMaps

/-- Diagonal normalization followed by the facet embedding. -/
def embed (f : Fin 8) : FormalCell.Series K →ₐ[K] Ambient K :=
  (rename (slotEmbedding f)).comp (rescaleAlgHom slope)

/-- The substitution variables of the actual face embedding. -/
def faceVariables (f : Fin 8) (i : Fin 8) : Ambient K := C (slope i) * X (slot f i)

/-- The face embedding is precisely substitution by its normalized variables. -/
theorem embed_eq_subst (f : Fin 8) (R : FormalCell.Series K) :
    embed f R = subst (faceVariables f) R := by
  rw [embed, AlgHom.comp_apply, rescaleAlgHom_apply, rescale_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X slope) (HasSubst.X_comp (slotEmbedding f))]
  congr 1
  funext i
  change subst (X (R := K) ∘ slotEmbedding f)
    (slope (K := K) i • (X i : FormalCell.Series K)) =
      (C (slope i) * X (slot f i) : Ambient K)
  rw [subst_smul (HasSubst.X_comp (slotEmbedding f)),
    subst_X (HasSubst.X_comp (slotEmbedding f)), smul_eq_C_mul]
  rfl

/-- Every local variable embeds with exactly its recorded slope. -/
theorem embed_X (f i : Fin 8) :
    embed (K := K) f (X i) = C (slope i) * X (slot f i) := by
  rw [embed_eq_subst, subst_X (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))]
  rfl

/-- The normalized face embedding is injective on arbitrary formal series. -/
theorem embed_injective (f : Fin 8) : Function.Injective (embed (K := K) f) := by
  intro R S h
  have hr : rescaleAlgHom (slope (K := K)) R = rescaleAlgHom slope S :=
    rename_injective (slotEmbedding f) h
  rw [rescaleAlgHom_apply, rescaleAlgHom_apply] at hr
  have hs := congrArg (rescale slope) hr
  simpa only [rescale_rescale,
    show slope * slope = (1 : Fin 8 → K) from funext slope_sq,
    rescale_one, RingHom.id_apply] using hs

/-- Every embedded density uses only variables of its geometric facet. -/
theorem embed_local (f : Fin 8) (R : FormalCell.Series K) :
    StencilExactnessSeries.Supported (threeFaceVertices (facet f)) (embed f R) := by
  intro d hd
  rw [← (slots f).2]
  exact rename_support (slotEmbedding f) _ d hd

/-- A Pfaffian completion with one specified inverse of its central coordinate.
This is a ring expression, so its identities apply directly to formal series. -/
def completion {R : Type*} [CommRing R] (x : Fin 11 → R) (u : R) : Fin 16 → R :=
  ![x 0, x 1, x 2, x 5, x 3, x 6, x 8,
    (x 1 * x 8 - x 2 * x 6 + x 3 * x 5) * u,
    x 4, x 7, x 9, (x 1 * x 9 - x 2 * x 7 + x 4 * x 5) * u,
    x 10, (x 1 * x 10 - x 3 * x 7 + x 4 * x 6) * u,
    (x 2 * x 10 - x 3 * x 9 + x 4 * x 8) * u,
    (x 5 * x 10 - x 6 * x 9 + x 7 * x 8) * u]

/-- The completion fixes all eleven prescribed coordinates. -/
theorem completion_free {R : Type*} [CommRing R] (x : Fin 11 → R) (u : R)
    (i : Fin 11) : completion x u (bkpStarVertex i) = x i := by
  fin_cases i <;> rfl

/-- The ring-valued Pfaffian completion solves all eight equations whenever `u*x₀=1`.
No field of rational functions or evaluation oracle is used in this identity. -/
theorem completion_solution {R : Type*} [CommRing R] (x : Fin 11 → R) (u : R)
    (hu : x 0 * u = 1) (f : BKPThreeFace) :
    quadric (fun i ↦ completion x u (sm f (binarySlot i))) = 0 := by
  obtain ⟨l, b⟩ := f
  fin_cases l <;> cases b
  · simp [quadric, completion, sm, binarySlot]
    linear_combination (x 2 * x 10 - x 3 * x 9 + x 4 * x 8) * hu
  · simp [quadric, completion, sm, binarySlot]
    ring
  · simp [quadric, completion, sm, binarySlot]
    linear_combination (x 1 * x 10 - x 3 * x 7 + x 4 * x 6) * hu
  · simp [quadric, completion, sm, binarySlot]
    ring
  · simp [quadric, completion, sm, binarySlot]
    linear_combination (x 1 * x 9 - x 2 * x 7 + x 4 * x 5) * hu
  · simp [quadric, completion, sm, binarySlot]
    ring
  · simp [quadric, completion, sm, binarySlot]
    linear_combination (x 1 * x 8 - x 2 * x 6 + x 3 * x 5) * hu
  · simp [quadric, completion, sm, binarySlot]
    ring

/-- The eleven independent formal tau values, centred at one. -/
def initial (i : Fin 11) : FormalCorner.Star K := 1 + X i

/-- The central formal tau is a unit, with its inverse explicitly specified. -/
theorem initial_inverse : initial (K := K) 0 * invOfUnit (initial 0) 1 = 1 := by
  apply mul_invOfUnit
  simp [initial]

/-- The sixteen completed tau series in the chart at vertex zero. -/
def tau (n : Fin 16) : FormalCorner.Star K := completion initial (invOfUnit (initial 0) 1) n

/-- Every completed tau value has constant coefficient one. -/
theorem tau_constant (n : Fin 16) : constantCoeff (tau (K := K) n) = 1 := by
  fin_cases n <;> simp [tau, completion, initial]

/-- The completed values solve every BKP face equation as formal series. -/
theorem tau_solution (f : BKPThreeFace) :
    quadric (fun i ↦ tau (K := K) (sm f (binarySlot i))) = 0 :=
  completion_solution initial _ initial_inverse f

/-- Reflect the Pfaffian chart to an arbitrary centre and subtract its constant tau. -/
def chartVariables (v w : CubeVertex) : FormalCorner.Star K :=
  tau (vertexEquiv.symm (reflect v w)) - 1

/-- Every chart variable is a zero-constant formal series. -/
theorem chartVariables_constant (v w : CubeVertex) :
    constantCoeff (chartVariables (K := K) v w) = 0 := by
  simp [chartVariables, tau_constant]

/-- The formal pullback at every one of the sixteen star centres. -/
def pull (v : CubeVertex) : Ambient K →ₐ[K] FormalCorner.Star K :=
  substAlgHom (hasSubst_of_constantCoeff_zero (chartVariables_constant v))

/-- The chart pullback sends ambient deviations to the explicit rational completion. -/
theorem pull_X (v w : CubeVertex) :
    pull (K := K) v (X w) = chartVariables v w :=
  substAlgHom_X _ w

/-- Pullback fixes each of the eleven free deviations at every centre. -/
theorem chartVariables_free (v : CubeVertex) (i : Fin 11) :
    chartVariables (K := K) v (free v i) = X i := by
  change tau (vertexEquiv.symm (reflect v (reflect v (vertex (bkpStarVertex i))))) - 1 = _
  rw [reflect_involutive v, show vertex (bkpStarVertex i) =
    vertexEquiv (bkpStarVertex i) from rfl, Equiv.symm_apply_apply]
  simp [tau, completion_free, initial]

/-- Pullback fixes arbitrary series in the free star variables, not just polynomials. -/
theorem free_identity (v : CubeVertex) (R : FormalCorner.Star K) : pull v (rename (free v) R) = R := by
  change substAlgHom _ (rename (free v) R) = R
  rw [substAlgHom_apply]
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp (free v))
    (hasSubst_of_constantCoeff_zero (chartVariables_constant v))]
  simp only [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero
    (chartVariables_constant v)), chartVariables_free, subst_self, id_eq]

/-- Bit reflection on finite bitmask labels. The remainder only supplies a bounded label. -/
def flipIndex (n m : Fin 16) : Fin 16 := ⟨(n.val ^^^ m.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- The bitmask and geometric descriptions of reflection agree. -/
theorem flipIndex_vertex : ∀ n m : Fin 16,
    vertexEquiv.symm (reflect (vertex n) (vertex m)) = flipIndex n m := by
  decide +kernel

/-- Reflection changes a face quadric by this single overall sign. -/
def reflectionSign {R : Type*} [CommRing R] (n : Fin 16) (l : Fin 4) : R :=
  if Bool.xor (vertex n (![1, 0, 0, 0] l)) (vertex n (![3, 3, 3, 2] l))
    then -1 else 1

set_option maxHeartbeats 800000 in
/-- Reflection transports the BKP equation to the reflected geometric face.
The statement is a universal polynomial identity over any commutative ring. -/
theorem reflection_quadric {R : Type*} [CommRing R]
    (x : Fin 16 → R) (n : Fin 16) (f : Fin 8) :
    quadric (fun i ↦ x (flipIndex n (sm (facet f) (binarySlot i)))) =
      reflectionSign n (facet f).1 *
        quadric (fun i ↦ x (sm ((facet f).1, Bool.xor (vertex n (facet f).1)
          (facet f).2) (binarySlot i))) := by
  fin_cases n <;> fin_cases f <;>
    norm_num [quadric, flipIndex, facet, vertex, reflectionSign, sm, binarySlot,
      Nat.testBit_eq_decide_div_mod_eq] <;> ring

/-- Reflection transports the formal solution identities as well as scalar identities. -/
theorem reflected_tau_solution (v : CubeVertex) (f : Fin 8) :
    quadric (fun i ↦ tau (K := K) (vertexEquiv.symm (reflect v (slot f i)))) = 0 := by
  obtain ⟨n, rfl⟩ := vertex_bijective.2 v
  simp only [slot, flipIndex_vertex]
  rw [reflection_quadric, tau_solution, mul_zero]

/-- Embedding the normalized equation recovers the original BKP equation in ambient tau. -/
theorem embed_equation (f : Fin 8) : embed (K := K) f equation =
    quadric (fun i ↦ 1 + X (slot f i)) := by
  have h (i : Fin 8) : embed (K := K) f (1 + C (slope i) * X i) =
      (1 + X (slot f i) : Ambient K) := by
    have hC : embed (K := K) f (C (slope i)) = C (slope i) := (embed f).commutes _
    rw [map_add, map_one, map_mul, hC, embed_X,
      ← mul_assoc, ← map_mul, slope_sq, map_one, one_mul]
  rw [equation_expansion]
  simp only [quadric, map_sub, map_add, map_mul, h]

/-- All eight equations vanish under every one of the sixteen concrete pullbacks. -/
theorem pull_solution (v : CubeVertex) (f : Fin 8) :
    pull (K := K) v (embed f equation) = 0 := by
  rw [embed_equation]
  convert reflected_tau_solution (K := K) v f using 1
  simp only [quadric, map_sub, map_add, map_mul, map_one, pull_X, chartVariables]
  ring

section Differentiation

variable {σ τ : Type*} [Fintype σ]

private theorem polynomial_chain
    (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (P : MvPolynomial σ K) (i : τ) :
    pderiv i (φ (P : MvPowerSeries σ K)) =
      ∑ j, φ (pderiv j (P : MvPowerSeries σ K)) * pderiv i (φ (X j)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      have hC : φ (C a) = C a := φ.commutes a
      simp [MvPolynomial.coe_C, hC]
  | add P Q hP hQ =>
      simp only [MvPolynomial.coe_add, map_add, hP, hQ, add_mul, sum_add_distrib]
  | mul_X P k hP =>
      have hx (j : σ) : pderiv j (X k : MvPowerSeries σ K) =
          if j = k then 1 else 0 := by
        split_ifs with h
        · subst j; exact pderiv_X_self
        · exact pderiv_X_of_ne (Ne.symm h)
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul,
        Derivation.leibniz, smul_eq_mul, hP, map_add, hx, add_mul, sum_add_distrib]
      simp only [apply_ite φ, map_one, map_zero, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      ring

/-- Chain rule for zero-constant substitution, allowing different finite variable sets. -/
theorem substitution_chain_rule (a : σ → MvPowerSeries τ K)
    (ha : ∀ j, constantCoeff (a j) = 0) (R : MvPowerSeries σ K) (i : τ) :
    pderiv i (subst a R) = ∑ j, subst a (pderiv j R) * pderiv i (a j) := by
  let : UniformSpace K := ⊥
  have hs := hasSubst_of_constantCoeff_zero ha
  let φ := substAlgHom (R := K) hs
  have hφ : Continuous φ := by
    change Continuous (substAlgHom (R := K) hs)
    rw [coe_substAlgHom]
    exact continuous_subst hs
  have hR : pderiv i (φ R) = ∑ j, φ (pderiv j R) * pderiv i (φ (X j)) := by
    refine WithPiTopology.denseRange_toMvPowerSeries.induction_on
      (p := fun R : MvPowerSeries σ K ↦ pderiv i (φ R) =
        ∑ j, φ (pderiv j R) * pderiv i (φ (X j))) R ?_ ?_
    · apply isClosed_eq ((continuous_formal_pderiv i).comp hφ)
      exact continuous_finsetSum _ fun j _ ↦
        (hφ.comp (continuous_formal_pderiv j)).mul continuous_const
    · intro P
      exact polynomial_chain φ P i
  simpa only [φ, substAlgHom_apply, subst_X hs] using hR

end Differentiation

/-- The face embedding obeys the normalized coordinate differentiation rule for all series. -/
theorem embed_derivative (f : Fin 8) (R : FormalCell.Series K) (v : CubeVertex) :
    pderiv v (embed f R) =
      ∑ i, if slot f i = v then slope (K := K) i • embed f (pderiv i R) else 0 := by
  classical
  simp_rw [embed_eq_subst]
  rw [substitution_chain_rule _ (by simp [faceVariables])]
  apply sum_congr rfl
  intro i _
  by_cases hi : slot f i = v
  · simp [faceVariables, Derivation.leibniz, hi, smul_eq_mul, smul_eq_C_mul, mul_comm]
  · simp [faceVariables, Derivation.leibniz, pderiv_X_of_ne hi, hi]

/-- The concrete face coordinate interface; no density or corner equations enter it. -/
def coordinates : FaceCoordinates K where
  embed := embed
  injective := embed_injective
  slot := slot
  slots := slots
  slope _ := slope
  slope_ne _ := slope_ne
  variable_eq := embed_X
  local_series := embed_local
  derivative := embed_derivative

/-- Diagonal normalization twice is the identity on arbitrary formal series. -/
theorem rescale_twice (R : FormalCell.Series K) : rescale slope (rescale slope R) = R := by
  rw [rescale_rescale, show slope * slope = (1 : Fin 8 → K) from funext slope_sq,
    rescale_one, RingHom.id_apply]

/-- Restrict ambient coefficients to a facet and undo its diagonal normalization. -/
def retract (f : Fin 8) : Ambient K →ₐ[K] FormalCell.Series K :=
  (rescaleAlgHom slope).comp (killCompl (slotEmbedding f))

/-- Retraction recovers every local formal series. -/
theorem retract_embed (f : Fin 8) (R : FormalCell.Series K) : retract f (embed f R) = R := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [killCompl_rename_app, rescale_twice]

/-- Retraction and re-embedding recover an ambient series supported on the facet. -/
theorem embed_retract (f : Fin 8) (R : Ambient K)
    (hR : StencilExactnessSeries.Supported (threeFaceVertices (facet f)) R) :
    embed f (retract f R) = R := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [rescale_twice]
  apply rename_killCompl_of_support (slotEmbedding f) R
  intro d hd
  rw [slotEmbedding_coe, (slots f).2]
  exact hR d hd

section Support

variable {σ τ : Type*}

/-- Rescaling formal variables preserves every coefficient support bound. -/
theorem rescale_supported (s : Finset σ) (a : σ → K) (R : MvPowerSeries σ K)
    (hR : FormalSupported s R) : FormalSupported s (rescale a R) := by
  intro d hd
  apply hR d
  intro hz
  exact hd (by simp [coeff_rescale, hz])

/-- Renaming transports a support bound to the image of its actual variable set. -/
theorem rename_supported [DecidableEq τ]
    (e : σ ↪ τ) (s : Finset σ) (R : MvPowerSeries σ K)
    (hR : FormalSupported s R) : FormalSupported (s.image e) (rename e R) := by
  classical
  intro d hd
  obtain ⟨a, rfl⟩ := (Finsupp.mem_range_embDomain_iff e d).mpr
    (rename_support e R d hd)
  rw [coeff_embDomain_rename] at hd
  intro w hw
  rw [Finsupp.support_embDomain] at hw
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
  exact mem_image.mpr ⟨i, hR a hd hi, rfl⟩

/-- Differentiating a formal series cannot enlarge its coefficient support. -/
theorem derivative_supported (s : Finset σ) (R : MvPowerSeries σ K)
    (hR : FormalSupported s R) (v : σ) : FormalSupported s (pderiv v R) := by
  intro d hd w hw
  have hc : coeff (d + Finsupp.single v 1) R ≠ 0 := by
    intro hz
    exact hd (by simp [coeff_pderiv, hz])
  apply hR _ hc
  exact Finsupp.support_mono (le_self_add : d ≤ d + Finsupp.single v 1) hw

/-- A finite sum preserves a common coefficient support bound. -/
theorem sum_supported {ι : Type*} [Fintype ι] (s : Finset σ)
    (R : ι → MvPowerSeries σ K) (hR : ∀ i, FormalSupported s (R i)) :
    FormalSupported s (∑ i, R i) := by
  intro d hd w hw
  by_contra hnot
  apply hd
  rw [map_sum]
  apply sum_eq_zero
  intro i _
  by_contra hi
  exact hnot (hR i d hi hw)

/-- Substitution by series in a fixed stencil produces a series in that stencil. -/
theorem substitution_supported [Fintype σ] [CharZero K]
    (s : Finset τ) (a : σ → MvPowerSeries τ K)
    (ha : ∀ i, constantCoeff (a i) = 0) (hs : ∀ i, FormalSupported s (a i))
    (R : MvPowerSeries σ K) : FormalSupported s (subst a R) := by
  apply (formalSupported_iff_pderiv s _).mpr
  intro w hw
  rw [substitution_chain_rule a ha]
  apply sum_eq_zero
  intro i _
  rw [formalSupported_pderiv_eq_zero (hs i) hw, mul_zero]

end Support

/-- Embedding a square series preserves its precise geometric square support. -/
theorem embed_square_supported (f : Fin 8) (F : FormalCell.Face)
    (R : FormalCell.Series K) (hR : FormalCell.OnFace F R) :
    FormalSupported (F.val.image (slot f)) (embed f R) := by
  have h := rename_supported (slotEmbedding f) _ _ (rescale_supported F.val slope R hR)
  have he : F.val.image (slotEmbedding f) = F.val.image (slot f) :=
    congrArg (fun e : Fin 8 → CubeVertex ↦ F.val.image e) (slotEmbedding_coe f)
  rw [he] at h
  simpa only [embed, AlgHom.comp_apply, rescaleAlgHom_apply] using h

/-- Every vertex of a square is at distance at most two from every other vertex of it. -/
theorem square_in_star : ∀ f : Fin 8, ∀ F : FormalCell.Face, ∀ v w : CubeVertex,
    v ∈ F.val.image (slot f) → w ∈ F.val.image (slot f) → w ∈ starVertices v := by
  unfold starVertices slot vertex sm facet binarySlot
  decide +kernel

/-- Derivatives of square potentials use only the free variables of a vertex-centred star. -/
theorem potential_local (v : CubeVertex) (f : Fin 8) (M : FormalCell.Series K)
    (hM : FormalCell.Potential M) :
    ∃ R : FormalCorner.Star K, pderiv v (embed f M) = rename (free v) R := by
  classical
  obtain ⟨m, rfl, hm⟩ := hM
  let s : Finset CubeVertex := univ.filter (fun w ↦ w ∈ starVertices v)
  have hterm (F : FormalCell.Face) : FormalSupported s (pderiv v (embed f (m F))) := by
    have hF := embed_square_supported f F (m F) (hm F)
    by_cases hv : v ∈ F.val.image (slot f)
    · intro d hd w hw
      exact mem_filter.mpr ⟨mem_univ _, square_in_star f F v w hv
        (derivative_supported _ _ hF v d hd hw)⟩
    · rw [formalSupported_pderiv_eq_zero hF hv]
      intro d hd
      exact False.elim (hd (map_zero _))
  have hall : FormalSupported s (pderiv v (embed f (∑ F, m F))) := by
    simpa only [map_sum] using sum_supported s _ hterm
  refine ⟨killCompl (free v) (pderiv v (embed f (∑ F, m F))), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [free_range]
  exact (mem_filter.mp (hall d hd hw)).2

/-- The sixteen fully specified BKP solution charts at the constant torus point. -/
def charts [CharZero K] : StarCharts (data (K := K)) coordinates where
  free := free
  free_range := free_range
  pull := pull
  free_identity := free_identity
  solution := pull_solution
  potential_local := potential_local

/-- The abstract separation square is precisely an embedded local square through its slot. -/
theorem square_geometry : ∀ f i (j : Fin 3), ∃ F : FormalCell.Face,
    i ∈ F.val ∧ F.val.image (slot f) =
      (formalBKPLowerFace (facet f).1 j).image (free (slot f i)) := by
  unfold formalBKPLowerFace slot free reflect vertex sm facet binarySlot
  decide +kernel

/-- Retraction of a series supported on an embedded square is supported on that local square. -/
theorem retract_square_supported (f : Fin 8) (F : FormalCell.Face) (R : Ambient K)
    (hR : FormalSupported (F.val.image (slot f)) R) :
    FormalCell.OnFace F (retract f R) := by
  intro d hd i hi
  change coeff d (rescaleAlgHom slope
    (killCompl (slotEmbedding f) R)) ≠ 0 at hd
  rw [rescaleAlgHom_apply, coeff_rescale, coeff_killCompl] at hd
  have hc := (mul_ne_zero_iff.mp hd).2
  have hmem : slot f i ∈ F.val.image (slot f) := by
    apply hR _ hc
    rw [Finsupp.support_embDomain]
    exact mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨k, hk, he⟩ := mem_image.mp hmem
  exact (slots f).1 he ▸ hk

/-- Concrete square descent for arbitrary formal series. Only finite square geometry,
coefficient restriction, and the proved free-chart identity are used. -/
theorem squareChartDescent [CharZero K] :
    SquareChartDescent (data (K := K)) coordinates charts := by
  constructor
  intro f i j
  obtain ⟨F, hi, hF⟩ := square_geometry f i j
  refine ⟨F, hi, ?_⟩
  intro g hg
  have hs : FormalSupported (F.val.image (slot f)) (rename (free (slot f i)) g) := by
    rw [hF]
    exact rename_supported _ _ g hg
  have hf : StencilExactnessSeries.Supported (threeFaceVertices (facet f))
      (rename (free (slot f i)) g) := by
    intro d hd w hw
    obtain ⟨k, _, rfl⟩ := mem_image.mp (hs d hd hw)
    rw [← (slots f).2]
    exact ⟨k, rfl⟩
  refine ⟨retract f (rename (free (slot f i)) g), retract_square_supported f F _ hs, ?_⟩
  exact (congrArg (pull (slot f i)) (embed_retract f _ hf)).trans
    (free_identity (slot f i) g)

/-- The inverse of the central tau has zero derivative in every other free variable. -/
theorem initial_inverse_derivative (w : Fin 11) (hw : w ≠ 0) :
    pderiv w (invOfUnit (initial (K := K) 0) 1) = 0 := by
  have h := congrArg (pderiv w) (initial_inverse (K := K))
  have hn : initial (K := K) 0 ≠ 0 := by
    intro hz
    have := congrArg constantCoeff hz
    simp [initial] at this
  have hp : pderiv w (initial (K := K) 0) = 0 := by
    simp [initial, pderiv_X_of_ne (Ne.symm hw)]
  simp only [Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero,
    Derivation.map_one_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hn

/-- The central variable belongs to the seven-variable stencil of each incident face. -/
theorem centre_mem_stencil : ∀ l : Fin 4, (0 : Fin 11) ∈ bkpLowerStencil l := by decide

set_option maxHeartbeats 800000 in
/-- Every completed tau on a lower face uses only that face's seven independent variables. -/
theorem tau_lower_supported [CharZero K] (l : Fin 4) (i : Fin 8) :
    FormalSupported (bkpLowerStencil l) (tau (K := K) (sm (l, false) (binarySlot i))) := by
  apply (formalSupported_iff_pderiv _ _).mpr
  intro w hw
  have hw0 : w ≠ 0 := by
    intro h
    subst w
    exact hw (centre_mem_stencil l)
  have hinv := initial_inverse_derivative (K := K) w hw0
  fin_cases l <;> fin_cases i <;> fin_cases w <;>
    simp_all [tau, completion, sm, binarySlot, initial, Derivation.leibniz,
      smul_eq_mul, bkpLowerStencil, bkpLowerSlot, Fin.forall_fin_succ]

/-- Reflection sends an incident face to the lower face with the same fixed direction. -/
def incidentLabel (v : CubeVertex) (l : Fin 4) : Fin 8 :=
  ⟨2 * l.val + if v l then 1 else 0, by split_ifs <;> omega⟩

/-- The abstract inverse facet enumeration agrees with its explicit binary label. -/
theorem incident_label (v : CubeVertex) (l : Fin 4) : incident v l = incidentLabel v l := by
  apply faceEquiv.injective
  change faceEquiv (faceEquiv.symm (l, v l)) = facet (incidentLabel v l)
  rw [Equiv.apply_symm_apply]
  cases h : v l <;> fin_cases l <;> simp_all [facet, incidentLabel]

/-- Reflection sends an incident face to the lower face with the same fixed direction. -/
theorem incident_reflection : ∀ v : CubeVertex, ∀ l : Fin 4, ∀ i : Fin 8,
    ∃ k : Fin 8, vertexEquiv.symm (reflect v (slot (incident v l) i)) =
      sm (l, false) (binarySlot k) := by
  simp only [incident_label]
  decide +kernel

/-- Each normalized face variable in an incident chart has precisely seven-variable locality. -/
theorem incident_variable_supported [CharZero K]
    (v : CubeVertex) (l : Fin 4) (i : Fin 8) :
    FormalSupported (bkpLowerStencil l)
      (C (slope i) * chartVariables (K := K) v (slot (incident v l) i)) := by
  obtain ⟨k, hk⟩ := incident_reflection v l i
  rw [chartVariables, hk, ← smul_eq_C_mul]
  apply formalSupported_smul
  apply (formalSupported_iff_pderiv _ _).mpr
  intro w hw
  rw [map_sub, formalSupported_pderiv_eq_zero (tau_lower_supported l k) hw,
    Derivation.map_one_eq_zero, sub_self]

/-- Pullback after normalized face embedding is substitution by the explicit chart variables. -/
theorem pull_embed_subst (v : CubeVertex) (f : Fin 8) (R : FormalCell.Series K) :
    pull v (embed f R) =
      subst (fun i ↦ C (slope i) * chartVariables v (slot f i)) R := by
  change substAlgHom _ (embed f R) = _
  rw [substAlgHom_apply]
  rw [embed_eq_subst, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))
    (hasSubst_of_constantCoeff_zero (chartVariables_constant v))]
  congr 1
  funext i
  simp [faceVariables, subst_mul (hasSubst_of_constantCoeff_zero
    (chartVariables_constant v)), subst_C,
    subst_X (hasSubst_of_constantCoeff_zero (chartVariables_constant v))]

/-- Arbitrary formal densities satisfy the chart-locality hypothesis. No corner equation is used. -/
theorem cornerLocality [CharZero K] (L : Fin 8 → FormalCell.Series K) :
    CornerLocality data coordinates charts L := by
  intro v l
  change FormalSupported (bkpLowerStencil l)
    (bkpFaceSign (K := K) (l, false) • (faceSign (K := K) (l, v l) •
      pull v (pderiv v (embed (incident v l) (L (incident v l))))))
  apply formalSupported_smul
  apply formalSupported_smul
  rw [embed_derivative, map_sum]
  apply sum_supported
  intro i
  split_ifs
  · rw [map_smul]
    apply formalSupported_smul
    rw [pull_embed_subst]
    exact substitution_supported _ _
      (by intro i; simp [chartVariables_constant]) (incident_variable_supported v l) _
  · simp only [map_zero]
    intro d hd
    exact False.elim (hd (map_zero _))

end
end FormalBKPCharts

open FormalCorner FormalBKPCharts MvPowerSeries in
/-- **Concrete formal BKP corner no-go at `τ ≡ 1`.** Over a characteristic-zero field,
every eight-tuple of arbitrary eight-variable formal densities satisfying the sixteen
corner equations in the explicit reflected Pfaffian charts decomposes as one
square-supported horizontal coboundary, facewise constants, and squares of the actual
normalized BKP equations. The sole density hypothesis is the displayed corner
equations; chart construction, locality, square descent, and the quadratic symbol
base are proved internally. This statement concerns this one constant point and
makes no analytic convergence assertion. -/
theorem formalBKP_corner_no_go_concrete {K : Type*} [Field K] [CharZero K]
    (L : Fin 8 → FormalCell.Series K)
    (hcorner : CornerEquations data coordinates charts L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, embed f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (embed f equation) ^ 2 * embed f (g f) := by
  exact formalBKP_miwa_corner_no_go'' data coordinates charts L (cornerLocality L)
    hcorner squareChartDescent

end IntegrableSystems.Variational.VBKP
