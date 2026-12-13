module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Tactic

/-!
# Constraint-square Hessians and transverse polynomial division

The rank statements concern a single fixed matrix over a field. The weights may
be chosen separately at each point; no uniform choice over a solution variety is
asserted. The open locus is certified by a determinant polynomial with a specified
nonzero evaluation, including over finite fields.

The explicit BKP Jacobian at the all-ones solution has rank five over every
field. Its uniformly weighted signed Gram matrix, and hence the corresponding
constraint-square Hessian, has rank at most four.

Hessians mean matrices of evaluated formal second partial derivatives. The Taylor
division results below concern polynomials in tangential and transverse variables;
they do not assert convergence of a formal series or a holomorphic chart theorem.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Matrix MvPolynomial

noncomputable section

section WeightedGram

variable {K : Type*} [Field K] {m n : ℕ}

/-- The weighted symmetric Gram matrix, without the Hessian's scalar factor two. -/
def constraintGram (J : Matrix (Fin m) (Fin n) K) (h : Fin m → K) :
    Matrix (Fin n) (Fin n) K := Jᵀ * diagonal h * J

/-- Entry formula, valid without positivity or a characteristic restriction. -/
theorem constraintGram_apply (J : Matrix (Fin m) (Fin n) K) (h : Fin m → K)
    (i j : Fin n) : constraintGram J h i j = ∑ f, J f i * h f * J f j := by
  unfold constraintGram
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Every weighted Gram matrix has rank at most that of its defining matrix. -/
theorem constraintGram_rank_le (J : Matrix (Fin m) (Fin n) K) (h : Fin m → K) :
    (constraintGram J h).rank ≤ J.rank := Matrix.rank_mul_le_right _ _

/-- Weights selecting the rows indexed by `a`; injectivity makes each selected weight one. -/
def constraintRowWeights {κ : Type*} [Fintype κ] (a : κ → Fin m) : Fin m → K :=
  fun j ↦ ∑ i, if a i = j then 1 else 0

/-- Selecting rows gives the ordinary Gram matrix of precisely those rows. -/
theorem constraintGram_rowWeights {κ : Type*} [Fintype κ]
    (J : Matrix (Fin m) (Fin n) K) (a : κ → Fin m) :
    constraintGram J (constraintRowWeights a) =
      (J.submatrix a id)ᵀ * J.submatrix a id := by
  classical
  ext i j
  simp only [constraintGram_apply, constraintRowWeights, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    mul_ite, ite_mul]

/-- A full-row-rank rectangular matrix has a Gram matrix of the same rank over any field.
The full-row-rank hypothesis is essential over fields with isotropic vectors. -/
theorem constraintGram_fullRowRank {κ : Type*} [Fintype κ]
    (B : Matrix κ (Fin n) K) (hB : B.rank = Fintype.card κ) :
    (Bᵀ * B).rank = Fintype.card κ := by
  have h := Matrix.rank_mul_ge Bᵀ B
  rw [Matrix.rank_transpose, hB] at h
  exact le_antisymm ((Matrix.rank_mul_le_right _ _).trans hB.le) (by omega)

/-- There are weights supported on exactly `rank J` selected rows attaining `rank J`.
This does not require an infinite field or a positive definite scalar product. -/
theorem exists_constraintGram_full_rank (J : Matrix (Fin m) (Fin n) K) :
    ∃ (s : Finset (Fin m)) (h : Fin m → K), s.card = J.rank ∧
      (∀ i, i ∉ s → h i = 0) ∧ (constraintGram J h).rank = J.rank := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K J.row
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let B := J.submatrix a id
  have hB : B.rank = Fintype.card κ := hli.rank_matrix
  have hBJ : B.rank = J.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    exact congrArg (fun S : Submodule K (Fin n → K) ↦ Module.finrank K S) hspan
  refine ⟨Finset.univ.image a, constraintRowWeights a, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, ← hB, hBJ]
  · intro i hi
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right]
    intro h
    exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  · rw [constraintGram_rowWeights]
    exact (constraintGram_fullRowRank B hB).trans (hB.symm.trans hBJ)

/-- An explicit polynomial certificate: the determinant of a compression of the
universal weighted Gram matrix by `C`. Here `κ` is the selected row index type. -/
def constraintGramPolynomial {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : Matrix (Fin m) (Fin n) K) (C₀ : Matrix (Fin n) κ K) :
    MvPolynomial (Fin m) K :=
  ((C₀.map MvPolynomial.C)ᵀ *
    ((J.map MvPolynomial.C)ᵀ * diagonal MvPolynomial.X * J.map MvPolynomial.C) *
      C₀.map MvPolynomial.C).det

/-- Evaluation of the determinant certificate is the corresponding compressed determinant. -/
theorem eval_constraintGramPolynomial {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : Matrix (Fin m) (Fin n) K) (C₀ : Matrix (Fin n) κ K) (h : Fin m → K) :
    eval h (constraintGramPolynomial J C₀) = (C₀ᵀ * constraintGram J h * C₀).det := by
  rw [constraintGramPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [constraintGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.diagonal_apply]

/-- For every fixed matrix, an explicit determinant polynomial has a nonempty
nonvanishing locus, all of whose weights give maximal possible Gram rank.
The witness evaluation equals one, so the statement remains nonvacuous over finite fields. -/
theorem exists_constraintGram_polynomial (J : Matrix (Fin m) (Fin n) K) :
    ∃ P : MvPolynomial (Fin m) K, P ≠ 0 ∧
      (∃ h₀, eval h₀ P = 1) ∧
      ∀ h, eval h P ≠ 0 → (constraintGram J h).rank = J.rank := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K J.row
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let B := J.submatrix a id
  have hB : B.rank = Fintype.card κ := hli.rank_matrix
  have hBJ : B.rank = J.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    exact congrArg (fun S : Submodule K (Fin n → K) ↦ Module.finrank K S) hspan
  obtain ⟨C₀, hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hB)
  have hcomp : C₀ᵀ * constraintGram J (constraintRowWeights a) * C₀ = 1 := by
    rw [constraintGram_rowWeights]
    change C₀ᵀ * (Bᵀ * B) * C₀ = 1
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_assoc, hC,
      Matrix.transpose_one, Matrix.one_mul]
  have heval : eval (constraintRowWeights a) (constraintGramPolynomial J C₀) = 1 := by
    rw [eval_constraintGramPolynomial, hcomp, Matrix.det_one]
  refine ⟨constraintGramPolynomial J C₀, ?_, ⟨_, heval⟩, ?_⟩
  · intro hz
    simp [hz] at heval
  · intro h hh
    rw [eval_constraintGramPolynomial] at hh
    have hr := Matrix.rank_of_det_ne_zero hh
    have hle : Fintype.card κ ≤ (constraintGram J h).rank := by
      rw [← hr]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact le_antisymm (constraintGram_rank_le J h) (hBJ ▸ hB ▸ hle)

end WeightedGram

section Hessian

variable {R : Type*} [CommRing R] {σ ι : Type*} [Fintype ι]

/-- Formal Jacobian of a finite family of polynomials evaluated at one point. -/
def constraintJacobian (Q : ι → MvPolynomial σ R) (x : σ → R) : Matrix ι σ R :=
  fun f i ↦ eval x (pderiv i (Q f))

/-- Formal Hessian, with entry `(i,j)` equal to `∂ᵢ∂ⱼ p` evaluated at `x`. -/
def constraintHessian (p : MvPolynomial σ R) (x : σ → R) : Matrix σ σ R :=
  fun i j ↦ eval x (pderiv i (pderiv j p))

/-- At a zero of `Q`, the second partial of `Q²` is twice the product of first partials.
This polynomial identity is valid over every commutative ring, including characteristic two. -/
theorem constraintSquare_second_partial (Q : MvPolynomial σ R) (x : σ → R)
    (hQ : eval x Q = 0) (i j : σ) :
    eval x (pderiv i (pderiv j (Q ^ 2))) =
      2 * eval x (pderiv i Q) * eval x (pderiv j Q) := by
  simp only [sq, pderiv_mul, map_add, map_mul, hQ, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- At a common zero of the constraints, the Hessian of the action with constant
weights `ε f * h f` is exactly `2 • (Jᵀ diag(ε*h) J)`. No rank-five assumption is made. -/
theorem constraintSquare_hessian [Fintype σ] [DecidableEq ι]
    (Q : ι → MvPolynomial σ R) (ε h : ι → R) (x : σ → R)
    (hx : ∀ f, eval x (Q f) = 0) :
    constraintHessian (∑ f, C (ε f * h f) * Q f ^ 2) x =
      (2 : R) • ((constraintJacobian Q x)ᵀ * diagonal (fun f ↦ ε f * h f) *
        constraintJacobian Q x) := by
  have hterm (i j : σ) (f : ι) :
      eval x (pderiv i (pderiv j (C (ε f * h f) * Q f ^ 2))) =
        (ε f * h f) * (2 * eval x (pderiv i (Q f)) * eval x (pderiv j (Q f))) := by
    rw [pderiv_C_mul, pderiv_C_mul, map_mul, eval_C,
      constraintSquare_second_partial _ _ (hx f)]
  ext i j
  simp only [constraintHessian, map_sum, hterm, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, constraintJacobian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

end Hessian

/-- At a fixed common zero, nonzero orientation weights and `2 ≠ 0` give a
nonempty polynomial nonvanishing locus on which the constraint-square Hessian
has exactly the Jacobian rank. The polynomial may depend on this fixed point. -/
theorem constraintSquare_generic_hessian {K : Type*} [Field K] {m n : ℕ}
    (Q : Fin m → MvPolynomial (Fin n) K) (ε : Fin m → K) (x : Fin n → K)
    (hx : ∀ f, eval x (Q f) = 0) (hε : ∀ f, ε f ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ P : MvPolynomial (Fin m) K, P ≠ 0 ∧ (∃ h₀, eval h₀ P = 1) ∧
      ∀ h, eval h P ≠ 0 →
        (constraintHessian (∑ f, C (ε f * h f) * Q f ^ 2) x).rank =
          (constraintJacobian Q x).rank := by
  obtain ⟨P, _, ⟨h₀, hh₀⟩, hgood⟩ := exists_constraintGram_polynomial
    (constraintJacobian Q x)
  let Pε := eval₂ C (fun f ↦ C (ε f) * X f) P
  have heval (h : Fin m → K) : eval h Pε = eval (fun f ↦ ε f * h f) P := by
    dsimp only [Pε]
    rw [← eval_assoc]
    have hfun : (eval h) ∘ (fun f ↦ C (ε f) * X f) = (fun f ↦ ε f * h f) := by
      funext f
      simp
    rw [hfun]
  have hw : eval (fun f ↦ (ε f)⁻¹ * h₀ f) Pε = 1 := by
    rw [heval]
    simpa only [← mul_assoc, mul_inv_cancel₀ (hε _), one_mul] using hh₀
  refine ⟨Pε, ?_, ⟨_, hw⟩, ?_⟩
  · intro hz
    simp [hz] at hw
  · intro h hh
    rw [heval] at hh
    rw [constraintSquare_hessian Q ε h x hx,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h2)]
    exact hgood _ hh


section BKPUnitCounterexample

/-- The eight three-face vertex lists in binary slot order. Faces are ordered
by fixed direction, lower then upper; vertices are decimal bitmasks. -/
def bkpSquareFaceVertices : Fin 8 → Fin 8 → Fin 16 := ![
    ![0, 2, 4, 6, 8, 10, 12, 14],
    ![1, 3, 5, 7, 9, 11, 13, 15],
    ![0, 1, 4, 5, 8, 9, 12, 13],
    ![2, 3, 6, 7, 10, 11, 14, 15],
    ![0, 1, 2, 3, 8, 9, 10, 11],
    ![4, 5, 6, 7, 12, 13, 14, 15],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![8, 9, 10, 11, 12, 13, 14, 15]]

/-- The BKP face quadrics `x₀x₇ - x₁x₆ + x₂x₅ - x₃x₄`,
embedded in sixteen variables. -/
def bkpSquareFaceQ {R : Type*} [CommRing R] (f : Fin 8) : MvPolynomial (Fin 16) R :=
  let v := bkpSquareFaceVertices f
  X (v 0) * X (v 7) - X (v 1) * X (v 6) + X (v 2) * X (v 5) - X (v 3) * X (v 4)

/-- The all-ones point satisfies every one of these eight BKP equations. -/
theorem bkpSquareFaceQ_at_one {R : Type*} [CommRing R] (f : Fin 8) :
    eval (fun _ ↦ 1) (bkpSquareFaceQ (R := R) f) = 0 := by
  simp [bkpSquareFaceQ]

/-- Explicit integer Jacobian at the all-ones point, in the declared face/vertex orders. -/
def bkpUnitJacobianZ : Matrix (Fin 8) (Fin 16) ℤ := ![
    ![1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
    ![0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1],
    ![1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0],
    ![0, 0, 1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1],
    ![1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, -1, 1, -1, 1],
    ![1, -1, 1, -1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, -1, 1, -1, 1]]

/-- The cubical boundary signs in the same face order. -/
def bkpSquareSignsZ : Fin 8 → ℤ := ![-1, 1, 1, -1, -1, 1, 1, -1]

/-- The counterexample vector: zero in weights zero through two, one in weight
three, and two at the top vertex. -/
def bkpSquareWitnessZ : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 2]

/-- Kernel-checked integer certificate that every face derivative applied to `w` is one. -/
theorem bkpUnitJacobian_witness : bkpUnitJacobianZ *ᵥ bkpSquareWitnessZ = 1 := by
  decide

/-- Kernel-checked signed face-gradient cancellation at every vertex. -/
theorem bkpUnitJacobian_signs : bkpUnitJacobianZᵀ *ᵥ bkpSquareSignsZ = 0 := by
  decide

/-- Entrywise integer gradient formula, checked on the finite face and vertex types. -/
theorem bkpUnitJacobian_entry : ∀ (f : Fin 8) (v : Fin 16), bkpUnitJacobianZ f v =
    ((if bkpSquareFaceVertices f 0 = v then 1 else 0) +
      (if bkpSquareFaceVertices f 7 = v then 1 else 0)) -
    ((if bkpSquareFaceVertices f 1 = v then 1 else 0) +
      (if bkpSquareFaceVertices f 6 = v then 1 else 0)) +
    ((if bkpSquareFaceVertices f 2 = v then 1 else 0) +
      (if bkpSquareFaceVertices f 5 = v then 1 else 0)) -
    ((if bkpSquareFaceVertices f 3 = v then 1 else 0) +
      (if bkpSquareFaceVertices f 4 = v then 1 else 0)) := by
  intro f v
  fin_cases f <;> fin_cases v <;> decide

/-- The uniform Gram matrix kills a vector that the Jacobian does not kill.
Both equalities used here are exact integer certificates. -/
theorem bkpUniformGram_witness :
    (bkpUnitJacobianZᵀ * diagonal bkpSquareSignsZ * bkpUnitJacobianZ) *ᵥ
      bkpSquareWitnessZ = 0 ∧ bkpUnitJacobianZ *ᵥ bkpSquareWitnessZ ≠ 0 := by
  constructor
  · rw [← Matrix.mulVec_mulVec, bkpUnitJacobian_witness, ← Matrix.mulVec_mulVec]
    have hd : diagonal bkpSquareSignsZ *ᵥ (1 : Fin 8 → ℤ) = bkpSquareSignsZ := by
      ext f
      simp [Matrix.mulVec_diagonal]
    rw [hd, bkpUnitJacobian_signs]
  · rw [bkpUnitJacobian_witness]
    decide

/-- The integer matrix displayed above is the actual formal BKP Jacobian over any field. -/
theorem bkpUnitJacobian_is_jacobian {K : Type*} [Field K] :
    constraintJacobian (bkpSquareFaceQ (R := K)) (fun _ ↦ 1) =
      bkpUnitJacobianZ.map (Int.castRingHom K) := by
  have hterm (a b v : Fin 16) :
      eval (fun _ ↦ (1 : K)) (pderiv v (X a * X b)) =
        (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
    by_cases ha : a = v <;> by_cases hb : b = v <;>
      simp [ha, hb]
  have hcast (p : Prop) [Decidable p] :
      (Int.cast : ℤ → K) (if p then 1 else 0) = (if p then 1 else 0 : K) := by
    split_ifs <;> simp
  ext f v
  change eval (fun _ ↦ (1 : K)) (pderiv v (bkpSquareFaceQ f)) =
    (bkpUnitJacobianZ f v : K)
  rw [bkpUnitJacobian_entry]
  simp only [bkpSquareFaceQ, map_sub, map_add, hterm, Int.cast_sub, Int.cast_add, hcast]

/-- Integer coordinates expressing all eight rows in five selected rows. -/
def bkpUnitRowFactorZ : Matrix (Fin 8) (Fin 5) ℤ := ![
    ![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![-1, 1, 1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![-1, 1, 2, -1, 0],
    ![0, 0, 0, 0, 1],
    ![-1, 1, 2, -2, 1]]

/-- These five rows span the full Jacobian, as an integer identity. -/
theorem bkpUnitJacobian_row_factor : bkpUnitJacobianZ =
    bkpUnitRowFactorZ * bkpUnitJacobianZ.submatrix ![0, 1, 2, 4, 6] id := by
  decide

/-- An integer inverse for the selected five-by-five Jacobian minor. -/
def bkpUnitMinorInverseZ : Matrix (Fin 5) (Fin 5) ℤ := ![
    ![0, 1, 1, -1, 1],
    ![0, 1, 0, 0, 0],
    ![-1, 1, 1, 0, 0],
    ![-1, 1, 2, -1, 0],
    ![-1, 1, 2, -2, 1]]

/-- The selected minor is unimodular; in particular its rank survives every field. -/
theorem bkpUnitJacobian_minor_inverse :
    bkpUnitJacobianZ.submatrix ![0, 1, 2, 4, 6] ![0, 1, 2, 4, 8] *
      bkpUnitMinorInverseZ = 1 := by
  decide

/-- The all-ones Jacobian has rank five over every field. This is a matrix rank
statement and does not assert the existence of an analytic chart. -/
theorem bkpUnitJacobian_rank {K : Type*} [Field K] :
    (bkpUnitJacobianZ.map (Int.castRingHom K)).rank = 5 := by
  let J := bkpUnitJacobianZ.map (Int.castRingHom K)
  have hfactor : J = bkpUnitRowFactorZ.map (Int.castRingHom K) *
      J.submatrix ![0, 1, 2, 4, 6] id := by
    simpa only [Matrix.map_mul, Matrix.submatrix_map, J] using
      congrArg (fun M ↦ M.map (Int.castRingHom K)) bkpUnitJacobian_row_factor
  have hinv : J.submatrix ![0, 1, 2, 4, 6] ![0, 1, 2, 4, 8] *
      bkpUnitMinorInverseZ.map (Int.castRingHom K) = 1 := by
    simpa only [Matrix.map_mul, Matrix.submatrix_map, J,
      Matrix.map_one (Int.castRingHom K) (map_zero _) (map_one _)]
      using congrArg (fun M ↦ M.map (Int.castRingHom K)) bkpUnitJacobian_minor_inverse
  have hminor : (J.submatrix ![0, 1, 2, 4, 6] ![0, 1, 2, 4, 8]).rank = 5 := by
    simpa only [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, hinv⟩)
  change J.rank = 5
  apply le_antisymm
  · rw [hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · rw [← hminor]
    exact Matrix.rank_submatrix_le J _ _

/-- Four rows used to factor the uniformly weighted Gram matrix. -/
def bkpUniformGramRightZ : Matrix (Fin 4) (Fin 16) ℤ := ![
    ![1, 0, 0, -1, 0, 1, -1, 0, -2, 1, -1, 2, 1, -2, 2, -1],
    ![0, 1, 0, -1, 0, 1, 0, -1, -1, 0, -1, 2, 1, -2, 1, 0],
    ![0, 0, 1, -1, 0, 0, 1, -1, -1, 1, -2, 2, 1, -1, 0, 0],
    ![0, 0, 0, 0, 1, -1, 1, -1, -1, 1, -1, 1, 0, 0, 0, 0]]

/-- A finite integer factorization through four columns certifies the rank drop.
The left factor consists of columns `0,1,2,4` of the Gram matrix. -/
theorem bkpUniformGram_factor :
    bkpUnitJacobianZᵀ * diagonal bkpSquareSignsZ * bkpUnitJacobianZ =
      (bkpUnitJacobianZᵀ * diagonal bkpSquareSignsZ * bkpUnitJacobianZ).submatrix
        id ![0, 1, 2, 4] * bkpUniformGramRightZ := by
  decide

/-- Uniform face weights give Gram rank at most four over any field, even though
`J` has rank five. This uses the explicit integer factorization, not numerical rank. -/
theorem bkpUniformGram_rank_le_four {K : Type*} [Field K] :
    (constraintGram (bkpUnitJacobianZ.map (Int.castRingHom K))
      (fun f ↦ (bkpSquareSignsZ f : K))).rank ≤ 4 := by
  have hfactor : constraintGram (bkpUnitJacobianZ.map (Int.castRingHom K))
      (fun f ↦ (bkpSquareSignsZ f : K)) =
        ((bkpUnitJacobianZᵀ * diagonal bkpSquareSignsZ * bkpUnitJacobianZ).submatrix
          id ![0, 1, 2, 4]).map (Int.castRingHom K) *
            bkpUniformGramRightZ.map (Int.castRingHom K) := by
    have hf := congrArg (fun M ↦ M.map (Int.castRingHom K)) bkpUniformGram_factor
    simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map (map_zero _)] at hf
    simpa only [constraintGram, Int.coe_castRingHom] using hf
  rw [hfactor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- The Hessian of the actual uniformly weighted BKP constraint-square action
at the all-ones solution has rank at most four, whereas its constraint Jacobian
has rank five. The conclusion also holds when the Hessian's factor two vanishes. -/
theorem bkpUniform_constraintSquare_hessian_rank {K : Type*} [Field K] :
    (constraintHessian
      (∑ f : Fin 8, C (bkpSquareSignsZ f : K) * (bkpSquareFaceQ f) ^ 2)
      (fun _ ↦ 1)).rank ≤ 4 := by
  have hh := constraintSquare_hessian (bkpSquareFaceQ (R := K))
    (fun f ↦ (bkpSquareSignsZ f : K)) (fun _ ↦ 1) (fun _ ↦ 1)
    bkpSquareFaceQ_at_one
  simp only [mul_one, bkpUnitJacobian_is_jacobian] at hh
  rw [hh]
  by_cases h2 : (2 : K) = 0
  · simp [h2]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h2)]
    exact bkpUniformGram_rank_le_four

end BKPUnitCounterexample

section TaylorDivision

variable {R : Type*} [CommRing R] {τ σ : Type*}

/-- Restriction to zero in the transverse variables `τ`, leaving the tangential
variables `σ` as polynomial variables. The transverse variables occupy `Sum.inl`. -/
def transverseZero : MvPolynomial (τ ⊕ σ) R →+* MvPolynomial σ R :=
  constantCoeff.comp (sumAlgEquiv R τ σ).toRingHom

/-- The restriction sends each transverse coordinate to zero. -/
@[simp] theorem transverseZero_X_inl (j : τ) :
    transverseZero (X (.inl j) : MvPolynomial (τ ⊕ σ) R) = 0 := by
  simp [transverseZero]

/-- The restriction preserves each tangential coordinate. -/
@[simp] theorem transverseZero_X_inr (j : σ) :
    transverseZero (X (.inr j) : MvPolynomial (τ ⊕ σ) R) = X j := by
  simp [transverseZero]

/-- Vanishing of the constant and linear coefficients implies membership in the
square of the variable ideal, over any commutative coefficient ring. -/
theorem polynomial_mem_variableIdeal_sq (f : MvPolynomial τ R)
    (h0 : constantCoeff f = 0) (h1 : ∀ j, constantCoeff (pderiv j f) = 0) :
    f ∈ idealOfVars τ R ^ 2 := by
  classical
  rw [mem_pow_idealOfVars_iff']
  intro d hd
  by_cases hz : d.degree = 0
  · have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hz
    simpa [this, ← constantCoeff_eq] using h0
  · have hd1 : d.degree = 1 := by omega
    have hr : d ∈ Set.range (fun j : τ ↦ Finsupp.single j 1) := by
      rw [Finsupp.range_single_one]
      exact hd1
    obtain ⟨j, rfl⟩ := hr
    simpa [constantCoeff_eq, coeff_pderiv] using h1 j

/-- Polynomial Taylor division in transverse coordinates: if restriction to `t=0`
and every restricted first transverse partial vanish as polynomials in the tangential
variables, then `f` belongs to the square of the transverse-coordinate ideal.
Neither coordinate type needs to be finite, and the coefficient ring may have
arbitrary characteristic. -/
theorem transverse_taylor_division (f : MvPolynomial (τ ⊕ σ) R)
    (h0 : transverseZero f = 0)
    (h1 : ∀ j : τ, transverseZero (pderiv (.inl j) f) = 0) :
    f ∈ (Ideal.span (Set.range fun j : τ ↦
      (X (.inl j) : MvPolynomial (τ ⊕ σ) R))) ^ 2 := by
  let e := sumAlgEquiv R τ σ
  have hf : e f ∈ idealOfVars τ (MvPolynomial σ R) ^ 2 := by
    apply polynomial_mem_variableIdeal_sq
    · exact h0
    · intro j
      simpa only [e, pderiv_sumAlgEquiv] using (show constantCoeff
        (sumAlgEquiv R τ σ (pderiv (.inl j) f)) = 0 from h1 j)
  have hmap : Ideal.map e.symm.toRingHom (idealOfVars τ (MvPolynomial σ R)) =
      Ideal.span (Set.range fun j : τ ↦ (X (.inl j) : MvPolynomial (τ ⊕ σ) R)) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext j
    simp [e, Function.comp_def]
  have hm := Ideal.mem_map_of_mem e.symm.toRingHom hf
  rw [Ideal.map_pow, hmap] at hm
  change e.symm (e f) ∈ _ at hm
  simpa only [AlgEquiv.symm_apply_apply] using hm

/-- The square of the transverse ideal is precisely the ideal generated by all
products `tᵢ tⱼ`, including the diagonal products. -/
theorem transverseIdeal_sq_eq_products :
    (Ideal.span (Set.range fun j : τ ↦ (X (.inl j) : MvPolynomial (τ ⊕ σ) R))) ^ 2 =
      Ideal.span (Set.range fun ij : τ × τ ↦
        (X (.inl ij.1) : MvPolynomial (τ ⊕ σ) R) * X (.inl ij.2)) := by
  classical
  rw [sq, Ideal.span_mul_span]
  congr 1
  ext p
  simp only [Set.mem_mul, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩

/-- Explicit product-generator version of polynomial transverse Taylor division. -/
theorem transverse_taylor_division_products (f : MvPolynomial (τ ⊕ σ) R)
    (h0 : transverseZero f = 0)
    (h1 : ∀ j : τ, transverseZero (pderiv (.inl j) f) = 0) :
    f ∈ Ideal.span (Set.range fun ij : τ × τ ↦
      (X (.inl ij.1) : MvPolynomial (τ ⊕ σ) R) * X (.inl ij.2)) := by
  rw [← transverseIdeal_sq_eq_products]
  exact transverse_taylor_division f h0 h1

/-- In one transverse coordinate, the Taylor-division conclusion is divisibility
by that coordinate squared, with a polynomial quotient. -/
theorem single_transverse_taylor_division (f : MvPolynomial (Unit ⊕ σ) R)
    (h0 : transverseZero f = 0)
    (h1 : transverseZero (pderiv (.inl ()) f) = 0) :
    ∃ g, f = (X (.inl ()) : MvPolynomial (Unit ⊕ σ) R) ^ 2 * g := by
  have hf := transverse_taylor_division f h0 (fun j ↦ by cases j; exact h1)
  have hr : Set.range (fun j : Unit ↦ (X (.inl j) : MvPolynomial (Unit ⊕ σ) R)) =
      {X (.inl ())} := by
    ext p
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      cases j
      rfl
    · rintro rfl
      exact ⟨(), rfl⟩
  rw [hr, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
  obtain ⟨g, hg⟩ := hf
  exact ⟨g, hg⟩

end TaylorDivision

end

end IntegrableSystems.Variational.VBKP
