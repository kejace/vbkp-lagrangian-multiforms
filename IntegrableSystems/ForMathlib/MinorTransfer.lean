module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integer matrices: residue witnesses and characteristic-zero rank bounds

A left inverse over `ZMod p` certifies a lower bound over every characteristic-zero
field.  The square-minor route transfers a nonzero integer determinant.  For a
rectangular matrix we lift the residue left inverse entrywise to an integer matrix;
its product with the original matrix is square and has determinant nonzero modulo
`p`.  This avoids choosing a nonzero maximal minor by an external algorithm.

All statements retain the integer matrix and the residue witness as explicit
hypotheses.  In particular, no residue row relation is asserted to lift to a row
relation in characteristic zero.  Row and column selectors are arbitrary functions:
a successful inverse witness itself rules out any harmful repetitions.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.MinorTransfer

open Matrix

variable {m n r k : Type*}

/-- Map an integer matrix to a specified ring using the canonical integer cast. -/
def castMatrix (R : Type*) [AddGroupWithOne R] (M : Matrix m n ℤ) : Matrix m n R :=
  M.map (Int.cast : ℤ → R)

/-- The square submatrix specified by its row and column selectors. -/
def selectedMinor (M : Matrix m n ℤ) (rows : k → m) (cols : k → n) : Matrix k k ℤ :=
  M.submatrix rows cols

/-- Integer representatives of residue entries, chosen in the canonical interval. -/
def liftResidues {p : ℕ} (B : Matrix m n (ZMod p)) : Matrix m n ℤ :=
  fun i j ↦ (B i j).val

@[simp]
theorem castMatrix_apply (R : Type*) [AddGroupWithOne R] (M : Matrix m n ℤ)
    (i : m) (j : n) : castMatrix R M i j = (M i j : R) := rfl

@[simp]
theorem selectedMinor_apply (M : Matrix m n ℤ) (rows : k → m) (cols : k → n)
    (i j : k) : selectedMinor M rows cols i j = M (rows i) (cols j) := rfl

/-- Casting commutes with arbitrary simultaneous row and column selection. -/
theorem castMatrix_submatrix (R : Type*) [AddGroupWithOne R] (M : Matrix m n ℤ)
    (rows : r → m) (cols : k → n) :
    castMatrix R (M.submatrix rows cols) = (castMatrix R M).submatrix rows cols := rfl

/-- Selecting a minor before casting gives the same matrix as selecting after casting. -/
theorem castMatrix_selectedMinor (R : Type*) [AddGroupWithOne R] (M : Matrix m n ℤ)
    (rows : k → m) (cols : k → n) :
    castMatrix R (selectedMinor M rows cols) = (castMatrix R M).submatrix rows cols := rfl

/-- Nested selections compose; neither selector needs to be injective in this identity. -/
theorem selectedMinor_submatrix (M : Matrix m n ℤ) (rows : r → m) (cols : k → n)
    {s : Type*} (rows' : s → r) (cols' : s → k) :
    selectedMinor (M.submatrix rows cols) rows' cols' =
      selectedMinor M (rows ∘ rows') (cols ∘ cols') := rfl

/-- Casting also commutes with transposition. -/
theorem castMatrix_transpose (R : Type*) [AddGroupWithOne R] (M : Matrix m n ℤ) :
    castMatrix R M.transpose = (castMatrix R M).transpose := rfl

/-- A selected minor of the transpose is the transpose of the minor with selectors swapped. -/
theorem selectedMinor_transpose (M : Matrix m n ℤ) (rows : k → n) (cols : k → m) :
    selectedMinor M.transpose rows cols = (selectedMinor M cols rows).transpose := rfl

/-- Canonical integer representatives reduce back to the original residue matrix. -/
@[simp]
theorem castMatrix_liftResidues {p : ℕ} [NeZero p] (B : Matrix m n (ZMod p)) :
    castMatrix (ZMod p) (liftResidues B) = B := by
  ext i j
  simp [castMatrix, liftResidues]

/-- Integer matrix multiplication is preserved by casting to any ring. -/
theorem castMatrix_mul (R : Type*) [NonAssocRing R] [Fintype n]
    (A : Matrix m n ℤ) (B : Matrix n k ℤ) :
    castMatrix R (A * B) = castMatrix R A * castMatrix R B := by
  exact Matrix.map_mul (f := Int.castRingHom R)

/-- Determinants of square integer matrices commute with canonical casts. -/
theorem det_castMatrix (R : Type*) [CommRing R] [Fintype k] [DecidableEq k]
    (M : Matrix k k ℤ) : (castMatrix R M).det = (M.det : R) :=
  ((Int.castRingHom R).map_det M).symm

/-- A nonzero residue determinant implies that the original integer determinant is nonzero. -/
theorem det_ne_zero_of_residue [Fintype k] [DecidableEq k] {p : ℕ}
    (M : Matrix k k ℤ) (h : (castMatrix (ZMod p) M).det ≠ 0) : M.det ≠ 0 := by
  intro hz
  apply h
  rw [det_castMatrix, hz, Int.cast_zero]

/-- A nonzero residue determinant stays nonzero over every characteristic-zero domain.
The conclusion concerns the determinant, without transferring any residue relation. -/
theorem det_cast_ne_zero_of_residue (K : Type*) [CommRing K] [IsDomain K] [CharZero K]
    [Fintype k] [DecidableEq k] {p : ℕ} (M : Matrix k k ℤ)
    (h : (castMatrix (ZMod p) M).det ≠ 0) : (castMatrix K M).det ≠ 0 := by
  rw [det_castMatrix]
  exact Int.cast_ne_zero.mpr (det_ne_zero_of_residue M h)

/-- For a square residue matrix, an explicit left inverse forces a nonzero determinant.
Only primality of `p` and the displayed matrix identity are assumed. -/
theorem det_ne_zero_of_leftInverse [Fintype k] [DecidableEq k] {p : ℕ} [Fact p.Prime]
    (M : Matrix k k (ZMod p)) (B : Matrix k k (ZMod p)) (h : B * M = 1) :
    M.det ≠ 0 := by
  have hd : B.det * M.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  intro hz
  rw [hz, mul_zero] at hd
  exact zero_ne_one hd

/-- A square residue left inverse implies full rank after casting the integer matrix
to any characteristic-zero field. -/
theorem rank_eq_of_square_leftInverse (K : Type*) [Field K] [CharZero K]
    [Fintype k] [DecidableEq k] {p : ℕ} [Fact p.Prime] (M : Matrix k k ℤ)
    (B : Matrix k k (ZMod p)) (h : B * castMatrix (ZMod p) M = 1) :
    (castMatrix K M).rank = Fintype.card k := by
  apply Matrix.rank_of_det_ne_zero
  exact det_cast_ne_zero_of_residue K M (det_ne_zero_of_leftInverse _ B h)

/-- The rank of an integer matrix over a characteristic-zero field is at least the
size of a selected square minor with nonzero residue determinant. -/
theorem rank_ge_of_selected_det (K : Type*) [Field K] [CharZero K]
    [Fintype n] [Fintype k] [DecidableEq k] {p : ℕ}
    (M : Matrix m n ℤ) (rows : k → m) (cols : k → n)
    (h : (castMatrix (ZMod p) (selectedMinor M rows cols)).det ≠ 0) :
    Fintype.card k ≤ (castMatrix K M).rank := by
  have hd := det_cast_ne_zero_of_residue K (selectedMinor M rows cols) h
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [castMatrix_selectedMinor] at hr
  rw [← hr]
  exact Matrix.rank_submatrix_le _ rows cols

/-- An explicit left inverse on a selected square residue minor certifies a rank
lower bound over every characteristic-zero field, with all selectors explicit. -/
theorem rank_ge_of_selected_leftInverse (K : Type*) [Field K] [CharZero K]
    [Fintype n] [Fintype k] [DecidableEq k] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (rows : k → m) (cols : k → n)
    (B : Matrix k k (ZMod p))
    (h : B * (castMatrix (ZMod p) M).submatrix rows cols = 1) :
    Fintype.card k ≤ (castMatrix K M).rank := by
  apply rank_ge_of_selected_det K M rows cols
  exact det_ne_zero_of_leftInverse _ B h

/-- Lift a rectangular residue left inverse, then multiply before reducing.
The resulting square integer product reduces exactly to the identity. -/
theorem liftResidues_mul_reduces_to_one [Fintype m] [DecidableEq n] {p : ℕ}
    [NeZero p] (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : B * castMatrix (ZMod p) M = 1) :
    castMatrix (ZMod p) (liftResidues B * M) = 1 := by
  rw [castMatrix_mul, castMatrix_liftResidues, h]

/-- A rectangular residue left inverse implies full column rank over any
characteristic-zero field.  The residue witness need not be square or integral. -/
theorem rank_eq_of_leftInverse (K : Type*) [Field K] [CharZero K]
    [Fintype m] [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : B * castMatrix (ZMod p) M = 1) :
    (castMatrix K M).rank = Fintype.card n := by
  have hp := liftResidues_mul_reduces_to_one M B h
  have hd : (castMatrix (ZMod p) (liftResidues B * M)).det ≠ 0 := by
    rw [hp, Matrix.det_one]
    exact one_ne_zero
  have hr := Matrix.rank_of_det_ne_zero (det_cast_ne_zero_of_residue K _ hd)
  rw [castMatrix_mul] at hr
  exact le_antisymm (Matrix.rank_le_card_width _) (hr ▸ Matrix.rank_mul_le_right _ _)

/-- A rectangular residue left inverse certifies the corresponding column-count
lower bound over a characteristic-zero field. -/
theorem rank_ge_of_leftInverse (K : Type*) [Field K] [CharZero K]
    [Fintype m] [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : B * castMatrix (ZMod p) M = 1) :
    Fintype.card n ≤ (castMatrix K M).rank :=
  (rank_eq_of_leftInverse K M B h).ge

/-- A residue left inverse on any selected rectangular submatrix bounds the rank
of the original integer matrix by the number of its selected columns. -/
theorem rank_ge_of_submatrix_leftInverse (K : Type*) [Field K] [CharZero K]
    [Fintype n] [Fintype r] [Fintype k] [DecidableEq k] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (rows : r → m) (cols : k → n)
    (B : Matrix k r (ZMod p))
    (h : B * (castMatrix (ZMod p) M).submatrix rows cols = 1) :
    Fintype.card k ≤ (castMatrix K M).rank := by
  have hr := rank_ge_of_leftInverse K (M.submatrix rows cols) B h
  rw [castMatrix_submatrix] at hr
  exact hr.trans (Matrix.rank_submatrix_le _ rows cols)

/-- A rectangular residue right inverse gives full row rank over a
characteristic-zero field, by applying left-inverse transfer to the transpose. -/
theorem rank_eq_of_rightInverse (K : Type*) [Field K] [CharZero K]
    [Fintype m] [Fintype n] [DecidableEq m] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : castMatrix (ZMod p) M * B = 1) :
    (castMatrix K M).rank = Fintype.card m := by
  have ht : B.transpose * castMatrix (ZMod p) M.transpose = 1 := by
    rw [castMatrix_transpose, ← Matrix.transpose_mul, h, Matrix.transpose_one]
  have hr := rank_eq_of_leftInverse K M.transpose B.transpose ht
  simpa only [castMatrix_transpose, Matrix.rank_transpose] using hr

/-- Selected square-minor transfer specialized to rational matrices. -/
theorem rational_rank_ge_of_selected_leftInverse [Fintype n] [Fintype k] [DecidableEq k]
    {p : ℕ} [Fact p.Prime] (M : Matrix m n ℤ) (rows : k → m) (cols : k → n)
    (B : Matrix k k (ZMod p))
    (h : B * (castMatrix (ZMod p) M).submatrix rows cols = 1) :
    Fintype.card k ≤ (castMatrix ℚ M).rank :=
  rank_ge_of_selected_leftInverse ℚ M rows cols B h

/-- Rectangular full-column transfer specialized to rational matrices. -/
theorem rational_rank_eq_of_leftInverse [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : B * castMatrix (ZMod p) M = 1) :
    (castMatrix ℚ M).rank = Fintype.card n :=
  rank_eq_of_leftInverse ℚ M B h

/-- A rectangular residue left inverse also certifies injectivity of the
characteristic-zero matrix acting on column vectors. -/
theorem mulVec_injective_of_leftInverse (K : Type*) [Field K] [CharZero K]
    [Fintype m] [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : B * castMatrix (ZMod p) M = 1) :
    Function.Injective (castMatrix K M).mulVec := by
  have hp := liftResidues_mul_reduces_to_one M B h
  have hd : (castMatrix (ZMod p) (liftResidues B * M)).det ≠ 0 := by
    rw [hp, Matrix.det_one]
    exact one_ne_zero
  have hi := Matrix.mulVec_injective_of_det_ne_zero
    (det_cast_ne_zero_of_residue K _ hd)
  intro x y hxy
  apply hi
  rw [castMatrix_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- Under an explicit residue left inverse, the cast matrix has linearly
independent columns over every characteristic-zero field. -/
theorem linearIndependent_columns_of_leftInverse (K : Type*) [Field K] [CharZero K]
    [Fintype m] [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : B * castMatrix (ZMod p) M = 1) :
    LinearIndependent K (castMatrix K M).col :=
  Matrix.mulVec_injective_iff.mp (mulVec_injective_of_leftInverse K M B h)

/-- A residue left inverse forces every characteristic-zero null vector to vanish. -/
theorem eq_zero_of_mulVec_eq_zero (K : Type*) [Field K] [CharZero K]
    [Fintype m] [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : B * castMatrix (ZMod p) M = 1) (v : n → K)
    (hv : (castMatrix K M).mulVec v = 0) : v = 0 := by
  apply mulVec_injective_of_leftInverse K M B h
  simpa using hv

/-- Finite-index form: a witnessed `a × b` selected submatrix gives the explicit
numeric bound `b`, independently of whether `a = b`. -/
theorem rank_ge_of_fin_submatrix_leftInverse (K : Type*) [Field K] [CharZero K]
    {a b u v p : ℕ} [Fact p.Prime] (M : Matrix (Fin u) (Fin v) ℤ)
    (rows : Fin a → Fin u) (cols : Fin b → Fin v)
    (B : Matrix (Fin b) (Fin a) (ZMod p))
    (h : B * (castMatrix (ZMod p) M).submatrix rows cols = 1) :
    b ≤ (castMatrix K M).rank := by
  simpa only [Fintype.card_fin] using rank_ge_of_submatrix_leftInverse K M rows cols B h

/-- A witness using selected rows proves full rank of the selected columns, even
when the original matrix has more rows than the residue calculation uses. -/
theorem rank_selected_columns_eq (K : Type*) [Field K] [CharZero K]
    [Fintype r] [Fintype k] [DecidableEq k] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (rows : r → m) (cols : k → n)
    (B : Matrix k r (ZMod p))
    (h : B * (castMatrix (ZMod p) M).submatrix rows cols = 1) :
    ((castMatrix K M).submatrix id cols).rank = Fintype.card k := by
  apply le_antisymm (Matrix.rank_le_card_width _)
  exact rank_ge_of_submatrix_leftInverse K (M.submatrix id cols) rows id B h

/-- A right inverse on selected rows and columns gives a rank lower bound by the
number of selected rows.  This is the row analogue of rectangular transfer. -/
theorem rank_ge_of_submatrix_rightInverse (K : Type*) [Field K] [CharZero K]
    [Fintype m] [Fintype n] [Fintype r] [Fintype k] [DecidableEq r]
    {p : ℕ} [Fact p.Prime] (M : Matrix m n ℤ) (rows : r → m) (cols : k → n)
    (B : Matrix k r (ZMod p))
    (h : (castMatrix (ZMod p) M).submatrix rows cols * B = 1) :
    Fintype.card r ≤ (castMatrix K M).rank := by
  have hr := rank_eq_of_rightInverse K (M.submatrix rows cols) B h
  rw [castMatrix_submatrix] at hr
  rw [← hr]
  exact Matrix.rank_submatrix_le _ rows cols

/-- Under an explicit residue right inverse, all rows of the cast matrix are
linearly independent over every characteristic-zero field. -/
theorem linearIndependent_rows_of_rightInverse (K : Type*) [Field K] [CharZero K]
    [Fintype m] [Fintype n] [DecidableEq m] {p : ℕ} [Fact p.Prime]
    (M : Matrix m n ℤ) (B : Matrix n m (ZMod p))
    (h : castMatrix (ZMod p) M * B = 1) :
    LinearIndependent K (castMatrix K M).row := by
  have ht : B.transpose * castMatrix (ZMod p) M.transpose = 1 := by
    rw [castMatrix_transpose, ← Matrix.transpose_mul, h, Matrix.transpose_one]
  exact linearIndependent_columns_of_leftInverse K M.transpose B.transpose ht

end IntegrableSystems.Variational.VBKP.MinorTransfer
