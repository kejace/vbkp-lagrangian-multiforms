module

public import IntegrableSystems.ForMathlib.MinorTransfer
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic

/-!
# Structural rank bounds for the selected Conjecture H matrix

The selected integer matrix has 403 rows and columns. Its rows, in order,
are 55 cubic coefficients, 311 quartic coefficients, and 37 fifth-order
tests. Its first 335 columns are quartic inputs; the remaining 68 are cubic
inputs. The cubic rows on quartic inputs are zero over the integers.

The numerical interface consists of a left inverse modulo 31 and a modular
row annihilating the 335 quartic columns, with a nonzero test-row tail.
The tail relation is used only over the residue field. In particular it is
never asserted to be a characteristic-zero relation.

This module does not construct the numerical witnesses or identify a literal
matrix with the semantic closure operator. Those are separate certificate
and chart obligations. All row and column selectors below are concrete `Fin`
maps in the order prescribed by the design.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.SelectedRankBounds

open Matrix Module
open IntegrableSystems.Variational.VBKP.MinorTransfer

noncomputable section

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

section Hyperplane

variable {F V W U : Type*} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- An injective test map on a kernel, whose image lies in a proper
hyperplane, bounds that kernel by the dimension of the hyperplane. -/
theorem kernel_bound_of_hyperplane (Q : V →ₗ[F] W) (T : V →ₗ[F] U)
    (hjoint : ∀ x, Q x = 0 → T x = 0 → x = 0)
    (h : U →ₗ[F] F) (hne : h ≠ 0)
    (hrel : ∀ x, Q x = 0 → h (T x) = 0) :
    finrank F Q.ker + 1 ≤ finrank F U := by
  let t : Q.ker →ₗ[F] h.ker :=
    (T.comp Q.ker.subtype).codRestrict h.ker (fun x ↦ hrel x x.property)
  have ht : Function.Injective t := by
    intro x y he
    apply Subtype.ext
    have hT : T (x.val - y.val) = 0 := by
      have he' : T x.val = T y.val := congrArg Subtype.val he
      simpa only [map_sub, sub_eq_zero] using he'
    have hQ : Q (x.val - y.val) = 0 := by
      rw [map_sub, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
        sub_self]
    exact sub_eq_zero.mp (hjoint _ hQ hT)
  have hd := LinearMap.finrank_le_finrank_of_injective ht
  have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  omega

end Hyperplane

section Transfer

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Any injective finite matrix over a field admits a matrix left inverse.
This is used to extract a residue witness from an independent column family. -/
theorem exists_matrix_leftInverse {F : Type*} [Field F] [DecidableEq n]
    (A : Matrix m n F) (hi : Function.Injective A.mulVec) :
    ∃ B : Matrix n m F, B * A = 1 := by
  classical
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have hh := congrArg LinearMap.toMatrix' hg
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id,
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] using hh

/-- Residue rank is a lower bound for characteristic-zero rank. Only
independent columns and determinant transfer are used; no modular relation
is transported to characteristic zero. -/
theorem rank_residue_le (K : Type*) [Field K] [CharZero K]
    {p : ℕ} [Fact p.Prime] (M : Matrix m n ℤ) :
    (castMatrix (ZMod p) M).rank ≤ (castMatrix K M).rank := by
  classical
  obtain ⟨ι, cols, hi, hs, hl⟩ :=
    exists_linearIndependent' (ZMod p) (castMatrix (ZMod p) M).col
  let : Finite ι := Finite.of_injective cols hi
  let : Fintype ι := Fintype.ofFinite ι
  have hli : LinearIndependent (ZMod p)
      ((castMatrix (ZMod p) M).submatrix id cols).col := hl
  obtain ⟨B, hB⟩ := exists_matrix_leftInverse _ (Matrix.mulVec_injective_iff.mpr hli)
  have hb := rank_ge_of_submatrix_leftInverse K M id cols B hB
  have hc : (castMatrix (ZMod p) M).rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hs]
    exact finrank_span_eq_card hl
  simpa only [hc] using hb

end Transfer

/-! ## Concrete selectors

The nested `Fin.natAdd` definitions keep the three row blocks compatible
with `Fin.sum_univ_add`. Their numerical values are 0, 55, and 366 plus
the local index. The column prefix is 0 through 334.
-/

/-- Cubic coefficient rows, indices 0 through 54. -/
def cubicRow (i : Fin 55) : Fin 403 := Fin.castAdd 348 i

/-- Quartic coefficient rows, indices 55 through 365. -/
def quarticRow (i : Fin 311) : Fin 403 := Fin.natAdd 55 (Fin.castAdd 37 i)

/-- Fifth-order test rows, indices 366 through 402. -/
def testRow (i : Fin 37) : Fin 403 := Fin.natAdd 55 (Fin.natAdd 311 i)

/-- The first 335 columns, all of which are quartic inputs. -/
def quarticColumn (i : Fin 335) : Fin 403 := Fin.castAdd 68 i

/-- The remaining 68 columns, all of which are cubic inputs. -/
def cubicColumn (i : Fin 68) : Fin 403 := Fin.natAdd 335 i

/-- The 311 by 335 quartic coefficient block. -/
def quarticBlock {R : Type*} (M : Matrix (Fin 403) (Fin 403) R) :
    Matrix (Fin 311) (Fin 335) R := M.submatrix quarticRow quarticColumn

/-- The 37 by 335 fifth-order test block on quartic inputs. -/
def testBlock {R : Type*} (M : Matrix (Fin 403) (Fin 403) R) :
    Matrix (Fin 37) (Fin 335) R := M.submatrix testRow quarticColumn

/-- All selected quartic columns, including the zero cubic rows. -/
def quarticColumns {R : Type*} (M : Matrix (Fin 403) (Fin 403) R) :
    Matrix (Fin 403) (Fin 335) R := M.submatrix id quarticColumn

@[simp] theorem cubicRow_val (i : Fin 55) : (cubicRow i).val = i.val := rfl

@[simp] theorem quarticRow_val (i : Fin 311) : (quarticRow i).val = 55 + i.val := rfl

@[simp] theorem testRow_val (i : Fin 37) : (testRow i).val = 366 + i.val := by
  simp only [testRow, Fin.val_natAdd]
  omega

@[simp] theorem quarticColumn_val (i : Fin 335) :
    (quarticColumn i).val = i.val := rfl

@[simp] theorem cubicColumn_val (i : Fin 68) :
    (cubicColumn i).val = 335 + i.val := rfl

/-- The selected quartic-column map has no repetitions. -/
theorem quarticColumn_injective : Function.Injective quarticColumn := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 403 ↦ x.val) h)

/-- The selected cubic-column map has no repetitions. -/
theorem cubicColumn_injective : Function.Injective cubicColumn := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [cubicColumn_val] at this
  omega

/-- The residue relation uses precisely the test-row coordinates. -/
def tailFunctional {F : Type*} [Field F] (h : Fin 403 → F) :
    (Fin 37 → F) →ₗ[F] F where
  toFun x := ∑ i, h (testRow i) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_left_comm, Finset.mul_sum]

/-- A nonzero entry in the tail makes its functional nonzero. -/
theorem tailFunctional_ne_zero {F : Type*} [Field F] (h : Fin 403 → F)
    (hne : ∃ i : Fin 37, h (testRow i) ≠ 0) : tailFunctional h ≠ 0 := by
  obtain ⟨i, hi⟩ := hne
  intro hz
  have hh := LinearMap.congr_fun hz (Pi.single i 1)
  apply hi
  simpa [tailFunctional, Pi.single_apply] using hh

/-- Casting the quartic block is exactly selecting it after casting. -/
theorem cast_quarticBlock (R : Type*) [AddGroupWithOne R]
    (M : Matrix (Fin 403) (Fin 403) ℤ) :
    castMatrix R (quarticBlock M) = quarticBlock (castMatrix R M) := rfl

/-- Casting the test block is exactly selecting it after casting. -/
theorem cast_testBlock (R : Type*) [AddGroupWithOne R]
    (M : Matrix (Fin 403) (Fin 403) ℤ) :
    castMatrix R (testBlock M) = testBlock (castMatrix R M) := rfl

/-! ## The modular hyperplane argument -/

/-- A zero cubic block remains zero after applying its quartic columns. -/
theorem quarticColumns_cubic_zero {F : Type*} [Field F]
    (A : Matrix (Fin 403) (Fin 403) F)
    (hz : ∀ i j, A (cubicRow i) (quarticColumn j) = 0)
    (x : Fin 335 → F) (i : Fin 55) :
    (quarticColumns A *ᵥ x) (cubicRow i) = 0 := by
  simp [Matrix.mulVec, dotProduct, quarticColumns, hz]

/-- The quartic and test blocks together detect every selected quartic
input whenever the complete selected columns are independent. -/
theorem quartic_test_joint_injective {F : Type*} [Field F]
    (A : Matrix (Fin 403) (Fin 403) F)
    (hi : Function.Injective (quarticColumns A).mulVec)
    (hz : ∀ i j, A (cubicRow i) (quarticColumn j) = 0)
    (x : Fin 335 → F) (hQ : quarticBlock A *ᵥ x = 0)
    (hT : testBlock A *ᵥ x = 0) : x = 0 := by
  apply hi
  rw [Matrix.mulVec_zero]
  funext i
  refine Fin.addCases (m := 55) (n := 348) ?_ ?_ i
  · intro j
    exact quarticColumns_cubic_zero A hz x j
  · intro j
    refine Fin.addCases (m := 311) (n := 37) ?_ ?_ j
    · intro k
      exact congrFun hQ k
    · intro k
      exact congrFun hT k

/-- On the quartic-block kernel, the full modular row relation is exactly
the relation cut out by its test-row tail. -/
theorem tail_relation_on_kernel {F : Type*} [Field F]
    (A : Matrix (Fin 403) (Fin 403) F)
    (hz : ∀ i j, A (cubicRow i) (quarticColumn j) = 0)
    (h : Fin 403 → F) (hrel : h ᵥ* quarticColumns A = 0)
    (x : Fin 335 → F) (hQ : quarticBlock A *ᵥ x = 0) :
    tailFunctional h (testBlock A *ᵥ x) = 0 := by
  have hd : h ⬝ᵥ (quarticColumns A *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, hrel, zero_dotProduct]
  change (∑ i : Fin 403, h i * (quarticColumns A *ᵥ x) i) = 0 at hd
  rw [Fin.sum_univ_add (a := 55) (b := 348),
    Fin.sum_univ_add (a := 311) (b := 37)] at hd
  have hc : ∀ i : Fin 55,
      (quarticColumns A *ᵥ x) (Fin.castAdd 348 i) = 0 :=
    quarticColumns_cubic_zero A hz x
  have hq : ∀ i : Fin 311,
      (quarticColumns A *ᵥ x) (Fin.natAdd 55 (Fin.castAdd 37 i)) = 0 :=
    fun i ↦ congrFun hQ i
  simp only [hc, hq, mul_zero, Finset.sum_const_zero, zero_add] at hd
  change (∑ i, h (testRow i) * (testBlock A *ᵥ x) i) = 0
  exact hd

/-- The hyperplane dimension estimate for the selected quartic block.
All objects in this statement live in one field; it will be applied to
`ZMod 31`, before any characteristic-zero transfer. -/
theorem quartic_rank_ge_of_relation {F : Type*} [Field F]
    (A : Matrix (Fin 403) (Fin 403) F)
    (hi : Function.Injective (quarticColumns A).mulVec)
    (hz : ∀ i j, A (cubicRow i) (quarticColumn j) = 0)
    (h : Fin 403 → F) (hrel : h ᵥ* quarticColumns A = 0)
    (hne : ∃ i : Fin 37, h (testRow i) ≠ 0) :
    299 ≤ (quarticBlock A).rank := by
  have hk := kernel_bound_of_hyperplane (quarticBlock A).mulVecLin
    (testBlock A).mulVecLin (quartic_test_joint_injective A hi hz)
    (tailFunctional h) (tailFunctional_ne_zero h hne)
    (tail_relation_on_kernel A hz h hrel)
  have hr := (quarticBlock A).mulVecLin.finrank_range_add_finrank_ker
  have hd : finrank F (Fin 335 → F) = 335 := by simp
  have ht : finrank F (Fin 37 → F) = 37 := by simp
  change (quarticBlock A).rank + finrank F (quarticBlock A).mulVecLin.ker = _ at hr
  omega

/-- A square left inverse makes all columns independent, hence also the
selected quartic subfamily. This lemma uses no characteristic assumption. -/
theorem quarticColumns_injective_of_leftInverse {F : Type*} [Field F]
    (A B : Matrix (Fin 403) (Fin 403) F) (hB : B * A = 1) :
    Function.Injective (quarticColumns A).mulVec := by
  have hi : Function.Injective A.mulVec := by
    intro x y he
    have hh := congrArg B.mulVec he
    simpa only [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec] using hh
  apply Matrix.mulVec_injective_iff.mpr
  exact (Matrix.mulVec_injective_iff.mp hi).comp quarticColumn quarticColumn_injective

/-- The first 335 columns have rank 335 in characteristic zero, independently
of the row relation used for the sharper quartic-block estimate. -/
theorem quarticColumns_rank (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (B : Matrix (Fin 403) (Fin 403) (ZMod 31))
    (hB : B * castMatrix (ZMod 31) M = 1) :
    (quarticColumns (castMatrix K M)).rank = 335 := by
  have hi := linearIndependent_columns_of_leftInverse K M B hB
  have hs : LinearIndependent K (quarticColumns (castMatrix K M)).col :=
    hi.comp quarticColumn quarticColumn_injective
  rw [Matrix.rank_eq_finrank_span_cols]
  simpa only [Fintype.card_fin] using finrank_span_eq_card hs

/-- The selected 403-square matrix has full rank over every characteristic-zero
field, by the integer determinant transfer of its modular left inverse. -/
theorem selected_full_rank (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (B : Matrix (Fin 403) (Fin 403) (ZMod 31))
    (hB : B * castMatrix (ZMod 31) M = 1) :
    (castMatrix K M).rank = 403 := by
  simpa only [Fintype.card_fin] using rank_eq_of_leftInverse K M B hB

/-- The 311 by 335 quartic block has rank at least 299 over any
characteristic-zero field. The relation `h` is used over `ZMod 31` only.
The hypotheses are exactly the numerical inverse, the structural zero
block, and the nonzero-tail modular annihilator required by design §4. -/
theorem selected_quartic_rank (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (B : Matrix (Fin 403) (Fin 403) (ZMod 31))
    (hB : B * castMatrix (ZMod 31) M = 1)
    (hz : ∀ i j, M (cubicRow i) (quarticColumn j) = 0)
    (h : Fin 403 → ZMod 31)
    (hrel : h ᵥ* quarticColumns (castMatrix (ZMod 31) M) = 0)
    (hne : ∃ i : Fin 37, h (testRow i) ≠ 0) :
    299 ≤ (quarticBlock (castMatrix K M)).rank := by
  have hz' : ∀ i j, castMatrix (ZMod 31) M (cubicRow i) (quarticColumn j) = 0 := by
    intro i j
    simp only [castMatrix_apply, hz, Int.cast_zero]
  have hr := quartic_rank_ge_of_relation (castMatrix (ZMod 31) M)
    (quarticColumns_injective_of_leftInverse _ B hB) hz' h hrel hne
  have ht := rank_residue_le K (p := 31) (quarticBlock M)
  rw [cast_quarticBlock, cast_quarticBlock] at ht
  exact hr.trans ht

/-- Both characteristic-zero conclusions of the selected J certificate.
No kernel dimension or row identity is transferred from the residue field. -/
theorem selected_rank_bounds (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 403) (Fin 403) ℤ)
    (B : Matrix (Fin 403) (Fin 403) (ZMod 31))
    (hB : B * castMatrix (ZMod 31) M = 1)
    (hz : ∀ i j, M (cubicRow i) (quarticColumn j) = 0)
    (h : Fin 403 → ZMod 31)
    (hrel : h ᵥ* quarticColumns (castMatrix (ZMod 31) M) = 0)
    (hne : ∃ i : Fin 37, h (testRow i) ≠ 0) :
    (castMatrix K M).rank = 403 ∧
      299 ≤ (quarticBlock (castMatrix K M)).rank :=
  ⟨selected_full_rank K M B hB, selected_quartic_rank K M B hB hz h hrel hne⟩

/-! ## Adding complementary pivots

The projection can be a row selection or any linear combination of rows.
It kills one column family, while detecting the other family injectively.
Thus independent pivots lost under the projection can be added to the
independent projected columns. No condition is imposed on the unused block.
-/

section Complementary

variable {F X Y V W U : Type*} [Field F]
  [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]
  [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
  [AddCommGroup U] [Module F U]

/-- Independent columns killed by a projection are independent from columns
whose projections are independent. The unused block can be arbitrary. -/
theorem projected_coprod_injective (f : X →ₗ[F] W) (g : Y →ₗ[F] W)
    (P : W →ₗ[F] U) (hf : Function.Injective f)
    (hg : Function.Injective (P.comp g)) (hz : P.comp f = 0) :
    Function.Injective (f.coprod g) := by
  intro x y he
  have hzero : ∀ z, P (f z) = 0 := fun z ↦ LinearMap.congr_fun hz z
  have hy : x.2 = y.2 := by
    apply hg
    have hp := congrArg P he
    simpa only [LinearMap.coprod_apply, map_add, hzero, zero_add,
      LinearMap.comp_apply] using hp
  apply Prod.ext ?_ hy
  apply hf
  have hh : f x.1 + g y.2 = f y.1 + g y.2 := by
    simpa only [LinearMap.coprod_apply, hy] using he
  exact add_right_cancel hh

/-- Two input families give an additive rank lower bound when one family
provides complementary pivots and the other is detected after projection. -/
theorem finrank_range_ge_of_projected_columns
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F W]
    (A : V →ₗ[F] W) (L : X →ₗ[F] V) (R : Y →ₗ[F] V)
    (P : W →ₗ[F] U) (hL : Function.Injective (A.comp L))
    (hR : Function.Injective (P.comp (A.comp R)))
    (hz : P.comp (A.comp L) = 0) :
    finrank F X + finrank F Y ≤ finrank F A.range := by
  have hi := projected_coprod_injective (A.comp L) (A.comp R) P hL hR hz
  have hs : ((A.comp L).coprod (A.comp R)).range ≤ A.range := by
    rintro w ⟨⟨x, y⟩, rfl⟩
    exact ⟨L x + R y, map_add A _ _⟩
  have hd := Submodule.finrank_mono hs
  simpa only [LinearMap.finrank_range_of_inj hi, Module.finrank_prod] using hd

end Complementary

/-- Matrix form of the complementary-pivot bound. `L` and `R` may select
columns or form arbitrary linear combinations. This applies successively
to the low-degree pivots, lower-face pivots, and selected J columns. -/
theorem rank_ge_of_projected_columns {F m n u : Type*} [Field F]
    [Fintype m] [Fintype n] [Fintype u] {a b : ℕ}
    (A : Matrix m n F) (L : Matrix n (Fin a) F) (R : Matrix n (Fin b) F)
    (P : Matrix u m F) (hL : Function.Injective (A * L).mulVec)
    (hR : Function.Injective (P * (A * R)).mulVec)
    (hz : P * (A * L) = 0) : a + b ≤ A.rank := by
  have hh := finrank_range_ge_of_projected_columns A.mulVecLin L.mulVecLin
    R.mulVecLin P.mulVecLin
    (by simpa only [← Matrix.mulVecLin_mul, Matrix.coe_mulVecLin] using hL)
    (by simpa only [← Matrix.mulVecLin_mul, Matrix.coe_mulVecLin] using hR)
    (by simp only [← Matrix.mulVecLin_mul, hz, Matrix.mulVecLin_zero])
  simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, smul_eq_mul,
    mul_one, Matrix.rank] using hh

end

end IntegrableSystems.Variational.VBKP.ConjH.SelectedRankBounds
