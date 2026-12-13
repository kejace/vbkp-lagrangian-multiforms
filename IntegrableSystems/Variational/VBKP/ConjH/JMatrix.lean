module

public import IntegrableSystems.Variational.VBKP.ConjH.JCoefficientRows
public import IntegrableSystems.Variational.VBKP.ConjH.JFactorEncoding
public import IntegrableSystems.Variational.VBKP.ConjH.JTests
public import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# The actual selected integer J matrix

The 403 columns are the committed integer descriptor products. The rows are
55 ordinary cubic coefficients, 311 ordinary quartic coefficients, and the
37 ordinary fifth differential tests. No packed-row weights enter this
definition. All selectors use `SelectedRankBounds` and the saved row order.

The cubic rows on the first 335 columns vanish over the integers: every
factor is centered and these columns contain four factors. Coefficient casts
and the integer test pairing identify the entries over every field.

The final modular identification has exactly two inputs, both identities of
functionals on arbitrary polynomials over `ZMod 31`. One identifies the
coefficient prefix and the other identifies the test tail. This module does
not establish either row-tree identity or assert any rank statement.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JMatrix

open MvPolynomial
open SelectedRankBounds (cubicRow quarticRow testRow quarticColumn cubicColumn)
open IntegrableSystems.Variational.VBKP.MinorTransfer (castMatrix)

noncomputable section

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- The selected integer rows applied to an arbitrary integer polynomial. -/
def rowsZ (p : MvPolynomial (Fin 11) ℤ) : Fin 403 → ℤ :=
  fun i => Fin.addCases (fun i : Fin 366 => p.coeff (JCoefficientRows.coefficientExponent i))
    (fun r : Fin 37 => JTests.testZ r p) i

/-- The actual selected matrix, defined before any coefficient reduction. -/
def matrixZ : Matrix (Fin 403) (Fin 403) ℤ :=
  fun i j => rowsZ (JFactorEncoding.columnPolynomial j.val) i

/-- The coefficient prefix reads exactly the committed multiplicity exponent. -/
@[simp] theorem rowsZ_coefficient (p : MvPolynomial (Fin 11) ℤ) (i : Fin 366) :
    rowsZ p (JCoefficientRows.selectedRow i) =
      p.coeff (JCoefficientRows.coefficientExponent i) := by
  simp [rowsZ, JCoefficientRows.selectedRow]

/-- The last 37 rows are the actual integer differential tests. -/
@[simp] theorem rowsZ_test (p : MvPolynomial (Fin 11) ℤ) (r : Fin 37) :
    rowsZ p (testRow r) = JTests.testZ r p := by
  have he : testRow r = Fin.natAdd 366 r := Fin.ext (by simp)
  rw [he]
  simp [rowsZ]

/-- Cubic integer rows use the same indices as the rank interface. -/
@[simp] theorem rowsZ_cubic (p : MvPolynomial (Fin 11) ℤ) (i : Fin 55) :
    rowsZ p (cubicRow i) = p.coeff (JCoefficientRows.cubicExponent i) := by
  rw [← JCoefficientRows.selectedRow_cubic, rowsZ_coefficient]
  simp

/-- Quartic integer rows use the same indices as the rank interface. -/
@[simp] theorem rowsZ_quartic (p : MvPolynomial (Fin 11) ℤ) (i : Fin 311) :
    rowsZ p (quarticRow i) = p.coeff (JCoefficientRows.quarticExponent i) := by
  rw [← JCoefficientRows.selectedRow_quartic, rowsZ_coefficient]
  simp

/-- Entry formula on the entire coefficient prefix. -/
@[simp] theorem matrixZ_coefficient (i : Fin 366) (j : Fin 403) :
    matrixZ (JCoefficientRows.selectedRow i) j =
      (JFactorEncoding.columnPolynomial j.val).coeff
        (JCoefficientRows.coefficientExponent i) := rowsZ_coefficient _ _

/-- Entry formula on the cubic coefficient block. -/
@[simp] theorem matrixZ_cubic (i : Fin 55) (j : Fin 403) :
    matrixZ (cubicRow i) j =
      (JFactorEncoding.columnPolynomial j.val).coeff (JCoefficientRows.cubicExponent i) :=
  rowsZ_cubic _ _

/-- Entry formula on the quartic coefficient block. -/
@[simp] theorem matrixZ_quartic (i : Fin 311) (j : Fin 403) :
    matrixZ (quarticRow i) j =
      (JFactorEncoding.columnPolynomial j.val).coeff (JCoefficientRows.quarticExponent i) :=
  rowsZ_quartic _ _

/-- Entry formula on the actual fifth-order test block. -/
@[simp] theorem matrixZ_test (r : Fin 37) (j : Fin 403) :
    matrixZ (testRow r) j = JTests.testZ r (JFactorEncoding.columnPolynomial j.val) :=
  rowsZ_test _ _

/-- Centeredness follows from the positive monomial lengths in the saved factors. -/
theorem integerFactor_constantCoeff (k : ℕ) (hk : k < 22) :
    (JFactorEncoding.integerFactor k).constantCoeff = 0 := by
  classical
  unfold JFactorEncoding.integerFactor JFactorEncoding.integerPolynomial
  rw [map_list_sum]
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  have hp := (JFactorEncoding.integerMonomial_bounds k hk m hm).1
  have he : JFactorEncoding.slotExponent m.1 ≠ 0 := by
    intro he
    have hd : m.1.length = 0 := by
      simpa only [JFactorEncoding.slotExponent_degree, map_zero] using
        congrArg Finsupp.degree he
    omega
  rw [← JFactorEncoding.monomial_slotExponent, C_mul_monomial, mul_one,
    constantCoeff_monomial]
  simp [he]

/-- The formal-series interpretation of every integer factor has order at least one. -/
theorem integerFactor_order (k : ℕ) (hk : k < 22) :
    (1 : ℕ∞) ≤ (JFactorEncoding.integerFactor k : MvPowerSeries (Fin 11) ℤ).order := by
  apply MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
  exact integerFactor_constantCoeff k hk

/-- A product of saved centered factors has order at least its number of factors. -/
theorem integerProduct_order (ids : List ℕ) (hi : ∀ k ∈ ids, k < 22) :
    (ids.length : ℕ∞) ≤
      (JFactorEncoding.integerProduct ids : MvPowerSeries (Fin 11) ℤ).order := by
  induction ids with
  | nil => simp [JFactorEncoding.integerProduct]
  | cons k ids ih =>
    have ht := ih (fun k hk => hi k (List.mem_cons_of_mem _ hk))
    have hk := integerFactor_order k (hi k List.mem_cons_self)
    have hprod : JFactorEncoding.integerProduct (k :: ids) =
        JFactorEncoding.integerFactor k * JFactorEncoding.integerProduct ids := by
      simp [JFactorEncoding.integerProduct]
    rw [hprod, MvPolynomial.coe_mul]
    have h := (add_le_add hk ht).trans MvPowerSeries.order_mul_ge
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using h

/-- The selected integer product has order at least its advertised input degree. -/
theorem columnPolynomial_order (j : Fin 403) :
    (JDescriptors.inputDegree j.val : ℕ∞) ≤
      (JFactorEncoding.columnPolynomial j.val : MvPowerSeries (Fin 11) ℤ).order := by
  have hlen : (JDescriptors.column j.val).factorIds.length =
      JDescriptors.inputDegree j.val := by
    simpa only [JDescriptors.descriptors, List.length_map] using
      JDescriptors.descriptor_length j.val j.isLt
  rw [← hlen]
  exact integerProduct_order _ (JFactorEncoding.column_factorIds_lt j.val j.isLt)

/-- Coefficients below the input degree vanish over the integers. -/
theorem columnPolynomial_coeff_eq_zero (j : Fin 403) (e : Fin 11 →₀ ℕ)
    (he : e.degree < JDescriptors.inputDegree j.val) :
    (JFactorEncoding.columnPolynomial j.val).coeff e = 0 := by
  have hlt : (e.degree : ℕ∞) < (JDescriptors.inputDegree j.val : ℕ∞) := by
    exact_mod_cast he
  exact MvPowerSeries.coeff_of_lt_order (hlt.trans_le (columnPolynomial_order j))

/-- The structural integer zero block required by the selected-rank interface. -/
theorem hz (i : Fin 55) (j : Fin 335) :
    matrixZ (cubicRow i) (quarticColumn j) = 0 := by
  rw [matrixZ_cubic]
  apply columnPolynomial_coeff_eq_zero
  simp only [JCoefficientRows.cubicExponent_degree, SelectedRankBounds.quarticColumn_val]
  rw [JDescriptors.inputDegree, ite_eq_left j.isLt]
  decide

section Cast

variable {K : Type*} [Field K]

/-- Cast columns keep their variables and change only the integer coefficients. -/
def columnPolynomial (K : Type*) [Field K] (j : Fin 403) : MvPolynomial (Fin 11) K :=
  MvPolynomial.map (Int.castRingHom K) (JFactorEncoding.columnPolynomial j.val)

/-- The cast matrix coefficient prefix is ordinary coefficient extraction. -/
theorem castMatrix_coefficient (i : Fin 366) (j : Fin 403) :
    castMatrix K matrixZ (JCoefficientRows.selectedRow i) j =
      (columnPolynomial K j).coeff (JCoefficientRows.coefficientExponent i) := by
  simp [castMatrix, columnPolynomial, coeff_map]

/-- Cubic cast entries are the actual 55-row cubic projection. -/
theorem castMatrix_cubic (i : Fin 55) (j : Fin 403) :
    castMatrix K matrixZ (cubicRow i) j =
      JCoefficientRows.cubicRows (columnPolynomial K j) i := by
  simp [castMatrix, columnPolynomial, coeff_map]

/-- Quartic cast entries are the actual 311-row quartic projection. -/
theorem castMatrix_quartic (i : Fin 311) (j : Fin 403) :
    castMatrix K matrixZ (quarticRow i) j =
      JCoefficientRows.quarticRows (columnPolynomial K j) i := by
  simp [castMatrix, columnPolynomial, coeff_map]

/-- Test cast entries are the actual differential tests, in any characteristic. -/
theorem castMatrix_test (r : Fin 37) (j : Fin 403) :
    castMatrix K matrixZ (testRow r) j = JTests.tests K (columnPolynomial K j) r := by
  simpa only [IntegrableSystems.Variational.VBKP.MinorTransfer.castMatrix_apply,
    matrixZ_test, JTests.tests_apply, columnPolynomial] using
    (JTests.cast_testZ (K := K) r (JFactorEncoding.columnPolynomial j.val))

/-- The structural zero block survives coefficient change to every field. -/
theorem castMatrix_hz (i : Fin 55) (j : Fin 335) :
    castMatrix K matrixZ (cubicRow i) (quarticColumn j) = 0 := by
  change (matrixZ (cubicRow i) (quarticColumn j) : K) = 0
  rw [hz, Int.cast_zero]

end Cast

/-- Modular identification needs only the two row identities on arbitrary
polynomials. The descriptor-stream interpretation is already proved. -/
theorem hm
    (hcoeff : ∀ (p : HitPolynomial.Polynomial) (i : Fin 366),
      HitPolynomial.rowFunctional FastPilot.rowTree
        (JCoefficientRows.selectedRow i).val p =
          p.coeff (JCoefficientRows.coefficientExponent i))
    (htest : ∀ (p : HitPolynomial.Polynomial) (r : Fin 37),
      HitPolynomial.rowFunctional FastPilot.rowTree (testRow r).val p =
        JTests.tests (ZMod 31) p r) :
    castMatrix (ZMod 31) matrixZ = DescriptorMatrix.hitMatrix JDescriptors.descriptors := by
  ext i j
  rw [JFactorEncoding.hitMatrix_entry]
  refine Fin.addCases (m := 366) (n := 37) (fun r => ?_) (fun r => ?_) i
  · change castMatrix (ZMod 31) matrixZ (JCoefficientRows.selectedRow r) j = _
    exact (castMatrix_coefficient (K := ZMod 31) r j).trans
      (hcoeff (columnPolynomial (ZMod 31) j) r).symm
  · have he : Fin.natAdd 366 r = testRow r := Fin.ext (by simp)
    rw [he]
    exact (castMatrix_test (K := ZMod 31) r j).trans
      (htest (columnPolynomial (ZMod 31) j) r).symm

end

end IntegrableSystems.Variational.VBKP.ConjH.JMatrix
