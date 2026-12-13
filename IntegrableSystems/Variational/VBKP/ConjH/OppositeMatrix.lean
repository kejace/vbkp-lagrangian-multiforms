module

public import IntegrableSystems.ForMathlib.MinorTransfer
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeDimensions
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeProducts
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeNormalEntries

/-!
# The semantic opposite-face minor and its geometric consequence

The selected integer matrix has 288 normal columns followed by sixteen
opposite-product differences. The columns carry no face signs. Rows and
columns use the committed increasing decimal-mask conventions.

An explicit left inverse modulo 31 gives independence of all these ambient
polynomials over any characteristic-zero field. Normal division turns a
boundary relation between the corresponding opposite tuples into a relation
between the two disjoint column blocks. The incidence signs occur only in
that relation and are units, so all coefficients vanish.

The resulting sixteen independent classes modulo the actual cubic boundary
space supply the finite input to the committed opposite-intersection
induction. The modular left inverse remains an explicit arithmetic input;
this module supplies neither inverse data nor a concrete inverse check.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeMatrix

open MvPolynomial
open scoped BigOperators

/-- The actual selected integer columns, with no incidence sign. -/
def columnZ (j : Fin 304) : MvPolynomial (Fin 16) ℤ :=
  if h : j.val < 288 then OppositeNormalEntries.normalColumnZ ⟨j.val, h⟩
  else OppositeProducts.differenceZ (OppositeOrder.pair ⟨j.val - 288, by omega⟩)
    (OppositeOrder.triple ⟨j.val - 288, by omega⟩)

/-- The first block is exactly the committed normal-column family. -/
@[simp] theorem columnZ_normal (j : Fin 288) :
    columnZ (OppositeOrder.normalEmbedding j) = OppositeNormalEntries.normalColumnZ j := by
  simp [columnZ, OppositeOrder.normalEmbedding, j.isLt]

/-- The last block is the lower product minus the negative-upper product. -/
@[simp] theorem columnZ_extra (j : Fin 16) :
    columnZ (OppositeOrder.extraEmbedding j) =
      OppositeProducts.differenceZ (OppositeOrder.pair j) (OppositeOrder.triple j) := by
  simp [columnZ, OppositeOrder.extraEmbedding]

/-- Ordinary coefficients of the selected cubic rows define the O minor. -/
def matrixZ : Matrix (Fin 304) (Fin 304) ℤ :=
  fun i j => (columnZ j).coeff (OppositeOrder.rows i)

/-- Normal-block entries retain the exact coefficient convention. -/
@[simp] theorem matrixZ_normal (i : Fin 304) (j : Fin 288) :
    matrixZ i (OppositeOrder.normalEmbedding j) =
      (OppositeNormalEntries.normalColumnZ j).coeff (OppositeOrder.rows i) := by
  simp [matrixZ]

/-- Extra-block entries retain the unsigned difference convention. -/
@[simp] theorem matrixZ_extra (i : Fin 304) (j : Fin 16) :
    matrixZ i (OppositeOrder.extraEmbedding j) =
      (OppositeProducts.differenceZ (OppositeOrder.pair j)
        (OppositeOrder.triple j)).coeff (OppositeOrder.rows i) := by
  simp [matrixZ]

variable {K : Type*} [Field K]

/-- The selected ambient polynomials after the canonical coefficient cast. -/
def column (j : Fin 304) : MvPolynomial (Fin 16) K :=
  MvPolynomial.map (Int.castRingHom K) (columnZ j)

/-- The normal block casts to the existing geometric normal-column family. -/
@[simp] theorem column_normal (j : Fin 288) :
    column (K := K) (OppositeOrder.normalEmbedding j) =
      OppositeNormalEntries.normalColumn j := by
  simp [column, OppositeNormalEntries.normalColumn]

/-- The extra block casts to the integer difference, without adding a sign. -/
@[simp] theorem column_extra (j : Fin 16) :
    column (K := K) (OppositeOrder.extraEmbedding j) =
      MvPolynomial.map (Int.castRingHom K)
        (OppositeProducts.differenceZ (OppositeOrder.pair j) (OppositeOrder.triple j)) := by
  simp [column]

/-- Extract the selected ordinary cubic coefficients as a linear map. -/
def coefficientMap : MvPolynomial (Fin 16) K →ₗ[K] (Fin 304 → K) :=
  LinearMap.pi fun i => lcoeff K (OppositeOrder.rows i)

/-- Coefficient extraction commutes with the canonical integer cast. -/
theorem coefficientMap_column (j : Fin 304) :
    coefficientMap (column (K := K) j) = (MinorTransfer.castMatrix K matrixZ).col j := by
  ext i
  exact coeff_map (Int.castRingHom K) (columnZ j) (OppositeOrder.rows i)

/-- The selected actual eight-tuples of homogeneous opposite cubics. -/
def selectedTuple (i : Fin 16) : WitnessBoundary.StarTuple K :=
  OppositeProducts.oppositeTuple (OppositeOrder.pair i) (OppositeOrder.triple i)

/-- Each selected tuple lies in the actual cubic opposite space. -/
theorem selectedTuple_mem_O (i : Fin 16) :
    selectedTuple (K := K) i ∈ WitnessIntersection.O 3 :=
  OppositeProducts.oppositeTuple_mem_O _ _

/-- The two embedded column-index sets are disjoint. -/
theorem disjoint_column_blocks :
    Disjoint (Set.range OppositeOrder.normalEmbedding)
      (Set.range OppositeOrder.extraEmbedding) := by
  apply Set.disjoint_left.mpr
  rintro j ⟨i, rfl⟩ ⟨k, hk⟩
  exact OppositeOrder.normalEmbedding_ne_extraEmbedding i k hk.symm

variable [CharZero K]

/-- A modular left inverse gives independence of the actual ambient columns. -/
theorem linearIndependent_column
    (B : Matrix (Fin 304) (Fin 304) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1) :
    LinearIndependent K (column (K := K)) := by
  have hi := MinorTransfer.linearIndependent_columns_of_leftInverse K matrixZ B hB
  have he : coefficientMap ∘ column (K := K) =
      (MinorTransfer.castMatrix K matrixZ).col := funext coefficientMap_column
  rw [← he] at hi
  exact LinearIndependent.of_comp coefficientMap hi

/-- The spans of the normal and extra ambient blocks have zero intersection. -/
theorem disjoint_normal_extra_spans
    (B : Matrix (Fin 304) (Fin 304) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1) :
    Disjoint (OppositeNormalEntries.normalSpan (K := K))
      (Submodule.span K (Set.range fun i : Fin 16 =>
        column (K := K) (OppositeOrder.extraEmbedding i))) := by
  have h := (linearIndependent_column (K := K) B hB).disjoint_span_image
    disjoint_column_blocks
  simpa only [← Set.range_comp, Function.comp_def, column_normal,
    OppositeNormalEntries.normalSpan] using h

/-- An extra-column combination in the normal span has zero coefficients. -/
theorem extra_coefficients_eq_zero
    (B : Matrix (Fin 304) (Fin 304) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1)
    (c : Fin 16 → K)
    (hc : (∑ i, c i • column (OppositeOrder.extraEmbedding i)) ∈
      OppositeNormalEntries.normalSpan (K := K)) :
    ∀ i, c i = 0 := by
  have he : (∑ i, c i • column (OppositeOrder.extraEmbedding i)) ∈
      Submodule.span K (Set.range fun i : Fin 16 =>
        column (K := K) (OppositeOrder.extraEmbedding i)) := by
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hz := Submodule.disjoint_def.mp (disjoint_normal_extra_spans B hB) _ hc he
  have hi := (linearIndependent_column (K := K) B hB).comp
    OppositeOrder.extraEmbedding OppositeOrder.extraEmbedding.injective
  exact Fintype.linearIndependent_iff.mp hi c hz

/-- A relation modulo actual boundaries becomes a signed normal-span relation. -/
theorem boundary_combination_mem_normalSpan (c : Fin 16 → K)
    (hc : (∑ i, c i • selectedTuple (K := K) i) ∈ WitnessBoundary.B 3) :
    (∑ i, (c i * MaskCharts.faceSign (DirectionLink.pairFace (OppositeOrder.pair i) 0)) •
      column (OppositeOrder.extraEmbedding i)) ∈
        OppositeNormalEntries.normalSpan (K := K) := by
  obtain ⟨q, hq, he⟩ := OppositeProducts.combination_cast_eq_normal_multiples
    Finset.univ OppositeOrder.pair OppositeOrder.triple c hc
  simp only [← column_extra] at he
  rw [he]
  exact OppositeNormalEntries.signedSum_normal_multiples_mem_span q hq

/-- Independence of the semantic minor kills every cubic boundary relation. -/
theorem boundary_combination_coefficients_eq_zero
    (B : Matrix (Fin 304) (Fin 304) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1)
    (c : Fin 16 → K)
    (hc : (∑ i, c i • selectedTuple (K := K) i) ∈ WitnessBoundary.B 3) :
    ∀ i, c i = 0 := by
  have hz := extra_coefficients_eq_zero B hB _ (boundary_combination_mem_normalSpan c hc)
  intro i
  have he := congrArg
    (fun a : K => a * MaskCharts.faceSign (DirectionLink.pairFace (OppositeOrder.pair i) 0))
    (hz i)
  simpa only [mul_assoc, MaskCharts.faceSign_sq, mul_one, zero_mul] using he

/-- The sixteen selected opposite classes are independent modulo actual `B 3`. -/
theorem linearIndependent_quotient
    (B : Matrix (Fin 304) (Fin 304) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1) :
    LinearIndependent K (fun i => (WitnessBoundary.B 3).mkQ (selectedTuple (K := K) i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have he : (WitnessBoundary.B 3).mkQ (∑ i, c i • selectedTuple (K := K) i) = 0 := by
    simpa only [map_sum, map_smul] using hc
  exact boundary_combination_coefficients_eq_zero B hB c
    ((Submodule.Quotient.mk_eq_zero _).mp he)

/-- The semantic modular left inverse supplies the actual cubic intersection bound. -/
theorem B_inf_O_three_le_D
    (B : Matrix (Fin 304) (Fin 304) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1) :
    WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤ WitnessIntersection.D 3 :=
  OppositeDimensions.B_inf_O_three_le_D selectedTuple selectedTuple_mem_O
    (linearIndependent_quotient B hB)

/-- Opposite intersection equality in every degree at least three, conditional
only on the explicit modular inverse of the semantic selected integer minor. -/
theorem B_inf_O_eq_D
    (B : Matrix (Fin 304) (Fin 304) (ZMod 31))
    (hB : B * MinorTransfer.castMatrix (ZMod 31) matrixZ = 1)
    {d : ℕ} (hd : 3 ≤ d) :
    WitnessBoundary.B (K := K) d ⊓ WitnessIntersection.O d = WitnessIntersection.D d :=
  WitnessIntersection.B_inf_O_eq_D_of_cubic (B_inf_O_three_le_D B hB) hd

end IntegrableSystems.Variational.VBKP.ConjH.OppositeMatrix
