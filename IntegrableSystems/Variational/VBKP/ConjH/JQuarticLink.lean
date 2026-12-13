module

public import IntegrableSystems.Variational.VBKP.ConjH.QuarticPivots
public import IntegrableSystems.Variational.VBKP.ConjH.JProjection

/-!
# Linking selected J columns to the actual quartic ranks

This module combines the committed modular J certificate with 335 actual
homogeneous quartic face inputs. The integer matrix is arbitrary. Its residue
identification and its cubic-row zero block are the hypotheses of
`JFullCheck`; its characteristic-zero quartic entries and test entries are
separate geometric hypotheses.

The quartic coefficient map is the committed `JCoefficientRows.quarticRows`.
It kills the missing-bit quartics, so the 649 lower-face pivots are already
available without any further annihilation assumption. The selected quartic
block has rank at least 299 by the modular hyperplane argument. This gives
rank at least 948 for the actual quartic symbol.

For the projected quartic map, pad each pair of selected quartic and test
rows with 55 zero cubic rows. The entry hypotheses identify these padded
vectors with the first 335 columns of the characteristic-zero matrix. Their
independence follows from the full selected certificate. Removing the padding
then proves independence of the pairs themselves and gives rank at least 984
after adding the lower-face pivots.

No concrete matrix, face input, or test is constructed here. In particular,
the tests need not annihilate the fifth symbol for these lower bounds. That
annihilation and the construction and entry identification of actual selected
inputs remain separate obligations for the formal Conjecture H assembly.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.JQuarticLink

open Module
open IntegrableSystems.Variational.VBKP.MinorTransfer

variable {K : Type*} [Field K]

/-- Pad the quartic and test row pair by the structurally zero cubic prefix.
The resulting order is exactly the saved 55/311/37 selected-row order. -/
def padRows : (Fin 311 → K) × (Fin 37 → K) →ₗ[K] (Fin 403 → K) where
  toFun z := Fin.append (0 : Fin 55 → K) (Fin.append z.1 z.2)
  map_add' x y := by
    apply JProjection.selected_ext <;> intro i <;>
      simp [SelectedRankBounds.cubicRow, SelectedRankBounds.quarticRow,
        SelectedRankBounds.testRow]
  map_smul' a x := by
    apply JProjection.selected_ext <;> intro i <;>
      simp [SelectedRankBounds.cubicRow, SelectedRankBounds.quarticRow,
        SelectedRankBounds.testRow]

/-- Padding introduces precisely the zero cubic rows. -/
@[simp] theorem padRows_cubicRow (z : (Fin 311 → K) × (Fin 37 → K))
    (i : Fin 55) : padRows z (SelectedRankBounds.cubicRow i) = 0 := by
  simp [padRows, SelectedRankBounds.cubicRow]

/-- Padding preserves every selected quartic coordinate. -/
@[simp] theorem padRows_quarticRow (z : (Fin 311 → K) × (Fin 37 → K))
    (i : Fin 311) : padRows z (SelectedRankBounds.quarticRow i) = z.1 i := by
  simp [padRows, SelectedRankBounds.quarticRow]

/-- Padding preserves every test coordinate. -/
@[simp] theorem padRows_testRow (z : (Fin 311 → K) × (Fin 37 → K))
    (i : Fin 37) : padRows z (SelectedRankBounds.testRow i) = z.2 i := by
  simp [padRows, SelectedRankBounds.testRow]

/-- The padded pair retains all information in both original row blocks. -/
theorem padRows_injective : Function.Injective (padRows (K := K)) := by
  intro x y he
  apply Prod.ext
  · funext i
    simpa only [padRows_quarticRow] using congrFun he (SelectedRankBounds.quarticRow i)
  · funext i
    simpa only [padRows_testRow] using congrFun he (SelectedRankBounds.testRow i)

section Entries

variable (M : Matrix (Fin 403) (Fin 403) ℤ)
  (tests : MvPolynomial (Fin 11) K →ₗ[K] (Fin 37 → K))
  (inputs : Fin 335 → BaseDimension.FaceBlock (K := K) 4)

variable
  (hquartic : ∀ (i : Fin 311) (j : Fin 335),
    JCoefficientRows.quarticRows (QuarticBase.symbol 4 (inputs j)) i =
      castMatrix K M (SelectedRankBounds.quarticRow i)
        (SelectedRankBounds.quarticColumn j))
  (htest : ∀ (i : Fin 37) (j : Fin 335),
    tests (WebSymbols.c (QuarticBase.faceCoe 4 (inputs j))) i =
      castMatrix K M (SelectedRankBounds.testRow i)
        (SelectedRankBounds.quarticColumn j))

include hquartic in
/-- The actual symbol columns equal the selected quartic coefficient block.
This uses only the quartic entry hypothesis, with no test-row hypothesis. -/
theorem symbolColumns_eq_quarticBlock :
    QuarticPivots.symbolColumns JCoefficientRows.quarticRows inputs =
      SelectedRankBounds.quarticBlock (castMatrix K M) := by
  ext i j
  exact hquartic i j

include hquartic htest in
/-- Two independent entry hypotheses identify the actual paired row blocks
with their selected matrix blocks, without any padding convention. -/
theorem projectedRows_eq_blocks (j : Fin 335) :
    QuarticPivots.projectedRows JCoefficientRows.quarticRows
      (FiniteReduction.projectedQuartic tests (inputs j)) =
        ((SelectedRankBounds.quarticBlock (castMatrix K M)).col j,
          (SelectedRankBounds.testBlock (castMatrix K M)).col j) := by
  apply Prod.ext
  · funext i
    exact hquartic i j
  · funext i
    exact htest i j

include hquartic htest in
/-- The structural integer zero block supplies the missing cubic entries;
the other two blocks are exactly the separate geometric entry hypotheses. -/
theorem padded_projectedRows_eq_column
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) (j : Fin 335) :
    padRows (QuarticPivots.projectedRows JCoefficientRows.quarticRows
      (FiniteReduction.projectedQuartic tests (inputs j))) =
        (castMatrix K M).col (SelectedRankBounds.quarticColumn j) := by
  apply JProjection.selected_ext
  · intro i
    rw [padRows_cubicRow]
    change 0 = (M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) : K)
    rw [hz i j, Int.cast_zero]
  · intro i
    rw [padRows_quarticRow]
    exact hquartic i j
  · intro i
    rw [padRows_testRow]
    exact htest i j

variable [CharZero K]

include hquartic in
/-- The committed modular hyperplane argument transfers the 299 lower bound
to the actual selected quartic symbol columns. -/
theorem symbolColumns_rank_ge
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    299 ≤ (QuarticPivots.symbolColumns
      (JCoefficientRows.quarticRows (K := K)) inputs).rank := by
  rw [symbolColumns_eq_quarticBlock M inputs hquartic]
  exact JFullCheck.selected_quartic_rank K M hm hz

include hquartic htest in
/-- The padded images are independent because they are a subfamily of the
403 certified columns. No modular relation is lifted to characteristic zero. -/
theorem padded_projectedRows_independent
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    LinearIndependent K (fun j ↦ padRows
      (QuarticPivots.projectedRows JCoefficientRows.quarticRows
        (FiniteReduction.projectedQuartic tests (inputs j)))) := by
  have he : (fun j ↦ padRows
      (QuarticPivots.projectedRows JCoefficientRows.quarticRows
        (FiniteReduction.projectedQuartic tests (inputs j)))) =
      (fun j ↦ (castMatrix K M).col (SelectedRankBounds.quarticColumn j)) :=
    funext (padded_projectedRows_eq_column M tests inputs hquartic htest hz)
  rw [he]
  exact (JProjection.selected_columns_independent M hm).comp
    SelectedRankBounds.quarticColumn SelectedRankBounds.quarticColumn_injective

include hquartic htest in
/-- Removing the zero padding gives independence of the actual projected-row
pairs in the representation used by `QuarticPivots`. -/
theorem projectedRows_independent
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    LinearIndependent K (fun j ↦
      QuarticPivots.projectedRows JCoefficientRows.quarticRows
        (FiniteReduction.projectedQuartic tests (inputs j))) :=
  LinearIndependent.of_comp padRows
    (padded_projectedRows_independent M tests inputs hquartic htest hm hz)

include hquartic htest in
/-- Packing the independent pairs yields rank exactly 335 for the two actual
selected output blocks. -/
theorem projectedColumns_rank
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    (QuarticPivots.projectedColumns JCoefficientRows.quarticRows tests inputs).rank = 335 :=
  QuarticPivots.projectedColumns_rank_of_independent JCoefficientRows.quarticRows tests inputs
    (projectedRows_independent M tests inputs hquartic htest hm hz)

include hquartic in
/-- Adding the committed 649 lower-face pivots to the actual selected symbol
columns proves the required quartic symbol rank bound 948. -/
theorem symbol_rank_ge
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    948 ≤ finrank K (QuarticBase.symbol (K := K) 4).range :=
  QuarticPivots.symbol_rank_ge JCoefficientRows.quarticRows
    (fun _ hp ↦ JCoefficientRows.quarticRows_eq_zero_of_mem_missingSpan hp) inputs
    (symbolColumns_rank_ge M inputs hquartic hm hz)

include hquartic htest in
/-- Adding the same lower-face pivots to the independent actual pairs proves
the projected quartic rank bound 984 for arbitrary tests. -/
theorem projectedQuartic_rank_ge
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    984 ≤ finrank K (FiniteReduction.projectedQuartic tests).range :=
  QuarticPivots.projectedQuartic_rank_ge_of_independent JCoefficientRows.quarticRows
    (fun _ hp ↦ JCoefficientRows.quarticRows_eq_zero_of_mem_missingSpan hp) tests inputs
    (projectedRows_independent M tests inputs hquartic htest hm hz)

include hquartic htest in
/-- Both actual quartic lower bounds, conditional only on the arbitrary
integer matrix's residue and zero-block identities and the two entry families.
The missing-span annihilation and complementary pivots are discharged. -/
theorem quartic_rank_bounds
    (hm : castMatrix (ZMod 31) M = DescriptorMatrix.hitMatrix JDescriptors.descriptors)
    (hz : ∀ i j, M (SelectedRankBounds.cubicRow i)
      (SelectedRankBounds.quarticColumn j) = 0) :
    948 ≤ finrank K (QuarticBase.symbol (K := K) 4).range ∧
      984 ≤ finrank K (FiniteReduction.projectedQuartic tests).range :=
  ⟨symbol_rank_ge M inputs hquartic hm hz,
    projectedQuartic_rank_ge M tests inputs hquartic htest hm hz⟩

end Entries

end IntegrableSystems.Variational.VBKP.ConjH.JQuarticLink
