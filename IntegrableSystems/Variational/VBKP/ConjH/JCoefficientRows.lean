module

public import IntegrableSystems.Variational.VBKP.ConjH.LowerPivots
public import IntegrableSystems.Variational.VBKP.ConjH.HitPolynomial
public import IntegrableSystems.Variational.VBKP.ConjH.SelectedRankBounds

/-!
# The selected cubic and quartic coefficient rows of J

The first 366 rows of the saved J minor are 55 cubic monomials and 311
quartic monomials. The data below transcribe `closure.row_keys` from the
pinned `packed.json`, SHA256
`df5fd64a5386956f85cd46e5d626db9f48337817300b1d620895de1687ea8818`.
The emitter `emit_j_coefficient_rows.py --check` checks this transcription.
It neither searches for witnesses nor calculates any matrix entries.

Coordinates use increasing global decimal masks `0,1,2,3,4,5,6,8,9,10,12`.
Each row is an actual `Sym (Fin 11) d`; its exponent counts multiplicities.
The executable key sums one base-eight positional weight per occurrence.
Encoding that exponent gives exactly this key, and its total degree is d.

Fullness is checked as coverage of each of the four global mask bits.
Consequently the coefficient projections annihilate the corresponding
`LowerPivots.missingSpan`. No chart, test-row, or selected-matrix identity
is assumed or asserted here. Quartic selection contains 311 of the 352 full
quartic monomials. The cubic selection contains all 55 full cubic monomials;
the statements used here require only that every selected row is full.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JCoefficientRows

open MvPolynomial

-- BEGIN SAVED CUBIC ROWS
/-- The saved 55 cubic rows, as ordered star-slot vectors. -/
def cubicSlots : Fin 55 → List.Vector (Fin 11) 3 :=
  ![⟨[0, 3, 10], rfl⟩,
    ⟨[0, 5, 9], rfl⟩,
    ⟨[0, 6, 8], rfl⟩,
    ⟨[1, 2, 10], rfl⟩,
    ⟨[1, 3, 10], rfl⟩,
    ⟨[1, 4, 9], rfl⟩,
    ⟨[1, 5, 9], rfl⟩,
    ⟨[1, 6, 7], rfl⟩,
    ⟨[1, 6, 8], rfl⟩,
    ⟨[1, 6, 9], rfl⟩,
    ⟨[1, 6, 10], rfl⟩,
    ⟨[1, 9, 10], rfl⟩,
    ⟨[2, 3, 10], rfl⟩,
    ⟨[2, 4, 8], rfl⟩,
    ⟨[2, 5, 7], rfl⟩,
    ⟨[2, 5, 8], rfl⟩,
    ⟨[2, 5, 9], rfl⟩,
    ⟨[2, 5, 10], rfl⟩,
    ⟨[2, 6, 8], rfl⟩,
    ⟨[2, 8, 10], rfl⟩,
    ⟨[3, 3, 10], rfl⟩,
    ⟨[3, 4, 7], rfl⟩,
    ⟨[3, 4, 8], rfl⟩,
    ⟨[3, 4, 9], rfl⟩,
    ⟨[3, 4, 10], rfl⟩,
    ⟨[3, 5, 7], rfl⟩,
    ⟨[3, 5, 8], rfl⟩,
    ⟨[3, 5, 9], rfl⟩,
    ⟨[3, 5, 10], rfl⟩,
    ⟨[3, 6, 7], rfl⟩,
    ⟨[3, 6, 8], rfl⟩,
    ⟨[3, 6, 9], rfl⟩,
    ⟨[3, 6, 10], rfl⟩,
    ⟨[3, 7, 10], rfl⟩,
    ⟨[3, 8, 10], rfl⟩,
    ⟨[3, 9, 10], rfl⟩,
    ⟨[3, 10, 10], rfl⟩,
    ⟨[4, 5, 9], rfl⟩,
    ⟨[4, 6, 8], rfl⟩,
    ⟨[4, 8, 9], rfl⟩,
    ⟨[5, 5, 9], rfl⟩,
    ⟨[5, 6, 7], rfl⟩,
    ⟨[5, 6, 8], rfl⟩,
    ⟨[5, 6, 9], rfl⟩,
    ⟨[5, 6, 10], rfl⟩,
    ⟨[5, 7, 9], rfl⟩,
    ⟨[5, 8, 9], rfl⟩,
    ⟨[5, 9, 9], rfl⟩,
    ⟨[5, 9, 10], rfl⟩,
    ⟨[6, 6, 8], rfl⟩,
    ⟨[6, 7, 8], rfl⟩,
    ⟨[6, 8, 8], rfl⟩,
    ⟨[6, 8, 9], rfl⟩,
    ⟨[6, 8, 10], rfl⟩,
    ⟨[8, 9, 10], rfl⟩]
-- END SAVED CUBIC ROWS

-- BEGIN SAVED QUARTIC ROWS
set_option maxRecDepth 2048 in
/-- The saved 311 quartic rows, as ordered star-slot vectors. -/
def quarticSlots : Fin 311 → List.Vector (Fin 11) 4 :=
  ![⟨[0, 0, 3, 10], rfl⟩,
    ⟨[0, 0, 5, 9], rfl⟩,
    ⟨[0, 0, 6, 8], rfl⟩,
    ⟨[0, 1, 2, 10], rfl⟩,
    ⟨[0, 1, 3, 10], rfl⟩,
    ⟨[0, 1, 4, 9], rfl⟩,
    ⟨[0, 1, 5, 9], rfl⟩,
    ⟨[0, 1, 6, 7], rfl⟩,
    ⟨[0, 1, 6, 8], rfl⟩,
    ⟨[0, 1, 6, 9], rfl⟩,
    ⟨[0, 1, 6, 10], rfl⟩,
    ⟨[0, 1, 9, 10], rfl⟩,
    ⟨[0, 2, 3, 10], rfl⟩,
    ⟨[0, 2, 4, 8], rfl⟩,
    ⟨[0, 2, 5, 7], rfl⟩,
    ⟨[0, 2, 5, 8], rfl⟩,
    ⟨[0, 2, 5, 9], rfl⟩,
    ⟨[0, 2, 5, 10], rfl⟩,
    ⟨[0, 2, 6, 8], rfl⟩,
    ⟨[0, 2, 8, 10], rfl⟩,
    ⟨[0, 3, 3, 10], rfl⟩,
    ⟨[0, 3, 4, 7], rfl⟩,
    ⟨[0, 3, 4, 8], rfl⟩,
    ⟨[0, 3, 4, 9], rfl⟩,
    ⟨[0, 3, 4, 10], rfl⟩,
    ⟨[0, 3, 5, 7], rfl⟩,
    ⟨[0, 3, 5, 8], rfl⟩,
    ⟨[0, 3, 5, 9], rfl⟩,
    ⟨[0, 3, 5, 10], rfl⟩,
    ⟨[0, 3, 6, 7], rfl⟩,
    ⟨[0, 3, 6, 8], rfl⟩,
    ⟨[0, 3, 6, 9], rfl⟩,
    ⟨[0, 3, 6, 10], rfl⟩,
    ⟨[0, 3, 7, 10], rfl⟩,
    ⟨[0, 3, 8, 10], rfl⟩,
    ⟨[0, 3, 9, 10], rfl⟩,
    ⟨[0, 3, 10, 10], rfl⟩,
    ⟨[0, 4, 5, 9], rfl⟩,
    ⟨[0, 4, 6, 8], rfl⟩,
    ⟨[0, 4, 8, 9], rfl⟩,
    ⟨[0, 5, 5, 9], rfl⟩,
    ⟨[0, 5, 6, 7], rfl⟩,
    ⟨[0, 5, 6, 8], rfl⟩,
    ⟨[0, 5, 6, 9], rfl⟩,
    ⟨[0, 5, 6, 10], rfl⟩,
    ⟨[0, 5, 7, 9], rfl⟩,
    ⟨[0, 5, 8, 9], rfl⟩,
    ⟨[0, 5, 9, 9], rfl⟩,
    ⟨[0, 5, 9, 10], rfl⟩,
    ⟨[0, 6, 6, 8], rfl⟩,
    ⟨[0, 6, 7, 8], rfl⟩,
    ⟨[0, 6, 8, 8], rfl⟩,
    ⟨[0, 6, 8, 9], rfl⟩,
    ⟨[0, 6, 8, 10], rfl⟩,
    ⟨[0, 8, 9, 10], rfl⟩,
    ⟨[1, 1, 2, 10], rfl⟩,
    ⟨[1, 1, 3, 10], rfl⟩,
    ⟨[1, 1, 4, 9], rfl⟩,
    ⟨[1, 1, 5, 9], rfl⟩,
    ⟨[1, 1, 6, 7], rfl⟩,
    ⟨[1, 1, 6, 8], rfl⟩,
    ⟨[1, 1, 6, 9], rfl⟩,
    ⟨[1, 1, 6, 10], rfl⟩,
    ⟨[1, 1, 9, 10], rfl⟩,
    ⟨[1, 2, 2, 10], rfl⟩,
    ⟨[1, 2, 3, 10], rfl⟩,
    ⟨[1, 2, 4, 7], rfl⟩,
    ⟨[1, 2, 4, 8], rfl⟩,
    ⟨[1, 2, 4, 9], rfl⟩,
    ⟨[1, 2, 4, 10], rfl⟩,
    ⟨[1, 2, 5, 7], rfl⟩,
    ⟨[1, 2, 5, 8], rfl⟩,
    ⟨[1, 2, 5, 9], rfl⟩,
    ⟨[1, 2, 5, 10], rfl⟩,
    ⟨[1, 2, 6, 7], rfl⟩,
    ⟨[1, 2, 6, 8], rfl⟩,
    ⟨[1, 2, 6, 9], rfl⟩,
    ⟨[1, 2, 6, 10], rfl⟩,
    ⟨[1, 2, 7, 10], rfl⟩,
    ⟨[1, 2, 8, 10], rfl⟩,
    ⟨[1, 2, 9, 10], rfl⟩,
    ⟨[1, 2, 10, 10], rfl⟩,
    ⟨[1, 3, 3, 10], rfl⟩,
    ⟨[1, 3, 4, 7], rfl⟩,
    ⟨[1, 3, 4, 8], rfl⟩,
    ⟨[1, 3, 4, 9], rfl⟩,
    ⟨[1, 3, 4, 10], rfl⟩,
    ⟨[1, 3, 5, 7], rfl⟩,
    ⟨[1, 3, 5, 8], rfl⟩,
    ⟨[1, 3, 5, 9], rfl⟩,
    ⟨[1, 3, 5, 10], rfl⟩,
    ⟨[1, 3, 6, 7], rfl⟩,
    ⟨[1, 3, 6, 8], rfl⟩,
    ⟨[1, 3, 6, 9], rfl⟩,
    ⟨[1, 3, 6, 10], rfl⟩,
    ⟨[1, 3, 7, 10], rfl⟩,
    ⟨[1, 3, 8, 10], rfl⟩,
    ⟨[1, 3, 9, 10], rfl⟩,
    ⟨[1, 3, 10, 10], rfl⟩,
    ⟨[1, 4, 4, 9], rfl⟩,
    ⟨[1, 4, 5, 9], rfl⟩,
    ⟨[1, 4, 6, 7], rfl⟩,
    ⟨[1, 4, 6, 8], rfl⟩,
    ⟨[1, 4, 6, 9], rfl⟩,
    ⟨[1, 4, 6, 10], rfl⟩,
    ⟨[1, 4, 7, 9], rfl⟩,
    ⟨[1, 4, 8, 9], rfl⟩,
    ⟨[1, 4, 9, 9], rfl⟩,
    ⟨[1, 4, 9, 10], rfl⟩,
    ⟨[1, 5, 5, 9], rfl⟩,
    ⟨[1, 5, 6, 7], rfl⟩,
    ⟨[1, 5, 6, 8], rfl⟩,
    ⟨[1, 5, 6, 9], rfl⟩,
    ⟨[1, 5, 6, 10], rfl⟩,
    ⟨[1, 5, 7, 9], rfl⟩,
    ⟨[1, 5, 8, 9], rfl⟩,
    ⟨[1, 5, 9, 9], rfl⟩,
    ⟨[1, 5, 9, 10], rfl⟩,
    ⟨[1, 6, 6, 7], rfl⟩,
    ⟨[1, 6, 6, 8], rfl⟩,
    ⟨[1, 6, 6, 9], rfl⟩,
    ⟨[1, 6, 6, 10], rfl⟩,
    ⟨[1, 6, 7, 7], rfl⟩,
    ⟨[1, 6, 7, 8], rfl⟩,
    ⟨[1, 6, 7, 9], rfl⟩,
    ⟨[1, 6, 7, 10], rfl⟩,
    ⟨[1, 6, 8, 8], rfl⟩,
    ⟨[1, 6, 8, 9], rfl⟩,
    ⟨[1, 6, 8, 10], rfl⟩,
    ⟨[1, 6, 9, 9], rfl⟩,
    ⟨[1, 6, 9, 10], rfl⟩,
    ⟨[1, 6, 10, 10], rfl⟩,
    ⟨[1, 7, 9, 10], rfl⟩,
    ⟨[1, 8, 9, 10], rfl⟩,
    ⟨[1, 9, 9, 10], rfl⟩,
    ⟨[1, 9, 10, 10], rfl⟩,
    ⟨[2, 2, 3, 10], rfl⟩,
    ⟨[2, 2, 4, 8], rfl⟩,
    ⟨[2, 2, 5, 7], rfl⟩,
    ⟨[2, 2, 5, 8], rfl⟩,
    ⟨[2, 2, 5, 9], rfl⟩,
    ⟨[2, 2, 5, 10], rfl⟩,
    ⟨[2, 2, 6, 8], rfl⟩,
    ⟨[2, 2, 8, 10], rfl⟩,
    ⟨[2, 3, 3, 10], rfl⟩,
    ⟨[2, 3, 4, 7], rfl⟩,
    ⟨[2, 3, 4, 8], rfl⟩,
    ⟨[2, 3, 4, 9], rfl⟩,
    ⟨[2, 3, 4, 10], rfl⟩,
    ⟨[2, 3, 5, 7], rfl⟩,
    ⟨[2, 3, 5, 8], rfl⟩,
    ⟨[2, 3, 5, 9], rfl⟩,
    ⟨[2, 3, 5, 10], rfl⟩,
    ⟨[2, 3, 6, 7], rfl⟩,
    ⟨[2, 3, 6, 8], rfl⟩,
    ⟨[2, 3, 6, 9], rfl⟩,
    ⟨[2, 3, 6, 10], rfl⟩,
    ⟨[2, 3, 7, 10], rfl⟩,
    ⟨[2, 3, 8, 10], rfl⟩,
    ⟨[2, 3, 9, 10], rfl⟩,
    ⟨[2, 3, 10, 10], rfl⟩,
    ⟨[2, 4, 4, 8], rfl⟩,
    ⟨[2, 4, 5, 7], rfl⟩,
    ⟨[2, 4, 5, 8], rfl⟩,
    ⟨[2, 4, 5, 9], rfl⟩,
    ⟨[2, 4, 5, 10], rfl⟩,
    ⟨[2, 4, 6, 8], rfl⟩,
    ⟨[2, 4, 7, 8], rfl⟩,
    ⟨[2, 4, 8, 8], rfl⟩,
    ⟨[2, 4, 8, 9], rfl⟩,
    ⟨[2, 4, 8, 10], rfl⟩,
    ⟨[2, 5, 5, 7], rfl⟩,
    ⟨[2, 5, 5, 8], rfl⟩,
    ⟨[2, 5, 5, 9], rfl⟩,
    ⟨[2, 5, 5, 10], rfl⟩,
    ⟨[2, 5, 6, 7], rfl⟩,
    ⟨[2, 5, 6, 8], rfl⟩,
    ⟨[2, 5, 6, 9], rfl⟩,
    ⟨[2, 5, 6, 10], rfl⟩,
    ⟨[2, 5, 7, 7], rfl⟩,
    ⟨[2, 5, 7, 8], rfl⟩,
    ⟨[2, 5, 7, 9], rfl⟩,
    ⟨[2, 5, 7, 10], rfl⟩,
    ⟨[2, 5, 8, 8], rfl⟩,
    ⟨[2, 5, 8, 9], rfl⟩,
    ⟨[2, 5, 8, 10], rfl⟩,
    ⟨[2, 5, 9, 9], rfl⟩,
    ⟨[2, 5, 9, 10], rfl⟩,
    ⟨[2, 5, 10, 10], rfl⟩,
    ⟨[2, 6, 6, 8], rfl⟩,
    ⟨[2, 6, 7, 8], rfl⟩,
    ⟨[2, 6, 8, 8], rfl⟩,
    ⟨[2, 6, 8, 9], rfl⟩,
    ⟨[2, 7, 8, 10], rfl⟩,
    ⟨[2, 8, 8, 10], rfl⟩,
    ⟨[2, 8, 9, 10], rfl⟩,
    ⟨[2, 8, 10, 10], rfl⟩,
    ⟨[3, 3, 3, 10], rfl⟩,
    ⟨[3, 3, 4, 7], rfl⟩,
    ⟨[3, 3, 4, 8], rfl⟩,
    ⟨[3, 3, 4, 9], rfl⟩,
    ⟨[3, 3, 4, 10], rfl⟩,
    ⟨[3, 3, 5, 7], rfl⟩,
    ⟨[3, 3, 5, 8], rfl⟩,
    ⟨[3, 3, 5, 9], rfl⟩,
    ⟨[3, 3, 5, 10], rfl⟩,
    ⟨[3, 3, 6, 7], rfl⟩,
    ⟨[3, 3, 6, 8], rfl⟩,
    ⟨[3, 3, 6, 9], rfl⟩,
    ⟨[3, 3, 6, 10], rfl⟩,
    ⟨[3, 3, 7, 10], rfl⟩,
    ⟨[3, 3, 8, 10], rfl⟩,
    ⟨[3, 3, 9, 10], rfl⟩,
    ⟨[3, 4, 4, 7], rfl⟩,
    ⟨[3, 4, 4, 8], rfl⟩,
    ⟨[3, 4, 4, 9], rfl⟩,
    ⟨[3, 4, 4, 10], rfl⟩,
    ⟨[3, 4, 5, 7], rfl⟩,
    ⟨[3, 4, 5, 8], rfl⟩,
    ⟨[3, 4, 5, 9], rfl⟩,
    ⟨[3, 4, 5, 10], rfl⟩,
    ⟨[3, 4, 6, 7], rfl⟩,
    ⟨[3, 4, 6, 8], rfl⟩,
    ⟨[3, 4, 6, 9], rfl⟩,
    ⟨[3, 4, 6, 10], rfl⟩,
    ⟨[3, 4, 7, 7], rfl⟩,
    ⟨[3, 4, 7, 8], rfl⟩,
    ⟨[3, 4, 8, 8], rfl⟩,
    ⟨[3, 4, 9, 9], rfl⟩,
    ⟨[3, 4, 10, 10], rfl⟩,
    ⟨[3, 5, 5, 7], rfl⟩,
    ⟨[3, 5, 5, 8], rfl⟩,
    ⟨[3, 5, 5, 9], rfl⟩,
    ⟨[3, 5, 5, 10], rfl⟩,
    ⟨[3, 5, 6, 8], rfl⟩,
    ⟨[3, 5, 6, 9], rfl⟩,
    ⟨[3, 5, 6, 10], rfl⟩,
    ⟨[3, 5, 7, 7], rfl⟩,
    ⟨[3, 5, 8, 8], rfl⟩,
    ⟨[3, 5, 8, 9], rfl⟩,
    ⟨[3, 5, 8, 10], rfl⟩,
    ⟨[3, 5, 9, 9], rfl⟩,
    ⟨[3, 5, 9, 10], rfl⟩,
    ⟨[3, 5, 10, 10], rfl⟩,
    ⟨[3, 6, 6, 7], rfl⟩,
    ⟨[3, 6, 6, 8], rfl⟩,
    ⟨[3, 6, 6, 9], rfl⟩,
    ⟨[3, 6, 6, 10], rfl⟩,
    ⟨[3, 6, 8, 8], rfl⟩,
    ⟨[3, 6, 9, 9], rfl⟩,
    ⟨[3, 6, 9, 10], rfl⟩,
    ⟨[3, 6, 10, 10], rfl⟩,
    ⟨[3, 7, 7, 10], rfl⟩,
    ⟨[3, 7, 8, 10], rfl⟩,
    ⟨[3, 7, 9, 10], rfl⟩,
    ⟨[3, 7, 10, 10], rfl⟩,
    ⟨[3, 8, 8, 10], rfl⟩,
    ⟨[3, 8, 9, 10], rfl⟩,
    ⟨[3, 8, 10, 10], rfl⟩,
    ⟨[3, 9, 9, 10], rfl⟩,
    ⟨[3, 9, 10, 10], rfl⟩,
    ⟨[3, 10, 10, 10], rfl⟩,
    ⟨[4, 4, 5, 9], rfl⟩,
    ⟨[4, 4, 6, 8], rfl⟩,
    ⟨[4, 4, 8, 9], rfl⟩,
    ⟨[4, 5, 5, 9], rfl⟩,
    ⟨[4, 5, 6, 7], rfl⟩,
    ⟨[4, 5, 6, 8], rfl⟩,
    ⟨[4, 5, 6, 9], rfl⟩,
    ⟨[4, 5, 6, 10], rfl⟩,
    ⟨[4, 5, 7, 9], rfl⟩,
    ⟨[4, 5, 8, 9], rfl⟩,
    ⟨[4, 5, 9, 9], rfl⟩,
    ⟨[4, 5, 9, 10], rfl⟩,
    ⟨[4, 6, 6, 8], rfl⟩,
    ⟨[4, 6, 7, 8], rfl⟩,
    ⟨[4, 6, 8, 8], rfl⟩,
    ⟨[4, 7, 8, 9], rfl⟩,
    ⟨[4, 8, 8, 9], rfl⟩,
    ⟨[4, 8, 9, 9], rfl⟩,
    ⟨[4, 8, 9, 10], rfl⟩,
    ⟨[5, 5, 5, 9], rfl⟩,
    ⟨[5, 5, 6, 7], rfl⟩,
    ⟨[5, 5, 6, 8], rfl⟩,
    ⟨[5, 5, 6, 9], rfl⟩,
    ⟨[5, 5, 6, 10], rfl⟩,
    ⟨[5, 5, 7, 9], rfl⟩,
    ⟨[5, 5, 8, 9], rfl⟩,
    ⟨[5, 6, 6, 7], rfl⟩,
    ⟨[5, 6, 6, 8], rfl⟩,
    ⟨[5, 6, 6, 9], rfl⟩,
    ⟨[5, 6, 6, 10], rfl⟩,
    ⟨[5, 6, 8, 8], rfl⟩,
    ⟨[5, 6, 9, 9], rfl⟩,
    ⟨[5, 6, 9, 10], rfl⟩,
    ⟨[5, 6, 10, 10], rfl⟩,
    ⟨[5, 7, 7, 9], rfl⟩,
    ⟨[5, 7, 8, 9], rfl⟩,
    ⟨[5, 7, 9, 9], rfl⟩,
    ⟨[5, 8, 8, 9], rfl⟩,
    ⟨[5, 8, 9, 9], rfl⟩,
    ⟨[5, 9, 9, 9], rfl⟩,
    ⟨[6, 6, 6, 8], rfl⟩,
    ⟨[6, 6, 7, 8], rfl⟩,
    ⟨[6, 7, 7, 8], rfl⟩,
    ⟨[6, 7, 8, 8], rfl⟩,
    ⟨[6, 8, 8, 8], rfl⟩,
    ⟨[7, 8, 9, 10], rfl⟩,
    ⟨[8, 8, 9, 10], rfl⟩,
    ⟨[8, 9, 9, 10], rfl⟩,
    ⟨[8, 9, 10, 10], rfl⟩]
-- END SAVED QUARTIC ROWS

/-- Cubic coefficient indices in their saved minor order. -/
def cubicIndex (i : Fin 55) : Sym (Fin 11) 3 := Sym.ofVector (cubicSlots i)

/-- Quartic coefficient indices in their saved minor order. -/
def quarticIndex (i : Fin 311) : Sym (Fin 11) 4 := Sym.ofVector (quarticSlots i)

/-- The exponent of a symmetric monomial counts each variable occurrence. -/
def rowExponent {d : ℕ} (s : Sym (Fin 11) d) : Fin 11 →₀ ℕ := s.val.toFinsupp

/-- The exponent used by the polynomial basis is the same multiplicity count. -/
theorem rowExponent_eq {d : ℕ} (s : Sym (Fin 11) d) :
    rowExponent s = (AmbientBlocks.exponentEquiv 11 d s).val := rfl

/-- A symmetric degree-d row has total exponent degree d. -/
@[simp] theorem rowExponent_degree {d : ℕ} (s : Sym (Fin 11) d) :
    (rowExponent s).degree = d := (AmbientBlocks.exponentEquiv 11 d s).property

/-- Executable base-eight key on a vector of slots; slot zero is least significant. -/
def vectorKey {d : ℕ} (v : List.Vector (Fin 11) d) : ℕ :=
  (v.val.map fun i ↦ 8 ^ i.val).sum

private theorem encode_list (xs : List (Fin 11)) :
    HitPolynomial.encode (xs : Multiset (Fin 11)).toFinsupp =
      (xs.map fun i ↦ 8 ^ i.val).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    change HitPolynomial.encode (Multiset.toFinsupp ({i} + (xs : Multiset (Fin 11)))) = _
    rw [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      HitPolynomial.encode_add, HitPolynomial.encode_single, ih]
    simp

/-- The list key agrees with the exponent encoder used by the executable hit stream. -/
theorem encode_vector (d : ℕ) (v : List.Vector (Fin 11) d) :
    HitPolynomial.encode (rowExponent (Sym.ofVector v)) = vectorKey v :=
  encode_list v.val

/-- Actual cubic exponent in the eleven star variables. -/
def cubicExponent (i : Fin 55) : Fin 11 →₀ ℕ := rowExponent (cubicIndex i)

/-- Actual quartic exponent in the eleven star variables. -/
def quarticExponent (i : Fin 311) : Fin 11 →₀ ℕ := rowExponent (quarticIndex i)

/-- Executable saved cubic monomial key. -/
def cubicKey (i : Fin 55) : ℕ := vectorKey (cubicSlots i)

/-- Executable saved quartic monomial key. -/
def quarticKey (i : Fin 311) : ℕ := vectorKey (quarticSlots i)

/-- The exponent and executable cubic key agree exactly over the naturals. -/
@[simp] theorem encode_cubicExponent (i : Fin 55) :
    HitPolynomial.encode (cubicExponent i) = cubicKey i := encode_vector 3 (cubicSlots i)

/-- The exponent and executable quartic key agree exactly over the naturals. -/
@[simp] theorem encode_quarticExponent (i : Fin 311) :
    HitPolynomial.encode (quarticExponent i) = quarticKey i :=
  encode_vector 4 (quarticSlots i)

@[simp] theorem cubicExponent_degree (i : Fin 55) : (cubicExponent i).degree = 3 :=
  rowExponent_degree (cubicIndex i)

@[simp] theorem quarticExponent_degree (i : Fin 311) : (quarticExponent i).degree = 4 :=
  rowExponent_degree (quarticIndex i)

/-- The cubic masks collectively cover every global bit. -/
theorem cubicIndex_covers : ∀ (i : Fin 55) (l : Fin 4), ∃ v ∈ cubicIndex i,
    (MaskCharts.starMask v).val.testBit l.val = true := by
  decide +kernel

/-- The quartic masks collectively cover every global bit. -/
theorem quarticIndex_covers : ∀ (i : Fin 311) (l : Fin 4), ∃ v ∈ quarticIndex i,
    (MaskCharts.starMask v).val.testBit l.val = true := by
  decide +kernel

/-- No selected cubic row is a missing-bit monomial. -/
theorem cubicIndex_full (i : Fin 55) : cubicIndex i ∉ LowerPivots.missingMonomials 3 :=
  (LowerPivots.fullMonomial_iff _).mpr (cubicIndex_covers i)

/-- No selected quartic row is a missing-bit monomial. -/
theorem quarticIndex_full (i : Fin 311) : quarticIndex i ∉ LowerPivots.missingMonomials 4 :=
  (LowerPivots.fullMonomial_iff _).mpr (quarticIndex_covers i)

/-- Embed the coefficient-row prefix into the complete 403-row minor. -/
def selectedRow (i : Fin 366) : Fin 403 := Fin.castAdd 37 i

/-- The prefix embedding preserves the saved zero-based row number. -/
@[simp] theorem selectedRow_val (i : Fin 366) : (selectedRow i).val = i.val := rfl

/-- The cubic prefix uses exactly the selector in `SelectedRankBounds`. -/
@[simp] theorem selectedRow_cubic (i : Fin 55) :
    selectedRow (Fin.castAdd 311 i) = SelectedRankBounds.cubicRow i := rfl

/-- The quartic suffix uses exactly the selector in `SelectedRankBounds`. -/
@[simp] theorem selectedRow_quartic (i : Fin 311) :
    selectedRow (Fin.natAdd 55 i) = SelectedRankBounds.quarticRow i := rfl

/-- Executable key in the combined coefficient-row prefix. -/
def coefficientKey (i : Fin 366) : ℕ := Fin.addCases cubicKey quarticKey i

/-- Executable homogeneous degree in the combined coefficient-row prefix. -/
def coefficientDegree (i : Fin 366) : ℕ := Fin.addCases (fun _ : Fin 55 ↦ 3)
  (fun _ : Fin 311 ↦ 4) i

/-- Multiplicity exponent in the combined coefficient-row prefix. -/
def coefficientExponent (i : Fin 366) : Fin 11 →₀ ℕ :=
  Fin.addCases cubicExponent quarticExponent i

@[simp] theorem coefficientKey_cubic (i : Fin 55) :
    coefficientKey (Fin.castAdd 311 i) = cubicKey i := by simp [coefficientKey]

@[simp] theorem coefficientKey_quartic (i : Fin 311) :
    coefficientKey (Fin.natAdd 55 i) = quarticKey i := by simp [coefficientKey]

@[simp] theorem coefficientDegree_cubic (i : Fin 55) :
    coefficientDegree (Fin.castAdd 311 i) = 3 := by simp [coefficientDegree]

@[simp] theorem coefficientDegree_quartic (i : Fin 311) :
    coefficientDegree (Fin.natAdd 55 i) = 4 := by simp [coefficientDegree]

@[simp] theorem coefficientExponent_cubic (i : Fin 55) :
    coefficientExponent (Fin.castAdd 311 i) = cubicExponent i := by
  simp [coefficientExponent]

@[simp] theorem coefficientExponent_quartic (i : Fin 311) :
    coefficientExponent (Fin.natAdd 55 i) = quarticExponent i := by
  simp [coefficientExponent]

/-- Combined row keys are precisely the executable exponent encodings. -/
theorem encode_coefficientExponent (i : Fin 366) :
    HitPolynomial.encode (coefficientExponent i) = coefficientKey i := by
  refine Fin.addCases (m := 55) (n := 311) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- Combined row degrees are the actual total exponent degrees. -/
theorem coefficientExponent_degree (i : Fin 366) :
    (coefficientExponent i).degree = coefficientDegree i := by
  refine Fin.addCases (m := 55) (n := 311) (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

noncomputable section

variable {K : Type*} [Field K]

/-- Extract the selected 55 ordinary cubic coefficients from a star polynomial. -/
def cubicRows : MvPolynomial (Fin 11) K →ₗ[K] (Fin 55 → K) :=
  LinearMap.pi fun i ↦ lcoeff K (cubicExponent i)

/-- Extract the selected 311 ordinary quartic coefficients from a star polynomial. -/
def quarticRows : MvPolynomial (Fin 11) K →ₗ[K] (Fin 311 → K) :=
  LinearMap.pi fun i ↦ lcoeff K (quarticExponent i)

@[simp] theorem cubicRows_apply (p : MvPolynomial (Fin 11) K) (i : Fin 55) :
    cubicRows p i = p.coeff (cubicExponent i) := rfl

@[simp] theorem quarticRows_apply (p : MvPolynomial (Fin 11) K) (i : Fin 311) :
    quarticRows p i = p.coeff (quarticExponent i) := rfl

/-- The cubic projection depends only on the degree-three homogeneous jet. -/
@[simp] theorem cubicRows_homogeneousComponent (p : MvPolynomial (Fin 11) K) :
    cubicRows (homogeneousComponent 3 p) = cubicRows p := by
  funext i
  simp [coeff_homogeneousComponent]

/-- The quartic projection depends only on the degree-four homogeneous jet. -/
@[simp] theorem quarticRows_homogeneousComponent (p : MvPolynomial (Fin 11) K) :
    quarticRows (homogeneousComponent 4 p) = quarticRows p := by
  funext i
  simp [coeff_homogeneousComponent]

/-- Lower-face cubic pivots have zero selected full cubic coefficients. -/
theorem cubicRows_eq_zero_of_mem_missingSpan {p : MvPolynomial (Fin 11) K}
    (hp : p ∈ LowerPivots.missingSpan 3) : cubicRows p = 0 := by
  funext i
  exact LowerPivots.coeff_full_eq_zero (cubicIndex i) (cubicIndex_full i) hp

/-- Lower-face quartic pivots have zero selected full quartic coefficients. -/
theorem quarticRows_eq_zero_of_mem_missingSpan {p : MvPolynomial (Fin 11) K}
    (hp : p ∈ LowerPivots.missingSpan 4) : quarticRows p = 0 := by
  funext i
  exact LowerPivots.coeff_full_eq_zero (quarticIndex i) (quarticIndex_full i) hp

/-- The missing cubic coordinate subspace lies in the cubic projection kernel. -/
theorem missingSpan_three_le_ker :
    LowerPivots.missingSpan (K := K) 3 ≤ (cubicRows (K := K)).ker :=
  fun _ hp ↦ cubicRows_eq_zero_of_mem_missingSpan hp

/-- The missing quartic coordinate subspace lies in the quartic projection kernel. -/
theorem missingSpan_four_le_ker :
    LowerPivots.missingSpan (K := K) 4 ≤ (quarticRows (K := K)).ker :=
  fun _ hp ↦ quarticRows_eq_zero_of_mem_missingSpan hp

/-- Every cubic coefficient row vanishes on a homogeneous input of other degree. -/
theorem cubicRows_eq_zero_of_homogeneous {d : ℕ} {p : MvPolynomial (Fin 11) K}
    (hp : p.IsHomogeneous d) (hd : 3 ≠ d) : cubicRows p = 0 := by
  funext i
  exact hp.coeff_eq_zero (by simpa using hd)

/-- Every quartic coefficient row vanishes on a homogeneous input of other degree. -/
theorem quarticRows_eq_zero_of_homogeneous {d : ℕ} {p : MvPolynomial (Fin 11) K}
    (hp : p.IsHomogeneous d) (hd : 4 ≠ d) : quarticRows p = 0 := by
  funext i
  exact hp.coeff_eq_zero (by simpa using hd)

end

end IntegrableSystems.Variational.VBKP.ConjH.JCoefficientRows
