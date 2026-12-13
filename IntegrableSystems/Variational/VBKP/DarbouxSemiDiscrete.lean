module

public import Mathlib.Tactic
public import Mathlib.Algebra.Field.Basic

/-!
# Darboux 3-Form Closure on R³×ℤ: Algebraic Certificate

Formalizes the algebraic heart of the R³×ℤ 4-cell closure identity for the
antisymmetrised Xue–Ferapontov–Pavlov Darboux 3-form density.

**Source.** `scripts/cas/vbkp-audit-20261211/verify_t4_companion.py`, which
passed Astra's cross-family audit (2026-12-11). See also
`docs/literature-search/fable-sprint/gp-b2-c5-companions-opus-20261210.md` §2.

## Setting

A 4-cell with directions 1, 2, 3 continuous and direction 4 discrete.
Variables `b_{ij}` (`i ≠ j`, `1 ≤ i,j ≤ 4`) are the rotation coefficients
of the mixed Darboux linear problem `D_k H_i = β_{ki} H_k`. The T₄-shift of
`b_{ij}` (for `i,j ∈ {1,2,3}`) is `b_{ij} + b_{i4}·b_{4j}`.

The face density for the (c,c,d)-type face with continuous directions `i,j` and
discrete direction 4 is the antisymmetrised XFP density
`A_{ij;4} = ½[F(m) − F(n)]`, where `m = b_{ij}b_{j4}b_{4i}` and
`n = b_{i4}b_{4j}b_{ji}` are the two roots, and `F` is XFP's Prop. 2 density
(2603.05211 eq. 19). The difference `Δ₄` of the continuous face `F₁₂₃` (XFP (53))
closes the R³×ℤ formula.

## Main results

* `ddd_factorization_x/y/z` : three polynomial root-pair factorization identities
  from the DDD section of `verify_t4_companion.py`; proved by `ring`.
* `darboux_semiDiscrete_closure_zero` : the rational R³×ℤ closure identity
  `D₁F₂₃ − D₂F₁₃ + D₃F₁₂ − Δ₄F₁₂₃ = 0` holds as a rational-function identity
  in the 12 rotation coefficients; proved by `field_simp; ring`.

## Scope

This file formalizes the **algebraic (rational-function) layer** of the closure.
The Python audit verifies that all 18 formal log-coefficient polynomials vanish,
and that the pure-rational remainder also vanishes (the theorem below). Full
analytic closure on R³×ℤ follows by combining these algebraic facts with the
log-derivative chain rule; that analytic step is left as a Lean Stage-B extension.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.DarbouxSemiDiscrete

-- ---------------------------------------------------------------------------
-- Section 1: DDD Root-Pair Product Factorizations
-- ---------------------------------------------------------------------------

section DDD_Factorizations

variable {K : Type*} [CommRing K]

/-- **DDD factorization I.**
For `b := x + y + z − 2 − T·x·y·z` and `c := (1−x)(1−y)(1−z)`,
the residue `(1−x)² + b(1−x) + c` equals `(1−x)·y·z·(1−T·x)`.
This is factorization (a=x, d=y, e=z) of `verify_t4_companion.py` (DDD section). -/
lemma ddd_factorization_x (x y z T : K) :
    (1 - x) ^ 2 + (x + y + z - 2 - T * x * y * z) * (1 - x) + (1 - x) * (1 - y) * (1 - z) =
    (1 - x) * (y * z * (1 - T * x)) := by ring

/-- **DDD factorization II.** Permutation `x ↔ y` of factorization I. -/
lemma ddd_factorization_y (x y z T : K) :
    (1 - y) ^ 2 + (x + y + z - 2 - T * x * y * z) * (1 - y) + (1 - x) * (1 - y) * (1 - z) =
    (1 - y) * (x * z * (1 - T * y)) := by ring

/-- **DDD factorization III.** Permutation `x ↔ z` of factorization I. -/
lemma ddd_factorization_z (x y z T : K) :
    (1 - z) ^ 2 + (x + y + z - 2 - T * x * y * z) * (1 - z) + (1 - x) * (1 - y) * (1 - z) =
    (1 - z) * (x * y * (1 - T * z)) := by ring

end DDD_Factorizations

-- ---------------------------------------------------------------------------
-- Section 2: R³×ℤ Closure Identity
-- ---------------------------------------------------------------------------

section Closure_R3Z

variable {K : Type*} [Field K] [CharZero K]

/-- Derivative of face(2,3) in direction 1, pure-rational part.

After SymPy `cancel`, the derivative of the antisymmetrised face(2,3) density
along the direction-1 Darboux flow evaluates to this rational expression.
All 18 formal log-coefficient polynomials vanish independently (Python assertion),
so only this rational skeleton survives in the closure sum. -/
noncomputable def D₁F₂₃ (b12 b13 b14 b21 b23 b24 b31 b32 b34 b41 b42 b43 : K) : K :=
  (-b12 * b23 * b24 * b34 ^ 2 * b41 * b42 * b43
   + b12 * b24 ^ 2 * b32 * b34 * b41 * b43 ^ 2
   - b13 * b23 * b24 * b34 ^ 2 * b41 * b42 ^ 2
   + b13 * b24 ^ 2 * b32 * b34 * b41 * b42 * b43
   - b14 * b21 * b23 * b34 ^ 2 * b42 ^ 2 * b43
   + b14 * b21 * b24 * b32 * b34 * b42 * b43 ^ 2
   - b14 * b23 * b24 * b31 * b34 * b42 ^ 2 * b43
   - 2 * b14 * b23 * b24 * b34 ^ 2 * b41 * b42 ^ 2 * b43
   + b14 * b24 ^ 2 * b31 * b32 * b42 * b43 ^ 2
   + 2 * b14 * b24 ^ 2 * b32 * b34 * b41 * b42 * b43 ^ 2)
  / (2 * b24 * b34 * b42 * b43)

/-- Derivative of face(1,3) in direction 2, pure-rational part.

After SymPy `cancel`; denominator `2·b₁₄·b₃₄·b₄₁·b₄₃`. -/
noncomputable def D₂F₁₃ (b12 b13 b14 b21 b23 b24 b31 b32 b34 b41 b42 b43 : K) : K :=
  (-b12 * b13 * b24 * b34 ^ 2 * b41 ^ 2 * b43
   + b12 * b14 * b24 * b31 * b34 * b41 * b43 ^ 2
   - b13 * b14 * b21 * b34 ^ 2 * b41 * b42 * b43
   - b13 * b14 * b23 * b34 ^ 2 * b41 ^ 2 * b42
   - b13 * b14 * b24 * b32 * b34 * b41 ^ 2 * b43
   - 2 * b13 * b14 * b24 * b34 ^ 2 * b41 ^ 2 * b42 * b43
   + b14 ^ 2 * b21 * b31 * b34 * b42 * b43 ^ 2
   + b14 ^ 2 * b23 * b31 * b34 * b41 * b42 * b43
   + b14 ^ 2 * b24 * b31 * b32 * b41 * b43 ^ 2
   + 2 * b14 ^ 2 * b24 * b31 * b34 * b41 * b42 * b43 ^ 2)
  / (2 * b14 * b34 * b41 * b43)

/-- Derivative of face(1,2) in direction 3, pure-rational part.

After SymPy `cancel`; denominator `2·b₁₄·b₂₄·b₄₁·b₄₂`. -/
noncomputable def D₃F₁₂ (b12 b13 b14 b21 b23 b24 b31 b32 b34 b41 b42 b43 : K) : K :=
  (-b12 * b13 * b24 ^ 2 * b34 * b41 ^ 2 * b42
   - b12 * b14 * b23 * b24 * b34 * b41 ^ 2 * b42
   - b12 * b14 * b24 ^ 2 * b31 * b41 * b42 * b43
   - b12 * b14 * b24 ^ 2 * b32 * b41 ^ 2 * b43
   - 2 * b12 * b14 * b24 ^ 2 * b34 * b41 ^ 2 * b42 * b43
   + b13 * b14 * b21 * b24 * b34 * b41 * b42 ^ 2
   + b14 ^ 2 * b21 * b23 * b34 * b41 * b42 ^ 2
   + b14 ^ 2 * b21 * b24 * b31 * b42 ^ 2 * b43
   + b14 ^ 2 * b21 * b24 * b32 * b41 * b42 * b43
   + 2 * b14 ^ 2 * b21 * b24 * b34 * b41 * b42 ^ 2 * b43)
  / (2 * b14 * b24 * b41 * b42)

/-- Discrete difference `Δ₄` of the continuous face density `F₁₂₃` (XFP (53)).
`Δ₄F₁₂₃ = F₁₂₃(T₄β) − F₁₂₃(β)` where `T₄β_{ij} = β_{ij} + β_{i4}β_{4j}`.
This is a polynomial in the rotation coefficients. -/
noncomputable def Δ₄F₁₂₃ (b12 b13 b14 b21 b23 b24 b31 b32 b34 b41 b42 b43 : K) : K :=
  - b12 * b23 * b34 * b41 - b12 * b24 * b31 * b43 - b12 * b24 * b34 * b41 * b43
  + b13 * b21 * b34 * b42 + b13 * b24 * b32 * b41 + b13 * b24 * b34 * b41 * b42
  + b14 * b21 * b32 * b43 + b14 * b21 * b34 * b42 * b43
  - b14 * b23 * b31 * b42 - b14 * b23 * b34 * b41 * b42
  - b14 * b24 * b31 * b42 * b43 + b14 * b24 * b32 * b41 * b43

/-- **R³×ℤ algebraic closure of the antisymmetrised XFP 3-form**
(Companion 1, `verify_t4_companion.py`).

The closure condition `D₁F₂₃ − D₂F₁₃ + D₃F₁₂ − Δ₄F₁₂₃ = 0` holds as a rational
function identity in the twelve rotation coefficients `β_{ij}`.

`D₁F₂₃`, `D₂F₁₃`, `D₃F₁₂` are the rational (pure-β) parts of the direction-k Lie
derivatives of the face densities, extracted by the SymPy audit after all 18 formal
log-coefficient polynomials are verified to vanish; `Δ₄F₁₂₃` is the discrete
difference of the continuous face density.

Hypotheses `hb14, hb24, hb34, hb41, hb42, hb43` are the nonvanishing conditions
on the six rotation coefficients appearing as denominators after `cancel`. -/
theorem darboux_semiDiscrete_closure_zero
    (b12 b13 b21 b23 b31 b32 b14 b41 b24 b42 b34 b43 : K)
    (hb14 : b14 ≠ 0) (hb24 : b24 ≠ 0) (hb34 : b34 ≠ 0)
    (hb41 : b41 ≠ 0) (hb42 : b42 ≠ 0) (hb43 : b43 ≠ 0) :
    D₁F₂₃ b12 b13 b14 b21 b23 b24 b31 b32 b34 b41 b42 b43
    - D₂F₁₃ b12 b13 b14 b21 b23 b24 b31 b32 b34 b41 b42 b43
    + D₃F₁₂ b12 b13 b14 b21 b23 b24 b31 b32 b34 b41 b42 b43
    - Δ₄F₁₂₃ b12 b13 b14 b21 b23 b24 b31 b32 b34 b41 b42 b43 = 0 := by
  unfold D₁F₂₃ D₂F₁₃ D₃F₁₂ Δ₄F₁₂₃
  field_simp [hb14, hb24, hb34, hb41, hb42, hb43]
  ring

end Closure_R3Z

end IntegrableSystems.Variational.VBKP.DarbouxSemiDiscrete
