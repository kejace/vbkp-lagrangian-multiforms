# Local Rigidity of Eight-Point BKP Multiforms and Uniqueness for Lattice KP

Standalone Lean 4 (`v4.36.0`, Mathlib-only, Palomar Registry format) formalization accompanying the manuscript `paper/lagrangian-multiforms-kp-bkp.pdf`.

## Verified Flagship Theorems (`Challenge.lean` / `Solution.lean`)

All trusted definitions and target statements live in the standalone Mathlib-only file `Challenge.lean` and are proved unconditionally in `Solution.lean` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero custom axioms, zero `native_decide`):

1. **`VBKPChallenge.thm_holomorphic_conjectureH_at_star`** — Unconditional local holomorphic closure-only exactness (Conjecture H, Theorem 7.2) at the rational BKP witness `a*` for constant on-shell closure.
2. **`VBKPChallenge.thm_holomorphic_conjectureH_zero_at_star`** — Literal local holomorphic exactness (Theorem 7.2) at `a*` when on-shell closure vanishes.
3. **`VBKPChallenge.thm_holomorphic_stencil_exactness`** — Holomorphic four-cube off-shell stencil exactness (Proposition 3.2).
4. **`VBKPChallenge.thm_bkp_star_charts_at_star`** — All sixteen biholomorphic BKP star charts and 64 seven-coordinate face-projection submersions at `a*` (Section 2).

The library (`VBKPLagrangianMultiforms.lean`) additionally proves holomorphic Miwa cell rigidity (`Analytic.holomorphic_miwa_cell_rigidity`), holomorphic BKP eight-point corner rigidity (`Analytic.holomorphic_bkp_corner_rigidity`), holomorphic strictly 3D planar-EL rigidity (`Analytic.holomorphic_planar_el_rigidity`), holomorphic four-cube KP uniqueness at the specified rational torus point `FormalKPCharts.point` assuming holomorphic reference densities (`Analytic.holomorphic_kp_4cube_uniqueness`), Phase A moving-center rigidity ingredients on the representative shared square `{0,1,2,3}` (`CoupledCubicMinor.lean` and `ProportionalLocus.lean`, outside `comparator.json`, independently verified with `con-ron`), and the complete formal-series variational census (`VBKPAxiomAudit.lean`: 8,430 declarations across 209 modules).

## Verification

```bash
python3 scripts/check-lean-sources.py .
ruby scripts/validate-formalization.rb formalization.yaml
bash scripts/verify-comparator.sh
```
