# Local Rigidity of Eight-Point BKP Multiforms and Uniqueness for Lattice KP

Standalone Lean 4 (`v4.36.0`, Mathlib-only, Palomar Registry format) formalization accompanying the manuscript `paper/lagrangian-multiforms-kp-bkp.pdf`.

## Verified Flagship Theorems (`Challenge.lean` / `Solution.lean`)

All trusted definitions and target statements live in the standalone Mathlib-only file `Challenge.lean` and are proved unconditionally in `Solution.lean` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero custom axioms, zero `native_decide`):

1. **`VBKPChallenge.thm_holomorphic_conjectureH_at_star`** — Local analytic closure-only exactness at the single germ `a*` for constant on-shell closure (single-germ case of Theorem 7.2; Theorem 7.2's Zariski-open neighborhood `U_cl` around `a*` is a paper proof/computation not formalized here, and extending to arbitrary regular torus germs remains open).
2. **`VBKPChallenge.thm_holomorphic_conjectureH_zero_at_star`** — Literal local analytic exactness at the single germ `a*` when on-shell closure vanishes (single-germ case of Theorem 7.2).
3. **`VBKPChallenge.thm_holomorphic_stencil_exactness`** — Holomorphic top-degree (degree-3) four-cube off-shell stencil exactness for zero alternating sum `d_top M = 0` (degree-3 zero-sum part of Proposition 3.2; lower degrees 0–2 and the constant off-shell sum `C` variant are paper proofs / outside the compared declaration).
4. **`VBKPChallenge.thm_bkp_star_charts_at_star`** — All sixteen biholomorphic BKP star charts and 64 seven-coordinate face-projection submersions at `a*` (Section 2).

The library (`VBKPLagrangianMultiforms.lean`) additionally proves holomorphic Miwa cell rigidity (`Analytic.holomorphic_miwa_cell_rigidity`), holomorphic BKP eight-point corner rigidity at the constant solution `tau = 1` (`Analytic.holomorphic_bkp_corner_rigidity`), holomorphic strictly 3D planar-EL rigidity at the constant solution `tau = 1` (`Analytic.holomorphic_planar_el_rigidity`), holomorphic four-cube KP uniqueness at the specified rational torus point `FormalKPCharts.point` assuming holomorphic reference densities (`Analytic.holomorphic_kp_4cube_uniqueness`), a formal-series variational census at specified base points and chart hypotheses (`FormalBKPCharts.lean` at constant `1`, `FormalEdgeQuadricCharts.lean` for `E(1,1,0)` and `E(1,-1,1)` at constant `1`, `FormalEdgeQuadricGauge.lean` at one explicit gauge-transported torus point per nonzero `r`, and `FormalRigidityUnconditional.lean` for general Miwa-type quadrics assuming star charts, corner locality, and square descent; `VBKPAxiomAudit.lean`: 8,430 declarations across 209 modules), and Phase A moving-center rigidity ingredients on the representative shared square `{0,1,2,3}` (`CoupledCubicMinor.lean` and `ProportionalLocus.lean`, outside `comparator.json`, independently verified with `con-ron`).

## Verification

```bash
python3 scripts/check-lean-sources.py .
ruby scripts/validate-formalization.rb formalization.yaml
bash scripts/verify-comparator.sh
```
