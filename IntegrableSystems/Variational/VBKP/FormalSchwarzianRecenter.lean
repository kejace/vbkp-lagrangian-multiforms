module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianStarSwap
public import IntegrableSystems.Variational.VBKP.FormalSchwarzianOrigin

/-!
# All Schwarzian star charts from a single centered solution

Moving the center across one edge exchanges three distance-two vertices with
their distance-three partners. Each exchange uses a different incident face.
The six other vertices of that face remain in the free list at every stage.
The single-coordinate inverse from `FormalSchwarzianStarSwap` therefore applies
three times, after which a permutation restores the standard free-slot order.

Iterating edge moves reaches every vertex. Thus a single centered assignment
at vertex zero, solving the eight faces and fixing the eleven free deviations,
constructs the entire `FormalSchwarzianGluing.Charts` interface. The existing
cleared-equation corner no-go is then specialized to these charts.
There is no hypothesis about completion at other vertices or convergence.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianRecenter

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (free slot)
open FormalSchwarzianStarSwap (Assignment Exchange)

variable {K : Type*} [Field K]

/-- Flip exactly one bit of a geometric cube vertex. -/
def flip (v : CubeVertex) (d : Fin 4) : CubeVertex :=
  fun j ↦ if j = d then !(v j) else v j

/-- The three pair slots missing the bit being flipped. Slots zero through
four are the center and its four neighbors; slots five through ten are pairs. -/
def swapIndex (d : Fin 4) (t : Fin 3) : Fin 11 :=
  ![![8, 9, 10], ![6, 7, 10], ![5, 7, 9], ![5, 6, 8]] d t

/-- The ordered free list after the first `n` of the three exchanges. Each
replacement adds the flipped bit to the corresponding old distance-two vertex. -/
def stage (v : CubeVertex) (d : Fin 4) (n : ℕ) : Fin 11 → CubeVertex :=
  fun i ↦ if ∃ t : Fin 3, t.val < n ∧ swapIndex d t = i
    then flip (free v i) d else free v i

/-- Before the first exchange the standard free list is unchanged. -/
theorem stage_zero (v : CubeVertex) (d : Fin 4) : stage v d 0 = free v := by
  funext i
  simp [stage]

/-- Advancing one stage is a single list-entry replacement. This finite cube
identity is independent of the coefficient field and of the equations. -/
theorem stage_step : ∀ (v : CubeVertex) (d : Fin 4) (t : Fin 3),
    Function.update (stage v d t.val) (swapIndex d t)
      (flip (free v (swapIndex d t)) d) = stage v d (t.val + 1) := by
  decide +kernel

/-- The two exchanged vertices lie on one face. Every other vertex of that
face remains free, at an index different from the exchanged index. -/
theorem stage_geometry : ∀ (v : CubeVertex) (d : Fin 4) (t : Fin 3),
    ∃ (f p q : Fin 8), p ≠ q ∧
      stage v d t.val (swapIndex d t) = slot f p ∧
      flip (free v (swapIndex d t)) d = slot f q ∧
      ∀ j : Fin 8, j ≠ p → j ≠ q →
        ∃ k : Fin 11, k ≠ swapIndex d t ∧ stage v d t.val k = slot f j := by
  decide +kernel

/-- Package the finite geometry for the algebraic single-exchange theorem. -/
def stageExchange (v : CubeVertex) (d : Fin 4) (t : Fin 3) :
    Exchange (stage v d t.val) (swapIndex d t)
      (flip (free v (swapIndex d t)) d) := Classical.choice (by
  obtain ⟨f, p, q, hpq, hp, hq, hr⟩ := stage_geometry v d t
  exact ⟨⟨f, p, q, hpq, hp, hq, hr⟩⟩)

/-- All three replacements leave an injective ordered free list. -/
theorem final_injective : ∀ (v : CubeVertex) (d : Fin 4),
    Function.Injective (stage v d 3) := by
  decide +kernel

/-- After the three exchanges the list has precisely the radius-two vertices
around the neighboring center, possibly in a different order. -/
theorem final_membership : ∀ (v : CubeVertex) (d : Fin 4) (w : CubeVertex),
    (∃ i, stage v d 3 i = w) ↔ ∃ i, free (flip v d) i = w := by
  decide +kernel

/-- Equality of the final and neighboring free ranges, as sets of vertices. -/
theorem final_range (v : CubeVertex) (d : Fin 4) :
    Set.range (stage v d 3) = Set.range (free (flip v d)) := by
  ext w
  exact final_membership v d w

/-- One stage of the edge move, with its inverse constructed from the actual
face slopes. No additional solution, locality, or invertibility input is used. -/
def advance (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (v : CubeVertex) (d : Fin 4) (t : Fin 3)
    (A : Assignment x (stage v d t.val)) :
    Assignment x (stage v d (t.val + 1)) := by
  have B := FormalSchwarzianStarSwap.swap x hx (stage v d t.val) A
    (swapIndex d t) (flip (free v (swapIndex d t)) d) (stageExchange v d t)
  rw [stage_step] at B
  exact B

/-- Recenter a solution assignment across one edge. The three unit-coordinate
exchanges are followed by a permutation of the eleven independent variables. -/
theorem neighbor (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (v : CubeVertex) (d : Fin 4) (A : Assignment x (free v)) :
    Nonempty (Assignment x (free (flip v d))) := by
  have A₀ : Assignment x (stage v d 0) := by simpa only [stage_zero] using A
  have A₁ := advance x hx v d 0 A₀
  have A₂ := advance x hx v d 1 A₁
  have A₃ := advance x hx v d 2 A₂
  exact FormalSchwarzianStarSwap.assignment_of_range x (stage v d 3)
    (free (flip v d)) (final_injective v d) (free (flip v d)).injective
    (final_range v d) A₃

/-- The zero vertex, whose deviations are the given starting chart. -/
def zero : CubeVertex := fun _ ↦ false

/-- A fixed finite edge path from zero to the requested vertex. -/
def path (v : CubeVertex) : List (Fin 4) := [0, 1, 2, 3].filter (fun d ↦ v d)

/-- The chosen path ends at its requested center. -/
theorem path_endpoint : ∀ v : CubeVertex, (path v).foldl flip zero = v := by
  decide +kernel

/-- Edge recentering iterates along an arbitrary finite path. -/
theorem along_path (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (ds : List (Fin 4)) (v : CubeVertex) (A : Assignment x (free v)) :
    Nonempty (Assignment x (free (ds.foldl flip v))) := by
  induction ds generalizing v with
  | nil => exact ⟨A⟩
  | cons d ds ih =>
    obtain ⟨B⟩ := neighbor x hx v d A
    exact ih (flip v d) B

/-- One centered solution at zero supplies an assignment at every vertex. -/
theorem assignments (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (A : Assignment x (free zero)) (v : CubeVertex) :
    Nonempty (Assignment x (free v)) := by
  have h := along_path x hx (path v) zero A
  rw [path_endpoint] at h
  exact h

/-- The substitution pullback associated to a centered assignment. -/
def pull {x : Fin 16 → K} {b : Fin 11 → CubeVertex} (A : Assignment x b) :
    Ambient K →ₐ[K] FormalCorner.Star K :=
  substAlgHom (hasSubst_of_constantCoeff_zero A.centered)

/-- Fixing the eleven variables fixes all series in them, in every degree. -/
theorem pull_free {x : Fin 16 → K} {v : CubeVertex}
    (A : Assignment x (free v)) (R : FormalCorner.Star K) :
    pull A (rename (free v) R) = R := by
  rw [pull, substAlgHom_apply, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp (free v))
      (hasSubst_of_constantCoeff_zero A.centered)]
  simp only [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero A.centered),
    A.fixes, subst_self, id_eq]

/-- Solving the actual faces annihilates the normalized embedded equations. -/
theorem pull_solution (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    {b : Fin 11 → CubeVertex} (A : Assignment x b) (f : Fin 8) :
    pull A (FormalSchwarzianGluing.embed x f
      (FormalSchwarzianGluing.equation x f)) = 0 := by
  rw [FormalSchwarzianGluing.embed_equation x hx]
  rw [pull, substAlgHom_apply]
  have hs := hasSubst_of_constantCoeff_zero A.centered
  simpa only [FormalSchwarzianCell.cleared, subst_sub hs, subst_mul hs,
    subst_add hs, subst_C, subst_X hs] using A.solves f

/-- Construct all sixteen solution charts from the one input chart at zero. -/
def charts (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (A : Assignment x (free zero)) : FormalSchwarzianGluing.Charts x hx where
  pull v := pull (Classical.choice (assignments x hx A v))
  free_identity v R := pull_free (Classical.choice (assignments x hx A v)) R
  solution v f := pull_solution x hx (Classical.choice (assignments x hx A v)) f

/-- The chart-existence obligation reduces to a single centered assignment
solving the eight cleared faces and fixing the eleven free deviations at zero. -/
theorem charts_nonempty (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (A : Assignment x (free zero)) :
    Nonempty (FormalSchwarzianGluing.Charts x hx) := ⟨charts x hx A⟩

/-- At zero the geometric free list is precisely the established eleven
bitmask labels, with the same parameter order as a completion formula. -/
theorem zero_free : ∀ i : Fin 11,
    free zero i = FormalBKPCharts.vertex (bkpStarVertex i) := by
  decide +kernel

/-- Convert a single bitmask-indexed variable assignment into the input of
recentring. The three inputs are centeredness, the eleven free identities,
and the eight actual cleared equations; no other charts are assumed. -/
def indexedAssignment (x : Fin 16 → K) (a : Fin 16 → FormalCorner.Star K)
    (ha : ∀ n, constantCoeff (a n) = 0)
    (hf : ∀ i, a (bkpStarVertex i) = X i)
    (hs : ∀ f, FormalSchwarzianCell.cleared
      (fun j ↦ C (FormalSchwarzianEight.face x f j) + a (faceVerts f j)) = 0) :
    Assignment x (free zero) where
  val w := a (FormalBKPCharts.vertexEquiv.symm w)
  centered w := ha _
  fixes i := by
    rw [zero_free]
    change a (FormalBKPCharts.vertexEquiv.symm
      (FormalBKPCharts.vertexEquiv (bkpStarVertex i))) = X i
    rw [Equiv.symm_apply_apply]
    exact hf i
  solves f := by
    simpa only [FormalSchwarzianEight.slots_eq,
      show ∀ n, FormalBKPCharts.vertexEquiv.symm (FormalBKPCharts.vertex n) = n
        from FormalBKPCharts.vertexEquiv.symm_apply_apply] using hs f

/-- Direct chart constructor for a bitmask-indexed centered solution at zero.
It is independent of any particular formula used to obtain that solution. -/
def chartsOfVariables (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (a : Fin 16 → FormalCorner.Star K) (ha : ∀ n, constantCoeff (a n) = 0)
    (hf : ∀ i, a (bkpStarVertex i) = X i)
    (hs : ∀ f, FormalSchwarzianCell.cleared
      (fun j ↦ C (FormalSchwarzianEight.face x f j) + a (faceVerts f j)) = 0) :
    FormalSchwarzianGluing.Charts x hx :=
  charts x hx (indexedAssignment x a ha hf hs)

/-- The existing cleared corner no-go, now assuming only the single centered
solution assignment at zero. The density input is the actual sixteen corner
equations for the constructed charts. -/
theorem corner_no_go_cleared [CharZero K]
    (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (A : Assignment x (free zero)) (L : Fin 8 → FormalCell.Series K)
    (hc : FormalSchwarzianGluing.CornerEquations x hx (charts x hx A) L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, FormalSchwarzianGluing.embed x f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (FormalSchwarzianCell.cleared (fun i ↦
            C (FormalSchwarzianEight.face x f i) + X (slot f i))) ^ 2 *
              FormalSchwarzianGluing.embed x f (g f) :=
  FormalSchwarzianGluing.corner_no_go_cleared x hx (charts x hx A) L hc

variable [CharZero K]

/-- All sixteen charts at a single base point. The zero-vertex assignment
comes from formal completion; the other charts use invertible exchanges. -/
def solutionCharts (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x) :
    FormalSchwarzianGluing.Charts x hx :=
  chartsOfVariables x hx (FormalSchwarzianOrigin.chartVariables x)
    (FormalSchwarzianOrigin.chartVariables_constant hx)
    (FormalSchwarzianOrigin.chartVariables_free x)
    (FormalSchwarzianOrigin.chartVariables_solution hx)

/-- **Formal Schwarzian corner no-go on the nonempty simultaneous open.**
At any point of this locus, the sixteen corner equations in the constructed
charts suffice. The eight slope-normalized local densities share a single
square-supported primitive; the remainders use the translated cleared equations. -/
theorem schwarzian_corner_no_go (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)
    (L : Fin 8 → FormalCell.Series K)
    (hc : FormalSchwarzianGluing.CornerEquations x hx (solutionCharts x hx) L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, FormalSchwarzianGluing.embed x f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (FormalSchwarzianCell.cleared (fun i ↦
            C (FormalSchwarzianEight.face x f i) + X (slot f i))) ^ 2 *
              FormalSchwarzianGluing.embed x f (g f) :=
  FormalSchwarzianGluing.corner_no_go_cleared x hx (solutionCharts x hx) L hc

end IntegrableSystems.Variational.VBKP.FormalSchwarzianRecenter
