module

public import IntegrableSystems.Variational.VBKP.FormalKPPrimitive
public import IntegrableSystems.Variational.VBKP.FormalKPCharts

/-!
# Density-level KP four-cube uniqueness

The formal LNQ primitive is constructed in `FormalKPPrimitive`. Combining it
with the explicit KP charts gives density decomposition from just the fourteen
active equations, over every characteristic-zero field at the specified rational
torus point. The equation-square remainder and jointly active support are exact.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace FormalKPPrimitive

open Finset MvPowerSeries FormalOctahedron FormalKP

variable {K : Type*} [Field K] [CharZero K]

/-- The freedom in the choice of a reference density consists of a constant and
an equation square. This also applies to choices produced by other constructions. -/
theorem reference_choice_difference (D : CellData K) (f : Fin 8)
    (P : Series K)
    (hP : ∀ i, D.equation f ∣ pderiv i P - reference (D.kappa f) i) :
    ∃ (b : K) (g : Series K),
      P - density D f = C b + D.equation f ^ 2 * g := by
  apply constraint_square_division (D.normalized f)
  intro i
  have h := (hP i).sub (density_derivative D f i)
  simpa only [map_sub, sub_sub_sub_cancel_right] using h

/-- Replacing the chosen density by another representative preserves its
LNQ derivative classes after adding an arbitrary constraint-square term. -/
theorem density_add_square_derivative (D : CellData K) (f : Fin 8)
    (b : K) (g : Series K) (i : Fin 6) :
    D.equation f ∣ pderiv i (density D f + C b + D.equation f ^ 2 * g) -
      reference (D.kappa f) i := by
  have hsq : D.equation f ∣ pderiv i (D.equation f ^ 2 * g) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_pow]
    refine dvd_add ?_ ?_
    · exact (dvd_pow_self _ (by decide : 2 ≠ 0)).mul_right _
    · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      exact (dvd_mul_left _ _).mul_right _ |>.mul_left _
  simpa only [map_add, pderiv_C, add_zero, add_sub_right_comm] using
    (density_derivative D f i).add hsq

/-- The primitive realizes the reference derivative block in every solution chart. -/
theorem density_in_chart (D : CellData K) (A : Coordinates D)
    (T : StarCharts (K := K))
    (hsol : ∀ v f, T.pull v (A.embed f (D.equation f)) = 0)
    (f : Fin 8) (v : Fin 16) :
    T.pull v (pderiv (vertex v) (A.embed f (density D f))) =
      T.pull v (referenceGlobal f v) := by
  have h := representative_in_chart D A T (density D)
    (fun f ↦ reference (D.kappa f)) hsol (density_derivative D) f v
  simpa only [globalForm, A.reference_identity] using h

/-- The constructed reference densities satisfy all fourteen active corner
equations, since the global reference blocks cancel identically. -/
theorem density_corners (D : CellData K) (A : Coordinates D)
    (T : StarCharts (K := K))
    (hsol : ∀ v f, T.pull v (A.embed f (D.equation f)) = 0) (v : Fin 16) :
    T.pull v (∑ f, (kpFaceEps f : K) •
      pderiv (vertex v) (A.embed f (density D f))) = 0 := by
  simp only [map_sum, map_smul, density_in_chart D A T hsol]
  have h := congrArg (T.pull v) (referenceGlobal_corner (K := K) v)
  simpa only [map_sum, map_smul, map_zero] using h

/-- Density recovery for geometric KP charts with the reference primitive
constructed internally. There is no primitive-realization hypothesis. -/
theorem density_decomposition (D : CellData K) (A : Coordinates D)
    (T : StarCharts (K := K)) (G : SeparationCharts D A T)
    (L : Fin 8 → Series K)
    (hsol : ∀ v f, T.pull v (A.embed f (D.equation f)) = 0)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → T.pull v
      (∑ f, (kpFaceEps f : K) • pderiv (vertex v) (A.embed f (L f))) = 0) :
    ∃ (c : K) (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, A.embed f (L f) = c • A.embed f (density D f) +
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        (A.embed f (D.equation f)) ^ 2 * A.embed f (g f) := by
  exact formalKP_four_cube_density_decomposition D A T G L (density D)
    hsol (density_derivative D) hc

/-- The complete density decomposition, retaining the derivative representatives
that witness the intrinsic, choice-independent LNQ scalar. -/
def DensityDecomposition (D : CellData K) (A : Coordinates D)
    (L : Fin 8 → Series K) (c : K) : Prop :=
  ∃ q : Fin 8 → Fin 6 → Series K,
    (∀ f, Supported (q f)) ∧
    (∀ f i, D.equation f ∣ pderiv i (L f) - q f i) ∧
    Decomposition D A q c ∧
    ∃ (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, A.embed f (L f) = c • A.embed f (density D f) +
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        (A.embed f (D.equation f)) ^ 2 * A.embed f (g f)

/-- Any two density decompositions have the same scalar, even when their
supported extensions and all their primitives were chosen independently. -/
theorem density_scalar_unique (D : CellData K) (A : Coordinates D)
    (L : Fin 8 → Series K) {c d : K}
    (hc : DensityDecomposition D A L c) (hd : DensityDecomposition D A L d) : c = d := by
  obtain ⟨q, hs, hq, hqd, _⟩ := hc
  obtain ⟨r, ht, hr, hrd, _⟩ := hd
  exact intrinsic_scalar_unique D A L q r hs ht hq hr hqd hrd

/-- The full density decomposition has exactly the scalar singled out by the
supported-extension theorem. All auxiliary choices are quantified independently. -/
theorem density_decomposition_unique (D : CellData K) (A : Coordinates D)
    (T : StarCharts (K := K)) (G : SeparationCharts D A T)
    (L : Fin 8 → Series K)
    (hsol : ∀ v f, T.pull v (A.embed f (D.equation f)) = 0)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → T.pull v
      (∑ f, (kpFaceEps f : K) • pderiv (vertex v) (A.embed f (L f))) = 0) :
    ∃! c : K, DensityDecomposition D A L c := by
  obtain ⟨c, ⟨q, hs, hq, hd⟩, _⟩ :=
    formalKP_four_cube_uniqueness D A T G L hsol hc
  obtain ⟨m, b, g, hm, he⟩ := density_recovery D A q c L (density D)
    hd hq (density_derivative D)
  have h : DensityDecomposition D A L c := ⟨q, hs, hq, hd, m, b, g, hm, he⟩
  exact ⟨c, h, fun d hd ↦ density_scalar_unique D A L hd h⟩

/-- Concrete reference densities at the rational KP torus point. -/
abbrev concreteDensity : Fin 8 → Series K := density FormalKPCharts.data

/-- No chart or reference primitive remains to be supplied at the concrete point. -/
theorem concreteDensity_derivative (f : Fin 8) (i : Fin 6) :
    (FormalKPCharts.data (K := K)).equation f ∣ pderiv i (concreteDensity (K := K) f) -
      reference (FormalKPCharts.kappa f) i :=
  density_derivative FormalKPCharts.data f i

/-- The explicitly constructed charts make the concrete reference stationary. -/
theorem concreteDensity_corners (v : Fin 16) :
    FormalKPCharts.pull v (∑ f, (kpFaceEps f : K) •
      pderiv (vertex v) (FormalKPCharts.embed f (concreteDensity (K := K) f))) = 0 :=
  density_corners FormalKPCharts.data FormalKPCharts.coordinates
    FormalKPCharts.charts FormalKPCharts.pull_solution v

/-- Concrete local derivatives realize the ambient reference in every star chart. -/
theorem concreteDensity_in_chart (f : Fin 8) (v : Fin 16) :
    FormalKPCharts.pull v
      (pderiv (vertex v) (FormalKPCharts.embed f (concreteDensity (K := K) f))) =
        FormalKPCharts.pull v (referenceGlobal f v) :=
  density_in_chart FormalKPCharts.data FormalKPCharts.coordinates
    FormalKPCharts.charts FormalKPCharts.pull_solution f v

/-- Any other local realization at the concrete point differs by exactly the
allowed constant and constraint-square ambiguity. -/
theorem concrete_reference_choice_difference (f : Fin 8) (P : Series K)
    (hP : ∀ i, (FormalKPCharts.data (K := K)).equation f ∣
      pderiv i P - reference (FormalKPCharts.kappa f) i) :
    ∃ (b : K) (g : Series K), P - concreteDensity (K := K) f =
      C b + (FormalKPCharts.data (K := K)).equation f ^ 2 * g :=
  reference_choice_difference FormalKPCharts.data f P hP

end FormalKPPrimitive

open FormalKPPrimitive FormalOctahedron FormalKP MvPowerSeries in
/-- **Concrete formal density-level KP four-cube decomposition.**
At the specified rational torus point, the fourteen active equations on arbitrary
six-variable face densities imply one common LNQ reference density block, one
jointly active horizontal coboundary, face constants and face-equation squares.
The reference densities, charts and every separation condition are constructed.
The result is formal and makes no convergence assertion. -/
theorem formalKP_four_cube_density_decomposition_concrete
    {K : Type*} [Field K] [CharZero K] (L : Fin 8 → Series K)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → FormalKPCharts.pull v
      (∑ f, (kpFaceEps f : K) •
        pderiv (vertex v) (FormalKPCharts.embed f (L f))) = 0) :
    ∃ (c : K) (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, FormalKPCharts.embed f (L f) =
        c • FormalKPCharts.embed f (concreteDensity (K := K) f) +
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        (FormalKPCharts.embed f ((FormalKPCharts.data (K := K)).equation f)) ^ 2 *
          FormalKPCharts.embed f (g f) := by
  exact density_decomposition FormalKPCharts.data FormalKPCharts.coordinates
    FormalKPCharts.charts FormalKPCharts.separation L FormalKPCharts.pull_solution hc

open FormalKPPrimitive FormalOctahedron FormalKP MvPowerSeries in
/-- The concrete density decomposition retains the unique intrinsic LNQ scalar,
including its independently chosen supported derivative representatives. -/
theorem formalKP_four_cube_density_uniqueness_concrete
    {K : Type*} [Field K] [CharZero K] (L : Fin 8 → Series K)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → FormalKPCharts.pull v
      (∑ f, (kpFaceEps f : K) •
        pderiv (vertex v) (FormalKPCharts.embed f (L f))) = 0) :
    ∃! c : K, DensityDecomposition FormalKPCharts.data FormalKPCharts.coordinates L c := by
  exact density_decomposition_unique FormalKPCharts.data FormalKPCharts.coordinates
    FormalKPCharts.charts FormalKPCharts.separation L FormalKPCharts.pull_solution hc

end IntegrableSystems.Variational.VBKP

end
