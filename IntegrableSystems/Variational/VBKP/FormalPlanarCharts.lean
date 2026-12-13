module

public import IntegrableSystems.Variational.VBKP.FormalPlanarELNoGo
public import IntegrableSystems.Variational.VBKP.FormalBKPCharts

/-!
# Concrete formal planar BKP chart at the constant solution

The nineteen non-corner deviations in `{-1,0,1}³` are independent variables.
Each of the eight outer corners belongs to just one cube. Reflecting that cube
about the central site puts its missing corner in slot `123`, where BKP gives
`τ₁₂₃ = (τ₁ τ₂₃ - τ₂ τ₁₃ + τ₃ τ₁₂) / τ₀`. The common denominator has constant
coefficient one, and its formal inverse is specified by `invOfUnit`.

The equation and density use physical deviations from `τ ≡ 1`, with local slots
`0,1,2,3,12,13,23,123`. Diagonal normalization is used only to supply the Miwa
data for the existing planar rigidity theorem. All chart laws, including locality,
are proved here independently of the density. The conclusion concerns arbitrary
formal densities at this single constant solution; it asserts no convergence.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace FormalPlanarCharts

open Finset MvPowerSeries

noncomputable section

variable {K : Type*} [Field K]

/-- The central site, retained as one of the nineteen independent coordinates. -/
def centre : FormalGrid3 := ⟨(1, 1, 1), by decide⟩

/-- The cube owning an outer corner; its values at other grid sites are unused. -/
def cornerCube (v : Grid3) : CubeIdx :=
  (if v.1 = 0 then 0 else 1, if v.2.1 = 0 then 0 else 1,
    if v.2.2 = 0 then 0 else 1)

/-- Reflect local slots so that slot zero is the grid centre in cube `c`. -/
def reflectedSlot (c : CubeIdx) (i : Fin 8) : Fin 8 :=
  cubeSlot (if c.1 = 1 then (cubeCoords i).1 else 1 - (cubeCoords i).1,
    if c.2.1 = 1 then (cubeCoords i).2.1 else 1 - (cubeCoords i).2.1,
    if c.2.2 = 1 then (cubeCoords i).2.2 else 1 - (cubeCoords i).2.2)

/-- The local reflection is its own inverse on all eight slots. -/
theorem reflectedSlot_involutive : ∀ c : CubeIdx,
    Function.Involutive (reflectedSlot c) := by
  change ∀ c i, reflectedSlot c (reflectedSlot c i) = i
  decide

/-- The first seven reflected slots are precisely the existing free cube coordinates. -/
theorem reflectedSlot_free : ∀ c : CubeIdx, ∀ i : Fin 7,
    shiftCube c (reflectedSlot c i.castSucc) = (formalPlanarCubeSlot c i).val := by
  decide

/-- Reflected slot seven is the outer corner of its cube. -/
theorem reflectedSlot_far : ∀ c : CubeIdx,
    reflectedSlot c 7 = FormalPlanar.farSlot c := by decide

/-- Each outer corner is recovered from its owning cube and its far slot. -/
theorem cornerCube_reconstruct : ∀ v : Grid3, isCorner v = true →
    shiftCube (cornerCube v) (FormalPlanar.farSlot (cornerCube v)) = v := by decide

/-- The far vertex is a corner belonging to the given cube. -/
theorem far_geometry : ∀ c : CubeIdx,
    isCorner (shiftCube c (FormalPlanar.farSlot c)) = true ∧
      cornerCube (shiftCube c (FormalPlanar.farSlot c)) = c := by decide

/-- Every cube's reflected slot zero is the same independent central coordinate. -/
theorem free_zero : ∀ c : CubeIdx, formalPlanarCubeSlot c 0 = centre := by decide

/-- The reflected seven-slot coordinates lie in the required cube stencil. -/
theorem free_mem_stencil (c : CubeIdx) (i : Fin 7) :
    formalPlanarCubeSlot c i ∈ formalPlanarStencil c := by
  rw [(formalPlanarCubeSlot_stencil c).1]
  exact mem_image.mpr ⟨i, mem_univ _, rfl⟩

/-- In particular, the central variable belongs to every cube stencil. -/
theorem centre_mem_stencil (c : CubeIdx) : centre ∈ formalPlanarStencil c := by
  rw [← free_zero c]
  exact free_mem_stencil c 0

/-- The unnormalized BKP equation, expanded in physical deviations from one. -/
def equation : FormalPlanar.Cell K :=
  FormalBKPCharts.quadric (fun i ↦ 1 + X i)

/-- The equation is the lattice BKP polynomial in the weight-ordered local slots. -/
theorem equation_expansion : equation (K := K) =
    (1 + X 0) * (1 + X 7) - (1 + X 1) * (1 + X 6) +
      (1 + X 2) * (1 + X 5) - (1 + X 3) * (1 + X 4) := rfl

/-- The scalar formula defining the centred equation is the library's lattice BKP
polynomial at tau one plus an arbitrary eight-slot deviation tuple. -/
theorem quadric_eq_Q_BKP (x : Fin 8 → K) :
    FormalBKPCharts.quadric (fun i ↦ 1 + x i) = Q_BKP (fun i ↦ 1 + x i) := rfl

/-- The physical equation vanishes at the constant solution. -/
theorem equation_constant : constantCoeff (equation (K := K)) = 0 := by
  simp [equation_expansion]

/-- The same nonzero signs used for the four-cube normalize the physical equation. -/
theorem equation_rescale : rescale FormalBKPCharts.slope (equation (K := K)) =
    FormalBKPCharts.equation := by
  have hX (i : Fin 8) : rescale FormalBKPCharts.slope (X i : FormalPlanar.Cell K) =
      C (FormalBKPCharts.slope i) * X i := by
    rw [rescale_eq_subst, subst_X (HasSubst.smul_X _)]
    exact smul_eq_C_mul _ _
  rw [FormalBKPCharts.equation_expansion]
  simp only [equation, FormalBKPCharts.quadric, map_sub, map_add, map_mul, map_one, hX]

/-- The concrete normalization has unit slopes and the prescribed Miwa Hessian. -/
theorem equation_normalized [CharZero K] :
    FormalCell.Normalized (rescale FormalBKPCharts.slope (equation (K := K)))
      (tripleMiwaH FormalBKPCharts.kappa) := by
  rw [equation_rescale]
  exact FormalBKPCharts.equation_normalized

/-- All four Miwa parameters at this constant solution are nonzero. -/
theorem kappa_ne (i : Fin 4) : FormalBKPCharts.kappa (K := K) i ≠ 0 := by
  fin_cases i <;> simp [FormalBKPCharts.kappa]

/-- A single reflected cube is completed by the solved far-corner formula. -/
def completion {R : Type*} [CommRing R] (x : Fin 7 → R) (u : R) : Fin 8 → R :=
  ![x 0, x 1, x 2, x 3, x 4, x 5, x 6,
    (x 1 * x 6 - x 2 * x 5 + x 3 * x 4) * u]

/-- The completion leaves all seven independent entries unchanged. -/
theorem completion_free {R : Type*} [CommRing R] (x : Fin 7 → R) (u : R)
    (i : Fin 7) : completion x u i.castSucc = x i := by
  fin_cases i <;> rfl

/-- The cube completion solves BKP over any commutative ring with `x₀ * u = 1`. -/
theorem completion_solution {R : Type*} [CommRing R] (x : Fin 7 → R) (u : R)
    (hu : x 0 * u = 1) : FormalBKPCharts.quadric (completion x u) = 0 := by
  simp [FormalBKPCharts.quadric, completion]
  linear_combination (x 1 * x 6 - x 2 * x 5 + x 3 * x 4) * hu

/-- Reflection in the first and third directions changes the overall BKP sign. -/
def reflectionSign {R : Type*} [CommRing R] (c : CubeIdx) : R :=
  if c.1 = c.2.2 then 1 else -1

/-- The reflection sign is nonzero over every nontrivial commutative ring. -/
theorem reflectionSign_ne {R : Type*} [CommRing R] [Nontrivial R] (c : CubeIdx) :
    reflectionSign (R := R) c ≠ 0 := by
  unfold reflectionSign
  split_ifs <;> simp

/-- Reflecting any local cube changes the BKP quadric only by an overall sign.
This is an identity of ring expressions, independent of chart construction. -/
theorem reflection_quadric {R : Type*} [CommRing R] (x : Fin 8 → R) (c : CubeIdx) :
    FormalBKPCharts.quadric (fun i ↦ x (reflectedSlot c i)) =
      reflectionSign c * FormalBKPCharts.quadric x := by
  rcases c with ⟨a, b, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [FormalBKPCharts.quadric, reflectedSlot, reflectionSign, cubeSlot, cubeCoords] <;>
    ring

/-- Independent tau values on the seven non-corner sites of cube `c`. -/
def initial (c : CubeIdx) (i : Fin 7) : FormalPlanar.Free K :=
  1 + X (formalPlanarCubeSlot c i)

/-- All independent tau series have constant coefficient one. -/
theorem initial_constant (c : CubeIdx) (i : Fin 7) :
    constantCoeff (initial (K := K) c i) = 1 := by simp [initial]

/-- The common central tau series, a unit with constant coefficient one. -/
def centralTau : FormalPlanar.Free K := 1 + X centre

/-- Each cube uses the same central denominator. -/
theorem initial_zero (c : CubeIdx) : initial (K := K) c 0 = centralTau := by
  simp [initial, centralTau, free_zero]

/-- Explicit formal inverse of the central tau. -/
def centralInverse : FormalPlanar.Free K := invOfUnit centralTau 1

/-- The denominator times its specified formal inverse is one. -/
theorem central_inverse : centralTau (K := K) * centralInverse = 1 := by
  apply mul_invOfUnit
  simp [centralTau]

/-- Each cube's far tau, obtained by solving its reflected BKP equation. -/
def cornerTau (c : CubeIdx) : FormalPlanar.Free K :=
  (initial c 1 * initial c 6 - initial c 2 * initial c 5 +
    initial c 3 * initial c 4) * centralInverse

/-- Each solved tau series is based at one. -/
theorem cornerTau_constant (c : CubeIdx) :
    constantCoeff (cornerTau (K := K) c) = 1 := by
  simp [cornerTau, initial_constant, centralInverse]

/-- The completed tau coordinates on all 27 grid sites. -/
def tau (v : Grid3) : FormalPlanar.Free K :=
  if h : isCorner v = false then 1 + X ⟨v, h⟩ else cornerTau (cornerCube v)

/-- The chart fixes each prescribed non-corner tau value. -/
theorem tau_free (u : FormalGrid3) : tau (K := K) u.val = 1 + X u := by
  simp [tau, u.property]

/-- The far coordinate of every cube is exactly its specified rational completion. -/
theorem tau_far (c : CubeIdx) :
    tau (K := K) (shiftCube c (FormalPlanar.farSlot c)) = cornerTau c := by
  simp [tau, (far_geometry c).1, (far_geometry c).2]

/-- All 27 tau coordinates are based at the constant solution. -/
theorem tau_constant (v : Grid3) : constantCoeff (tau (K := K) v) = 1 := by
  unfold tau
  split_ifs <;> simp [cornerTau_constant]

/-- The zero-constant deviations defining the concrete nineteen-variable chart. -/
def chartVariables (v : Grid3) : FormalPlanar.Free K := tau v - 1

/-- Every chart substitution variable has zero constant coefficient. -/
theorem chartVariables_constant (v : Grid3) :
    constantCoeff (chartVariables (K := K) v) = 0 := by
  simp [chartVariables, tau_constant]

/-- The concrete chart fixes all nineteen independent deviation variables. -/
theorem chartVariables_free (u : FormalGrid3) :
    chartVariables (K := K) u.val = X u := by
  simp [chartVariables, tau_free]

/-- In reflected local slots, each grid cube is exactly its seven-variable completion. -/
theorem tau_cube (c : CubeIdx) (i : Fin 8) :
    tau (K := K) (shiftCube c (reflectedSlot c i)) =
      completion (initial c) centralInverse i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change tau (shiftCube c (reflectedSlot c 7)) = completion (initial c) centralInverse 7
    rw [reflectedSlot_far, tau_far]
    rfl
  · rw [reflectedSlot_free, tau_free, completion_free]
    rfl

/-- The reflected completed coordinates solve their cube equation. -/
theorem tau_reflected_solution (c : CubeIdx) :
    FormalBKPCharts.quadric (fun i ↦ tau (K := K) (shiftCube c (reflectedSlot c i))) =
      0 := by
  simp only [tau_cube]
  apply completion_solution
  rw [initial_zero]
  exact central_inverse

/-- All eight physical, unreflected BKP equations vanish on the concrete chart. -/
theorem tau_solution (c : CubeIdx) :
    FormalBKPCharts.quadric (fun i ↦ tau (K := K) (shiftCube c i)) = 0 := by
  have h := reflection_quadric (fun i ↦ tau (K := K) (shiftCube c i)) c
  rw [tau_reflected_solution] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (reflectionSign_ne c)

/-- Substitution of the centred chart coordinates solves the physical cube equation. -/
theorem chartVariables_solution (c : CubeIdx) :
    subst (chartVariables (K := K) ∘ shiftCube c) (equation (K := K)) = 0 := by
  let h := hasSubst_of_constantCoeff_zero
    (fun i ↦ chartVariables_constant (K := K) (shiftCube c i))
  let φ := substAlgHom (R := K) h
  have hX (i : Fin 8) : φ (1 + X i) = tau (shiftCube c i) := by
    rw [map_add, map_one,
      show φ (X i) = chartVariables (shiftCube c i) from substAlgHom_X _ i]
    simp [chartVariables]
  change subst (fun i ↦ chartVariables (shiftCube c i)) equation = 0
  rw [← substAlgHom_apply (R := K) h]
  change φ equation = 0
  simpa only [equation, FormalBKPCharts.quadric, map_sub, map_add, map_mul, hX] using
    tau_solution (K := K) c

/-- Outside a cube stencil, all seven independent tau values have zero derivative. -/
theorem initial_derivative (c : CubeIdx) (i : Fin 7) (w : FormalGrid3)
    (hw : w ∉ formalPlanarStencil c) : pderiv w (initial (K := K) c i) = 0 := by
  have hi : formalPlanarCubeSlot c i ≠ w := by
    intro h
    exact hw (h ▸ free_mem_stencil c i)
  simp [initial, pderiv_X_of_ne hi]

/-- The central inverse has zero derivative in every other independent variable.
This follows by differentiating the explicit multiplicative inverse identity. -/
theorem centralInverse_derivative (w : FormalGrid3) (hw : w ≠ centre) :
    pderiv w (centralInverse (K := K)) = 0 := by
  have h := congrArg (pderiv w) (central_inverse (K := K))
  have hn : centralTau (K := K) ≠ 0 := by
    intro hz
    have hc := congrArg constantCoeff hz
    simp [centralTau] at hc
  have hp : pderiv w (centralTau (K := K)) = 0 := by
    simp [centralTau, pderiv_X_of_ne (Ne.symm hw)]
  simp only [Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero,
    Derivation.map_one_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hn

/-- Each initial tau value is supported on its cube's seven independent sites. -/
theorem initial_supported [CharZero K] (c : CubeIdx) (i : Fin 7) :
    FormalSupported (formalPlanarStencil c) (initial (K := K) c i) :=
  (formalSupported_iff_pderiv _ _).mpr (initial_derivative c i)

/-- The solved far corner depends only on the seven free variables of its own cube. -/
theorem cornerTau_supported [CharZero K] (c : CubeIdx) :
    FormalSupported (formalPlanarStencil c) (cornerTau (K := K) c) := by
  apply (formalSupported_iff_pderiv _ _).mpr
  intro w hw
  have hw0 : w ≠ centre := fun h ↦ hw (h.symm ▸ centre_mem_stencil c)
  have hi (j : Fin 7) := initial_derivative (K := K) c j w hw
  simp [cornerTau, Derivation.leibniz, smul_eq_mul, hi,
    centralInverse_derivative w hw0]

/-- Every entry of the local completion is supported on the same seven-site stencil. -/
theorem completion_supported [CharZero K] (c : CubeIdx) (i : Fin 8) :
    FormalSupported (formalPlanarStencil c)
      (completion (initial (K := K) c) centralInverse i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact cornerTau_supported c
  · rw [completion_free]
    exact initial_supported c j

/-- Locality holds in the physical cube slots, including the eliminated corner. -/
theorem tau_supported [CharZero K] (c : CubeIdx) (i : Fin 8) :
    FormalSupported (formalPlanarStencil c) (tau (K := K) (shiftCube c i)) := by
  have h := tau_cube (K := K) c (reflectedSlot c i)
  rw [reflectedSlot_involutive c i] at h
  rw [h]
  exact completion_supported c _

/-- Subtracting the constant tau preserves each cube's seven-variable locality. -/
theorem chartVariables_supported [CharZero K] (c : CubeIdx) (i : Fin 8) :
    FormalSupported (formalPlanarStencil c) (chartVariables (K := K) (shiftCube c i)) := by
  apply (formalSupported_iff_pderiv _ _).mpr
  intro w hw
  simp only [chartVariables, map_sub, Derivation.map_one_eq_zero, sub_zero]
  exact formalSupported_pderiv_eq_zero (tau_supported c i) hw

/-- Concrete density-independent chart laws for the eight BKP cubes at `τ ≡ 1`.
The nineteen free coordinates, centering, locality and all equations are proved. -/
theorem chartLaws [CharZero K] :
    FormalPlanar.ChartLaws (equation (K := K)) chartVariables where
  centered := chartVariables_constant
  free := chartVariables_free
  cube_local := chartVariables_supported
  solution := chartVariables_solution

/-- Substitution of the explicit nineteen-variable BKP chart into ambient series. -/
def pull : MvPowerSeries Grid3 K →ₐ[K] FormalPlanar.Free K :=
  substAlgHom (hasSubst_of_constantCoeff_zero chartVariables_constant)

/-- The explicit pullback agrees with the chart-law interface used by planar rigidity. -/
theorem pull_eq_chart [CharZero K] :
    pull (K := K) = FormalPlanar.pull chartLaws := rfl

/-- Ambient deviations pull back to the explicit completed chart coordinates. -/
theorem pull_X (v : Grid3) : pull (K := K) (X v) = chartVariables v :=
  substAlgHom_X _ v

/-- The pullback fixes arbitrary formal series in the nineteen independent variables. -/
theorem pull_free [CharZero K] (f : FormalPlanar.Free K) :
    pull (rename FormalPlanar.freeEmbedding f) = f := by
  rw [pull_eq_chart, FormalPlanar.pull_free]

/-- Each translated physical BKP equation vanishes under the concrete pullback. -/
theorem pull_solution [CharZero K] (c : CubeIdx) :
    pull (rename (shiftCube c) (equation (K := K))) = 0 := by
  rw [pull_eq_chart, FormalPlanar.pull_solution]

end
end FormalPlanarCharts

open MvPowerSeries FormalPlanarCharts in
/-- **Concrete formal three-dimensional planar BKP no-go at `τ ≡ 1`.**
Over a characteristic-zero field, let `L` be one autonomous eight-variable formal
density in physical deviations, with slots `0,1,2,3,12,13,23,123`. If its planar
Euler expression vanishes after the explicit nineteen-variable BKP substitution,
then `L` is three forward differences of four-variable face series, a constant,
and the square of the actual centred BKP equation times a formal series.

The displayed Euler identity is the sole density hypothesis. Chart existence,
locality, all eight cube equations and nonzero Miwa normalization data are supplied
internally. This is a formal statement at the constant solution one; it does not
assert analytic convergence, other base points, or four-dimensional closure. -/
theorem formalBKP_planar_el_no_go_concrete {K : Type*} [Field K] [CharZero K]
    (L : FormalPlanar.Cell K) (hEL : pull (planarEL3DSeries L) = 0) :
    ∃ A B D : MvPowerSeries (Fin 4) K, ∃ (c : K) (g : FormalPlanar.Cell K),
      L = div3DSeries A B D + C c + equation ^ 2 * g := by
  apply formalPlanarEL3D_miwa_no_go equation FormalBKPCharts.slope
    FormalBKPCharts.slope_ne FormalBKPCharts.kappa kappa_ne equation_normalized
    chartVariables chartLaws L
  simpa only [← pull_eq_chart] using hEL

end IntegrableSystems.Variational.VBKP
