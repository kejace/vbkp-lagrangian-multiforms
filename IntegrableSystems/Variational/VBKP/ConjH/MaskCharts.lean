module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Tactic

/-!
# Mask-ordered formal BKP charts at the rational witness

Global vertices are decimal masks `0,...,15`. The eleven independent deviations
are ordered by masks `0,1,2,3,4,5,6,8,9,10,12`. Face `2*l+s` fixes bit `l`
to `s`; its eight local vertices are in increasing mask order. In particular,
local masks 3 and 4 have not been exchanged into the weight-ordered convention.

The Pfaffian completion below is an identity over commutative rings with a
specified inverse of the central value. Thus its specialization to formal power
series uses actual unit inverses, without treating a power series ring as a
field. The face parametrizations reconstruct all eight ambient deviations after
centered substitution along `pi`. No jet or incidence calculation is used here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.MaskCharts

open MvPowerSeries

noncomputable section

variable {K : Type*} [Field K]

/-- The eleven free global masks, in increasing decimal order. -/
def starMask : Fin 11 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12]

/-- The local-to-global mask map for face `2*l+s`, in increasing local order. -/
def faceMask : Fin 8 → Fin 8 → Fin 16 :=
  ![![0, 2, 4, 6, 8, 10, 12, 14], ![1, 3, 5, 7, 9, 11, 13, 15],
    ![0, 1, 4, 5, 8, 9, 12, 13], ![2, 3, 6, 7, 10, 11, 14, 15],
    ![0, 1, 2, 3, 8, 9, 10, 11], ![4, 5, 6, 7, 12, 13, 14, 15],
    ![0, 1, 2, 3, 4, 5, 6, 7], ![8, 9, 10, 11, 12, 13, 14, 15]]

/-- Distinct independent coordinates label distinct vertices. -/
theorem starMask_injective : Function.Injective starMask := by decide

/-- Each face has eight distinct vertices. -/
theorem faceMask_injective (f : Fin 8) : Function.Injective (faceMask f) := by
  fin_cases f <;> decide

/-- The table selects precisely the side encoded in `f=2*l+s`. -/
theorem faceMask_range : ∀ (f : Fin 8) (v : Fin 16),
    (∃ i, faceMask f i = v) ↔ v.val.testBit (f.val / 2) = decide (f.val % 2 = 1) := by
  decide

/-- The rational witness, whose entries happen to be integers. -/
def point (v : Fin 16) : K :=
  ![1, 2, 3, 5, 7, 11, 13, 28, 17, 19, 23, 74, 29, 112, 147, 139] v

/-- No vertex of the chosen witness is zero in characteristic zero. -/
theorem point_ne_zero [CharZero K] (v : Fin 16) : point (K := K) v ≠ 0 := by
  fin_cases v <;> norm_num [point]

/-- Boundary orientations in face order `2*l+s`. -/
def faceSign (f : Fin 8) : K := ![-1, 1, 1, -1, -1, 1, 1, -1] f

/-- A face orientation is its own inverse. -/
theorem faceSign_sq (f : Fin 8) : faceSign (K := K) f * faceSign f = 1 := by
  fin_cases f <;> norm_num [faceSign]

/-- The BKP equation in increasing local-mask order, over any commutative ring. -/
def quadric {R : Type*} [CommRing R] (z : Fin 8 → R) : R :=
  z 0 * z 7 - z 1 * z 6 + z 2 * z 5 - z 3 * z 4

/-- The witness satisfies every face equation. -/
theorem point_solution (f : Fin 8) :
    quadric (fun i ↦ point (K := K) (faceMask f i)) = 0 := by
  fin_cases f <;> norm_num [quadric, point, faceMask]

/-- Pfaffian completion in increasing free-mask order, with a supplied inverse. -/
def completion {R : Type*} [CommRing R] (z : Fin 11 → R) (u : R) : Fin 16 → R :=
  ![z 0, z 1, z 2, z 3, z 4, z 5, z 6,
    (z 1 * z 6 - z 2 * z 5 + z 4 * z 3) * u,
    z 7, z 8, z 9, (z 1 * z 9 - z 2 * z 8 + z 7 * z 3) * u,
    z 10, (z 1 * z 10 - z 4 * z 8 + z 7 * z 5) * u,
    (z 2 * z 10 - z 4 * z 9 + z 7 * z 6) * u,
    (z 3 * z 10 - z 5 * z 9 + z 8 * z 6) * u]

/-- Completion leaves the eleven independent coordinates unchanged. -/
theorem completion_free {R : Type*} [CommRing R] (z : Fin 11 → R) (u : R)
    (i : Fin 11) : completion z u (starMask i) = z i := by
  fin_cases i <;> rfl

/-- The four lower equations use the central inverse; the upper equations are
Pfaffian polynomial identities and require no further inversion. -/
theorem completion_solution {R : Type*} [CommRing R] (z : Fin 11 → R) (u : R)
    (hu : z 0 * u = 1) (f : Fin 8) :
    quadric (fun i ↦ completion z u (faceMask f i)) = 0 := by
  fin_cases f
  · simp [quadric, completion, faceMask]
    linear_combination (z 2 * z 10 - z 4 * z 9 + z 7 * z 6) * hu
  · simp [quadric, completion, faceMask]
    ring
  · simp [quadric, completion, faceMask]
    linear_combination (z 1 * z 10 - z 4 * z 8 + z 7 * z 5) * hu
  · simp [quadric, completion, faceMask]
    ring
  · simp [quadric, completion, faceMask]
    linear_combination (z 1 * z 9 - z 2 * z 8 + z 7 * z 3) * hu
  · simp [quadric, completion, faceMask]
    ring
  · simp [quadric, completion, faceMask]
    linear_combination (z 1 * z 6 - z 2 * z 5 + z 4 * z 3) * hu
  · simp [quadric, completion, faceMask]
    ring

/-- The eleven uncentered formal free values. -/
def initial (i : Fin 11) : MvPowerSeries (Fin 11) K := C (point (starMask i)) + X i

/-- The global denominator has constant coefficient one. -/
theorem initial_zero_constant : constantCoeff (initial (K := K) 0) = 1 := by
  simp [initial, point, starMask]

/-- The formal central denominator is a unit. -/
theorem initial_zero_isUnit : IsUnit (initial (K := K) 0) := by
  rw [isUnit_iff_constantCoeff, initial_zero_constant]
  exact isUnit_one

/-- The inverse used in the global Pfaffian completion. -/
def centralInverse : MvPowerSeries (Fin 11) K := invOfUnit (initial 0) 1

/-- Multiplication by the actual inverse clears the central denominator. -/
theorem centralInverse_mul : initial (K := K) 0 * centralInverse = 1 :=
  mul_invOfUnit _ _ initial_zero_constant

/-- The sixteen uncentered formal values of the star chart at the witness. -/
def tau (v : Fin 16) : MvPowerSeries (Fin 11) K := completion initial centralInverse v

/-- The chart fixes all eleven free uncentered values. -/
theorem tau_free (i : Fin 11) : tau (K := K) (starMask i) = initial i :=
  completion_free _ _ i

/-- The completion is centered at exactly the specified rational witness. -/
theorem tau_constant (v : Fin 16) : constantCoeff (tau (K := K) v) = point v := by
  fin_cases v <;> norm_num [tau, completion, initial, centralInverse, point, starMask]

/-- Every completed vertex value is a unit. -/
theorem tau_isUnit [CharZero K] (v : Fin 16) : IsUnit (tau (K := K) v) := by
  rw [isUnit_iff_constantCoeff, tau_constant]
  exact isUnit_iff_ne_zero.mpr (point_ne_zero v)

/-- All eight equations hold as identities of formal power series. -/
theorem tau_solution (f : Fin 8) :
    quadric (fun i ↦ tau (K := K) (faceMask f i)) = 0 :=
  completion_solution _ _ centralInverse_mul f

/-- Global centered deviations. -/
def x (v : Fin 16) : MvPowerSeries (Fin 11) K := tau v - C (point v)

/-- Every global deviation has zero constant coefficient. -/
theorem x_constant (v : Fin 16) : constantCoeff (x (K := K) v) = 0 := by
  simp [x, tau_constant]

/-- The independent deviations are exactly the eleven formal variables. -/
theorem x_free (i : Fin 11) : x (K := K) (starMask i) = X i := by
  simp [x, tau_free, initial]

/-- The global completion solves all face equations in centered coordinates. -/
theorem x_solution (f : Fin 8) :
    quadric (fun i ↦ C (point (faceMask f i)) + x (K := K) (faceMask f i)) = 0 := by
  simpa only [x, add_sub_cancel] using tau_solution (K := K) f

/-- Pullback of eight-variable series by the full face of the global chart. -/
def facePull (f : Fin 8) : MvPowerSeries (Fin 8) K →ₐ[K] MvPowerSeries (Fin 11) K :=
  substAlgHom (hasSubst_of_constantCoeff_zero (fun i ↦ x_constant (faceMask f i)))

/-- Full-face pullback sends each variable to its global centered deviation. -/
theorem facePull_X (f : Fin 8) (i : Fin 8) :
    facePull (K := K) f (X i) = x (faceMask f i) := substAlgHom_X _ _

/-- The seven independent local deviations selected from the global chart. -/
def pi (f : Fin 8) (i : Fin 7) : MvPowerSeries (Fin 11) K :=
  x (faceMask f i.castSucc)

/-- The global-to-face chart is centered. -/
theorem pi_constant (f : Fin 8) (i : Fin 7) : constantCoeff (pi (K := K) f i) = 0 :=
  x_constant _

/-- Centeredness makes arbitrary formal substitution along `pi` well-defined. -/
theorem pi_hasSubst (f : Fin 8) : HasSubst (pi (K := K) f) :=
  hasSubst_of_constantCoeff_zero (pi_constant f)

/-- Pullback from seven local deviations to the eleven independent deviations. -/
def piPull (f : Fin 8) : MvPowerSeries (Fin 7) K →ₐ[K] MvPowerSeries (Fin 11) K :=
  substAlgHom (pi_hasSubst f)

/-- The pullback sends each formal variable to its designated deviation. -/
theorem piPull_X (f : Fin 8) (i : Fin 7) : piPull (K := K) f (X i) = pi f i :=
  substAlgHom_X _ _

/-- Centered substitution preserves coefficient constants. -/
theorem piPull_C (f : Fin 8) (a : K) : piPull f (C a) = C a :=
  (piPull f).commutes a

/-- The seven uncentered local independent coordinates. -/
def localInitial (f : Fin 8) (i : Fin 7) : MvPowerSeries (Fin 7) K :=
  C (point (faceMask f i.castSucc)) + X i

/-- The constant coefficient of each local coordinate is its witness value. -/
theorem localInitial_constant (f : Fin 8) (i : Fin 7) :
    constantCoeff (localInitial (K := K) f i) = point (faceMask f i.castSucc) := by
  simp [localInitial]

/-- The local solving denominator is a unit at every face. -/
theorem localInitial_isUnit [CharZero K] (f : Fin 8) (i : Fin 7) :
    IsUnit (localInitial (K := K) f i) := by
  rw [isUnit_iff_constantCoeff, localInitial_constant]
  exact isUnit_iff_ne_zero.mpr (point_ne_zero _)

variable [CharZero K]

/-- The scalar unit determining the local formal inverse. -/
def localUnit (f : Fin 8) : Kˣ := Units.mk0 (point (faceMask f 0)) (point_ne_zero _)

/-- The actual formal inverse of the local mask-zero value. -/
def localInverse (f : Fin 8) : MvPowerSeries (Fin 7) K :=
  invOfUnit (localInitial f 0) (localUnit f)

/-- Multiplication clears the local denominator. -/
theorem localInverse_mul (f : Fin 8) :
    localInitial (K := K) f 0 * localInverse f = 1 := by
  apply mul_invOfUnit
  simp [localInitial, localUnit]

/-- The uncentered value at the top local mask, solved from the local equation. -/
def localTop (f : Fin 8) : MvPowerSeries (Fin 7) K :=
  (localInitial f 1 * localInitial f 6 - localInitial f 2 * localInitial f 5 +
    localInitial f 3 * localInitial f 4) * localInverse f

/-- The eight centered local deviations; `Fin 7` excludes precisely local mask 7. -/
def rho (f : Fin 8) : Fin 8 → MvPowerSeries (Fin 7) K :=
  ![X 0, X 1, X 2, X 3, X 4, X 5, X 6, localTop f - C (point (faceMask f 7))]

/-- The parametrization fixes the first seven deviations. -/
theorem rho_free (f : Fin 8) (i : Fin 7) : rho (K := K) f i.castSucc = X i := by
  fin_cases i <;> rfl

/-- The top value is centered at the witness, including on the upper faces. -/
theorem localTop_constant (f : Fin 8) :
    constantCoeff (localTop (K := K) f) = point (faceMask f 7) := by
  fin_cases f <;>
    norm_num [localTop, localInitial, localInverse, localUnit, faceMask, point]

/-- All eight local deviations are centered. -/
theorem rho_constant (f : Fin 8) (i : Fin 8) :
    constantCoeff (rho (K := K) f i) = 0 := by
  fin_cases i <;> simp [rho, localTop_constant]

/-- Arbitrary series can be pulled back along the local parametrization. -/
theorem rho_hasSubst (f : Fin 8) : HasSubst (rho (K := K) f) :=
  hasSubst_of_constantCoeff_zero (rho_constant f)

/-- The local centered parametrization as an algebra homomorphism. -/
def rhoPull (f : Fin 8) : MvPowerSeries (Fin 8) K →ₐ[K] MvPowerSeries (Fin 7) K :=
  substAlgHom (rho_hasSubst f)

/-- The local pullback substitutes exactly the eight displayed deviations. -/
theorem rhoPull_X (f : Fin 8) (i : Fin 8) : rhoPull (K := K) f (X i) = rho f i :=
  substAlgHom_X _ _

/-- Restoring the witness constants recovers the independent local values. -/
theorem rho_uncentered_free (f : Fin 8) (i : Fin 7) :
    C (point (faceMask f i.castSucc)) + rho (K := K) f i.castSucc = localInitial f i := by
  rw [rho_free]
  rfl

/-- The local parametrization solves its full nonlinear BKP equation. -/
theorem rho_solution (f : Fin 8) :
    quadric (fun i ↦ C (point (faceMask f i)) + rho (K := K) f i) = 0 := by
  have hu := localInverse_mul (K := K) f
  change localInitial (K := K) f 0 *
      (C (point (faceMask f 7)) + (localTop f - C (point (faceMask f 7)))) -
    localInitial f 1 * localInitial f 6 + localInitial f 2 * localInitial f 5 -
    localInitial f 3 * localInitial f 4 = 0
  dsimp [localTop]
  linear_combination
    (localInitial (K := K) f 1 * localInitial f 6 -
      localInitial f 2 * localInitial f 5 + localInitial f 3 * localInitial f 4) * hu

omit [CharZero K] in
/-- Substitution of the seven local independent values recovers global tau values. -/
theorem piPull_localInitial (f : Fin 8) (i : Fin 7) :
    piPull (K := K) f (localInitial f i) = tau (faceMask f i.castSucc) := by
  rw [localInitial, map_add, piPull_C, piPull_X]
  simp [pi, x]

/-- Solving a BKP equation is valid in any commutative ring with this inverse. -/
theorem top_of_quadric {R : Type*} [CommRing R] (z : Fin 8 → R) (u : R)
    (hu : z 0 * u = 1) (hq : quadric z = 0) :
    (z 1 * z 6 - z 2 * z 5 + z 3 * z 4) * u = z 7 := by
  dsimp [quadric] at hq
  linear_combination -u * hq + z 7 * hu

/-- The pulled-back local inverse inverts the actual global face denominator. -/
theorem piPull_localInverse_mul (f : Fin 8) :
    tau (K := K) (faceMask f 0) * piPull f (localInverse f) = 1 := by
  have h := congrArg (piPull (K := K) f) (localInverse_mul f)
  simpa only [map_mul, map_one, piPull_localInitial, Fin.castSucc_zero] using h

/-- The solved top value agrees with the global Pfaffian value after substitution. -/
theorem piPull_localTop (f : Fin 8) :
    piPull (K := K) f (localTop f) = tau (faceMask f 7) := by
  simp only [localTop, map_mul, map_add, map_sub, piPull_localInitial]
  convert top_of_quadric (fun i ↦ tau (K := K) (faceMask f i))
    (piPull f (localInverse f)) (piPull_localInverse_mul f) (tau_solution f) using 1
  norm_num [Fin.castSucc]

/-- Reconstruction: `rho_f` composed with `pi_f` is the full face of the star. -/
theorem rho_comp_pi (f : Fin 8) (i : Fin 8) :
    piPull (K := K) f (rho f i) = x (faceMask f i) := by
  fin_cases i
  all_goals first
  | exact piPull_X f _
  | change piPull (K := K) f (localTop f - C (point (faceMask f 7))) =
      tau (faceMask f 7) - C (point (faceMask f 7))
    rw [map_sub, piPull_C, piPull_localTop]

/-- The same reconstruction in the raw centered substitution notation. -/
theorem subst_rho_pi (f : Fin 8) (i : Fin 8) :
    subst (pi (K := K) f) (rho (K := K) f i) = x (K := K) (faceMask f i) := by
  simpa only [piPull, substAlgHom_apply] using rho_comp_pi (K := K) f i

/-- Reconstruction holds for arbitrary formal series on a face, to all orders. -/
theorem piPull_rhoPull (f : Fin 8) (P : MvPowerSeries (Fin 8) K) :
    piPull f (rhoPull f P) = facePull f P := by
  simp only [piPull, rhoPull, facePull, substAlgHom_apply]
  rw [subst_comp_subst_apply (rho_hasSubst f) (pi_hasSubst f)]
  simp only [subst_rho_pi]

/-- The two-step local pullback is the actual full-face algebra homomorphism. -/
theorem piPull_comp_rhoPull (f : Fin 8) :
    (piPull (K := K) f).comp (rhoPull f) = facePull f := by
  apply DFunLike.ext
  intro P
  exact piPull_rhoPull f P

end

end IntegrableSystems.Variational.VBKP.ConjH.MaskCharts
