module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianTwist
public import IntegrableSystems.Variational.VBKP.FormalSchwarzianRecenter

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Original deviations for the level-twisted Schwarzian system

The ambient and local coordinate changes are centered fractional substitutions.
They commute with the actual ordered slot embeddings. Polynomial clearing is
performed before transport; its ambient unit is retracted to the local face
ring. Thus the face factor used in density squares is a local formal series.
The sixteen charts below are constructed from the untwisted solution charts.
-/

@[expose] public section
noncomputable section
namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianTwistedTransport

open MvPowerSeries FormalCorner
open FormalBKPCharts (slot slotEmbedding vertex vertexEquiv)
open FormalMobiusCoordinates FormalSchwarzianTwist

variable {K : Type*} [Field K]

/-- Matrix family indexed by geometric cube vertices. -/
def matrix (g : Fractional K) (v : CubeVertex) : Fractional K :=
  levelMatrix g (vertexEquiv.symm v)

/-- Base point in geometric vertex indexing. -/
def base (a : Fin 16 → K) (v : CubeVertex) : K := a (vertexEquiv.symm v)

variable (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
  (ha : ∀ n, g.den (a n) ≠ 0 ∧ g.adj.den (a n) ≠ 0)

include hg in
/-- All ambient coordinate matrices are invertible. -/
theorem matrix_det (v : CubeVertex) : (matrix g v).det ≠ 0 :=
  levelMatrix_det g hg _

include ha in
/-- All ambient coordinate substitutions are regular at the chosen point. -/
theorem matrix_regular (v : CubeVertex) : (matrix g v).den (base a v) ≠ 0 :=
  levelMatrix_regular g a ha _

/-- Pullback from untwisted to original centered ambient deviations. -/
def change : Ambient K ≃ₐ[K] Ambient K :=
  coordinates (matrix g) (base a) (matrix_det g hg) (matrix_regular g a ha)

/-- The same pullback on one original eight-variable face ring. -/
def localChange (f : Fin 8) : FormalCell.Series K ≃ₐ[K] FormalCell.Series K :=
  coordinates (matrix g ∘ slotEmbedding f) (base a ∘ slotEmbedding f)
    (fun i ↦ matrix_det g hg (slotEmbedding f i))
    (fun i ↦ matrix_regular g a ha (slotEmbedding f i))

/-- Slot renaming commutes with the centered level substitution. -/
theorem change_rename (f : Fin 8) (R : FormalCell.Series K) :
    change g a hg ha (rename (slotEmbedding f) R) =
      rename (slotEmbedding f) (localChange g a hg ha f R) :=
  coordinates_rename (slotEmbedding f) (matrix g) (base a)
    (matrix_det g hg) (matrix_regular g a ha) R

/-- The inverse pullback obeys the identical slot compatibility. -/
theorem inverse_rename (f : Fin 8) (R : FormalCell.Series K) :
    (change g a hg ha).symm (rename (slotEmbedding f) R) =
      rename (slotEmbedding f) ((localChange g a hg ha f).symm R) :=
  FormalMobiusCoordinates.inverse_rename (slotEmbedding f) (matrix g) (base a)
    (matrix_det g hg) (matrix_regular g a ha) R

/-- Ambient affine coordinates, with actual original deviations. -/
def affine (a : Fin 16 → K) (n : Fin 16) : Ambient K := C (a n) + X (vertex n)

/-- Untwisted translated equation in the eight original face deviations. -/
def untwistedLocal (x : Fin 16 → K) (f : Fin 8) : FormalCell.Series K :=
  FormalSchwarzianCell.cleared (fun i ↦ C (FormalSchwarzianEight.face x f i) + X i)

/-- Polynomial-cleared twisted equation in the eight original deviations. -/
def twistedLocal (f : Fin 8) : FormalCell.Series K :=
  twistedCleared (lift g) (fun i ↦ C (FormalSchwarzianEight.face a f i) + X i)

/-- The actual polynomial-cleared equation in ambient original deviations. -/
def twistedEquation (f : Fin 8) : Ambient K :=
  rename (slotEmbedding f) (twistedLocal g a f)

/-- Renaming an untwisted local equation gives its actual ambient equation. -/
theorem rename_untwisted (x : Fin 16 → K) (f : Fin 8) :
    rename (slotEmbedding f) (untwistedLocal x f) =
      FormalSchwarzianCell.cleared (FormalSchwarzianEight.face (affine x) f) := by
  simp only [untwistedLocal, FormalSchwarzianCell.cleared, map_sub, map_mul,
    map_add, rename_C, rename_X, affine, FormalSchwarzianEight.face,
    FormalSchwarzianEight.slots_eq, FormalBKPCharts.slotEmbedding_coe]

/-- Renaming polynomial clearing commutes with inclusion of the matrix scalars. -/
theorem rename_twisted (f : Fin 8) :
    twistedEquation g a f =
      twistedCleared (lift g) (FormalSchwarzianEight.face (affine a) f) := by
  simp [twistedEquation, twistedLocal, twistedCleared, Fractional.den,
    Fractional.num, Fractional.adj, lift, Fractional.map,
    FormalSchwarzianEight.face, affine, FormalBKPCharts.slotEmbedding_coe,
    FormalSchwarzianEight.slots_eq]

/-- Affine coordinate pullback is the specified five-level action. -/
theorem change_variable (n : Fin 16) :
    change g a hg ha (affine (levels g a) n) =
      levels (lift g) (affine a) n := by
  have hv : vertexEquiv.symm (vertex n) = n := vertexEquiv.symm_apply_apply n
  have hb : (matrix g (vertex n)).act (base a (vertex n)) = levels g a n := by
    simpa only [matrix, base, hv] using levelMatrix_act g a n
  rw [affine, ← hb]
  change coordinates (matrix g) (base a) _ _ _ = _
  rw [coordinates_variable]
  simp only [matrix, base, hv]
  unfold levelMatrix levels
  split_ifs <;> simp [lift, Fractional.map, Fractional.adj, affine,
    Fractional.act, Fractional.num, Fractional.den, Ring.inverse_one]

include ha in
/-- The actual affine family satisfies both denominator regularity conditions. -/
theorem affine_regular : Regular (lift g) (affine a) := by
  intro n
  constructor
  · exact regular_lift g _ (ha n).1 (vertex n)
  · have he : (lift g : Fractional (Ambient K)).adj = lift g.adj := by
      simp [lift, Fractional.map, Fractional.adj]
    rw [he]
    exact regular_lift g.adj _ (ha n).2 (vertex n)

/-- Polynomial-cleared face transport has an ambient unit multiplier. -/
theorem ambient_factor (f : Fin 8) :
    ∃ u : (Ambient K)ˣ,
      change g a hg ha (rename (slotEmbedding f) (untwistedLocal (levels g a) f)) =
        (u : Ambient K) * twistedEquation g a f := by
  rw [rename_untwisted, rename_twisted]
  have hd : IsUnit (lift g : Fractional (Ambient K)).det := by
    simpa [lift] using (isUnit_iff_ne_zero.mpr hg).map (C (σ := CubeVertex))
  obtain ⟨u, hu⟩ := face_cleared_factor (lift g) hd (affine a)
    (affine_regular g a ha) f
  refine ⟨u, ?_⟩
  have hm := map_cleared (change g a hg ha).toRingHom
    (FormalSchwarzianEight.face (affine (levels g a)) f)
  simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, RingHom.coe_coe] at hm
  rw [hm]
  simp only [FormalSchwarzianEight.face, change_variable g a hg ha]
  exact hu

/-- Retraction makes the clearing unit local to the face. No ambient multiplier
is silently treated as an eight-variable density. -/
theorem local_factor (f : Fin 8) :
    ∃ u : (FormalCell.Series K)ˣ,
      localChange g a hg ha f (untwistedLocal (levels g a) f) =
        (u : FormalCell.Series K) * twistedLocal g a f := by
  obtain ⟨u, hu⟩ := ambient_factor g a hg ha f
  rw [change_rename, twistedEquation] at hu
  let r := killCompl (slotEmbedding f) (R := K)
  refine ⟨(u.isUnit.map r).unit, ?_⟩
  rw [IsUnit.unit_spec]
  have hr := congrArg r hu
  simpa only [r, map_mul, killCompl_rename_app] using hr

/-- Original-coordinate pullback associated to each constructed untwisted chart. -/
def pull [CharZero K] (hx : FormalSchwarzianEight.Locus (levels g a))
    (v : CubeVertex) : Ambient K →ₐ[K] FormalCorner.Star K :=
  ((FormalSchwarzianRecenter.solutionCharts (levels g a) hx).pull v).comp
    (change g a hg ha).symm.toAlgHom

/-- Chart transport is valid for every formal ambient series. -/
theorem pull_change [CharZero K] (hx : FormalSchwarzianEight.Locus (levels g a))
    (v : CubeVertex) (R : Ambient K) :
    pull g a hg ha hx v (change g a hg ha R) =
      (FormalSchwarzianRecenter.solutionCharts (levels g a) hx).pull v R := by
  change (FormalSchwarzianRecenter.solutionCharts (levels g a) hx).pull v
    ((change g a hg ha).symm (change g a hg ha R)) = _
  rw [AlgEquiv.symm_apply_apply]

/-- Each transported chart fixes every series in its eleven transported free
coordinates, so the coordinate choice does not depend on the density. -/
theorem pull_free [CharZero K] (hx : FormalSchwarzianEight.Locus (levels g a))
    (v : CubeVertex) (R : FormalCorner.Star K) :
    pull g a hg ha hx v (change g a hg ha (rename (FormalBKPCharts.free v) R)) = R := by
  rw [pull_change]
  exact (FormalSchwarzianRecenter.solutionCharts (levels g a) hx).free_identity v R

/-- Every constructed transported chart solves all eight twisted polynomials. -/
theorem pull_solution [CharZero K] (hx : FormalSchwarzianEight.Locus (levels g a))
    (v : CubeVertex) (f : Fin 8) :
    pull g a hg ha hx v (twistedEquation g a f) = 0 := by
  obtain ⟨u, hu⟩ := ambient_factor g a hg ha f
  have hs := (FormalSchwarzianRecenter.solutionCharts (levels g a) hx).solution v f
  rw [FormalSchwarzianGluing.embed_equation _ hx] at hs
  have he : rename (slotEmbedding f) (untwistedLocal (levels g a) f) =
      FormalSchwarzianCell.cleared (fun i ↦
        C (FormalSchwarzianEight.face (levels g a) f i) + X (slot f i)) := by
    simp [untwistedLocal, FormalSchwarzianCell.cleared,
      FormalBKPCharts.slotEmbedding_coe]
  rw [← he, ← pull_change g a hg ha hx v, hu, map_mul] at hs
  exact ((u.isUnit.map (pull g a hg ha hx v)).mul_left_cancel
    (hs.trans (mul_zero _).symm))

/-- The ambient chain rule has the actual unit diagonal derivative. -/
theorem change_derivative (R : Ambient K) (v : CubeVertex) :
    pderiv v (change g a hg ha R) =
      pderiv v (vars (matrix g) (base a) v) * change g a hg ha (pderiv v R) :=
  coordinates_chain_rule (matrix g) (base a) (matrix_det g hg) (matrix_regular g a ha) R v

/-- The chain factor stays a unit after restriction to every transported chart. -/
theorem pull_jacobian_unit [CharZero K]
    (hx : FormalSchwarzianEight.Locus (levels g a)) (v : CubeVertex) :
    IsUnit (pull g a hg ha hx v (pderiv v (vars (matrix g) (base a) v))) :=
  (isUnit_jacobian (matrix g) (base a) (matrix_det g hg)
    (matrix_regular g a ha) v).map (pull g a hg ha hx v)

end IntegrableSystems.Variational.VBKP.FormalSchwarzianTwistedTransport
