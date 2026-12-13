module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianTwistedTransport
public import IntegrableSystems.Variational.VBKP.FormalSchwarzianTwistLocus

/-!
# Formal density no-go for level-twisted Schwarzian BKP

Densities here are arbitrary formal series in the actual original centered
face deviations. Their sixteen original ambient corner derivatives vanish
on explicitly transported solution star charts. The sole geometric assumptions
are nonzero matrix determinant, the stated affine denominator regularity, and
membership of the transformed point in the simultaneous Schwarzian locus.

The resulting primitive is one common geometric square-supported two-cochain.
Each remainder is the square of the polynomial-cleared twisted face equation
times an eight-variable local formal series. There are no chart-existence,
stationarity-transfer, locality, gluing, or division assumptions.
-/

@[expose] public section
noncomputable section
namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianTwistedNoGo

open MvPowerSeries FormalCorner
open FormalBKPCharts (slot slotEmbedding)
open FormalMobiusCoordinates FormalSchwarzianTwist
open FormalSchwarzianTwistedTransport

variable {K : Type*} [Field K] [CharZero K]
variable (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
  (ha : ∀ n, g.den (a n) ≠ 0 ∧ g.adj.den (a n) ≠ 0)
  (hx : FormalSchwarzianEight.Locus (levels g a))

/-- The original signed action, with no normalization of its face densities. -/
def originalAction (L : Fin 8 → FormalCell.Series K) : Ambient K :=
  StencilExactnessSeries.boundaryTop (K := K)
    (fun f ↦ rename (slotEmbedding (faceEquiv.symm f)) (L (faceEquiv.symm f)))

/-- Sixteen corner equations differentiated in original centered deviations. -/
def OriginalCornerEquations (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v, pull g a hg ha hx v (pderiv v (originalAction L)) = 0

/-- The charts appearing in the original corner equations annihilate the
polynomial-cleared local constraint on every one of the eight faces. -/
theorem transported_constraints (v : CubeVertex) (f : Fin 8) :
    pull g a hg ha hx v (rename (slotEmbedding f) (twistedLocal g a f)) = 0 :=
  pull_solution g a hg ha hx v f

/-- Inverse-slope normalization after undoing the local fractional pullback. -/
def normalize (f : Fin 8) (R : FormalCell.Series K) : FormalCell.Series K :=
  rescale (fun i ↦ (FormalSchwarzianGluing.slope (levels g a) f i)⁻¹)
    ((localChange g a hg ha f).symm R)

include hx in
omit [CharZero K] in
/-- The arbitrary original density is recovered by normalized embedding and
fractional pullback, for every coefficient and in every degree. -/
theorem embed_normalize (f : Fin 8) (R : FormalCell.Series K) :
    FormalSchwarzianGluing.embed (levels g a) f (normalize g a hg ha f R) =
      rename (slotEmbedding f) ((localChange g a hg ha f).symm R) := by
  simp only [FormalSchwarzianGluing.embed, normalize, AlgHom.comp_apply,
    rescaleAlgHom_apply, rescale_rescale]
  have hs : (fun i ↦ (FormalSchwarzianGluing.slope (levels g a) f i)⁻¹) *
      FormalSchwarzianGluing.slope (levels g a) f = 1 := by
    funext i
    exact inv_mul_cancel₀ (FormalSchwarzianGluing.slope_ne (levels g a) hx f i)
  rw [hs, rescale_one, RingHom.id_apply]

include hx in
omit [CharZero K] in
/-- The normalization represents every original local density. -/
theorem change_embed_normalize (f : Fin 8) (R : FormalCell.Series K) :
    change g a hg ha
      (FormalSchwarzianGluing.embed (levels g a) f (normalize g a hg ha f R)) =
        rename (slotEmbedding f) R := by
  rw [embed_normalize g a hg ha hx, change_rename, AlgEquiv.apply_symm_apply]

omit [CharZero K] in
/-- The horizontal differential commutes with the ambient coordinate pullback. -/
theorem change_boundaryTop (F : ThreeFace → Ambient K) :
    change g a hg ha (StencilExactnessSeries.boundaryTop (K := K) F) =
      StencilExactnessSeries.boundaryTop (K := K) (fun f ↦ change g a hg ha (F f)) :=
  StencilExactnessSeries.map_boundaryTop (change g a hg ha).toLinearMap F

include hx in
omit [CharZero K] in
/-- Equality of actions includes every orientation sign. -/
theorem action_transport (L : Fin 8 → FormalCell.Series K) :
    change g a hg ha
      (StencilExactnessSeries.boundaryTop (K := K)
        (FormalSchwarzianGluing.ambientFaces (levels g a)
          (fun f ↦ normalize g a hg ha f (L f)))) = originalAction L := by
  rw [change_boundaryTop]
  congr 1
  funext f
  exact change_embed_normalize g a hg ha hx _ _

/-- Each original corner derivative is the untwisted corner expression times
the pulled-back unit diagonal Jacobian. -/
theorem corner_transport (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) :
    pull g a hg ha hx v (pderiv v (originalAction L)) =
      pull g a hg ha hx v (pderiv v (vars (matrix g) (base a) v)) *
        FormalSchwarzianGluing.chartCorner (levels g a) hx
          (FormalSchwarzianRecenter.solutionCharts (levels g a) hx)
          (fun f ↦ normalize g a hg ha f (L f)) v := by
  rw [← action_transport g a hg ha hx L, change_derivative, map_mul,
    pull_change, FormalSchwarzianGluing.ambient_corner_eq]

/-- Stationarity transfers by cancellation of the proved unit Jacobian;
no stationarity transfer premise is required. -/
theorem corners_iff (L : Fin 8 → FormalCell.Series K) :
    OriginalCornerEquations g a hg ha hx L ↔
      FormalSchwarzianGluing.CornerEquations (levels g a) hx
        (FormalSchwarzianRecenter.solutionCharts (levels g a) hx)
        (fun f ↦ normalize g a hg ha f (L f)) := by
  constructor
  · intro h v
    have hv := h v
    rw [corner_transport g a hg ha hx] at hv
    exact (pull_jacobian_unit g a hg ha hx v).mul_left_cancel
      (hv.trans (mul_zero _).symm)
  · intro h v
    rw [corner_transport g a hg ha hx]
    have hv : FormalSchwarzianGluing.chartCorner (levels g a) hx
        (FormalSchwarzianRecenter.solutionCharts (levels g a) hx)
        (fun f ↦ normalize g a hg ha f (L f)) v = 0 := h v
    rw [hv, mul_zero]

/-- Arbitrary normalized local series pull back to local original series. -/
def pullLocal (f : Fin 8) (R : FormalCell.Series K) : FormalCell.Series K :=
  localChange g a hg ha f (rescale (FormalSchwarzianGluing.slope (levels g a) f) R)

omit [CharZero K] in
/-- In particular the local square remainder stays in its eight-variable ring. -/
theorem change_embed (f : Fin 8) (R : FormalCell.Series K) :
    change g a hg ha (FormalSchwarzianGluing.embed (levels g a) f R) =
      rename (slotEmbedding f) (pullLocal g a hg ha f R) := by
  simp only [FormalSchwarzianGluing.embed, AlgHom.comp_apply,
    rescaleAlgHom_apply, pullLocal]
  exact change_rename g a hg ha f _

omit [CharZero K] in
/-- Coordinate pullback preserves the support of every geometric square. -/
theorem change_square_supported (q : TwoFace) (R : Ambient K)
    (hR : StencilExactnessSeries.Supported (twoFaceVertices q) R) :
    StencilExactnessSeries.Supported (twoFaceVertices q) (change g a hg ha R) :=
  coordinates_supported (matrix g) (base a) (matrix_det g hg)
    (matrix_regular g a ha) _ R hR

omit [CharZero K] in
/-- One common primitive is transported through the horizontal differential. -/
theorem change_boundaryTwo (m : TwoFace → Ambient K) (f : ThreeFace) :
    change g a hg ha (StencilExactnessSeries.boundaryTwo (K := K) m f) =
      StencilExactnessSeries.boundaryTwo (K := K) (fun q ↦ change g a hg ha (m q)) f :=
  StencilExactnessSeries.map_boundaryTwo (change g a hg ha).toLinearMap m f

/-- Polynomial-cleared twisted no-go in actual original centered deviations.
Only the sixteen original corner equations are density hypotheses. The
transformed point lies in the simultaneous untwisted rigidity locus. -/
theorem twisted_corner_no_go (L : Fin 8 → FormalCell.Series K)
    (hc : OriginalCornerEquations g a hg ha hx L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (r : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, rename (slotEmbedding f) (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          twistedEquation g a f ^ 2 * rename (slotEmbedding f) (r f) := by
  obtain ⟨m, c, r, hm, hr⟩ := FormalSchwarzianRecenter.schwarzian_corner_no_go
    (levels g a) hx (fun f ↦ normalize g a hg ha f (L f))
    ((corners_iff g a hg ha hx L).mp hc)
  choose u hu using local_factor g a hg ha
  refine ⟨fun q ↦ change g a hg ha (m q), c,
    fun f ↦ (u f : FormalCell.Series K) ^ 2 * pullLocal g a hg ha f (r f),
    fun q ↦ change_square_supported g a hg ha q _ (hm q), ?_⟩
  intro f
  have he := congrArg (change g a hg ha) (hr f)
  have hC (k : K) : change g a hg ha (C k) = C k := (change g a hg ha).commutes k
  simp only [map_add, map_mul, map_pow, hC, change_boundaryTwo,
    change_embed_normalize g a hg ha hx, change_embed] at he
  have hq : change g a hg ha
      (FormalSchwarzianCell.cleared (fun i ↦
        C (FormalSchwarzianEight.face (levels g a) f i) + X (slot f i))) =
      rename (slotEmbedding f) ((u f : FormalCell.Series K) * twistedLocal g a f) := by
    have heq : FormalSchwarzianCell.cleared (fun i ↦
        C (FormalSchwarzianEight.face (levels g a) f i) + X (slot f i)) =
        rename (slotEmbedding f) (untwistedLocal (levels g a) f) := by
      simp [untwistedLocal, FormalSchwarzianCell.cleared,
        FormalBKPCharts.slotEmbedding_coe]
    rw [heq, change_rename, hu f]
  rw [hq, map_mul] at he
  rw [he, map_mul, map_pow]
  change _ + _ + (_ * twistedEquation g a f) ^ 2 * _ = _
  ring

/-- The same decomposition written entirely with the local polynomial-cleared
constraint. This states explicitly that both factors of the remainder are local. -/
theorem twisted_corner_no_go_local (L : Fin 8 → FormalCell.Series K)
    (hc : OriginalCornerEquations g a hg ha hx L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (r : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, rename (slotEmbedding f) (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          rename (slotEmbedding f) (twistedLocal g a f ^ 2 * r f) := by
  obtain ⟨m, c, r, hm, hr⟩ := twisted_corner_no_go g a hg ha hx L hc
  refine ⟨m, c, r, hm, ?_⟩
  intro f
  simpa only [map_mul, map_pow, twistedEquation] using hr f

open FormalSchwarzianTwistLocus in
/-- For every invertible twist, the relative open is nonempty and at each of
its rational points the sixteen original corner equations imply the local
square decomposition. The open is taken inside the cleared solution spectrum. -/
theorem twisted_corner_no_go_on_open (hdet : g.det ≠ 0) :
    IsOpen (openLocus g hdet) ∧ (openLocus g hdet).Nonempty ∧
    ∀ (x : Fin 16 → K) (h : Locus g x) (L : Fin 8 → FormalCell.Series K),
      OriginalCornerEquations g x hdet h.1 h.2 L →
      ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (r : Fin 8 → FormalCell.Series K),
        (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
        ∀ f, rename (slotEmbedding f) (L f) =
          StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
            rename (slotEmbedding f) (twistedLocal g x f ^ 2 * r f) :=
  ⟨isOpen_openLocus g hdet, openLocus_nonempty g hdet,
    fun x h ↦ twisted_corner_no_go_local g x hdet h.1 h.2⟩

end IntegrableSystems.Variational.VBKP.FormalSchwarzianTwistedNoGo
