module

public import IntegrableSystems.Variational.VBKP.FormalMobiusCoordinates
public import IntegrableSystems.Variational.VBKP.FormalSchwarzianEight

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Schwarzian level twists on the ordered four-cube

The level change is `(g⁻¹,id,id,g,g)` at weights zero through four.
On a lower face it is exactly the endpoint twist. On an upper face it differs
from the endpoint twist by a common Möbius transformation of the cross-ratio
block `{0,4,5,6}`. Each block uses each of its four vertices once in each
cleared product, so its denominator product and determinant square give a unit.

We work over a commutative ring on the unit-denominator domain. Specializing
to centered formal variables over a field gives the formal regular-domain
statement without rational-function or analytic convergence assumptions.
Face ideals and their powers agree after the weight change. No corner gluing
or transport of a chosen rigidity open locus is asserted here.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianTwist

open FormalMobiusCoordinates FormalSchwarzianCell

variable {R : Type*} [CommRing R]

/-- Apply a fractional transformation to the second ordered cross-ratio block. -/
def block (g : Fractional R) (x : Fin 8 → R) : Fin 8 → R :=
  ![g.act (x 0), x 1, x 2, x 3, g.act (x 4), g.act (x 5), g.act (x 6), x 7]

/-- The four denominators in that block, each occurring once. -/
def blockDen (g : Fractional R) (x : Fin 8 → R) : R :=
  g.den (x 5) * g.den (x 4) * g.den (x 6) * g.den (x 0)

/-- Only the four denominators belonging to the transformed block are needed. -/
def BlockRegular (g : Fractional R) (x : Fin 8 → R) : Prop :=
  IsUnit (g.den (x 0)) ∧ IsUnit (g.den (x 4)) ∧
    IsUnit (g.den (x 5)) ∧ IsUnit (g.den (x 6))

/-- Clearing a block transformation introduces its determinant square. -/
theorem block_cleared (g : Fractional R) (x : Fin 8 → R)
    (hx : BlockRegular g x) :
    cleared (block g x) * blockDen g x = g.det ^ 2 * cleared x := by
  have h54 := g.difference (x 5) (x 4) hx.2.2.1 hx.2.1
  have h60 := g.difference (x 6) (x 0) hx.2.2.2 hx.1
  have h05 := g.difference (x 0) (x 5) hx.1 hx.2.2.1
  have h46 := g.difference (x 4) (x 6) hx.2.1 hx.2.2.2
  calc
    _ = (x 1 - x 3) * (x 2 - x 7) *
          ((g.act (x 5) - g.act (x 4)) * (g.den (x 5) * g.den (x 4))) *
          ((g.act (x 6) - g.act (x 0)) * (g.den (x 6) * g.den (x 0))) -
        (x 3 - x 2) * (x 7 - x 1) *
          ((g.act (x 0) - g.act (x 5)) * (g.den (x 0) * g.den (x 5))) *
          ((g.act (x 4) - g.act (x 6)) * (g.den (x 4) * g.den (x 6))) := by
      simp only [cleared, block, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, blockDen]
      ring
    _ = _ := by rw [h54, h60, h05, h46]; unfold cleared; ring

/-- The block clearing product is a unit on its regular domain. -/
theorem isUnit_blockDen (g : Fractional R) (x : Fin 8 → R)
    (hx : BlockRegular g x) : IsUnit (blockDen g x) :=
  ((hx.2.2.1.mul hx.2.1).mul hx.2.2.2).mul hx.1

/-- The exact unit multiplier of a regular block transformation. -/
def blockUnit (g : Fractional R) (hg : IsUnit g.det) (x : Fin 8 → R)
    (hx : BlockRegular g x) : Rˣ :=
  hg.unit ^ 2 * (isUnit_blockDen g x hx).unit⁻¹

/-- The cleared equation is transformed to a unit multiple, before quotienting. -/
theorem block_factor (g : Fractional R) (hg : IsUnit g.det) (x : Fin 8 → R)
    (hx : BlockRegular g x) :
    cleared (block g x) = (blockUnit g hg x hx : R) * cleared x := by
  apply (isUnit_blockDen g x hx).mul_right_cancel
  rw [block_cleared g x hx]
  simp only [blockUnit, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have h := (isUnit_blockDen g x hx).unit.inv_mul
  calc
    _ = g.det ^ 2 * (cleared x * 1) := by ring
    _ = _ := by rw [← h]; simp only [IsUnit.unit_spec]; ring

/-- The twist at local slots zero and seven. -/
def endpoints (g : Fractional R) (x : Fin 8 → R) : Fin 8 → R :=
  ![g.adj.act (x 0), x 1, x 2, x 3, x 4, x 5, x 6, g.act (x 7)]

/-- The twisted cleared local equation, with no implicit clearing choices. -/
def twisted (g : Fractional R) (x : Fin 8 → R) : R := cleared (endpoints g x)

/-- Polynomial clearing of the endpoint-twisted equation. No inverse occurs
in this expression. -/
def twistedCleared (g : Fractional R) (x : Fin 8 → R) : R :=
  (x 1 - x 3) * (x 2 * g.den (x 7) - g.num (x 7)) * (x 5 - x 4) *
      (x 6 * g.adj.den (x 0) - g.adj.num (x 0)) -
    (x 3 - x 2) * (g.num (x 7) - x 1 * g.den (x 7)) *
      (g.adj.num (x 0) - x 5 * g.adj.den (x 0)) * (x 4 - x 6)

/-- The two endpoint factors used to clear the rational twist. -/
def twistDen (g : Fractional R) (x : Fin 8 → R) : R :=
  g.adj.den (x 0) * g.den (x 7)

/-- Clearing the endpoint denominators produces the explicit polynomial. -/
theorem twisted_mul_den (g : Fractional R) (x : Fin 8 → R)
    (h0 : IsUnit (g.adj.den (x 0))) (h7 : IsUnit (g.den (x 7))) :
    twisted g x * twistDen g x = twistedCleared g x := by
  have h₀ := g.adj.act_mul_den (x 0) h0
  have h₇ := g.act_mul_den (x 7) h7
  have h2 : (x 2 - g.act (x 7)) * g.den (x 7) =
      x 2 * g.den (x 7) - g.num (x 7) := by linear_combination -h₇
  have h6 : (x 6 - g.adj.act (x 0)) * g.adj.den (x 0) =
      x 6 * g.adj.den (x 0) - g.adj.num (x 0) := by linear_combination -h₀
  have h1 : (g.act (x 7) - x 1) * g.den (x 7) =
      g.num (x 7) - x 1 * g.den (x 7) := by linear_combination h₇
  have h5 : (g.adj.act (x 0) - x 5) * g.adj.den (x 0) =
      g.adj.num (x 0) - x 5 * g.adj.den (x 0) := by linear_combination h₀
  calc
    _ = (x 1 - x 3) * ((x 2 - g.act (x 7)) * g.den (x 7)) * (x 5 - x 4) *
        ((x 6 - g.adj.act (x 0)) * g.adj.den (x 0)) -
      (x 3 - x 2) * ((g.act (x 7) - x 1) * g.den (x 7)) *
        ((g.adj.act (x 0) - x 5) * g.adj.den (x 0)) * (x 4 - x 6) := by
      simp only [twisted, cleared, endpoints, twistDen, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = _ := by rw [h2, h6, h1, h5]; rfl

/-- Actual vertex weights in increasing binary-mask order. -/
def weight : Fin 16 → ℕ := ![0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4]

/-- Apply the five level transformations to ambient vertex values. -/
def levels (g : Fractional R) (x : Fin 16 → R) (v : Fin 16) : R :=
  if weight v = 0 then g.adj.act (x v)
  else if weight v ≤ 2 then x v else g.act (x v)

/-- A single explicit regular domain sufficient for all eight faces and both
coordinate directions. It may exclude additional harmless affine points. -/
def Regular (g : Fractional R) (x : Fin 16 → R) : Prop :=
  ∀ v, IsUnit (g.den (x v)) ∧ IsUnit (g.adj.den (x v))

/-- Face side in the established ordered facet table. -/
def lower (f : Fin 8) : Prop := f.val % 2 = 0

instance (f : Fin 8) : Decidable (lower f) := inferInstanceAs (Decidable (f.val % 2 = 0))

/-- Upper faces have identity at their first four slots and `g` at the others. -/
def upperValues (g : Fractional R) (x : Fin 8 → R) : Fin 8 → R :=
  ![x 0, x 1, x 2, x 3, g.act (x 4), g.act (x 5), g.act (x 6), g.act (x 7)]

/-- The face table proves the weight change has precisely two local patterns. -/
theorem face_levels (g : Fractional R) (x : Fin 16 → R) (f : Fin 8) :
    FormalSchwarzianEight.face (levels g x) f =
      if lower f then endpoints g (FormalSchwarzianEight.face x f)
      else upperValues g (FormalSchwarzianEight.face x f) := by
  funext i
  fin_cases f <;> fin_cases i <;>
    simp [FormalSchwarzianEight.face, faceVerts, levels, weight, lower,
      endpoints, upperValues]

/-- On an upper face the block action cancels the inverse at local slot zero. -/
theorem block_endpoints (g : Fractional R) (hg : IsUnit g.det) (x : Fin 8 → R)
    (hx : IsUnit (g.adj.den (x 0))) :
    block g (endpoints g x) = upperValues g x := by
  have h : g.act (g.adj.act (x 0)) = x 0 := by
    simpa using g.adj.adj_act_act (by simpa using hg) (x 0) hx
  funext i
  fin_cases i <;> simp [block, endpoints, upperValues, h]

/-- All denominators in the upper-face block are units. -/
theorem endpoints_regular (g : Fractional R) (hg : IsUnit g.det)
    (x : Fin 16 → R) (hx : Regular g x) (f : Fin 8) :
    BlockRegular g (endpoints g (FormalSchwarzianEight.face x f)) := by
  have h0 : IsUnit (g.den (g.adj.act (x (faceVerts f 0)))) := by
    simpa using g.adj.regular_adj (by simpa using hg) _ (hx _).2
  exact ⟨h0, (hx _).1, (hx _).1, (hx _).1⟩

/-- The face-dependent unit is one on lower faces and the block multiplier
on upper faces. -/
def faceUnit (g : Fractional R) (hg : IsUnit g.det) (x : Fin 16 → R)
    (hx : Regular g x) (f : Fin 8) : Rˣ :=
  if lower f then 1 else
    blockUnit g hg (endpoints g (FormalSchwarzianEight.face x f))
      (endpoints_regular g hg x hx f)

/-- The level transformation sends every cleared face equation to the
corresponding endpoint-twisted equation multiplied by an explicit unit. -/
theorem face_factor (g : Fractional R) (hg : IsUnit g.det) (x : Fin 16 → R)
    (hx : Regular g x) (f : Fin 8) :
    cleared (FormalSchwarzianEight.face (levels g x) f) =
      (faceUnit g hg x hx f : R) * twisted g (FormalSchwarzianEight.face x f) := by
  rw [face_levels]
  by_cases hf : lower f
  · simp [hf, faceUnit, twisted]
  · rw [ite_eq_right hf, faceUnit, ite_eq_right hf, twisted,
      ← block_endpoints g hg _ (hx _).2]
    exact block_factor g hg _ (endpoints_regular g hg x hx f)

/-- A unit multiple generates exactly the same principal ideal. -/
theorem ideal_unit (u : Rˣ) (q : R) :
    Ideal.span ({(u : R) * q} : Set R) = Ideal.span ({q} : Set R) :=
  Ideal.span_singleton_mul_left_unit u.isUnit q

/-- Equality of principal constraints preserves their squares and every power. -/
theorem ideal_unit_pow (u : Rˣ) (q : R) (n : ℕ) :
    Ideal.span ({(u : R) * q} : Set R) ^ n = Ideal.span ({q} : Set R) ^ n := by
  rw [ideal_unit]

/-- Each transformed ambient face ideal equals the twisted face ideal. -/
theorem face_ideal (g : Fractional R) (hg : IsUnit g.det) (x : Fin 16 → R)
    (hx : Regular g x) (f : Fin 8) :
    Ideal.span ({cleared (FormalSchwarzianEight.face (levels g x) f)} : Set R) =
      Ideal.span ({twisted g (FormalSchwarzianEight.face x f)} : Set R) := by
  rw [face_factor g hg x hx f, ideal_unit]

/-- The same identity holds for the squares used in formal density remainders. -/
theorem face_ideal_pow (g : Fractional R) (hg : IsUnit g.det) (x : Fin 16 → R)
    (hx : Regular g x) (f : Fin 8) (n : ℕ) :
    Ideal.span ({cleared (FormalSchwarzianEight.face (levels g x) f)} : Set R) ^ n =
      Ideal.span ({twisted g (FormalSchwarzianEight.face x f)} : Set R) ^ n := by
  rw [face_ideal g hg x hx f]

/-- Every face of the weight-transformed untwisted system is a unit multiple
of the polynomial-cleared endpoint twist. -/
theorem face_cleared_factor (g : Fractional R) (hg : IsUnit g.det) (x : Fin 16 → R)
    (hx : Regular g x) (f : Fin 8) :
    ∃ u : Rˣ, cleared (FormalSchwarzianEight.face (levels g x) f) =
      (u : R) * twistedCleared g (FormalSchwarzianEight.face x f) := by
  let q := FormalSchwarzianEight.face x f
  have hd : IsUnit (twistDen g q) := (hx (faceVerts f 0)).2.mul (hx (faceVerts f 7)).1
  refine ⟨faceUnit g hg x hx f * hd.unit⁻¹, ?_⟩
  rw [face_factor g hg x hx f, ← twisted_mul_den g q (hx _).2 (hx _).1]
  simp only [Units.val_mul]
  have he : (hd.unit⁻¹ : Rˣ).val * twistDen g q = 1 := by
    exact (congrArg (fun z : R ↦ (↑hd.unit⁻¹ : R) * z) hd.unit_spec).symm.trans
      hd.unit.inv_mul
  calc
    _ = (faceUnit g hg x hx f : R) * twisted g q * 1 := by ring
    _ = _ := by rw [← he]; ring

/-- The polynomial-cleared constraints generate the same face ideals. -/
theorem face_cleared_ideal (g : Fractional R) (hg : IsUnit g.det) (x : Fin 16 → R)
    (hx : Regular g x) (f : Fin 8) :
    Ideal.span ({cleared (FormalSchwarzianEight.face (levels g x) f)} : Set R) =
      Ideal.span ({twistedCleared g (FormalSchwarzianEight.face x f)} : Set R) := by
  obtain ⟨u, hu⟩ := face_cleared_factor g hg x hx f
  rw [hu, ideal_unit]

/-- Ideal powers, including squares, also agree for polynomial clearing. -/
theorem face_cleared_ideal_pow (g : Fractional R) (hg : IsUnit g.det) (x : Fin 16 → R)
    (hx : Regular g x) (f : Fin 8) (n : ℕ) :
    Ideal.span ({cleared (FormalSchwarzianEight.face (levels g x) f)} : Set R) ^ n =
      Ideal.span ({twistedCleared g (FormalSchwarzianEight.face x f)} : Set R) ^ n := by
  rw [face_cleared_ideal g hg x hx f]

/-- Mapping a cleared equation along a ring homomorphism evaluates it on the
mapped eight vertex values. -/
theorem map_cleared {S : Type*} [CommRing S] (F : R →+* S) (x : Fin 8 → R) :
    F (cleared x) = cleared (fun i ↦ F (x i)) := by
  simp only [cleared, map_sub, map_mul]

/-- Centered variables of an ambient affine formal chart. -/
def centered {K : Type*} [Field K] (a : Fin 16 → K) (v : Fin 16) :
    MvPowerSeries (Fin 16) K := MvPowerSeries.C (a v) + MvPowerSeries.X v

/-- Away from the poles, the centered formal chart lies in the specified
regular domain. Both forward and inverse denominator conditions are explicit. -/
theorem centered_regular {K : Type*} [Field K] (g : Fractional K) (a : Fin 16 → K)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) :
    Regular (lift g) (centered a) := by
  intro v
  constructor
  · exact regular_lift g _ (ha v).1 v
  · have he : (lift g : Fractional (MvPowerSeries (Fin 16) K)).adj = lift g.adj := by
      simp [lift, Fractional.map, Fractional.adj]
    rw [he]
    exact regular_lift g.adj _ (ha v).2 v

section Formal

open MvPowerSeries

variable {K : Type*} [Field K]

/-- Matrix family implementing the five levels. -/
def levelMatrix (g : Fractional K) (v : Fin 16) : Fractional K :=
  if weight v = 0 then g.adj else if weight v ≤ 2 then ⟨1, 0, 0, 1⟩ else g

/-- The matrix family is precisely the specified weight-dependent action. -/
theorem levelMatrix_act (g : Fractional K) (x : Fin 16 → K) (v : Fin 16) :
    (levelMatrix g v).act (x v) = levels g x v := by
  unfold levelMatrix levels
  split_ifs <;> simp [Fractional.act, Fractional.num, Fractional.den, Ring.inverse_one]

/-- Every level matrix has nonzero determinant. -/
theorem levelMatrix_det (g : Fractional K) (hg : g.det ≠ 0) (v : Fin 16) :
    (levelMatrix g v).det ≠ 0 := by
  unfold levelMatrix
  split_ifs
  · simpa only [Fractional.det_adj] using hg
  · simp [Fractional.det]
  · exact hg

/-- The matrix family is regular at every point in the chosen affine domain. -/
theorem levelMatrix_regular (g : Fractional K) (a : Fin 16 → K)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) (v : Fin 16) :
    (levelMatrix g v).den (a v) ≠ 0 := by
  unfold levelMatrix
  split_ifs
  · exact (ha v).2
  · simp [Fractional.den]
  · exact (ha v).1

/-- Centered formal substitution equivalence for the weight change. -/
def levelCoordinates (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) :
    MvPowerSeries (Fin 16) K ≃ₐ[K] MvPowerSeries (Fin 16) K :=
  coordinates (levelMatrix g) a (levelMatrix_det g hg) (levelMatrix_regular g a ha)

/-- The fractional matrix at each level commutes with inclusion of constants. -/
theorem lift_levelMatrix (g : Fractional K) (v : Fin 16) :
    lift (levelMatrix g v) =
      (if weight v = 0 then (lift g).adj else
        if weight v ≤ 2 then ⟨1, 0, 0, 1⟩ else lift g :
          Fractional (MvPowerSeries (Fin 16) K)) := by
  unfold levelMatrix
  split_ifs <;> simp [lift, Fractional.map, Fractional.adj]

/-- The formal equivalence sends affine coordinates centered at the transformed
point to the actual level transformations of the original affine coordinates. -/
theorem levelCoordinates_variable (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) (v : Fin 16) :
    levelCoordinates g a hg ha (centered (levels g a) v) =
      levels (lift g) (centered a) v := by
  rw [centered, ← levelMatrix_act, levelCoordinates, coordinates_variable,
    lift_levelMatrix]
  unfold levels
  split_ifs <;> simp [centered, Fractional.act, Fractional.num, Fractional.den,
    Ring.inverse_one]

/-- The centered untwisted equation pulls back to a unit times the centered
twisted equation, on each of the eight actual faces. -/
theorem formal_face_factor (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) (f : Fin 8) :
    ∃ u : (MvPowerSeries (Fin 16) K)ˣ,
      levelCoordinates g a hg ha (cleared (FormalSchwarzianEight.face
        (centered (levels g a)) f)) =
        (u : MvPowerSeries (Fin 16) K) *
          twisted (lift g) (FormalSchwarzianEight.face (centered a) f) := by
  have hd : IsUnit (lift g : Fractional (MvPowerSeries (Fin 16) K)).det := by
    simpa [lift] using (isUnit_iff_ne_zero.mpr hg).map (C (σ := Fin 16))
  refine ⟨faceUnit (lift g) hd (centered a) (centered_regular g a ha) f, ?_⟩
  rw [show levelCoordinates g a hg ha (cleared (FormalSchwarzianEight.face
      (centered (levels g a)) f)) =
      cleared (FormalSchwarzianEight.face (levels (lift g) (centered a)) f) from ?_]
  · exact face_factor (lift g) hd _ (centered_regular g a ha) f
  · have hm := map_cleared (levelCoordinates g a hg ha).toRingHom
      (FormalSchwarzianEight.face (centered (levels g a)) f)
    simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, RingHom.coe_coe] at hm
    rw [hm]
    congr 1
    funext i
    exact levelCoordinates_variable g a hg ha (faceVerts f i)

/-- The formal coordinate equivalence maps each principal face ideal to the
twisted principal face ideal, with all pole factors invertible. -/
theorem formal_face_ideal (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) (f : Fin 8) :
    Ideal.map (levelCoordinates g a hg ha).toRingHom
      (Ideal.span ({cleared (FormalSchwarzianEight.face
        (centered (levels g a)) f)} : Set (MvPowerSeries (Fin 16) K))) =
      Ideal.span ({twisted (lift g) (FormalSchwarzianEight.face (centered a) f)} :
        Set (MvPowerSeries (Fin 16) K)) := by
  obtain ⟨u, hu⟩ := formal_face_factor g a hg ha f
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span ({levelCoordinates g a hg ha _} : Set (MvPowerSeries (Fin 16) K)) = _
  rw [hu, ideal_unit]

/-- Squares and arbitrary powers are preserved by the actual formal coordinate
change, rather than just by a pointwise equivalence of solution sets. -/
theorem formal_face_ideal_pow (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) (f : Fin 8) (n : ℕ) :
    Ideal.map (levelCoordinates g a hg ha).toRingHom
      (Ideal.span ({cleared (FormalSchwarzianEight.face
        (centered (levels g a)) f)} : Set (MvPowerSeries (Fin 16) K)) ^ n) =
      Ideal.span ({twisted (lift g) (FormalSchwarzianEight.face (centered a) f)} :
        Set (MvPowerSeries (Fin 16) K)) ^ n := by
  rw [Ideal.map_pow, formal_face_ideal g a hg ha f]

/-- Polynomial-cleared version of the formal unit identity. -/
theorem formal_face_cleared_factor (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) (f : Fin 8) :
    ∃ u : (MvPowerSeries (Fin 16) K)ˣ,
      levelCoordinates g a hg ha (cleared (FormalSchwarzianEight.face
        (centered (levels g a)) f)) =
        (u : MvPowerSeries (Fin 16) K) *
          twistedCleared (lift g) (FormalSchwarzianEight.face (centered a) f) := by
  obtain ⟨u, hu⟩ := formal_face_factor g a hg ha f
  let q := FormalSchwarzianEight.face (centered a) f
  have hr := centered_regular g a ha
  have hd : IsUnit (twistDen (lift g) q) :=
    (hr (faceVerts f 0)).2.mul (hr (faceVerts f 7)).1
  refine ⟨u * hd.unit⁻¹, ?_⟩
  rw [hu, ← twisted_mul_den (lift g) q (hr _).2 (hr _).1]
  simp only [Units.val_mul]
  have he : (hd.unit⁻¹ : (MvPowerSeries (Fin 16) K)ˣ).val * twistDen (lift g) q = 1 := by
    exact (congrArg (fun z : MvPowerSeries (Fin 16) K ↦ (↑hd.unit⁻¹ : _) * z)
      hd.unit_spec).symm.trans hd.unit.inv_mul
  calc
    _ = (u : MvPowerSeries (Fin 16) K) * twisted (lift g) q * 1 := by ring
    _ = _ := by rw [← he]; ring

/-- The polynomial-cleared face ideals are the actual images under the centered
formal algebra equivalence. -/
theorem formal_face_cleared_ideal (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) (f : Fin 8) :
    Ideal.map (levelCoordinates g a hg ha).toRingHom
      (Ideal.span ({cleared (FormalSchwarzianEight.face
        (centered (levels g a)) f)} : Set (MvPowerSeries (Fin 16) K))) =
      Ideal.span ({twistedCleared (lift g) (FormalSchwarzianEight.face (centered a) f)} :
        Set (MvPowerSeries (Fin 16) K)) := by
  obtain ⟨u, hu⟩ := formal_face_cleared_factor g a hg ha f
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span ({levelCoordinates g a hg ha _} : Set (MvPowerSeries (Fin 16) K)) = _
  rw [hu, ideal_unit]

/-- The polynomial-cleared ideal-square transport, with every power included. -/
theorem formal_face_cleared_ideal_pow (g : Fractional K) (a : Fin 16 → K) (hg : g.det ≠ 0)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) (f : Fin 8) (n : ℕ) :
    Ideal.map (levelCoordinates g a hg ha).toRingHom
      (Ideal.span ({cleared (FormalSchwarzianEight.face
        (centered (levels g a)) f)} : Set (MvPowerSeries (Fin 16) K)) ^ n) =
      Ideal.span ({twistedCleared (lift g) (FormalSchwarzianEight.face (centered a) f)} :
        Set (MvPowerSeries (Fin 16) K)) ^ n := by
  rw [Ideal.map_pow, formal_face_cleared_ideal g a hg ha f]

end Formal

end IntegrableSystems.Variational.VBKP.FormalSchwarzianTwist
