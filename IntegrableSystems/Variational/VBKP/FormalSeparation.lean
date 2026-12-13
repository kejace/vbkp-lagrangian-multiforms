module

public import IntegrableSystems.Variational.VBKP.BKP4CubeSeparation
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Formal power series separation on vertex stars

All support conditions and equalities in this file are coefficientwise. The seven
Stanley–Reisner equations imply additivity on the three two-faces over a commutative ring with
no additive natural-number torsion. The corner and planar separation results take
locality and the relation in independent star coordinates as explicit hypotheses.
They do not construct a formal implicit-function chart or assert convergence.

The variables, faces, orientations and forbidden supports agree with the polynomial
modules. In particular, slots `4, 5, 6` denote `12, 13, 23`, respectively.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Finset MvPowerSeries

noncomputable section

section Coefficients

variable {σ R : Type*} [CommRing R]

/-- Every nonzero coefficient has its exponent supported in the indicated variables. -/
def FormalSupported (s : Finset σ) (f : MvPowerSeries σ R) : Prop :=
  ∀ d, coeff d f ≠ 0 → d.support ⊆ s

/-- A formal series is a sum of three series supported in the indicated faces. -/
def FormalFaceSum (s : Fin 3 → Finset σ) (f : MvPowerSeries σ R) : Prop :=
  ∃ g : Fin 3 → MvPowerSeries σ R, f = ∑ j, g j ∧ ∀ j, FormalSupported (s j) (g j)

/-- Keep precisely the coefficients satisfying a predicate; no infinite sum is used. -/
def formalCoefficientPart (P : (σ →₀ ℕ) → Prop) (f : MvPowerSeries σ R) :
    MvPowerSeries σ R := by
  classical
  exact fun d ↦ if P d then coeff d f else 0

open scoped Classical in
@[simp] theorem coeff_formalCoefficientPart (P : (σ →₀ ℕ) → Prop)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (formalCoefficientPart P f) = if P d then coeff d f else 0 := by
  classical
  rfl

/-- Assign every allowed monomial to its first containing face. This works over any
commutative ring and imposes no finiteness condition on the series support. -/
theorem formalFaceSum_of_support (s : Fin 3 → Finset σ) (f : MvPowerSeries σ R)
    (hf : ∀ d, coeff d f ≠ 0 → ∃ j, d.support ⊆ s j) : FormalFaceSum s f := by
  classical
  let A := fun d : σ →₀ ℕ ↦ d.support ⊆ s 0
  let B := fun d : σ →₀ ℕ ↦ d.support ⊆ s 1
  let a := formalCoefficientPart A f
  let b := formalCoefficientPart (fun d ↦ ¬A d ∧ B d) f
  let c := formalCoefficientPart (fun d ↦ ¬A d ∧ ¬B d) f
  refine ⟨![a, b, c], ?_, ?_⟩
  · apply MvPowerSeries.ext
    intro d
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, map_add, a, b, c,
      coeff_formalCoefficientPart]
    by_cases ha : A d <;> by_cases hb : B d <;> simp [ha, hb]
  · intro j d hd
    fin_cases j
    · simp only [a] at hd
      by_cases ha : A d
      · exact ha
      · simp [ha] at hd
    · simp only [b] at hd
      by_cases hab : ¬A d ∧ B d
      · exact hab.2
      · simp [hab] at hd
    · simp only [c] at hd
      by_cases hab : ¬A d ∧ ¬B d
      · have hdf : coeff d f ≠ 0 := by simpa [hab] using hd
        obtain ⟨j, hj⟩ := hf d hdf
        fin_cases j
        · exact (hab.1 hj).elim
        · exact (hab.2 hj).elim
        · exact hj
      · simp [hab] at hd

/-- Three-face additivity excludes coefficients outside the union of the face supports. -/
theorem formalFaceSum_support {s : Fin 3 → Finset σ} {f : MvPowerSeries σ R}
    (hf : FormalFaceSum s f) (d : σ →₀ ℕ) (hd : coeff d f ≠ 0) :
    ∃ j, d.support ⊆ s j := by
  classical
  obtain ⟨g, rfl, hg⟩ := hf
  by_contra h
  have hz : ∀ j, coeff d (g j) = 0 := by
    intro j
    by_contra hj
    exact h ⟨j, hg j d hj⟩
  exact hd (by simp [map_sum, hz])

/-- The support characterization of formal three-face additivity is valid over every
commutative ring, including rings with positive characteristic. -/
theorem formalFaceSum_iff (s : Fin 3 → Finset σ) (f : MvPowerSeries σ R) :
    FormalFaceSum s f ↔ ∀ d, coeff d f ≠ 0 → ∃ j, d.support ⊆ s j :=
  ⟨formalFaceSum_support, formalFaceSum_of_support s f⟩

/-- Formal mixed partial derivatives, composed in the order of the variable list. -/
def formalMixedPartial : List σ → Module.End R (MvPowerSeries σ R)
  | [] => LinearMap.id
  | i :: l => (MvPowerSeries.pderiv i).toLinearMap.comp (formalMixedPartial l)

@[simp] theorem formalMixedPartial_nil (f : MvPowerSeries σ R) :
    formalMixedPartial [] f = f := rfl

@[simp] theorem formalMixedPartial_cons (i : σ) (l : List σ) (f : MvPowerSeries σ R) :
    formalMixedPartial (i :: l) f = MvPowerSeries.pderiv i (formalMixedPartial l f) := rfl

/-- Formal partial derivatives commute, as follows directly from their coefficients. -/
theorem formalPderiv_comm (i j : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  classical
  by_cases h : i = j
  · subst j
    rfl
  · apply MvPowerSeries.ext
    intro d
    simp only [MvPowerSeries.coeff_pderiv, Finsupp.add_apply,
      Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h), add_zero]
    rw [show d + Finsupp.single i 1 + Finsupp.single j 1 =
      d + Finsupp.single j 1 + Finsupp.single i 1 by ac_rfl]
    ring

private theorem formalMixedPartial_pderiv (l : List σ) (i : σ)
    (f : MvPowerSeries σ R) :
    formalMixedPartial l (MvPowerSeries.pderiv i f) =
      MvPowerSeries.pderiv i (formalMixedPartial l f) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [formalMixedPartial_cons, ih, formalPderiv_comm j i]

/-- A mixed formal derivative vanishes if any variable in its list has zero derivative. -/
theorem formalMixedPartial_eq_zero_of_mem {l : List σ} {i : σ} (hi : i ∈ l)
    {f : MvPowerSeries σ R} (hf : MvPowerSeries.pderiv i f = 0) :
    formalMixedPartial l f = 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [formalMixedPartial_cons, ← formalMixedPartial_pderiv, hf, map_zero]
    · rw [formalMixedPartial_cons, ih hi, map_zero]

variable [NoZeroSMulDivisors ℕ R]

private theorem formalCoeff_pderiv_ne_zero {f : MvPowerSeries σ R}
    {d : σ →₀ ℕ} {i : σ} (hd : coeff d f ≠ 0) (hi : d i ≠ 0) :
    coeff (d - Finsupp.single i 1) (MvPowerSeries.pderiv i f) ≠ 0 := by
  classical
  rw [MvPowerSeries.coeff_pderiv, Finsupp.sub_add_single_one_cancel hi]
  have he : (d - Finsupp.single i (1 : ℕ)) i + 1 = d i := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have he' : (((d - Finsupp.single i (1 : ℕ)) i : ℕ) : R) + 1 = (d i : R) := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → R) he
  rw [he', ← nsmul_eq_mul']
  intro hz
  exact (eq_zero_or_eq_zero_of_smul_eq_zero hz).elim hi hd

/-- Over a ring without additive natural-number torsion, a squarefree mixed differential
equation excludes every coefficient whose exponent contains its whole variable list. -/
theorem formalMixedPartial_support_exclusion {l : List σ} (hl : l.Nodup)
    {f : MvPowerSeries σ R} (hf : formalMixedPartial l f = 0)
    {d : σ →₀ ℕ} (hd : coeff d f ≠ 0) : ¬∀ i ∈ l, i ∈ d.support := by
  classical
  induction l generalizing f d with
  | nil => simp_all
  | cons i l ih =>
    intro hall
    have hi : d i ≠ 0 := Finsupp.mem_support_iff.mp (hall i (by simp))
    have hcoeff := formalCoeff_pderiv_ne_zero hd hi
    have htail : formalMixedPartial l (MvPowerSeries.pderiv i f) = 0 := by
      rw [formalMixedPartial_pderiv]
      exact hf
    apply ih (List.nodup_cons.mp hl).2 htail hcoeff
    intro j hj
    have hji : j ≠ i := fun h ↦ (List.nodup_cons.mp hl).1 (h ▸ hj)
    simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji] using
      hall j (List.mem_cons_of_mem i hj)

/-- The seven formal Stanley–Reisner equations in the specified seven variables. -/
def FormalPlanarAnnihilated (f : MvPowerSeries (Fin 7) R) : Prop :=
  ∀ k : Fin 7, formalMixedPartial (planarNonface k) f = 0

/-- The seven equations imply three-square additivity for a formal series. The only
coefficient hypothesis is absence of additive natural-number torsion; characteristic-zero
fields satisfy it. No convergence or bound on the degree is assumed. -/
theorem formalStanleyReisner_decomposition (f : MvPowerSeries (Fin 7) R)
    (hf : FormalPlanarAnnihilated f) : FormalFaceSum planarFace f := by
  apply formalFaceSum_of_support
  intro d hd
  have h := planar_support_classification d.support fun k ↦
    formalMixedPartial_support_exclusion (planarNonface_nodup k) (hf k) hd
  rcases h with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

end Coefficients

section LocalRelations

variable {σ ι R : Type*} [CommRing R]

/-- Scalar multiplication cannot introduce variables into a formal series. -/
theorem formalSupported_smul {s : Finset σ} {f : MvPowerSeries σ R}
    (hf : FormalSupported s f) (r : R) : FormalSupported s (r • f) := by
  intro d hd
  apply hf d
  intro hz
  exact hd (by simp [map_smul, hz])

/-- Support locality implies zero derivative in any missing variable, in any characteristic. -/
theorem formalSupported_pderiv_eq_zero {s : Finset σ} {f : MvPowerSeries σ R}
    (hf : FormalSupported s f) {v : σ} (hv : v ∉ s) :
    MvPowerSeries.pderiv v f = 0 := by
  classical
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_pderiv, map_zero]
  have hz : coeff (d + Finsupp.single v 1) f = 0 := by
    by_contra h
    apply hv
    apply hf _ h
    simp [Finsupp.mem_support_iff]
  rw [hz, zero_mul]

/-- Over a ring without additive natural-number torsion, differential locality and
coefficient locality are equivalent. -/
theorem formalSupported_iff_pderiv [NoZeroSMulDivisors ℕ R]
    (s : Finset σ) (f : MvPowerSeries σ R) :
    FormalSupported s f ↔ ∀ v, v ∉ s → MvPowerSeries.pderiv v f = 0 := by
  refine ⟨fun h _ hv ↦ formalSupported_pderiv_eq_zero h hv, ?_⟩
  intro h d hd v hv
  by_contra hnot
  exact formalMixedPartial_support_exclusion (l := [v]) (by simp)
    (by simpa using h v hnot) hd (by simpa using hv)

/-- In a finite relation with zero sum, each nonzero coefficient of one summand occurs
in the variable stencil of at least one other summand. Only coefficient cancellation
and the stated locality hypotheses are used. -/
theorem formalRelation_support [Fintype ι] (s : ι → Finset σ)
    (p : ι → MvPowerSeries σ R) (hlocal : ∀ i, FormalSupported (s i) (p i))
    (hsum : ∑ i, p i = 0) (t : ι) (d : σ →₀ ℕ) (hd : coeff d (p t) ≠ 0) :
    ∃ i, i ≠ t ∧ d.support ⊆ s i := by
  classical
  by_contra h
  have hz (i : ι) (hi : i ≠ t) : coeff d (p i) = 0 := by
    by_contra hcoeff
    exact h ⟨i, hi, hlocal i d hcoeff⟩
  have he := congrArg (coeff d) hsum
  rw [map_sum, map_zero, sum_eq_single t] at he
  · exact hd he
  · intro i _ hi
    exact hz i hi
  · simp

end LocalRelations

section FourCube

/-- The three squares through the centre in lower face `l`, in the eleven star variables. -/
def formalBKPLowerFace (l : Fin 4) (j : Fin 3) : Finset (Fin 11) :=
  (planarFace j).image (bkpLowerSlot l)

/-- Any two distinct lower faces intersect in one of the three squares of either face.
This includes every choice of the selected lower face, without a symmetry hypothesis. -/
theorem formalBKPLower_intersections : ∀ l m : Fin 4, l ≠ m →
    ∃ j : Fin 3, bkpLowerStencil l ∩ bkpLowerStencil m = formalBKPLowerFace l j := by
  decide

/-- Each mapped forbidden support occurs in exactly its own lower face. -/
theorem formalBKPNonface_unique_lower : ∀ l m : Fin 4, ∀ k : Fin 7,
    (∀ i ∈ planarNonface k, bkpLowerSlot l i ∈ bkpLowerStencil m) ↔ m = l := by
  decide

variable {K : Type*} [Field K]

/-- The corner relation is an identity of formal series in the eleven independent star
variables; chart construction and its interpretation as an on-shell equation are inputs. -/
def FormalBKPCornerEquation (p : Fin 4 → MvPowerSeries (Fin 11) K) : Prop :=
  ∑ l, bkpFaceSign (K := K) (l, false) • p l = 0

/-- In the formal star ring, each Stanley–Reisner operator for face `l` kills every other
face-local summand. No characteristic restriction is needed for this implication. -/
theorem formalBKP_other_lower_annihilated (p : Fin 4 → MvPowerSeries (Fin 11) K)
    (hlocal : ∀ l, FormalSupported (bkpLowerStencil l) (p l))
    (l m : Fin 4) (k : Fin 7) (hm : m ≠ l) :
    formalMixedPartial ((planarNonface k).map (bkpLowerSlot l)) (p m) = 0 := by
  have h : ¬∀ i ∈ planarNonface k, bkpLowerSlot l i ∈ bkpLowerStencil m :=
    fun h ↦ hm ((formalBKPNonface_unique_lower l m k).mp h)
  push Not at h
  obtain ⟨i, hi, hnot⟩ := h
  apply formalMixedPartial_eq_zero_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact formalSupported_pderiv_eq_zero (hlocal m) hnot

/-- Applying any of the seven mapped operators to the formal oriented corner equation
isolates the selected summand, for each of the four lower faces. -/
theorem formalBKP_corner_annihilated (p : Fin 4 → MvPowerSeries (Fin 11) K)
    (hlocal : ∀ l, FormalSupported (bkpLowerStencil l) (p l))
    (hsum : FormalBKPCornerEquation p) (l : Fin 4) (k : Fin 7) :
    formalMixedPartial ((planarNonface k).map (bkpLowerSlot l)) (p l) = 0 := by
  have h := congrArg (formalMixedPartial ((planarNonface k).map (bkpLowerSlot l))) hsum
  rw [map_sum, map_zero, sum_eq_single l] at h
  · rw [map_smul] at h
    have h' := congrArg (fun f ↦ bkpFaceSign (K := K) (l, false) • f) h
    simpa only [smul_smul, bkpFaceSign_sq, one_smul, smul_zero] using h'
  · intro m _ hm
    simp only [map_smul, formalBKP_other_lower_annihilated p hlocal l m k hm, smul_zero]
  · simp

/-- Four-cube formal corner separation: if four series depend only on their seven
non-antipode lower-face variables and their oriented sum is zero in the eleven-variable
star ring, each is a sum of three square-supported series. This coefficient proof works
over every field, and therefore in particular over characteristic-zero fields. -/
theorem formalBKP4Cube_separation (p : Fin 4 → MvPowerSeries (Fin 11) K)
    (hlocal : ∀ l, FormalSupported (bkpLowerStencil l) (p l))
    (hsum : FormalBKPCornerEquation p) : ∀ l, FormalFaceSum (formalBKPLowerFace l) (p l) := by
  intro l
  apply formalFaceSum_of_support
  intro d hd
  have hsign : bkpFaceSign (K := K) (l, false) ≠ 0 := by
    intro hz
    have h := bkpFaceSign_sq (K := K) (l, false)
    simp [hz] at h
  have hd' : coeff d (bkpFaceSign (K := K) (l, false) • p l) ≠ 0 := by
    simpa only [map_smul, smul_eq_mul] using mul_ne_zero hsign hd
  obtain ⟨m, hm, hdm⟩ := formalRelation_support bkpLowerStencil
    (fun l ↦ bkpFaceSign (K := K) (l, false) • p l)
    (fun l ↦ formalSupported_smul (hlocal l) _) hsum l d hd'
  obtain ⟨j, hj⟩ := formalBKPLower_intersections l m (Ne.symm hm)
  refine ⟨j, ?_⟩
  rw [← hj]
  exact subset_inter (hlocal l d hd) hdm

/-- Differential locality can replace coefficient locality in characteristic zero
(more generally, when the coefficient field has no additive natural-number torsion). -/
theorem formalBKP4Cube_separation_of_pderiv [NoZeroSMulDivisors ℕ K]
    (p : Fin 4 → MvPowerSeries (Fin 11) K)
    (hlocal : ∀ l v, v ∉ bkpLowerStencil l → MvPowerSeries.pderiv v (p l) = 0)
    (hsum : FormalBKPCornerEquation p) : ∀ l, FormalFaceSum (formalBKPLowerFace l) (p l) :=
  formalBKP4Cube_separation p
    (fun l ↦ (formalSupported_iff_pderiv _ _).mpr (hlocal l)) hsum

end FourCube

section PlanarGrid

/-- The nineteen free sites of the grid, with its eight outer corners removed. -/
abbrev FormalGrid3 := {v : Grid3 // isCorner v = false}

/-- There are exactly nineteen independent non-corner variables. -/
theorem formalGrid3_card : Fintype.card FormalGrid3 = 19 := by decide

/-- A cube's seven free sites, inside the nineteen-variable ambient ring. -/
def formalPlanarStencil (c : CubeIdx) : Finset FormalGrid3 :=
  univ.filter fun v ↦ v.val ∈ nonCorners c

/-- Reflection about the central grid site sends the positive cube to cube `c`. -/
def formalPlanarReflection (c : CubeIdx) (v : Grid3) : Grid3 :=
  (if c.1 = 1 then v.1 else 2 - v.1,
    if c.2.1 = 1 then v.2.1 else 2 - v.2.1,
    if c.2.2 = 1 then v.2.2 else 2 - v.2.2)

/-- Reflected non-antipode slots are non-corners. -/
theorem formalPlanarReflection_noncorner : ∀ c : CubeIdx, ∀ i : Fin 7,
    isCorner (formalPlanarReflection c (planarSlot i)) = false := by decide

/-- Local seven-slot coordinates on any of the eight cubes, by central reflection. -/
def formalPlanarCubeSlot (c : CubeIdx) (i : Fin 7) : FormalGrid3 :=
  ⟨formalPlanarReflection c (planarSlot i), formalPlanarReflection_noncorner c i⟩

/-- The positive cube uses the original polynomial slot order. -/
def formalPlanarSlot : Fin 7 → FormalGrid3 := formalPlanarCubeSlot positiveCube

/-- Forgetting the non-corner proof recovers the existing grid variable map. -/
theorem formalPlanarSlot_val : ∀ i : Fin 7, (formalPlanarSlot i).val = planarSlot i := by
  decide

/-- Every reflected cube has precisely its seven distinct non-corner slots. -/
theorem formalPlanarCubeSlot_stencil : ∀ c : CubeIdx,
    formalPlanarStencil c = univ.image (formalPlanarCubeSlot c) ∧
      Function.Injective (formalPlanarCubeSlot c) := by decide

/-- The three two-faces through the central site of cube `c` in the free grid variables. -/
def formalPlanarFace (c : CubeIdx) (j : Fin 3) : Finset FormalGrid3 :=
  (planarFace j).image (formalPlanarCubeSlot c)

/-- The intersection of two different cubes is contained in a central two-face of either.
This finite statement includes the coordinate reflections for all eight cubes. -/
theorem formalPlanar_intersections : ∀ c b : CubeIdx, c ≠ b → ∃ j : Fin 3,
    formalPlanarStencil c ∩ formalPlanarStencil b ⊆ formalPlanarFace c j := by decide

/-- Each reflected forbidden support is contained in exactly its own cube's free stencil. -/
theorem formalPlanarNonface_unique_cube : ∀ c b : CubeIdx, ∀ k : Fin 7,
    (∀ i ∈ planarNonface k, formalPlanarCubeSlot c i ∈ formalPlanarStencil b) ↔ b = c := by
  simp only [formalPlanarStencil, mem_filter, mem_univ, true_and]
  decide

variable {R : Type*} [CommRing R]

/-- In the nineteen-variable formal planar ring, the seven operators for cube `c` kill
every other cube-local summand. This uses coefficient locality alone. -/
theorem formalPlanar_other_annihilated (p : CubeIdx → MvPowerSeries FormalGrid3 R)
    (hlocal : ∀ c, FormalSupported (formalPlanarStencil c) (p c))
    (c b : CubeIdx) (k : Fin 7) (hb : b ≠ c) :
    formalMixedPartial ((planarNonface k).map (formalPlanarCubeSlot c)) (p b) = 0 := by
  have h : ¬∀ i ∈ planarNonface k, formalPlanarCubeSlot c i ∈ formalPlanarStencil b :=
    fun h ↦ hb ((formalPlanarNonface_unique_cube c b k).mp h)
  push Not at h
  obtain ⟨i, hi, hnot⟩ := h
  apply formalMixedPartial_eq_zero_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact formalSupported_pderiv_eq_zero (hlocal b) hnot

/-- A zero planar sum forces all seven formal differential equations on each summand. -/
theorem formalPlanarEL3D_annihilated (p : CubeIdx → MvPowerSeries FormalGrid3 R)
    (hlocal : ∀ c, FormalSupported (formalPlanarStencil c) (p c))
    (hsum : ∑ c, p c = 0) (c : CubeIdx) (k : Fin 7) :
    formalMixedPartial ((planarNonface k).map (formalPlanarCubeSlot c)) (p c) = 0 := by
  have h := congrArg (formalMixedPartial ((planarNonface k).map (formalPlanarCubeSlot c))) hsum
  rw [map_sum, map_zero, sum_eq_single c] at h
  · exact h
  · intro b _ hb
    exact formalPlanar_other_annihilated p hlocal c b k hb
  · simp

/-- Strictly three-dimensional formal planar separation: eight series in the nineteen
non-corner variables, each local to its cube's seven free sites and with zero sum,
each split into three central two-face series. This includes the positive cube and all
seven reflected cubes. It uses no four-cube equation, convergence or characteristic bound. -/
theorem formalPlanarEL3D_separation (p : CubeIdx → MvPowerSeries FormalGrid3 R)
    (hlocal : ∀ c, FormalSupported (formalPlanarStencil c) (p c))
    (hsum : ∑ c, p c = 0) : ∀ c, FormalFaceSum (formalPlanarFace c) (p c) := by
  intro c
  apply formalFaceSum_of_support
  intro d hd
  obtain ⟨b, hb, hdb⟩ := formalRelation_support formalPlanarStencil p hlocal hsum c d hd
  obtain ⟨j, hj⟩ := formalPlanar_intersections c b (Ne.symm hb)
  exact ⟨j, (subset_inter (hlocal c d hd) hdb).trans hj⟩

/-- With coefficients free of additive natural-number torsion, differential locality
also suffices for the nineteen-variable formal planar separation theorem. -/
theorem formalPlanarEL3D_separation_of_pderiv [NoZeroSMulDivisors ℕ R]
    (p : CubeIdx → MvPowerSeries FormalGrid3 R)
    (hlocal : ∀ c v, v ∉ formalPlanarStencil c → MvPowerSeries.pderiv v (p c) = 0)
    (hsum : ∑ c, p c = 0) : ∀ c, FormalFaceSum (formalPlanarFace c) (p c) :=
  formalPlanarEL3D_separation p
    (fun c ↦ (formalSupported_iff_pderiv _ _).mpr (hlocal c)) hsum

end PlanarGrid

section PolynomialBridges

variable {σ R : Type*} [CommRing R]

/-- Formal mixed differentiation of an embedded polynomial is its polynomial mixed
derivative. This bridge does not require characteristic zero. -/
theorem formalMixedPartial_coe (l : List σ) (f : MvPolynomial σ R) :
    formalMixedPartial l (f : MvPowerSeries σ R) =
      (mixedPartial l f : MvPolynomial σ R) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [formalMixedPartial_cons, mixedPartial_cons, ih, MvPowerSeries.pderiv_coe]

/-- Coefficient support of a polynomial is unchanged under its embedding into series. -/
theorem formalSupported_coe_iff (s : Finset σ) (f : MvPolynomial σ R) :
    FormalSupported s (f : MvPowerSeries σ R) ↔ ∀ d ∈ f.support, d.support ⊆ s := by
  simp only [FormalSupported, MvPolynomial.coeff_coe, MvPolynomial.mem_support_iff]

/-- Polynomial variable locality and formal coefficient locality agree exactly. -/
theorem formalSupported_coe_iff_vars (s : Finset σ) (f : MvPolynomial σ R) :
    FormalSupported s (f : MvPowerSeries σ R) ↔ f.vars ⊆ s := by
  rw [formalSupported_coe_iff]
  refine ⟨?_, ?_⟩
  · intro h v hv
    obtain ⟨d, hd, hvd⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
    exact h d hd hvd
  · intro h d hd
    exact (MvPolynomial.support_subset_vars_of_mem_support hd).trans h

/-- The seven formal annihilators specialize to exactly the seven polynomial ones. -/
theorem formalPlanarAnnihilated_coe_iff (f : MvPolynomial (Fin 7) R) :
    FormalPlanarAnnihilated (f : MvPowerSeries (Fin 7) R) ↔ PlanarAnnihilated id f := by
  simp only [FormalPlanarAnnihilated, PlanarAnnihilated, List.map_id,
    formalMixedPartial_coe, MvPolynomial.coe_eq_zero_iff]

/-- An embedded seven-variable polynomial has a formal three-square decomposition
exactly when it has a polynomial three-square decomposition. Thus allowing infinitely
many coefficients in the summands does not weaken the polynomial support condition. -/
theorem formalFaceSum_coe_iff (f : MvPolynomial (Fin 7) R) :
    FormalFaceSum planarFace (f : MvPowerSeries (Fin 7) R) ↔ TwoFaceSum f := by
  classical
  refine ⟨?_, ?_⟩
  · intro h
    apply twoFaceSum_of_support
    intro d hd
    obtain ⟨j, hj⟩ := formalFaceSum_support h d
      (by simpa only [MvPolynomial.coeff_coe] using MvPolynomial.mem_support_iff.mp hd)
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  · rintro ⟨a, b, c, he, ha, hb, hc⟩
    refine ⟨![(a : MvPowerSeries (Fin 7) R), b, c], ?_, ?_⟩
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      rw [he, MvPolynomial.coe_add, MvPolynomial.coe_add, add_assoc]
    · intro j
      fin_cases j
      · exact (formalSupported_coe_iff _ a).mpr ha
      · exact (formalSupported_coe_iff _ b).mpr hb
      · exact (formalSupported_coe_iff _ c).mpr hc

/-- The polynomial Stanley–Reisner splitting theorem follows from formal separation
and the exact support bridge, under the same natural-number torsion hypothesis. -/
theorem formalStanleyReisner_polynomial_corollary [NoZeroSMulDivisors ℕ R]
    (f : MvPolynomial (Fin 7) R) (hf : PlanarAnnihilated id f) : TwoFaceSum f :=
  (formalFaceSum_coe_iff f).mp (formalStanleyReisner_decomposition _
    ((formalPlanarAnnihilated_coe_iff f).mpr hf))

/-- Explicit formal form of the seven equations, in slot order `0,1,2,3,12,13,23`. -/
theorem formalPlanarAnnihilated_iff (f : MvPowerSeries (Fin 7) R) :
    FormalPlanarAnnihilated f ↔
      MvPowerSeries.pderiv 4 (MvPowerSeries.pderiv 5 f) = 0 ∧
      MvPowerSeries.pderiv 4 (MvPowerSeries.pderiv 6 f) = 0 ∧
      MvPowerSeries.pderiv 5 (MvPowerSeries.pderiv 6 f) = 0 ∧
      MvPowerSeries.pderiv 4 (MvPowerSeries.pderiv 3 f) = 0 ∧
      MvPowerSeries.pderiv 5 (MvPowerSeries.pderiv 2 f) = 0 ∧
      MvPowerSeries.pderiv 6 (MvPowerSeries.pderiv 1 f) = 0 ∧
      MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 2 (MvPowerSeries.pderiv 3 f)) = 0 := by
  simp [FormalPlanarAnnihilated, Fin.forall_fin_succ, planarNonface]

/-- The seven displayed Stanley–Reisner operators imply a formal decomposition into
the three squares through the centre, over coefficients without natural-number torsion. -/
theorem formalStanleyReisner_decomposition_explicit [NoZeroSMulDivisors ℕ R]
    (f : MvPowerSeries (Fin 7) R)
    (h45 : MvPowerSeries.pderiv 4 (MvPowerSeries.pderiv 5 f) = 0)
    (h46 : MvPowerSeries.pderiv 4 (MvPowerSeries.pderiv 6 f) = 0)
    (h56 : MvPowerSeries.pderiv 5 (MvPowerSeries.pderiv 6 f) = 0)
    (h43 : MvPowerSeries.pderiv 4 (MvPowerSeries.pderiv 3 f) = 0)
    (h52 : MvPowerSeries.pderiv 5 (MvPowerSeries.pderiv 2 f) = 0)
    (h61 : MvPowerSeries.pderiv 6 (MvPowerSeries.pderiv 1 f) = 0)
    (h123 : MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 2 (MvPowerSeries.pderiv 3 f)) = 0) :
    FormalFaceSum planarFace f :=
  formalStanleyReisner_decomposition f
    ((formalPlanarAnnihilated_iff f).mpr ⟨h45, h46, h56, h43, h52, h61, h123⟩)

/-- Polynomial lower-face corner data embed into the formal theorem for all four lower
faces. The hypotheses use exactly the polynomial stencils and corner orientation. -/
theorem formalBKP4Cube_polynomial_bridge {K : Type*} [Field K]
    (p : Fin 4 → MvPolynomial (Fin 11) K)
    (hlocal : ∀ l, (p l).vars ⊆ bkpLowerStencil l) (hsum : BKPStarCornerEquation p) :
    ∀ l, FormalFaceSum (formalBKPLowerFace l) (p l : MvPowerSeries (Fin 11) K) := by
  apply formalBKP4Cube_separation
  · intro l
    exact (formalSupported_coe_iff_vars _ _).mpr (hlocal l)
  · apply MvPowerSeries.ext
    intro d
    have h := congrArg (MvPolynomial.lcoeff K d) hsum
    simpa only [map_sum, map_smul, map_zero, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_coe] using h

/-- Polynomials in the nineteen free planar variables are a direct specialization of
formal planar separation, for the positive cube and every reflected cube. -/
theorem formalPlanarEL3D_polynomial_bridge (p : CubeIdx → MvPolynomial FormalGrid3 R)
    (hlocal : ∀ c, (p c).vars ⊆ formalPlanarStencil c) (hsum : ∑ c, p c = 0) :
    ∀ c, FormalFaceSum (formalPlanarFace c) (p c : MvPowerSeries FormalGrid3 R) := by
  apply formalPlanarEL3D_separation
  · intro c
    exact (formalSupported_coe_iff_vars _ _).mpr (hlocal c)
  · apply MvPowerSeries.ext
    intro d
    have h := congrArg (MvPolynomial.lcoeff R d) hsum
    simpa only [map_sum, map_zero, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_coe] using h

end PolynomialBridges

end

end IntegrableSystems.Variational.VBKP
