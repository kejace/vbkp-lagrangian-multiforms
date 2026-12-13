module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Tactic

/-!
# Polynomial planar Euler–Lagrange separation in three dimensions

The eight cubes in the three-by-three-by-three grid have disjoint outer corners.
Seven minimal nonfaces of the three coordinate two-faces uniquely determine the
positive cube. Differentiating a relation between cube-local polynomials therefore
annihilates its positive summand by the seven Stanley–Reisner operators.

Over a ring without additive natural-number torsion, these differential conditions
exclude precisely the monomials not lying in a coordinate two-face. Partitioning
the remaining monomials gives a sum of three two-face polynomials. The support
partition itself works over every commutative ring.

This is the polynomial separation step of Theorem 2 in
`docs/research/V-BKP/conjh-phase1-proof-draft.md`; analytic coordinate charts,
holomorphic decomposition, and subsequent divergence exactness are separate claims.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Finset MvPolynomial

noncomputable section

/-- Grid indices encode the coordinates `-1, 0, 1` by `0, 1, 2`. -/
abbrev Grid3 := Fin 3 × Fin 3 × Fin 3

/-- A cube index gives its three lower endpoints in grid indices. -/
abbrev CubeIdx := Fin 2 × Fin 2 × Fin 2

/-- The eight outer corners of the grid. -/
def isCorner (v : Grid3) : Bool :=
  (v.1 == 0 || v.1 == 2) && (v.2.1 == 0 || v.2.1 == 2) &&
    (v.2.2 == 0 || v.2.2 == 2)

/-- The eight vertices covered by an elementary cube. -/
def cubeVertices (c : CubeIdx) : Finset Grid3 :=
  univ.filter fun v ↦
    c.1.val ≤ v.1.val ∧ v.1.val ≤ c.1.val + 1 ∧
    c.2.1.val ≤ v.2.1.val ∧ v.2.1.val ≤ c.2.1.val + 1 ∧
    c.2.2.val ≤ v.2.2.val ∧ v.2.2.val ≤ c.2.2.val + 1

/-- The seven vertices left after removing the outer corner of a cube. -/
def nonCorners (c : CubeIdx) : Finset Grid3 :=
  (cubeVertices c).filter fun v ↦ isCorner v = false

/-- The cube with physical coordinates in `{0, 1}³`. -/
def positiveCube : CubeIdx := (1, 1, 1)

/-- Non-corner slots of the positive cube, in the order used in the proof draft. -/
def planarSlot : Fin 7 → Grid3 :=
  ![(1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2),
    (2, 2, 1), (2, 1, 2), (1, 2, 2)]

/-- The seven squarefree generators of the Stanley–Reisner ideal. -/
def planarNonface : Fin 7 → List (Fin 7) :=
  ![[4, 5], [4, 6], [5, 6], [4, 3], [5, 2], [6, 1], [1, 2, 3]]

/-- The three coordinate two-faces through slot zero. -/
def planarFace : Fin 3 → Finset (Fin 7) :=
  ![{0, 1, 2, 4}, {0, 1, 3, 5}, {0, 2, 3, 6}]

/-- Every outer corner is covered by exactly one elementary cube. -/
theorem corner_unique_cube :
    ∀ v : Grid3, isCorner v = true → ∃! c : CubeIdx, v ∈ cubeVertices c := by
  unfold ExistsUnique
  decide

/-- Each forbidden subset lies in the positive cube and in no other cube. -/
theorem planarNonface_unique_cube :
    ∀ k : Fin 7, ∀ c : CubeIdx,
      (∀ i ∈ planarNonface k, planarSlot i ∈ cubeVertices c) ↔ c = positiveCube := by
  decide

/-- The slot map lists precisely the seven non-corner vertices. -/
theorem nonCorners_positiveCube : nonCorners positiveCube = univ.image planarSlot := by
  decide

/-- The seven slots are distinct. -/
theorem planarSlot_injective : Function.Injective planarSlot := by
  decide

/-- No generator differentiates twice in the same variable. -/
theorem planarNonface_nodup : ∀ k : Fin 7, (planarNonface k).Nodup := by
  decide

/-- Avoiding the seven minimal nonfaces is equivalent to lying in one of the faces. -/
theorem planar_support_classification :
    ∀ s : Finset (Fin 7),
      (∀ k : Fin 7, ¬∀ i ∈ planarNonface k, i ∈ s) →
      s ⊆ planarFace 0 ∨ s ⊆ planarFace 1 ∨ s ⊆ planarFace 2 := by
  decide +kernel

section Differential

variable {σ τ R : Type*} [CommRing R]

/-- A list of variables specifies a composition of partial derivatives. -/
def mixedPartial : List σ → Module.End R (MvPolynomial σ R)
  | [] => LinearMap.id
  | i :: l => (pderiv i).toLinearMap.comp (mixedPartial l)

@[simp] theorem mixedPartial_nil (f : MvPolynomial σ R) : mixedPartial [] f = f := rfl

@[simp] theorem mixedPartial_cons (i : σ) (l : List σ) (f : MvPolynomial σ R) :
    mixedPartial (i :: l) f = pderiv i (mixedPartial l f) := rfl

private theorem mixedPartial_pderiv (l : List σ) (i : σ) (f : MvPolynomial σ R) :
    mixedPartial l (pderiv i f) = pderiv i (mixedPartial l f) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [mixedPartial_cons, ih, pderiv_comm j i]

/-- One missing variable kills any mixed operator containing it. -/
theorem mixedPartial_eq_zero_of_mem {l : List σ} {i : σ} (hi : i ∈ l)
    {f : MvPolynomial σ R} (hf : pderiv i f = 0) : mixedPartial l f = 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [mixedPartial_cons, ← mixedPartial_pderiv, hf, map_zero]
    · rw [mixedPartial_cons, ih hi, map_zero]

/-- Mixed partials commute with injective renaming of the variables. -/
theorem mixedPartial_rename (u : σ → τ) (hu : Function.Injective u)
    (l : List σ) (f : MvPolynomial σ R) :
    mixedPartial (l.map u) (rename u f) = rename u (mixedPartial l f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, mixedPartial_cons, ih, pderiv_rename hu]

/-- The seven Stanley–Reisner differential equations, with arbitrary slot variables. -/
def PlanarAnnihilated (u : Fin 7 → σ) (f : MvPolynomial σ R) : Prop :=
  ∀ k : Fin 7, mixedPartial ((planarNonface k).map u) f = 0

/-- Explicit form of the seven operators, including the third-order generator. -/
theorem planarAnnihilated_iff (u : Fin 7 → σ) (f : MvPolynomial σ R) :
    PlanarAnnihilated u f ↔
      pderiv (u 4) (pderiv (u 5) f) = 0 ∧
      pderiv (u 4) (pderiv (u 6) f) = 0 ∧
      pderiv (u 5) (pderiv (u 6) f) = 0 ∧
      pderiv (u 4) (pderiv (u 3) f) = 0 ∧
      pderiv (u 5) (pderiv (u 2) f) = 0 ∧
      pderiv (u 6) (pderiv (u 1) f) = 0 ∧
      pderiv (u 1) (pderiv (u 2) (pderiv (u 3) f)) = 0 := by
  simp [PlanarAnnihilated, Fin.forall_fin_succ, planarNonface]

/-- A relation between the eight cube-local polynomials isolates the positive term. -/
theorem planarEL3D_annihilated (p : CubeIdx → MvPolynomial Grid3 R)
    (hlocal : ∀ c v, v ∉ nonCorners c → pderiv v (p c) = 0)
    (hsum : ∑ c, p c = 0) : PlanarAnnihilated planarSlot (p positiveCube) := by
  classical
  intro k
  have hother (c : CubeIdx) (hc : c ≠ positiveCube) :
      mixedPartial ((planarNonface k).map planarSlot) (p c) = 0 := by
    have h : ¬∀ i ∈ planarNonface k, planarSlot i ∈ cubeVertices c :=
      fun h ↦ hc ((planarNonface_unique_cube k c).mp h)
    push Not at h
    obtain ⟨i, hi, hnot⟩ := h
    apply mixedPartial_eq_zero_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)
    exact hlocal c _ (fun hv ↦ hnot (mem_filter.mp hv).1)
  have h := congrArg (mixedPartial ((planarNonface k).map planarSlot)) hsum
  rw [map_sum, map_zero, sum_eq_single positiveCube] at h
  · exact h
  · intro c _ hc
    exact hother c hc
  · simp

variable [NoZeroSMulDivisors ℕ R]

private theorem coeff_pderiv_ne_zero {f : MvPolynomial σ R} {d : σ →₀ ℕ} {i : σ}
    (hd : f.coeff d ≠ 0) (hi : d i ≠ 0) :
    (pderiv i f).coeff (d - Finsupp.single i 1) ≠ 0 := by
  classical
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi]
  have he : (d - Finsupp.single i (1 : ℕ)) i + 1 = d i := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have he' : (((d - Finsupp.single i (1 : ℕ)) i : ℕ) : R) + 1 = (d i : R) := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → R) he
  rw [he', mul_comm, ← nsmul_eq_mul]
  intro hz
  exact (eq_zero_or_eq_zero_of_smul_eq_zero hz).elim hi hd

/-- A squarefree mixed differential equation excludes every divisible monomial. -/
theorem mixedPartial_support_exclusion {l : List σ} (hl : l.Nodup)
    {f : MvPolynomial σ R} (hf : mixedPartial l f = 0)
    {d : σ →₀ ℕ} (hd : d ∈ f.support) : ¬∀ i ∈ l, i ∈ d.support := by
  classical
  induction l generalizing f d with
  | nil => simp_all
  | cons i l ih =>
    intro hall
    have hi : d i ≠ 0 := Finsupp.mem_support_iff.mp (hall i (by simp))
    have hcoeff := coeff_pderiv_ne_zero (mem_support_iff.mp hd) hi
    have htail : mixedPartial l (pderiv i f) = 0 := by
      rw [mixedPartial_pderiv]
      exact hf
    apply ih (List.nodup_cons.mp hl).2 htail (mem_support_iff.mpr hcoeff)
    intro j hj
    have hji : j ≠ i := fun h ↦ (List.nodup_cons.mp hl).1 (h ▸ hj)
    simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji] using
      hall j (List.mem_cons_of_mem i hj)

/-- Differential locality implies actual variable support over a torsion-free ring. -/
theorem vars_subset_of_pderiv_eq_zero (f : MvPolynomial σ R) (s : Finset σ)
    (hf : ∀ v, v ∉ s → pderiv v f = 0) : f.vars ⊆ s := by
  classical
  intro v hv
  by_contra hnot
  obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).mp hv
  exact mixedPartial_support_exclusion (l := [v]) (by simp)
    (by simpa using hf v hnot) hd (by simpa using hvd)

end Differential

section Decomposition

variable {R : Type*} [CommRing R]

/-- Every monomial uses only variables in the specified finite face. -/
def FaceSupported (s : Finset (Fin 7)) (f : MvPolynomial (Fin 7) R) : Prop :=
  ∀ d ∈ f.support, d.support ⊆ s

/-- A decomposition into the three coordinate two-faces, allowing overlaps. -/
def TwoFaceSum (f : MvPolynomial (Fin 7) R) : Prop :=
  ∃ f₁ f₂ f₃ : MvPolynomial (Fin 7) R,
    f = f₁ + f₂ + f₃ ∧ FaceSupported (planarFace 0) f₁ ∧
      FaceSupported (planarFace 1) f₂ ∧ FaceSupported (planarFace 2) f₃

/-- Partitioning allowed monomials proves decomposition over any commutative ring. -/
theorem twoFaceSum_of_support (f : MvPolynomial (Fin 7) R)
    (hf : ∀ d ∈ f.support,
      d.support ⊆ planarFace 0 ∨ d.support ⊆ planarFace 1 ∨ d.support ⊆ planarFace 2) :
    TwoFaceSum f := by
  classical
  let A := fun d : Fin 7 →₀ ℕ ↦ d.support ⊆ planarFace 0
  let B := fun d : Fin 7 →₀ ℕ ↦ d.support ⊆ planarFace 1
  refine ⟨AddMonoidAlgebra.ofCoeff (f.coeff.filter A),
    AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun d ↦ ¬A d ∧ B d)),
    AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun d ↦ ¬A d ∧ ¬B d)), ?_, ?_, ?_, ?_⟩
  · ext d
    change f.coeff d = (if A d then f.coeff d else 0) +
      (if ¬A d ∧ B d then f.coeff d else 0) +
      (if ¬A d ∧ ¬B d then f.coeff d else 0)
    by_cases ha : A d <;> by_cases hb : B d <;> simp [ha, hb]
  · intro d hd
    exact (mem_filter.mp hd).2
  · intro d hd
    exact (mem_filter.mp hd).2.2
  · intro d hd
    obtain ⟨hd, ha, hb⟩ := mem_filter.mp hd
    exact (hf d hd).resolve_left ha |>.resolve_left hb

/-- The Stanley–Reisner differential equations force a sum of two-face polynomials. -/
theorem stanleyReisner_twoFace_decomposition [NoZeroSMulDivisors ℕ R]
    (f : MvPolynomial (Fin 7) R) (hf : PlanarAnnihilated id f) : TwoFaceSum f := by
  apply twoFaceSum_of_support f
  intro d hd
  apply planar_support_classification
  intro k
  exact mixedPartial_support_exclusion (planarNonface_nodup k)
    (by simpa using hf k) hd

/-- A formulation with the seven mixed derivative hypotheses written explicitly. -/
theorem stanleyReisner_twoFace_decomposition_explicit [NoZeroSMulDivisors ℕ R]
    (f : MvPolynomial (Fin 7) R)
    (h45 : pderiv 4 (pderiv 5 f) = 0) (h46 : pderiv 4 (pderiv 6 f) = 0)
    (h56 : pderiv 5 (pderiv 6 f) = 0) (h43 : pderiv 4 (pderiv 3 f) = 0)
    (h52 : pderiv 5 (pderiv 2 f) = 0) (h61 : pderiv 6 (pderiv 1 f) = 0)
    (h123 : pderiv 1 (pderiv 2 (pderiv 3 f)) = 0) : TwoFaceSum f := by
  apply stanleyReisner_twoFace_decomposition f
  exact (planarAnnihilated_iff id f).mpr ⟨h45, h46, h56, h43, h52, h61, h123⟩

/-- The positive summand of a cube-local relation is a sum of three two-face terms.
The equality is in the full grid polynomial ring, with the faces embedded by the slot map. -/
theorem planarEL3D_separates_into_twoFaceSum [NoZeroSMulDivisors ℕ R]
    (p : CubeIdx → MvPolynomial Grid3 R)
    (hlocal : ∀ c v, v ∉ nonCorners c → pderiv v (p c) = 0)
    (hsum : ∑ c, p c = 0) :
    ∃ f₁ f₂ f₃ : MvPolynomial (Fin 7) R,
      p positiveCube = rename planarSlot f₁ + rename planarSlot f₂ + rename planarSlot f₃ ∧
      FaceSupported (planarFace 0) f₁ ∧ FaceSupported (planarFace 1) f₂ ∧
      FaceSupported (planarFace 2) f₃ := by
  classical
  have hv := vars_subset_of_pderiv_eq_zero (p positiveCube) (nonCorners positiveCube)
    (hlocal positiveCube)
  have hr : ↑(p positiveCube).vars ⊆ Set.range planarSlot := by
    intro v hv'
    have hm := hv hv'
    rw [nonCorners_positiveCube] at hm
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := exists_rename_eq_of_vars_subset_range (p positiveCube)
    planarSlot planarSlot_injective hr
  have ha := planarEL3D_annihilated p hlocal hsum
  have hfa : PlanarAnnihilated id f := by
    intro k
    apply rename_injective planarSlot planarSlot_injective
    simpa only [List.map_id, map_zero, ← mixedPartial_rename planarSlot
      planarSlot_injective, hf] using ha k
  obtain ⟨f₁, f₂, f₃, he, h₁, h₂, h₃⟩ := stanleyReisner_twoFace_decomposition f hfa
  refine ⟨f₁, f₂, f₃, ?_, h₁, h₂, h₃⟩
  rw [← hf, he, map_add, map_add]

end Decomposition

end

end IntegrableSystems.Variational.VBKP
