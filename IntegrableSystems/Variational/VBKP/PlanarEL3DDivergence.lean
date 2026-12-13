module

public import IntegrableSystems.Variational.VBKP.PlanarEL3DSeparation

/-!
# Off-shell polynomial divergence exactness on the three-cube

Translation of a monomial lying wholly in an upper face differs from that monomial
by a face divergence. Moving such monomials down in all three directions gives an
anchored representative. Distinct translates of nonconstant anchored monomials
cannot coincide. Multiplying the Euler–Lagrange equation by the central variable
therefore isolates each anchored coefficient, with a nonzero natural multiplier.
Natural-number torsion freeness makes the representative constant.

The argument proves exactness for arbitrary cube polynomials, hence in particular
for sums of six two-face polynomials. It concerns polynomial identities off shell;
no analytic regularity or equation of motion is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Finset MvPolynomial

noncomputable section

/-- Lower two-face normal to the first coordinate. -/
def faceX0 : Fin 4 → Fin 8 := ![0, 2, 3, 6]

/-- Upper two-face normal to the first coordinate. -/
def faceX1 : Fin 4 → Fin 8 := ![1, 4, 5, 7]

/-- Lower two-face normal to the second coordinate. -/
def faceY0 : Fin 4 → Fin 8 := ![0, 1, 3, 5]

/-- Upper two-face normal to the second coordinate. -/
def faceY1 : Fin 4 → Fin 8 := ![2, 4, 6, 7]

/-- Lower two-face normal to the third coordinate. -/
def faceZ0 : Fin 4 → Fin 8 := ![0, 1, 2, 4]

/-- Upper two-face normal to the third coordinate. -/
def faceZ1 : Fin 4 → Fin 8 := ![3, 5, 6, 7]

private def face (a : Fin 3) (b : Fin 2) : Fin 4 → Fin 8 :=
  ![![faceX0, faceX1], ![faceY0, faceY1], ![faceZ0, faceZ1]] a b

/-- Coordinates of the eight cube slots. -/
def cubeCoords : Fin 8 → CubeIdx :=
  ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]

/-- Slot number of a cube vertex. -/
def cubeSlot (c : CubeIdx) : Fin 8 :=
  ![![![0, 3], ![2, 6]], ![![1, 5], ![4, 7]]] c.1 c.2.1 c.2.2

private def component {n : ℕ} (c : Fin n × Fin n × Fin n) (a : Fin 3) : Fin n :=
  ![c.1, c.2.1, c.2.2] a

/-- Embed the eight slots in the cube with the given lower endpoints. -/
def shiftCube (c : CubeIdx) (i : Fin 8) : Grid3 :=
  (⟨c.1.val + (cubeCoords i).1.val, by omega⟩,
    ⟨c.2.1.val + (cubeCoords i).2.1.val, by omega⟩,
    ⟨c.2.2.val + (cubeCoords i).2.2.val, by omega⟩)

/-- The slot at the central grid vertex in a given cube. -/
def originSlot (c : CubeIdx) : Fin 8 := cubeSlot (1 - c.1, 1 - c.2.1, 1 - c.2.2)

private theorem shift_injective : ∀ c, Function.Injective (shiftCube c) := by decide
private theorem shift_origin : ∀ c, shiftCube c (originSlot c) = (1, 1, 1) := by decide
private theorem origin_surjective : Function.Surjective originSlot := by decide
private theorem face_injective : ∀ a b, Function.Injective (face a b) := by decide

variable {R : Type*} [CommRing R]

/-- The sum of the three forward face differences. -/
def div3D (A B D : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 8) R :=
  (rename faceX1 A - rename faceX0 A) + (rename faceY1 B - rename faceY0 B) +
    (rename faceZ1 D - rename faceZ0 D)

/-- The autonomous planar Euler–Lagrange operator on the surrounding eight cubes. -/
def planarEL3D (L : MvPolynomial (Fin 8) R) : MvPolynomial Grid3 R :=
  ∑ s : CubeIdx, rename (shiftCube s) (pderiv (originSlot s) L)

@[simp] theorem planarEL3D_add (P Q : MvPolynomial (Fin 8) R) :
    planarEL3D (P + Q) = planarEL3D P + planarEL3D Q := by
  simp [planarEL3D, sum_add_distrib]

@[simp] theorem planarEL3D_sub (P Q : MvPolynomial (Fin 8) R) :
    planarEL3D (P - Q) = planarEL3D P - planarEL3D Q := by
  simp [planarEL3D, sum_sub_distrib]

@[simp] theorem planarEL3D_C (c : R) : planarEL3D (C c) = 0 := by
  simp [planarEL3D]

private def unface : Fin 3 → Fin 8 → Fin 4 :=
  ![![0, 0, 1, 2, 1, 2, 3, 3], ![0, 1, 0, 2, 1, 3, 2, 3],
    ![0, 1, 2, 0, 3, 1, 2, 3]]

private theorem face_derivative (a : Fin 3) (b : Fin 2) (i : Fin 8)
    (P : MvPolynomial (Fin 4) R) :
    pderiv i (rename (face a b) P) =
      if face a b (unface a i) = i then rename (face a b) (pderiv (unface a i) P)
      else 0 := by
  classical
  split_ifs with h
  · calc
      _ = pderiv (face a b (unface a i)) (rename (face a b) P) :=
        congrArg (fun j ↦ pderiv j (rename (face a b) P)) h.symm
      _ = _ := pderiv_rename (face_injective a b) _ P
  · apply pderiv_eq_zero_of_notMem_vars
    intro hi
    obtain ⟨j, _, hj⟩ := mem_image.mp (vars_rename (face a b) P hi)
    exact h (hj ▸ (show face a b (unface a (face a b j)) = face a b j from by
      have ht : ∀ a b j, unface a (face a b j) = j := by decide
      rw [ht]))

private def flip (a : Fin 3) : Fin 8 → Fin 8 :=
  ![![1, 0, 4, 5, 2, 3, 7, 6], ![2, 4, 0, 6, 1, 7, 3, 5],
    ![3, 5, 6, 0, 7, 1, 2, 4]] a

private def flipCube (a : Fin 3) (c : CubeIdx) : CubeIdx := cubeCoords (flip a (cubeSlot c))

private theorem face_EL (a : Fin 3) (P : MvPolynomial (Fin 4) R) :
    planarEL3D (rename (face a 1) P) = planarEL3D (rename (face a 0) P) := by
  classical
  have ht (c : CubeIdx) :
      rename (shiftCube c) (pderiv (originSlot c) (rename (face a 1) P)) =
      rename (shiftCube (flipCube a c))
        (pderiv (originSlot (flipCube a c)) (rename (face a 0) P)) := by
    rcases c with ⟨x, y, z⟩
    fin_cases a <;> fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp only [face_derivative]
    all_goals
      simp [face, faceX0, faceX1, faceY0, faceY1, faceZ0, faceZ1,
        originSlot, unface, flipCube, flip, cubeSlot, cubeCoords, shiftCube, Function.comp_def]
    all_goals
      apply congrArg (fun f : Fin 4 → Grid3 ↦ rename f _)
      funext k
      fin_cases k <;> rfl
  unfold planarEL3D
  simp_rw [ht]
  exact Fintype.sum_bijective (flipCube a) (by
    have h : ∀ a c, flipCube a (flipCube a c) = c := by decide
    exact Function.bijective_iff_has_inverse.mpr ⟨flipCube a, h a, h a⟩) _ _ (fun _ ↦ rfl)

/-- Every total divergence, with an arbitrary constant, has zero Euler–Lagrange operator. -/
theorem planarEL3D_div3D_add_C (A B D : MvPolynomial (Fin 4) R) (c : R) :
    planarEL3D (div3D A B D + C c) = 0 := by
  have hx := face_EL 0 A
  have hy := face_EL 1 B
  have hz := face_EL 2 D
  simpa [div3D, face] using show
    (planarEL3D (rename (face 0 1) A) - planarEL3D (rename (face 0 0) A)) +
    (planarEL3D (rename (face 1 1) B) - planarEL3D (rename (face 1 0) B)) +
    (planarEL3D (rename (face 2 1) D) - planarEL3D (rename (face 2 0) D)) = 0 by
      rw [hx, hy, hz]; simp

/-- Each coordinate minimum of the support is zero, possibly at different vertices. -/
private def Anchored (S : Finset (Fin 8)) : Prop :=
  ∀ a : Fin 3, ∃ i ∈ S, component (cubeCoords i) a = 0

private theorem anchored_unique (s t : CubeIdx) (S T : Finset (Fin 8))
    (hS : Anchored S) (hT : Anchored T)
    (he : S.image (shiftCube s) = T.image (shiftCube t)) : s = t := by
  have hcoord (c : CubeIdx) (i : Fin 8) (a : Fin 3) :
      (component (shiftCube c i) a).val =
        (component c a).val + (component (cubeCoords i) a).val := by
    fin_cases a <;> rfl
  have lower (c e : CubeIdx) (U V : Finset (Fin 8)) (hU : Anchored U)
      (h : U.image (shiftCube c) = V.image (shiftCube e)) (a : Fin 3) :
      component e a ≤ component c a := by
    obtain ⟨i, hi, hz⟩ := hU a
    obtain ⟨j, _, hj⟩ := mem_image.mp (h ▸ mem_image.mpr ⟨i, hi, rfl⟩)
    have hc := congrArg (fun v ↦ (component v a).val) hj
    rw [hcoord, hcoord, hz] at hc
    exact show (component e a).val ≤ (component c a).val by omega
  have h (a : Fin 3) := le_antisymm (lower _ _ _ _ hT he.symm a)
    (lower _ _ _ _ hS he a)
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

private theorem coeff_diagonal (P : MvPolynomial (Fin 8) R) (i : Fin 8)
    (d : Fin 8 →₀ ℕ) : (X i * pderiv i P).coeff d = d i • P.coeff d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [mul_add, hP, hQ]
  | monomial e r =>
    rw [X_mul_pderiv_monomial, coeff_smul]
    by_cases he : e = d
    · subst e; rfl
    · simp [coeff_monomial, he]

private theorem anchored_kernel [NoZeroSMulDivisors ℕ R]
    (P : MvPolynomial (Fin 8) R)
    (hP : ∀ d ∈ P.support, d ≠ 0 → Anchored d.support)
    (hEL : planarEL3D P = 0) : P = C (constantCoeff P) := by
  classical
  have hweighted : (∑ s : CubeIdx,
      rename (shiftCube s) (X (originSlot s) * pderiv (originSlot s) P)) = 0 := by
    simpa only [planarEL3D, mul_sum, map_mul, rename_X, shift_origin, mul_zero] using
      congrArg (X (1, 1, 1) * ·) hEL
  have hz (d : Fin 8 →₀ ℕ) (hd : d ≠ 0) : P.coeff d = 0 := by
    by_contra hn
    have hds := mem_support_iff.mpr hn
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
    obtain ⟨s, hs⟩ := origin_surjective i
    have hcoeff := congrArg (fun Q ↦ Q.coeff (d.mapDomain (shiftCube s))) hweighted
    rw [coeff_sum, sum_eq_single s] at hcoeff
    · rw [coeff_rename_mapDomain _ (shift_injective s), coeff_diagonal, hs,
        AddMonoidAlgebra.coeff_zero] at hcoeff
      exact (eq_zero_or_eq_zero_of_smul_eq_zero hcoeff).elim
        (Finsupp.mem_support_iff.mp hi) hn
    · intro t _ hts
      apply coeff_rename_eq_zero
      intro e he
      rw [coeff_diagonal]
      by_cases he0 : e = 0
      · simp [he0]
      by_cases heP : P.coeff e = 0
      · simp [heP]
      exfalso
      apply hts
      apply anchored_unique t s e.support d.support
        (hP e (mem_support_iff.mpr heP) he0) (hP d hds hd)
      simpa using congrArg Finsupp.support he
    · simp
  ext d
  by_cases hd : d = 0
  · subst d; simp [constantCoeff_eq]
  · simp [hz d hd, coeff_C, Ne.symm hd]

private def IsDiv (P : MvPolynomial (Fin 8) R) : Prop :=
  ∃ A B D, P = div3D A B D

private theorem isDiv_zero : IsDiv (0 : MvPolynomial (Fin 8) R) :=
  ⟨0, 0, 0, by simp [div3D]⟩

private theorem isDiv_add {P Q : MvPolynomial (Fin 8) R}
    (hP : IsDiv P) (hQ : IsDiv Q) : IsDiv (P + Q) := by
  obtain ⟨A, B, D, rfl⟩ := hP
  obtain ⟨A', B', D', rfl⟩ := hQ
  exact ⟨A + A', B + B', D + D', by simp only [div3D, map_add]; abel⟩

private def upper (a : Fin 3) : Finset (Fin 8) := univ.image (face a 1)

private theorem shift_difference (a : Fin 3) (P : MvPolynomial (Fin 8) R)
    (hP : P.vars ⊆ upper a) : IsDiv (P - rename (flip a) P) := by
  classical
  have hr : ↑P.vars ⊆ Set.range (face a 1) := by
    intro i hi
    obtain ⟨j, _, hj⟩ := mem_image.mp (hP hi)
    exact ⟨j, hj⟩
  obtain ⟨A, rfl⟩ := exists_rename_eq_of_vars_subset_range P _ (face_injective a 1) hr
  have hf : ∀ a, flip a ∘ face a 1 = face a 0 := by decide
  rw [rename_rename, hf]
  fin_cases a
  · exact ⟨A, 0, 0, by simp [div3D, face]⟩
  · exact ⟨0, A, 0, by simp [div3D, face]⟩
  · exact ⟨0, 0, A, by simp [div3D, face]⟩

private def move (a : Fin 3) (S : Finset (Fin 8)) : Fin 8 → Fin 8 :=
  if S ⊆ upper a then flip a else id

private def lowerPath (S : Finset (Fin 8)) : Fin 4 → Fin 8 → Fin 8 :=
  ![id, move 0 S, move 1 S ∘ move 0 S, move 2 S ∘ move 1 S ∘ move 0 S]

private theorem lowerPath_step (S : Finset (Fin 8)) (a : Fin 3) :
    lowerPath S a.succ = move a S ∘ lowerPath S a.castSucc := by
  fin_cases a <;> rfl

private theorem lowerPath_upper : ∀ S (a : Fin 3), S ⊆ upper a →
    S.image (lowerPath S a.castSucc) ⊆ upper a := by
  decide +kernel

private theorem lowerPath_anchored :
    ∀ S : Finset (Fin 8), S.Nonempty → Anchored (S.image (lowerPath S 3)) := by
  unfold Anchored
  decide +kernel

private theorem monomial_representative (d : Fin 8 →₀ ℕ) (r : R) :
    ∃ Q : MvPolynomial (Fin 8) R, IsDiv (monomial d r - Q) ∧
      ∀ e ∈ Q.support, e ≠ 0 → Anchored e.support := by
  classical
  let S := d.support
  let P : MvPolynomial (Fin 8) R := monomial d r
  let Q := rename (lowerPath S 3) P
  have hstep (a : Fin 3) : IsDiv
      (rename (lowerPath S a.castSucc) P - rename (lowerPath S a.succ) P) := by
    rw [lowerPath_step, ← rename_rename]
    by_cases h : S ⊆ upper a
    · simp only [move, h, ↓reduceIte]
      apply shift_difference
      apply (vars_rename _ _).trans
      apply (image_subset_image ?_).trans (lowerPath_upper S a h)
      by_cases hr : r = 0
      · simp [P, hr]
      · exact (vars_monomial hr).subset
    · simpa [move, h] using (isDiv_zero : IsDiv (0 : MvPolynomial (Fin 8) R))
  refine ⟨Q, ?_, ?_⟩
  · have h := isDiv_add (isDiv_add (hstep 0) (hstep 1)) (hstep 2)
    have h0 : rename (lowerPath S 0) P = P := by simp [lowerPath]
    convert h using 1
    change P - Q = (rename (lowerPath S 0) P - rename (lowerPath S 1) P) +
      (rename (lowerPath S 1) P - rename (lowerPath S 2) P) +
      (rename (lowerPath S 2) P - Q)
    rw [h0]; abel
  · intro e he he0
    have he' : e = d.mapDomain (lowerPath S 3) := by
      exact mem_singleton.mp (support_monomial_subset (by
        simpa only [Q, P, rename_monomial] using he))
    subst e
    rw [Finsupp.support_mapDomain_of_nonneg (zero_le : 0 ≤ d)]
    apply lowerPath_anchored
    apply Finsupp.support_nonempty_iff.mpr
    intro hd
    exact he0 (by simp [hd])

private theorem anchored_representative (P : MvPolynomial (Fin 8) R) :
    ∃ Q : MvPolynomial (Fin 8) R, IsDiv (P - Q) ∧
      ∀ e ∈ Q.support, e ≠ 0 → Anchored e.support := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d r => exact monomial_representative d r
  | add P Q hP hQ =>
    obtain ⟨P', hP', hnP⟩ := hP
    obtain ⟨Q', hQ', hnQ⟩ := hQ
    refine ⟨P' + Q', ?_, fun e he he0 ↦ ?_⟩
    · convert isDiv_add hP' hQ' using 1; abel
    · rcases mem_union.mp (support_add he) with hp | hq
      · exact hnP e hp he0
      · exact hnQ e hq he0

/-- Off-shell exactness for any polynomial density on the eight cube slots. -/
theorem planarEL3D_exact [NoZeroSMulDivisors ℕ R] (M : MvPolynomial (Fin 8) R)
    (hM : planarEL3D M = 0) :
    ∃ A B D : MvPolynomial (Fin 4) R, ∃ c : R, M = div3D A B D + C c := by
  obtain ⟨Q, ⟨A, B, D, he⟩, hQ⟩ := anchored_representative M
  have hd : planarEL3D (M - Q) = 0 := by
    rw [he]
    simpa using planarEL3D_div3D_add_C A B D (0 : R)
  have hQE : planarEL3D Q = 0 := by simpa [hM] using hd
  have hconst := anchored_kernel Q hQ hQE
  exact ⟨A, B, D, constantCoeff Q, by rw [← he, ← hconst]; abel⟩

/-- The polynomial kernel consists precisely of total divergences and constants. -/
theorem planarEL3D_eq_zero_iff [NoZeroSMulDivisors ℕ R] (M : MvPolynomial (Fin 8) R) :
    planarEL3D M = 0 ↔
      ∃ A B D : MvPolynomial (Fin 4) R, ∃ c : R, M = div3D A B D + C c := by
  constructor
  · exact planarEL3D_exact M
  · rintro ⟨A, B, D, c, rfl⟩
    exact planarEL3D_div3D_add_C A B D c

/-- Exactness for an arbitrary sum of the six opposite two-face polynomials. -/
theorem planarEL3D_twoFace_exact [NoZeroSMulDivisors ℕ R]
    (F0 F1 G0 G1 H0 H1 : MvPolynomial (Fin 4) R)
    (hM : planarEL3D ((rename faceX0 F0 + rename faceX1 F1) +
      (rename faceY0 G0 + rename faceY1 G1) + (rename faceZ0 H0 + rename faceZ1 H1)) = 0) :
    ∃ A B D : MvPolynomial (Fin 4) R, ∃ c : R,
      (rename faceX0 F0 + rename faceX1 F1) + (rename faceY0 G0 + rename faceY1 G1) +
        (rename faceZ0 H0 + rename faceZ1 H1) = div3D A B D + C c :=
  planarEL3D_exact _ hM

end

end IntegrableSystems.Variational.VBKP
