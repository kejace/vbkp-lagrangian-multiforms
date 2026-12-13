module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianTwist
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Nonemptiness of the regular Schwarzian twist locus

Common translation preserves the cleared equation, its slopes and its normalized
Hessian. We translate the committed simultaneous witness to avoid finitely many
poles, then apply the inverse level transformations. Both forward and adjugate
denominators are excluded at every resulting coordinate. The conclusion includes
all eight polynomial-cleared twisted equations, with no chart or gluing premise.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianTwistLocus

open FormalMobiusCoordinates FormalSchwarzianNormalization

variable {K : Type*} [Field K]

/-- Common translation of an indexed configuration. -/
def translate {ι : Type*} (x : ι → K) (t : K) : ι → K := fun i ↦ x i + t

/-- Polynomial substitution implementing a common translation. -/
def translation (t : K) : TriplePoly K →+* TriplePoly K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ MvPolynomial.X i + MvPolynomial.C t)

/-- Evaluation of the translated polynomial translates the evaluation point. -/
theorem eval_translation (x : Fin 8 → K) (t : K) (P : TriplePoly K) :
    MvPolynomial.eval x (translation t P) = MvPolynomial.eval (translate x t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translation]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, hP]
    congr 1
    simp [translation, translate]

/-- A common constant translation commutes with each partial derivative. -/
theorem pderiv_translation (t : K) (P : TriplePoly K) (i : Fin 8) :
    MvPolynomial.pderiv i (translation t P) =
      translation t (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [translation]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P j hP =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hP, map_add]
    have hX : translation t (MvPolynomial.X j) =
        MvPolynomial.X j + MvPolynomial.C t := by simp [translation]
    rw [hX]
    by_cases h : j = i
    · subst j
      simp
    · simp [h, MvPolynomial.pderiv_X]

/-- The cleared Schwarzian polynomial depends only on differences. -/
theorem translation_polynomial (t : K) :
    translation t (polynomial (K := K)) = polynomial := by
  simp [translation, polynomial, FormalSchwarzianCell.cleared]

/-- Translation leaves the polynomial gradient unchanged. -/
theorem translation_slopePoly (t : K) (i : Fin 8) :
    translation t (slopePoly (K := K) i) = slopePoly i := by
  rw [slopePoly, ← pderiv_translation, translation_polynomial]

/-- Translation leaves the unnormalized polynomial Hessian unchanged. -/
theorem translation_hessianPoly (t : K) (i j : Fin 8) :
    translation t (hessianPoly (K := K) i j) = hessianPoly i j := by
  rw [hessianPoly, ← pderiv_translation, ← pderiv_translation, translation_polynomial]

/-- The cleared equation is invariant under common translation. -/
theorem cleared_translate (x : Fin 8 → K) (t : K) :
    FormalSchwarzianCell.cleared (translate x t) = FormalSchwarzianCell.cleared x := by
  simp [FormalSchwarzianCell.cleared, translate]

/-- All actual first derivatives are invariant under common translation. -/
theorem slope_translate (x : Fin 8 → K) (t : K) (i : Fin 8) :
    slope (translate x t) i = slope x i := by
  unfold slope
  rw [← eval_translation, translation_slopePoly]

/-- Inverse-slope normalization also preserves the Hessian under translation. -/
theorem hessian_translate (x : Fin 8 → K) (t : K) :
    hessian (translate x t) = hessian x := by
  funext i j
  simp only [hessian, slope_translate]
  rw [← eval_translation, translation_hessianPoly]

/-- The cross-ratio denominator test is invariant under translation. -/
theorem crossDenominator_translate (x : Fin 8 → K) (t : K) :
    MvPolynomial.eval (translate x t) FormalSchwarzianOpen.crossDenominator =
      MvPolynomial.eval x FormalSchwarzianOpen.crossDenominator := by
  simp [FormalSchwarzianOpen.crossDenominator, translate]

/-- Translation preserves all local solution and rigidity conditions. -/
theorem cell_locus_translate (x : Fin 8 → K) (t : K) :
    FormalSchwarzianOpen.Locus (translate x t) ↔ FormalSchwarzianOpen.Locus x := by
  simp only [FormalSchwarzianOpen.locus_iff_conditions, cleared_translate,
    slope_translate, crossDenominator_translate, hessian_translate]

/-- Face restriction commutes with common translation. -/
theorem face_translate (x : Fin 16 → K) (t : K) (f : Fin 8) :
    FormalSchwarzianEight.face (translate x t) f =
      translate (FormalSchwarzianEight.face x f) t := rfl

/-- The complete simultaneous eight-face locus is translation invariant. -/
theorem locus_translate (x : Fin 16 → K) (t : K) :
    FormalSchwarzianEight.Locus (translate x t) ↔ FormalSchwarzianEight.Locus x := by
  simp only [FormalSchwarzianEight.Locus, face_translate, cell_locus_translate]

/-- A nonsingular fractional denominator has at most one affine zero. -/
theorem den_zero_subsingleton (g : Fractional K) (hg : g.det ≠ 0) :
    Set.Subsingleton {x : K | g.den x = 0} := by
  intro x hx y hy
  change g.c * x + g.d = 0 at hx
  change g.c * y + g.d = 0 at hy
  by_cases hc : g.c = 0
  · have hd : g.d = 0 := by simpa [hc] using hx
    exact (hg (by simp [Fractional.det, hc, hd])).elim
  · apply (mul_left_cancel₀ hc)
    linear_combination hx - hy

/-- Fractional action is injective on its explicit regular domain. -/
theorem act_injective_regular (g : Fractional K) (hg : g.det ≠ 0)
    {x y : K} (hx : g.den x ≠ 0) (hy : g.den y ≠ 0)
    (hxy : g.act x = g.act y) : x = y := by
  have h := g.difference x y (isUnit_iff_ne_zero.mpr hx) (isUnit_iff_ne_zero.mpr hy)
  rw [hxy, sub_self, zero_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hg)

/-- Bad translations for a fractional change followed by a denominator test. -/
def bad (h q : Fractional K) (b : K) : Set K :=
  {t | h.den (b + t) = 0 ∨ q.den (h.act (b + t)) = 0}

/-- Only finitely many translations can fail any one composed denominator test. -/
theorem bad_finite (h q : Fractional K) (hh : h.det ≠ 0) (hq : q.det ≠ 0)
    (b : K) : (bad h q b).Finite := by
  have hp : Set.Subsingleton {t : K | h.den (b + t) = 0} := by
    intro t ht s hs
    exact add_left_cancel (den_zero_subsingleton h hh ht hs)
  have hr : Set.Subsingleton
      {t : K | h.den (b + t) ≠ 0 ∧ q.den (h.act (b + t)) = 0} := by
    intro t ht s hs
    apply add_left_cancel (a := b)
    exact act_injective_regular h hh ht.1 hs.1
      (den_zero_subsingleton q hq ht.2 hs.2)
  apply (hp.finite.union hr.finite).subset
  intro t ht
  by_cases ht' : h.den (b + t) = 0
  · exact Or.inl ht'
  · exact Or.inr ⟨ht', ht.resolve_left ht'⟩

/-- The inverse of the specified transformation at each vertex level. -/
def inverseLevels (g : Fractional K) (x : Fin 16 → K) (v : Fin 16) : K :=
  (FormalSchwarzianTwist.levelMatrix g v).adj.act (x v)

/-- Inverse levels recover the desired untwisted configuration away from their poles. -/
theorem levels_inverseLevels (g : Fractional K) (hg : g.det ≠ 0)
    (x : Fin 16 → K)
    (hx : ∀ v, (FormalSchwarzianTwist.levelMatrix g v).adj.den (x v) ≠ 0) :
    FormalSchwarzianTwist.levels g (inverseLevels g x) = x := by
  funext v
  rw [← FormalSchwarzianTwist.levelMatrix_act]
  simpa only [inverseLevels, Fractional.adj_adj] using
    (FormalSchwarzianTwist.levelMatrix g v).adj.adj_act_act
    (by simpa using isUnit_iff_ne_zero.mpr (FormalSchwarzianTwist.levelMatrix_det g hg v))
    (x v) (isUnit_iff_ne_zero.mpr (hx v))

section Nonempty

variable [CharZero K]

/-- Translate any configuration so every inverse level is defined and its image
avoids both forward and adjugate poles, at all sixteen vertices. -/
theorem exists_regular_inverse_translate (g : Fractional K) (hg : g.det ≠ 0)
    (x : Fin 16 → K) : ∃ t : K,
      (∀ v, (FormalSchwarzianTwist.levelMatrix g v).adj.den (x v + t) ≠ 0) ∧
      (∀ v, g.den (inverseLevels g (translate x t) v) ≠ 0 ∧
        g.adj.den (inverseLevels g (translate x t) v) ≠ 0) := by
  let h (v : Fin 16) := (FormalSchwarzianTwist.levelMatrix g v).adj
  have hh (v : Fin 16) : (h v).det ≠ 0 := by
    simpa [h] using FormalSchwarzianTwist.levelMatrix_det g hg v
  have hf : (⋃ v : Fin 16, bad (h v) g (x v) ∪ bad (h v) g.adj (x v)).Finite :=
    Set.finite_iUnion fun v ↦ (bad_finite _ _ (hh v) hg _).union
      (bad_finite _ _ (hh v) (by simpa using hg) _)
  obtain ⟨t, ht⟩ := hf.exists_notMem
  have hgood (v : Fin 16) :
      t ∉ bad (h v) g (x v) ∧ t ∉ bad (h v) g.adj (x v) := by
    have hv : t ∉ bad (h v) g (x v) ∪ bad (h v) g.adj (x v) :=
      fun hu ↦ ht (Set.mem_iUnion.mpr ⟨v, hu⟩)
    exact not_or.mp hv
  refine ⟨t, ?_, ?_⟩
  · intro v hz
    exact (hgood v).1 (Or.inl hz)
  · intro v
    exact ⟨fun hz ↦ (hgood v).1 (Or.inr hz),
      fun hz ↦ (hgood v).2 (Or.inr hz)⟩

/-- For every nonsingular Möbius matrix there is a point with all thirty-two
forward and inverse denominators nonzero whose level transform lies in the
simultaneous untwisted rigidity locus. -/
theorem exists_locus (g : Fractional K) (hg : g.det ≠ 0) :
    ∃ a : Fin 16 → K, (∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) ∧
      FormalSchwarzianEight.Locus (FormalSchwarzianTwist.levels g a) := by
  obtain ⟨t, ht, ha⟩ := exists_regular_inverse_translate g hg
    (FormalSchwarzianEight.point (K := K))
  refine ⟨inverseLevels g (translate FormalSchwarzianEight.point t), ha, ?_⟩
  rw [levels_inverseLevels g hg (translate FormalSchwarzianEight.point t) ht]
  exact (locus_translate _ _).mpr FormalSchwarzianEight.point_mem

end Nonempty

/-- On the regular locus, all eight polynomial-cleared twisted equations vanish. -/
theorem twistedCleared_eq_zero (g : Fractional K) (hg : g.det ≠ 0)
    (a : Fin 16 → K) (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0)
    (hl : FormalSchwarzianEight.Locus (FormalSchwarzianTwist.levels g a))
    (f : Fin 8) :
    FormalSchwarzianTwist.twistedCleared g (FormalSchwarzianEight.face a f) = 0 := by
  have hr : FormalSchwarzianTwist.Regular g a := fun v ↦
    ⟨isUnit_iff_ne_zero.mpr (ha v).1, isUnit_iff_ne_zero.mpr (ha v).2⟩
  obtain ⟨u, hu⟩ := FormalSchwarzianTwist.face_cleared_factor g
    (isUnit_iff_ne_zero.mpr hg) a hr f
  have hz := FormalSchwarzianEight.solution hl f
  rw [hu] at hz
  exact (mul_eq_zero.mp hz).resolve_left u.ne_zero

/-- Nonemptiness with all eight cleared equations included explicitly. -/
theorem exists_locus_solution [CharZero K] (g : Fractional K) (hg : g.det ≠ 0) :
    ∃ a : Fin 16 → K, (∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) ∧
      FormalSchwarzianEight.Locus (FormalSchwarzianTwist.levels g a) ∧
      ∀ f, FormalSchwarzianTwist.twistedCleared g (FormalSchwarzianEight.face a f) = 0 := by
  obtain ⟨a, ha, hl⟩ := exists_locus g hg
  exact ⟨a, ha, hl, twistedCleared_eq_zero g hg a ha hl⟩

/-- The original-coordinate regular rigidity locus, with every pole excluded. -/
def Locus (g : Fractional K) (a : Fin 16 → K) : Prop :=
  (∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) ∧
    FormalSchwarzianEight.Locus (FormalSchwarzianTwist.levels g a)

/-- All eight polynomial-cleared twisted constraints. -/
def Solution (g : Fractional K) (a : Fin 16 → K) : Prop :=
  ∀ f, FormalSchwarzianTwist.twistedCleared g (FormalSchwarzianEight.face a f) = 0

/-- On the full pole-free domain, polynomial clearing loses no equation. -/
theorem solution_iff (g : Fractional K) (hg : g.det ≠ 0) (a : Fin 16 → K)
    (ha : ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) :
    Solution g a ↔ FormalSchwarzianEight.Solution (FormalSchwarzianTwist.levels g a) := by
  have hr : FormalSchwarzianTwist.Regular g a := fun v ↦
    ⟨isUnit_iff_ne_zero.mpr (ha v).1, isUnit_iff_ne_zero.mpr (ha v).2⟩
  have he (f : Fin 8) :
      FormalSchwarzianCell.cleared
        (FormalSchwarzianEight.face (FormalSchwarzianTwist.levels g a) f) = 0 ↔
      FormalSchwarzianTwist.twistedCleared g (FormalSchwarzianEight.face a f) = 0 := by
    obtain ⟨u, hu⟩ := FormalSchwarzianTwist.face_cleared_factor g
      (isUnit_iff_ne_zero.mpr hg) a hr f
    rw [hu, mul_eq_zero]
    simp only [u.ne_zero, false_or]
  simp only [Solution, FormalSchwarzianEight.Solution, he]

/-- Product excluding both matrix denominators at every original coordinate. -/
def polePolynomial (g : Fractional K) : FormalSchwarzianEight.Poly K :=
  ∏ v : Fin 16,
    (MvPolynomial.C g.c * MvPolynomial.X v + MvPolynomial.C g.d) *
      (MvPolynomial.C (-g.c) * MvPolynomial.X v + MvPolynomial.C g.a)

/-- The pole polynomial encodes exactly the thirty-two stated exclusions. -/
theorem polePolynomial_ne (g : Fractional K) (a : Fin 16 → K) :
    MvPolynomial.eval a (polePolynomial g) ≠ 0 ↔
      ∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0 := by
  simp [polePolynomial, Fractional.den, Fractional.adj, Finset.prod_ne_zero_iff]

/-- Every level-substituted polynomial has a polynomial numerator and a
denominator that is nonzero on the explicit regular domain. The induction
keeps all expressions factored and makes no degree or genericity assumption. -/
theorem clear_denominators (g : Fractional K) (P : FormalSchwarzianEight.Poly K) :
    ∃ N D : FormalSchwarzianEight.Poly K,
      ∀ a : Fin 16 → K, (∀ v, g.den (a v) ≠ 0 ∧ g.adj.den (a v) ≠ 0) →
        MvPolynomial.eval a D ≠ 0 ∧
          MvPolynomial.eval a N =
            MvPolynomial.eval (FormalSchwarzianTwist.levels g a) P * MvPolynomial.eval a D := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨MvPolynomial.C c, 1, ?_⟩
    intro a ha
    simp
  | add P Q hP hQ =>
    obtain ⟨NP, DP, hP⟩ := hP
    obtain ⟨NQ, DQ, hQ⟩ := hQ
    refine ⟨NP * DQ + NQ * DP, DP * DQ, ?_⟩
    intro a ha
    obtain ⟨hDP, hNP⟩ := hP a ha
    obtain ⟨hDQ, hNQ⟩ := hQ a ha
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero hDP hDQ, by rw [hNP, hNQ]; ring⟩
  | mul_X P v hP =>
    obtain ⟨NP, DP, hP⟩ := hP
    let h := FormalSchwarzianTwist.levelMatrix g v
    let Nv : FormalSchwarzianEight.Poly K :=
      MvPolynomial.C h.a * MvPolynomial.X v + MvPolynomial.C h.b
    let Dv : FormalSchwarzianEight.Poly K :=
      MvPolynomial.C h.c * MvPolynomial.X v + MvPolynomial.C h.d
    refine ⟨NP * Nv, DP * Dv, ?_⟩
    intro a ha
    obtain ⟨hDP, hNP⟩ := hP a ha
    have hDv : MvPolynomial.eval a Dv = h.den (a v) := by
      simp [Dv, Fractional.den]
    have hd : h.den (a v) ≠ 0 := FormalSchwarzianTwist.levelMatrix_regular g a ha v
    have hNv : MvPolynomial.eval a Nv =
        FormalSchwarzianTwist.levels g a v * MvPolynomial.eval a Dv := by
      rw [hDv, ← FormalSchwarzianTwist.levelMatrix_act]
      simpa only [Nv, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Fractional.num] using (h.act_mul_den (a v) (isUnit_iff_ne_zero.mpr hd)).symm
    simp only [map_mul, MvPolynomial.eval_X]
    exact ⟨mul_ne_zero hDP (hDv ▸ hd), by rw [hNP, hNv]; ring⟩

/-- Clearing the rational level substitution gives a single relative
principal-open description on the original twisted solution scheme. -/
theorem exists_openPolynomial (g : Fractional K) (hg : g.det ≠ 0) :
    ∃ Q : FormalSchwarzianEight.Poly K, ∀ a : Fin 16 → K,
      Locus g a ↔ Solution g a ∧ MvPolynomial.eval a Q ≠ 0 := by
  obtain ⟨N, D, hND⟩ := clear_denominators g FormalSchwarzianEight.openPolynomial
  refine ⟨polePolynomial g * N, ?_⟩
  intro a
  constructor
  · rintro ⟨ha, hl⟩
    obtain ⟨hs, ho⟩ := (FormalSchwarzianEight.locus_iff _).mp hl
    obtain ⟨hd, hn⟩ := hND a ha
    refine ⟨(solution_iff g hg a ha).mpr hs, ?_⟩
    rw [map_mul, hn]
    exact mul_ne_zero ((polePolynomial_ne g a).mpr ha) (mul_ne_zero ho hd)
  · rintro ⟨hs, ho⟩
    rw [map_mul, mul_ne_zero_iff] at ho
    have ha := (polePolynomial_ne g a).mp ho.1
    obtain ⟨_, hn⟩ := hND a ha
    rw [hn] at ho
    refine ⟨ha, (FormalSchwarzianEight.locus_iff _).mpr ?_⟩
    exact ⟨(solution_iff g hg a ha).mp hs, (mul_ne_zero_iff.mp ho.2).1⟩

/-- A polynomial defining the full regular twist locus, chosen from the
factored denominator-clearing construction. -/
def openPolynomial (g : Fractional K) (hg : g.det ≠ 0) : FormalSchwarzianEight.Poly K :=
  (exists_openPolynomial g hg).choose

/-- Exact rational-point meaning of the chosen principal-open polynomial. -/
theorem locus_iff (g : Fractional K) (hg : g.det ≠ 0) (a : Fin 16 → K) :
    Locus g a ↔ Solution g a ∧ MvPolynomial.eval a (openPolynomial g hg) ≠ 0 :=
  (exists_openPolynomial g hg).choose_spec a

/-- Each defining polynomial is the actual cleared endpoint twist. -/
def facePolynomial (g : Fractional K) (f : Fin 8) : FormalSchwarzianEight.Poly K :=
  FormalSchwarzianTwist.twistedCleared (g.map MvPolynomial.C)
    (fun i ↦ MvPolynomial.X (faceVerts f i))

/-- Evaluation of the twisted defining polynomial agrees with the field equation. -/
theorem eval_facePolynomial (g : Fractional K) (a : Fin 16 → K) (f : Fin 8) :
    MvPolynomial.eval a (facePolynomial g f) =
      FormalSchwarzianTwist.twistedCleared g (FormalSchwarzianEight.face a f) := by
  simp [facePolynomial, FormalSchwarzianTwist.twistedCleared, Fractional.map,
    Fractional.den, Fractional.num, Fractional.adj, FormalSchwarzianEight.face]

/-- Affine scheme cut out by the eight twisted cleared polynomials. -/
abbrev SolutionSpectrum (g : Fractional K) :=
  {p : PrimeSpectrum (FormalSchwarzianEight.Poly K) // ∀ f, facePolynomial g f ∈ p.asIdeal}

/-- The relative principal open giving the full pole-free twist rigidity locus. -/
def openLocus (g : Fractional K) (hg : g.det ≠ 0) : Set (SolutionSpectrum g) :=
  Subtype.val ⁻¹' (PrimeSpectrum.basicOpen (openPolynomial g hg) :
    Set (PrimeSpectrum (FormalSchwarzianEight.Poly K)))

/-- The twisted rigidity locus is relatively Zariski open. -/
theorem isOpen_openLocus (g : Fractional K) (hg : g.det ≠ 0) :
    IsOpen (openLocus g hg) :=
  PrimeSpectrum.isOpen_basicOpen.preimage continuous_subtype_val

/-- Twisted field solutions are precisely evaluation primes on the twisted scheme. -/
theorem pointPrime_on_solution (g : Fractional K) (a : Fin 16 → K) :
    (∀ f, facePolynomial g f ∈ (FormalSchwarzianEight.pointPrime a).asIdeal) ↔
      Solution g a := by
  change (∀ f, MvPolynomial.eval a (facePolynomial g f) = 0) ↔ _
  simp only [eval_facePolynomial, Solution]

/-- The relative open has exactly the requested regular rational points. -/
theorem locus_iff_spectrum (g : Fractional K) (hg : g.det ≠ 0) (a : Fin 16 → K) :
    Locus g a ↔ ∃ h : ∀ f,
      facePolynomial g f ∈ (FormalSchwarzianEight.pointPrime a).asIdeal,
      (⟨FormalSchwarzianEight.pointPrime a, h⟩ : SolutionSpectrum g) ∈ openLocus g hg := by
  rw [locus_iff g hg a]
  constructor
  · rintro ⟨hs, ho⟩
    exact ⟨(pointPrime_on_solution g a).mpr hs, ho⟩
  · rintro ⟨hs, ho⟩
    exact ⟨(pointPrime_on_solution g a).mp hs, ho⟩

/-- Every invertible twist has a nonempty relative principal rigidity open
over any characteristic-zero field. -/
theorem openLocus_nonempty [CharZero K] (g : Fractional K) (hg : g.det ≠ 0) :
    (openLocus g hg).Nonempty := by
  obtain ⟨a, ha, hl⟩ := exists_locus g hg
  obtain ⟨h, hh⟩ := (locus_iff_spectrum g hg a).mp ⟨ha, hl⟩
  exact ⟨⟨FormalSchwarzianEight.pointPrime a, h⟩, hh⟩

end IntegrableSystems.Variational.VBKP.FormalSchwarzianTwistLocus
