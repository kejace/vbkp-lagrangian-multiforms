module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianEight

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Rational completion of the ordered Schwarzian four-cube

The auxiliary parameters are the discrete Moutard parameters
`bᵢⱼ = (xᵢ - xⱼ)/(xᵢⱼ - x₀)`. They give short formulas for all four
triple vertices and for the final vertex. The latter has the Pfaffian
`b₁₂*b₃₄ - b₁₃*b₂₄ + b₁₄*b₂₃` as its denominator.

The proofs use only field identities. The upper faces are reduced to the same
seven-input cell formula as the lower faces, using three shifted-parameter
identities and four expressions for the final vertex. No face equation is an
input to the consistency theorem. All nonvanishing assumptions concern the
explicit denominators of the rational formulas.

This module constructs the star at vertex zero. It does not construct formal
series charts, their reflected counterparts, or compatible face potentials.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianCompletion

open FormalSchwarzianCell (cleared)
open FormalSchwarzianEight (face Solution)

variable {K : Type*} [Field K]

/-- The denominator of a triple vertex. -/
def triDen (p q r : K) : K := p - q + r

/-- The four-direction Pfaffian denominator. -/
def pf (p q r s t u : K) : K := p * u - q * t + r * s

/-- The two-direction Moutard interpolation formula. -/
def pair (o a b p : K) : K := o + (a - b) / p

/-- The three-direction Moutard interpolation formula. -/
def triple (a b c p q r : K) : K :=
  (r * a - q * b + p * c) / triDen p q r

/-- The four-direction interpolation formula. -/
def quadruple (o a b c d p q r s t u : K) : K :=
  o + (triDen s t u * a - triDen q r u * b +
    triDen p r t * c - triDen p q s * d) / pf p q r s t u

/-- One lower face, in precisely the slots of `FormalSchwarzianEight.face`.
The last slot is the unique rationally solved triple vertex when its slope
is nonzero. The identity itself needs only the displayed denominators. -/
theorem cell_formula (o a b c p q r : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hD : triDen p q r ≠ 0) :
    cleared ![o, a, b, c, pair o a b p, pair o a c q,
      pair o b c r, triple a b c p q r] = 0 := by
  simp only [cleared, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  unfold pair triple
  field_simp
  unfold triDen
  ring

/-- Shift an edge parameter past the first direction of a triple. -/
theorem pair_shift_first (o a b c p q r : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hD : triDen p q r ≠ 0) :
    pair a (pair o a b p) (pair o a c q) (triDen p q r / (p * q)) =
      triple a b c p q r := by
  unfold pair triple
  field_simp
  unfold triDen
  ring

/-- Shift an edge parameter past the middle direction of a triple. -/
theorem pair_shift_middle (o a b c p q r : K)
    (hp : p ≠ 0) (hr : r ≠ 0) (hD : triDen p q r ≠ 0) :
    pair b (pair o a b p) (pair o b c r) (triDen p q r / (p * r)) =
      triple a b c p q r := by
  unfold pair triple
  field_simp
  unfold triDen
  ring

/-- Shift an edge parameter past the last direction of a triple. -/
theorem pair_shift_last (o a b c p q r : K)
    (hq : q ≠ 0) (hr : r ≠ 0) (hD : triDen p q r ≠ 0) :
    pair c (pair o a c q) (pair o b c r) (triDen p q r / (q * r)) =
      triple a b c p q r := by
  unfold pair triple
  field_simp
  unfold triDen
  ring

/-- The shifted triple denominator over direction one is the Pfaffian. -/
theorem shifted_den_one (p q r s t u : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    triDen (triDen p q s / (p*q)) (triDen p r t / (p*r))
      (triDen q r u / (q*r)) = pf p q r s t u / (p*q*r) := by
  unfold triDen pf
  field_simp
  ring

/-- The shifted triple denominator over direction two is the Pfaffian. -/
theorem shifted_den_two (p q r s t u : K)
    (hp : p ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    triDen (triDen p q s / (p*s)) (triDen p r t / (p*t))
      (triDen s t u / (s*t)) = pf p q r s t u / (p*s*t) := by
  unfold triDen pf
  field_simp
  ring

/-- The shifted triple denominator over direction three is the Pfaffian. -/
theorem shifted_den_three (p q r s t u : K)
    (hq : q ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    triDen (triDen p q s / (q*s)) (triDen q r u / (q*u))
      (triDen s t u / (s*u)) = pf p q r s t u / (q*s*u) := by
  unfold triDen pf
  field_simp
  ring

/-- The shifted triple denominator over direction four is the Pfaffian. -/
theorem shifted_den_four (p q r s t u : K)
    (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) :
    triDen (triDen p r t / (r*t)) (triDen q r u / (r*u))
      (triDen s t u / (t*u)) = pf p q r s t u / (r*t*u) := by
  unfold triDen pf
  field_simp
  ring

/-- Solving the upper face over direction one gives the common final value. -/
theorem upper_one (o a b c d p q r s t u : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hP : pf p q r s t u ≠ 0) :
    triple (pair o a b p) (pair o a c q) (pair o a d r)
      (triDen p q s / (p*q)) (triDen p r t / (p*r))
      (triDen q r u / (q*r)) = quadruple o a b c d p q r s t u := by
  unfold triple
  rw [shifted_den_one p q r s t u hp hq hr]
  unfold pair quadruple
  field_simp
  unfold triDen pf
  ring

/-- Solving the upper face over direction two gives the same final value. -/
theorem upper_two (o a b c d p q r s t u : K)
    (hp : p ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hP : pf p q r s t u ≠ 0) :
    triple (pair o a b p) (pair o b c s) (pair o b d t)
      (triDen p q s / (p*s)) (triDen p r t / (p*t))
      (triDen s t u / (s*t)) = quadruple o a b c d p q r s t u := by
  unfold triple
  rw [shifted_den_two p q r s t u hp hs ht]
  unfold pair quadruple
  field_simp
  unfold triDen pf
  ring

/-- Solving the upper face over direction three gives the same final value. -/
theorem upper_three (o a b c d p q r s t u : K)
    (hq : q ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (hP : pf p q r s t u ≠ 0) :
    triple (pair o a c q) (pair o b c s) (pair o c d u)
      (triDen p q s / (q*s)) (triDen q r u / (q*u))
      (triDen s t u / (s*u)) = quadruple o a b c d p q r s t u := by
  unfold triple
  rw [shifted_den_three p q r s t u hq hs hu]
  unfold pair quadruple
  field_simp
  unfold triDen pf
  ring

/-- Solving the upper face over direction four gives the same final value. -/
theorem upper_four (o a b c d p q r s t u : K)
    (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (hP : pf p q r s t u ≠ 0) :
    triple (pair o a d r) (pair o b d t) (pair o c d u)
      (triDen p r t / (r*t)) (triDen q r u / (r*u))
      (triDen s t u / (t*u)) = quadruple o a b c d p q r s t u := by
  unfold triple
  rw [shifted_den_four p q r s t u hr ht hu]
  unfold pair quadruple
  field_simp
  unfold triDen pf
  ring

/-- Eleven independent coordinates before replacing the six pair parameters by
six prescribed pair values. No equations are imposed on these coordinates. -/
structure Data (K : Type*) where
  o : K
  a : K
  b : K
  c : K
  d : K
  p : K
  q : K
  r : K
  s : K
  t : K
  u : K

/-- All denominators used in the Moutard completion are nonzero. -/
structure Regular (z : Data K) : Prop where
  hp : z.p ≠ 0
  hq : z.q ≠ 0
  hr : z.r ≠ 0
  hs : z.s ≠ 0
  ht : z.t ≠ 0
  hu : z.u ≠ 0
  h123 : triDen z.p z.q z.s ≠ 0
  h124 : triDen z.p z.r z.t ≠ 0
  h134 : triDen z.q z.r z.u ≠ 0
  h234 : triDen z.s z.t z.u ≠ 0
  hP : pf z.p z.q z.r z.s z.t z.u ≠ 0

/-- The sixteen vertices are listed in bitmask order, as in `faceVerts`. -/
def complete (z : Data K) : Fin 16 → K :=
  ![z.o, z.a, z.b, pair z.o z.a z.b z.p, z.c,
    pair z.o z.a z.c z.q, pair z.o z.b z.c z.s,
    triple z.a z.b z.c z.p z.q z.s,
    z.d, pair z.o z.a z.d z.r, pair z.o z.b z.d z.t,
    triple z.a z.b z.d z.p z.r z.t, pair z.o z.c z.d z.u,
    triple z.a z.c z.d z.q z.r z.u,
    triple z.b z.c z.d z.s z.t z.u,
    quadruple z.o z.a z.b z.c z.d z.p z.q z.r z.s z.t z.u]

/-- The four upper solutions before identifying them with the common final
value. The order is the fixed direction `1,2,3,4`. -/
def upperCandidate (z : Data K) : Fin 4 → K :=
  ![triple (pair z.o z.a z.b z.p) (pair z.o z.a z.c z.q) (pair z.o z.a z.d z.r)
      (triDen z.p z.q z.s / (z.p*z.q)) (triDen z.p z.r z.t / (z.p*z.r))
      (triDen z.q z.r z.u / (z.q*z.r)),
    triple (pair z.o z.a z.b z.p) (pair z.o z.b z.c z.s) (pair z.o z.b z.d z.t)
      (triDen z.p z.q z.s / (z.p*z.s)) (triDen z.p z.r z.t / (z.p*z.t))
      (triDen z.s z.t z.u / (z.s*z.t)),
    triple (pair z.o z.a z.c z.q) (pair z.o z.b z.c z.s) (pair z.o z.c z.d z.u)
      (triDen z.p z.q z.s / (z.q*z.s)) (triDen z.q z.r z.u / (z.q*z.u))
      (triDen z.s z.t z.u / (z.s*z.u)),
    triple (pair z.o z.a z.d z.r) (pair z.o z.b z.d z.t) (pair z.o z.c z.d z.u)
      (triDen z.p z.r z.t / (z.r*z.t)) (triDen z.q z.r z.u / (z.r*z.u))
      (triDen z.s z.t z.u / (z.t*z.u))]

/-- Every upper candidate is the same explicit final value. -/
theorem upperCandidate_eq {z : Data K} (h : Regular z) (l : Fin 4) :
    upperCandidate z l = complete z 15 := by
  fin_cases l
  · exact upper_one _ _ _ _ _ _ _ _ _ _ _ h.hp h.hq h.hr h.hP
  · exact upper_two _ _ _ _ _ _ _ _ _ _ _ h.hp h.hs h.ht h.hP
  · exact upper_three _ _ _ _ _ _ _ _ _ _ _ h.hq h.hs h.hu h.hP
  · exact upper_four _ _ _ _ _ _ _ _ _ _ _ h.hr h.ht h.hu h.hP

/-- The remaining three upper solutions agree with any chosen first upper
solution, without assuming any upper or lower face equations. -/
theorem upper_candidates_agree {z : Data K} (h : Regular z) (l m : Fin 4) :
    upperCandidate z l = upperCandidate z m :=
  (upperCandidate_eq h l).trans (upperCandidate_eq h m).symm

/-- Four nonzero shifted parameters on the first upper face. -/
theorem shifted_regular_one {z : Data K} (h : Regular z) :
    triDen z.p z.q z.s / (z.p*z.q) ≠ 0 ∧
    triDen z.p z.r z.t / (z.p*z.r) ≠ 0 ∧
    triDen z.q z.r z.u / (z.q*z.r) ≠ 0 ∧
    triDen (triDen z.p z.q z.s / (z.p*z.q))
      (triDen z.p z.r z.t / (z.p*z.r))
      (triDen z.q z.r z.u / (z.q*z.r)) ≠ 0 := by
  rw [shifted_den_one _ _ _ _ _ _ h.hp h.hq h.hr]
  exact ⟨div_ne_zero h.h123 (mul_ne_zero h.hp h.hq),
    div_ne_zero h.h124 (mul_ne_zero h.hp h.hr),
    div_ne_zero h.h134 (mul_ne_zero h.hq h.hr),
    div_ne_zero h.hP (mul_ne_zero (mul_ne_zero h.hp h.hq) h.hr)⟩

/-- The upper face with fixed first bit, with all pair and final values
identified through the shifted Moutard parameters. -/
theorem complete_upper_one {z : Data K} (h : Regular z) :
    cleared (face (complete z) 1) = 0 := by
  obtain ⟨hp, hq, hr, hD⟩ := shifted_regular_one h
  have hc := cell_formula z.a (pair z.o z.a z.b z.p)
    (pair z.o z.a z.c z.q) (pair z.o z.a z.d z.r)
    (triDen z.p z.q z.s / (z.p*z.q))
    (triDen z.p z.r z.t / (z.p*z.r))
    (triDen z.q z.r z.u / (z.q*z.r)) hp hq hr hD
  rw [pair_shift_first _ _ _ _ _ _ _ h.hp h.hq h.h123,
    pair_shift_first _ _ _ _ _ _ _ h.hp h.hr h.h124,
    pair_shift_first _ _ _ _ _ _ _ h.hq h.hr h.h134,
    upper_one _ _ _ _ _ _ _ _ _ _ _ h.hp h.hq h.hr h.hP] at hc
  exact hc

/-- The upper face with fixed second bit gives the same completion. -/
theorem complete_upper_two {z : Data K} (h : Regular z) :
    cleared (face (complete z) 3) = 0 := by
  have hD : triDen (triDen z.p z.q z.s / (z.p*z.s))
      (triDen z.p z.r z.t / (z.p*z.t))
      (triDen z.s z.t z.u / (z.s*z.t)) ≠ 0 := by
    rw [shifted_den_two _ _ _ _ _ _ h.hp h.hs h.ht]
    exact div_ne_zero h.hP (mul_ne_zero (mul_ne_zero h.hp h.hs) h.ht)
  have hc := cell_formula z.b (pair z.o z.a z.b z.p)
    (pair z.o z.b z.c z.s) (pair z.o z.b z.d z.t)
    (triDen z.p z.q z.s / (z.p*z.s))
    (triDen z.p z.r z.t / (z.p*z.t))
    (triDen z.s z.t z.u / (z.s*z.t))
    (div_ne_zero h.h123 (mul_ne_zero h.hp h.hs))
    (div_ne_zero h.h124 (mul_ne_zero h.hp h.ht))
    (div_ne_zero h.h234 (mul_ne_zero h.hs h.ht)) hD
  rw [pair_shift_middle _ _ _ _ _ _ _ h.hp h.hs h.h123,
    pair_shift_middle _ _ _ _ _ _ _ h.hp h.ht h.h124,
    pair_shift_first _ _ _ _ _ _ _ h.hs h.ht h.h234,
    upper_two _ _ _ _ _ _ _ _ _ _ _ h.hp h.hs h.ht h.hP] at hc
  exact hc

/-- The upper face with fixed third bit gives the same completion. -/
theorem complete_upper_three {z : Data K} (h : Regular z) :
    cleared (face (complete z) 5) = 0 := by
  have hD : triDen (triDen z.p z.q z.s / (z.q*z.s))
      (triDen z.q z.r z.u / (z.q*z.u))
      (triDen z.s z.t z.u / (z.s*z.u)) ≠ 0 := by
    rw [shifted_den_three _ _ _ _ _ _ h.hq h.hs h.hu]
    exact div_ne_zero h.hP (mul_ne_zero (mul_ne_zero h.hq h.hs) h.hu)
  have hc := cell_formula z.c (pair z.o z.a z.c z.q)
    (pair z.o z.b z.c z.s) (pair z.o z.c z.d z.u)
    (triDen z.p z.q z.s / (z.q*z.s))
    (triDen z.q z.r z.u / (z.q*z.u))
    (triDen z.s z.t z.u / (z.s*z.u))
    (div_ne_zero h.h123 (mul_ne_zero h.hq h.hs))
    (div_ne_zero h.h134 (mul_ne_zero h.hq h.hu))
    (div_ne_zero h.h234 (mul_ne_zero h.hs h.hu)) hD
  rw [pair_shift_last _ _ _ _ _ _ _ h.hq h.hs h.h123,
    pair_shift_middle _ _ _ _ _ _ _ h.hq h.hu h.h134,
    pair_shift_middle _ _ _ _ _ _ _ h.hs h.hu h.h234,
    upper_three _ _ _ _ _ _ _ _ _ _ _ h.hq h.hs h.hu h.hP] at hc
  exact hc

/-- The upper face with fixed fourth bit gives the same completion. -/
theorem complete_upper_four {z : Data K} (h : Regular z) :
    cleared (face (complete z) 7) = 0 := by
  have hD : triDen (triDen z.p z.r z.t / (z.r*z.t))
      (triDen z.q z.r z.u / (z.r*z.u))
      (triDen z.s z.t z.u / (z.t*z.u)) ≠ 0 := by
    rw [shifted_den_four _ _ _ _ _ _ h.hr h.ht h.hu]
    exact div_ne_zero h.hP (mul_ne_zero (mul_ne_zero h.hr h.ht) h.hu)
  have hc := cell_formula z.d (pair z.o z.a z.d z.r)
    (pair z.o z.b z.d z.t) (pair z.o z.c z.d z.u)
    (triDen z.p z.r z.t / (z.r*z.t))
    (triDen z.q z.r z.u / (z.r*z.u))
    (triDen z.s z.t z.u / (z.t*z.u))
    (div_ne_zero h.h124 (mul_ne_zero h.hr h.ht))
    (div_ne_zero h.h134 (mul_ne_zero h.hr h.hu))
    (div_ne_zero h.h234 (mul_ne_zero h.ht h.hu)) hD
  rw [pair_shift_last _ _ _ _ _ _ _ h.hr h.ht h.h124,
    pair_shift_last _ _ _ _ _ _ _ h.hr h.hu h.h134,
    pair_shift_last _ _ _ _ _ _ _ h.ht h.hu h.h234,
    upper_four _ _ _ _ _ _ _ _ _ _ _ h.hr h.ht h.hu h.hP] at hc
  exact hc

/-- Rational four-dimensional consistency in the actual ordered face table.
All four lower equations and all four upper equations hold. -/
theorem complete_solution {z : Data K} (h : Regular z) : Solution (complete z) := by
  intro f
  fin_cases f
  · exact cell_formula z.o z.b z.c z.d z.s z.t z.u h.hs h.ht h.hu h.h234
  · exact complete_upper_one h
  · exact cell_formula z.o z.a z.c z.d z.q z.r z.u h.hq h.hr h.hu h.h134
  · exact complete_upper_two h
  · exact cell_formula z.o z.a z.b z.d z.p z.r z.t h.hp h.hr h.ht h.h124
  · exact complete_upper_three h
  · exact cell_formula z.o z.a z.b z.c z.p z.q z.s h.hp h.hq h.hs h.h123
  · exact complete_upper_four h

/-- Recover the Moutard parameters from eleven prescribed star values, in
`bkpStarVertex` order. Only the six differences from the base are divided by. -/
def parameters (x : Fin 11 → K) : Data K :=
  ⟨x 0, x 1, x 2, x 3, x 4,
    (x 1-x 2)/(x 5-x 0), (x 1-x 3)/(x 6-x 0),
    (x 1-x 4)/(x 7-x 0), (x 2-x 3)/(x 8-x 0),
    (x 2-x 4)/(x 9-x 0), (x 3-x 4)/(x 10-x 0)⟩

/-- Nonvanishing conditions on the eleven independent inputs. These impose
no face equations: they are explicit rational denominator conditions. -/
def Admissible (x : Fin 11 → K) : Prop := Regular (parameters x)

/-- Completion of eleven given vertex values, rather than auxiliary parameters. -/
def completion (x : Fin 11 → K) : Fin 16 → K := complete (parameters x)

/-- A single prescribed pair value is recovered without assuming any equation. -/
theorem pair_recover (o a b v : K)
    (hp : (a-b)/(v-o) ≠ 0) : pair o a b ((a-b)/(v-o)) = v := by
  have hab : a-b ≠ 0 := (div_ne_zero_iff.mp hp).1
  unfold pair
  field_simp
  ring

/-- The completion fixes all eleven star coordinates. -/
theorem completion_free {x : Fin 11 → K} (h : Admissible x) (i : Fin 11) :
    completion x (bkpStarVertex i) = x i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact pair_recover _ _ _ _ h.hp
  · exact pair_recover _ _ _ _ h.hq
  · exact pair_recover _ _ _ _ h.hr
  · exact pair_recover _ _ _ _ h.hs
  · exact pair_recover _ _ _ _ h.ht
  · exact pair_recover _ _ _ _ h.hu

/-- All eight equations are satisfied by the rational completion of free data. -/
theorem completion_solution {x : Fin 11 → K} (h : Admissible x) :
    Solution (completion x) := complete_solution h

/-- No independent initial coordinate is lost on the admissible domain. -/
theorem completion_injective {x y : Fin 11 → K} (hx : Admissible x)
    (hy : Admissible y) (hxy : completion x = completion y) : x = y := by
  funext i
  rw [← completion_free hx i, ← completion_free hy i, hxy]

/-- The rational consistency result is an existence theorem for every
admissible choice of all eleven prescribed values. -/
theorem exists_solution {x : Fin 11 → K} (h : Admissible x) :
    ∃ y : Fin 16 → K, Solution y ∧ ∀ i, y (bkpStarVertex i) = x i :=
  ⟨completion x, completion_solution h, completion_free h⟩

/-- The six original parameter denominators are also forced to be nonzero. -/
theorem initial_denominators {x : Fin 11 → K} (h : Admissible x) :
    x 5-x 0 ≠ 0 ∧ x 6-x 0 ≠ 0 ∧ x 7-x 0 ≠ 0 ∧
    x 8-x 0 ≠ 0 ∧ x 9-x 0 ≠ 0 ∧ x 10-x 0 ≠ 0 :=
  ⟨(div_ne_zero_iff.mp h.hp).2, (div_ne_zero_iff.mp h.hq).2,
    (div_ne_zero_iff.mp h.hr).2, (div_ne_zero_iff.mp h.hs).2,
    (div_ne_zero_iff.mp h.ht).2, (div_ne_zero_iff.mp h.hu).2⟩

/-- If the ordered cross-ratio denominators are nonzero, the rational
completion solves the original rational equation on the indicated face. -/
theorem completion_crossRatio {x : Fin 11 → K} (h : Admissible x) (f : Fin 8)
    (h₁ : (face (completion x) f 3-face (completion x) f 2) *
      (face (completion x) f 7-face (completion x) f 1) ≠ 0)
    (h₂ : (face (completion x) f 5-face (completion x) f 4) *
      (face (completion x) f 6-face (completion x) f 0) ≠ 0) :
    FormalSchwarzianCell.crossRatio (face (completion x) f 1)
      (face (completion x) f 3) (face (completion x) f 2) (face (completion x) f 7) =
    FormalSchwarzianCell.crossRatio (face (completion x) f 0)
      (face (completion x) f 5) (face (completion x) f 4) (face (completion x) f 6) :=
  (FormalSchwarzianCell.cleared_iff_crossRatio _ h₁ h₂).mp (completion_solution h f)

/-- The last-slot coefficient of the actual cleared cell controls uniqueness
of solving a face. This is an affine identity, independent of any solution. -/
theorem cleared_last_affine (x : Fin 8 → K) (t : K) :
    cleared (Function.update x 7 t) = cleared x +
      (t-x 7) * FormalSchwarzianEight.factoredSlope x 7 := by
  simp [cleared, Function.update, FormalSchwarzianEight.factoredSlope]
  ring

/-- With nonzero last-slot coefficient, solving the cleared equation for
that slot has exactly one possible value. -/
theorem last_unique (x : Fin 8 → K) (t : K)
    (hx : cleared x = 0) (ht : cleared (Function.update x 7 t) = 0)
    (hs : FormalSchwarzianEight.factoredSlope x 7 ≠ 0) : t = x 7 := by
  rw [cleared_last_affine, hx, zero_add] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hs)

section CharacteristicZero

variable [CharZero K]

/-- The integer star from the simultaneous good-locus witness. -/
def witness : Fin 11 → K := ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

/-- The explicit denominator domain is nonempty in every characteristic-zero
field; this check concerns only the eleven prescribed coordinates. -/
theorem witness_admissible : Admissible (witness (K := K)) := by
  constructor <;> norm_num [parameters, witness, triDen, pf]

/-- The rational completion specializes to the existing simultaneous regular
point, including the final value `5381/199`. -/
theorem completion_witness : completion (witness (K := K)) =
    FormalSchwarzianEight.point := by
  funext i
  fin_cases i <;> norm_num [completion, complete, parameters, witness,
    pair, triple, quadruple, triDen, pf, FormalSchwarzianEight.point]

/-- At the witness all eight faces have all eight nonzero slopes and both
Hessian tests, as well as the ordered rational denominators. -/
theorem witness_locus : FormalSchwarzianEight.Locus
    (completion (witness (K := K))) := by
  rw [completion_witness]
  exact FormalSchwarzianEight.point_mem

end CharacteristicZero

end IntegrableSystems.Variational.VBKP.FormalSchwarzianCompletion
