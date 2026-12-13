module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic

/-!
# Symbol scaling and explicit O2 census multipliers

Algebraic parts of N1, N11 and N12 of the V-BKP audit (2026-12-10).
The O2 slots are `0,1,2,3,12,13,23,123`; four-cube vertices use binary masks.
Both multiplier families are autonomous: opposite faces use the same positional
formula. Their actions have explicit integral expressions as products of face
residues. Thus closure, all sixteen corner equations, and double zero hold over
arbitrary commutative rings, including at `r = 0` and in positive characteristic.
These witnesses do not assert the census upper bound, nontriviality modulo face
squares, or equivalence of the corner equations with the cube constraints.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.O2CensusGluing

open MvPolynomial Finset

section Multipliers

variable {K : Type*} [CommRing K]

/-- The exact rank-one O2 linear rule, in O2 slot order. -/
def ell (p q r : K) (x : Fin 8 → K) : K :=
  x 0 + p * x 1 + q * x 2 + r * x 3 + p * q * x 4 +
    p * r * x 5 + q * r * x 6 + p * q * r * x 7

/-- Embed the O2 slots in each lower face of the four-cube. -/
def lowerSlots : Fin 4 → Fin 8 → Fin 16 :=
  ![![0, 2, 4, 8, 6, 10, 12, 14], ![0, 1, 4, 8, 5, 9, 12, 13],
    ![0, 1, 2, 8, 3, 9, 10, 11], ![0, 1, 2, 4, 3, 5, 6, 7]]

/-- An upper face adds the omitted direction to every lower-face vertex. -/
def faceSlots (l : Fin 4) (s : Bool) (v : Fin 8) : Fin 16 :=
  lowerSlots l v + if s then ![1, 2, 4, 8] l else 0

/-- Boundary orientation: omitted directions are numbered from zero. -/
def orientation (l : Fin 4) (s : Bool) : K :=
  (-1) ^ l.val * if s then 1 else -1

/-- The eight face residues. -/
def residue (p q r : K) (x : Fin 16 → K) (l : Fin 4) (s : Bool) : K :=
  ell p q r (x ∘ faceSlots l s)

/-- Family (A), on the normalisation `(1,-1,r)` of `p+q=0`. -/
def multiplierA (r : K) (l : Fin 4) (x : Fin 8 → K) : K :=
  ![x 0 - x 1 + r * (x 3 - x 5), 2 * (x 0 + r * x 3),
    x 0 + x 2 + r * (x 3 + x 6), 0] l

/-- Family (A'), on the normalisation `(r,-1,1)` of `q+r=0`. -/
def multiplierB (r : K) (l : Fin 4) (x : Fin 8 → K) : K :=
  ![0, -(x 0 + x 2) - r * (x 1 + x 4), -2 * (x 0 + r * x 1),
    -(x 0 - x 3) - r * (x 1 - x 5)] l

/-- Autonomous multiplier density, on either side of a face. -/
def density (p q r : K) (g : Fin 4 → (Fin 8 → K) → K)
    (l : Fin 4) (x : Fin 8 → K) : K := g l x * ell p q r x

/-- The alternating sum over all eight faces. -/
def action (p q r : K) (g : Fin 4 → (Fin 8 → K) → K) (x : Fin 16 → K) : K :=
  ∑ l, ∑ s : Bool, orientation l s * density p q r g l (x ∘ faceSlots l s)

/-- The four-cube variety means all eight face constraints, without chart assumptions. -/
def OnShell (p q r : K) (x : Fin 16 → K) : Prop := ∀ l s, residue p q r x l s = 0

/-- Every individual multiplier density vanishes on solutions. -/
theorem density_onShell (p q r : K) (g : Fin 4 → (Fin 8 → K) → K)
    (x : Fin 16 → K) (h : OnShell p q r x) (l : Fin 4) (s : Bool) :
    density p q r g l (x ∘ faceSlots l s) = 0 := by
  exact mul_eq_zero_of_right _ (h l s)

/-- In particular the whole on-shell action is zero. -/
theorem action_onShell (p q r : K) (g : Fin 4 → (Fin 8 → K) → K)
    (x : Fin 16 → K) (h : OnShell p q r x) : action p q r g x = 0 := by
  simp [action, density_onShell p q r g x h]

/-- Integral double-zero certificate for family (A). -/
theorem actionA_factor (r : K) (x : Fin 16 → K) :
    action 1 (-1) r (multiplierA r) x =
      residue 1 (-1) r x 0 false * (residue 1 (-1) r x 0 true - residue 1 (-1) r x 2 true) +
      residue 1 (-1) r x 0 true * (residue 1 (-1) r x 0 true -
        2 * residue 1 (-1) r x 1 true + residue 1 (-1) r x 2 true) := by
  simp [action, density, multiplierA, residue, ell, orientation, faceSlots, lowerSlots,
    Fin.sum_univ_succ]
  ring

/-- Integral double-zero certificate for the direction-reversed family (A'). -/
theorem actionB_factor (r : K) (x : Fin 16 → K) :
    action r (-1) 1 (multiplierB r) x =
      (residue r (-1) 1 x 0 false + r * residue r (-1) 1 x 0 true) *
        (residue r (-1) 1 x 3 true - residue r (-1) 1 x 1 true) +
      residue r (-1) 1 x 1 true * ((r + 1) * residue r (-1) 1 x 1 true -
        2 * residue r (-1) 1 x 2 true + (1 - r) * residue r (-1) 1 x 3 true) := by
  simp [action, density, multiplierB, residue, ell, orientation, faceSlots, lowerSlots,
    Fin.sum_univ_succ]
  ring

/-- Reversal of the three ordered directions, in O2 slots. -/
def reverseSlots : Fin 8 → Fin 8 := ![0, 3, 2, 1, 6, 5, 4, 7]

/-- Direction reversal exchanges the first and third parameters. -/
theorem ell_reverse (p q r : K) (x : Fin 8 → K) :
    ell p q r (x ∘ reverseSlots) = ell r q p x := by
  simp [ell, reverseSlots]
  ring

/-- The explicit second family is precisely the signed reversal of the first. -/
theorem multiplierB_reverse (r : K) (l : Fin 4) (x : Fin 8 → K) :
    multiplierB r l x = -multiplierA r (3 - l) (x ∘ reverseSlots) := by
  fin_cases l <;> simp [multiplierA, multiplierB, reverseSlots] <;> ring

/-- The polynomial ideal generated by the eight face rules. -/
def faceIdeal (p q r : K) : Ideal (MvPolynomial (Fin 16) K) :=
  Ideal.span (Set.range fun f : Fin 4 × Bool ↦ residue (C p) (C q) (C r) X f.1 f.2)

private theorem residue_mem (p q r : K) (l : Fin 4) (s : Bool) :
    residue (C p) (C q) (C r) X l s ∈ faceIdeal p q r :=
  Ideal.subset_span ⟨(l, s), rfl⟩

/-- The polynomial action of (A) belongs to the square of the constraint ideal. -/
theorem actionA_doubleZero (r : K) :
    action 1 (-1) (C r) (multiplierA (C r)) X ∈ faceIdeal 1 (-1) r ^ 2 := by
  rw [actionA_factor, pow_two]
  apply Ideal.add_mem
  · exact Ideal.mul_mem_mul (by simpa using residue_mem (1 : K) (-1) r 0 false)
      (Ideal.sub_mem _ (by simpa using residue_mem (1 : K) (-1) r 0 true)
        (by simpa using residue_mem (1 : K) (-1) r 2 true))
  · apply Ideal.mul_mem_mul (by simpa using residue_mem (1 : K) (-1) r 0 true)
    apply Ideal.add_mem
    · exact Ideal.sub_mem _ (by simpa using residue_mem (1 : K) (-1) r 0 true)
        (Ideal.mul_mem_left _ _ (by simpa using residue_mem (1 : K) (-1) r 1 true))
    · simpa using residue_mem (1 : K) (-1) r 2 true

/-- The mirror action also has double zero, without dividing by a parameter. -/
theorem actionB_doubleZero (r : K) :
    action (C r) (-1) 1 (multiplierB (C r)) X ∈ faceIdeal r (-1) 1 ^ 2 := by
  rw [actionB_factor, pow_two]
  have h (l : Fin 4) (s : Bool) :
      residue (C r) (-1) 1 X l s ∈ faceIdeal r (-1) 1 := by
    simpa using residue_mem r (-1) (1 : K) l s
  apply Ideal.add_mem
  · exact Ideal.mul_mem_mul (Ideal.add_mem _ (h 0 false)
      (Ideal.mul_mem_left _ _ (h 0 true))) (Ideal.sub_mem _ (h 3 true) (h 1 true))
  · exact Ideal.mul_mem_mul (h 1 true) (Ideal.add_mem _
      (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (h 1 true))
        (Ideal.mul_mem_left _ _ (h 2 true))) (Ideal.mul_mem_left _ _ (h 3 true)))

@[simp] private theorem eval_residue (p q r : K) (x : Fin 16 → K)
    (l : Fin 4) (s : Bool) :
    eval x (residue (C p) (C q) (C r) X l s) = residue p q r x l s := by
  simp [residue, ell]

/-- All sixteen Euler–Lagrange corners of (A) vanish on the full variety. -/
theorem actionA_corners (r : K) (x : Fin 16 → K) (h : OnShell 1 (-1) r x)
    (v : Fin 16) :
    eval x (pderiv v (action 1 (-1) (C r) (multiplierA (C r)) X)) = 0 := by
  have hz (l : Fin 4) (s : Bool) :
      eval x (residue 1 (-1) (C r) X l s) = 0 := by
    simpa only [map_one, map_neg] using
      (eval_residue (1 : K) (-1) r x l s).trans (h l s)
  rw [actionA_factor]
  simp [hz]

/-- All sixteen Euler–Lagrange corners of (A') vanish on the full variety. -/
theorem actionB_corners (r : K) (x : Fin 16 → K) (h : OnShell r (-1) 1 x)
    (v : Fin 16) :
    eval x (pderiv v (action (C r) (-1) 1 (multiplierB (C r)) X)) = 0 := by
  have hz (l : Fin 4) (s : Bool) :
      eval x (residue (C r) (-1) 1 X l s) = 0 := by
    simpa only [map_one, map_neg] using
      (eval_residue r (-1) (1 : K) x l s).trans (h l s)
  rw [actionB_factor]
  simp [hz]

end Multipliers

section Gauge

variable {K : Type*} [CommRing K]

/-- Hamming weights in O2 slot order. -/
def slotWeight : Fin 8 → ℕ := ![0, 1, 1, 1, 2, 2, 2, 3]

/-- Hamming weights of binary-mask four-cube vertices. -/
def vertexWeight : Fin 16 → ℕ := ![0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4]

/-- The positional gauge on a three-cube. -/
def slotGauge (lam : K) (x : Fin 8 → K) (v : Fin 8) : K := lam ^ slotWeight v * x v

/-- The lattice gauge `X_v ↦ λ^{|v|} X_v`. -/
def gauge (lam : K) (x : Fin 16 → K) (v : Fin 16) : K := lam ^ vertexWeight v * x v

/-- Substitution in the rule scales all three parameters by λ. -/
theorem ell_slotGauge (lam p q r : K) (x : Fin 8 → K) :
    ell p q r (slotGauge lam x) = ell (lam * p) (lam * q) (lam * r) x := by
  simp [ell, slotGauge, slotWeight]
  ring

/-- Restriction to an upper face introduces one additional factor of λ. -/
theorem gauge_face (lam : K) (x : Fin 16 → K) (l : Fin 4) (s : Bool) :
    gauge lam x ∘ faceSlots l s =
      (lam ^ (if s then 1 else 0)) • slotGauge lam (x ∘ faceSlots l s) := by
  funext v
  fin_cases l <;> fin_cases v <;> cases s <;>
    simp [gauge, slotGauge, vertexWeight, slotWeight, faceSlots, lowerSlots,
      Pi.smul_apply, smul_eq_mul, Function.comp_def] <;> ring

/-- The rule identity on all eight faces, including the upper-face factor. -/
theorem residue_gauge (lam p q r : K) (x : Fin 16 → K) (l : Fin 4) (s : Bool) :
    residue p q r (gauge lam x) l s =
      lam ^ (if s then 1 else 0) * residue (lam * p) (lam * q) (lam * r) x l s := by
  unfold residue
  rw [gauge_face]
  have h (a : K) (z : Fin 8 → K) : ell p q r (a • z) = a * ell p q r z := by
    simp [ell, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, ell_slotGauge]

/-- Every homogeneous quadratic density acquires the extra factor λ² on an
upper face. The remaining positional gauge is the same as on the lower face. -/
theorem upper_quadratic_gauge (lam : K) (Q : MvPolynomial (Fin 8) K)
    (hQ : Q.IsHomogeneous 2) (x : Fin 16 → K) (l : Fin 4) :
    eval (gauge lam x ∘ faceSlots l true) Q =
      lam ^ 2 * eval (slotGauge lam (x ∘ faceSlots l true)) Q := by
  rw [gauge_face]
  simpa using hQ.eval_smul lam (slotGauge lam (x ∘ faceSlots l true))

end Gauge

section Symbols

variable {K : Type*} [Field K]

/-- Diagonal polynomial substitution. The pullback of `dt_v` has the same factor. -/
def diagonal (a : Fin 8 → K) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (fun v ↦ C (a v) * X v)

@[simp] theorem diagonal_C (a : Fin 8 → K) (c : K) : diagonal a (C c) = C c := by
  simp [diagonal]

@[simp] theorem diagonal_X (a : Fin 8 → K) (v : Fin 8) :
    diagonal a (X v) = C (a v) * X v := by
  simp [diagonal]

/-- Diagonal substitutions compose by pointwise multiplication. -/
theorem diagonal_diagonal (a b : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    diagonal a (diagonal b P) = diagonal (a * b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P v hP => simp [hP, mul_assoc, mul_left_comm]

@[simp] theorem diagonal_one (P : MvPolynomial (Fin 8) K) : diagonal 1 P = P := by
  simp [diagonal]

/-- The formal chain rule for a diagonal substitution. -/
theorem pderiv_diagonal (a : Fin 8 → K) (P : MvPolynomial (Fin 8) K) (v : Fin 8) :
    pderiv v (diagonal a P) = C (a v) * diagonal a (pderiv v P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ, mul_add]
  | mul_X P w hP =>
    simp only [map_mul, pderiv_mul, diagonal_X, pderiv_X,
      Pi.single_apply, map_add, hP]
    split_ifs with h
    · subst w; simp; ring
    · simp; ring

/-- Substitution never changes a monomial's exponent vector. -/
theorem diagonal_monomial (a : Fin 8 → K) (m : Fin 8 →₀ ℕ) :
    diagonal a (monomial m 1) = (m.prod fun v k ↦ a v ^ k) • monomial m 1 := by
  change aeval _ _ = _
  rw [aeval_monomial]
  simp only [algebraMap_eq, map_one, one_mul, mul_pow,
    Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
  rw [C_mul']
  congr 1
  simp only [monomial_eq, map_one, one_mul]

/-- Convert O2 slots to their three-dimensional binary masks. -/
def slotMask : Fin 8 → ℕ := ![0, 1, 2, 4, 3, 5, 6, 7]

/-- Degree-`d` sums of polynomials on the three two-faces through `v`.
The exponent support must lie on at least one such two-face. -/
def localSymbol (d : ℕ) (v : Fin 8) : Submodule K (MvPolynomial (Fin 8) K) :=
  Submodule.span K {P | ∃ m : Fin 8 →₀ ℕ, m.degree = d ∧
    (∃ a : Fin 3, ∀ w ∈ m.support,
      (slotMask w).testBit a.val = (slotMask v).testBit a.val) ∧ P = monomial m 1}

/-- Diagonal changes preserve degree and every two-face stencil. -/
theorem diagonal_localSymbol (a : Fin 8 → K) (d : ℕ) (v : Fin 8)
    {P : MvPolynomial (Fin 8) K} (h : P ∈ localSymbol d v) :
    diagonal a P ∈ localSymbol d v := by
  induction h using Submodule.span_induction with
  | mem P h =>
    obtain ⟨m, hd, hs, rfl⟩ := h
    rw [diagonal_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hd, hs, rfl⟩)
  | zero => simp
  | add P Q _ _ hP hQ => simpa using Submodule.add_mem _ hP hQ
  | smul c P _ hP => simpa using Submodule.smul_mem _ c hP

/-- The defining linear polynomial of the tangent hyperplane. -/
def normalPolynomial (n : Fin 8 → K) : MvPolynomial (Fin 8) K := ∑ v, C (n v) * X v

/-- Coefficients of the exterior derivative of a polynomial one-form. -/
def curl (p : Fin 8 → MvPolynomial (Fin 8) K) (i j : Fin 8) : MvPolynomial (Fin 8) K :=
  pderiv i (p j) - pderiv j (p i)

private theorem curl_add (p q : Fin 8 → MvPolynomial (Fin 8) K) (i j : Fin 8) :
    curl (p + q) i j = curl p i j + curl q i j := by
  simp [curl]
  ring

private theorem curl_smul (c : K) (p : Fin 8 → MvPolynomial (Fin 8) K) (i j : Fin 8) :
    curl (c • p) i j = c • curl p i j := by
  simp [curl, smul_sub]

/-- The algebraic degree-`d` symbol space. Closedness on the hyperplane is
expressed by `dω = dn ∧ α` modulo its defining polynomial. This retains formal
polynomial identities over finite fields, rather than testing field-valued points. -/
def symbolSpace (d : ℕ) (n : Fin 8 → K) :
    Submodule K (Fin 8 → MvPolynomial (Fin 8) K) where
  carrier := {p | (∀ v, p v ∈ localSymbol d v) ∧
    ∃ (α : Fin 8 → MvPolynomial (Fin 8) K) (β : Fin 8 → Fin 8 → MvPolynomial (Fin 8) K),
      ∀ i j, curl p i j = C (n i) * α j - C (n j) * α i + normalPolynomial n * β i j}
  zero_mem' := ⟨fun v ↦ Submodule.zero_mem _, 0, 0, by simp [curl]⟩
  add_mem' := by
    rintro p q ⟨hp, α, β, he⟩ ⟨hq, γ, δ, hf⟩
    refine ⟨fun v ↦ Submodule.add_mem _ (hp v) (hq v), α + γ, β + δ, ?_⟩
    intro i j
    rw [curl_add, he, hf]
    simp only [Pi.add_apply]
    ring
  smul_mem' := by
    rintro c p ⟨hp, α, β, he⟩
    refine ⟨fun v ↦ Submodule.smul_mem _ c (hp v), c • α, c • β, ?_⟩
    intro i j
    rw [curl_smul, he]
    simp only [Pi.smul_apply, ← C_mul']
    ring

/-- Pullback of a one-form: coefficients and differentials both transform. -/
def pullForm (a : Fin 8 → K) :
    (Fin 8 → MvPolynomial (Fin 8) K) →ₗ[K] (Fin 8 → MvPolynomial (Fin 8) K) where
  toFun p v := a v • diagonal a (p v)
  map_add' p q := by ext v; simp [smul_add]
  map_smul' c p := by ext v; simp [smul_smul, mul_comm]

/-- Pullbacks compose by multiplication of their diagonal factors. -/
theorem pullForm_pullForm (a b : Fin 8 → K) (p : Fin 8 → MvPolynomial (Fin 8) K) :
    pullForm a (pullForm b p) = pullForm (a * b) p := by
  ext v
  simp [pullForm, diagonal_diagonal, smul_smul]

@[simp] theorem pullForm_one (p : Fin 8 → MvPolynomial (Fin 8) K) : pullForm 1 p = p := by
  ext v
  simp [pullForm]

/-- The hyperplane equation transforms with the same diagonal. -/
theorem diagonal_normal (a n : Fin 8 → K) :
    diagonal a (normalPolynomial n) = normalPolynomial (a * n) := by
  simp [normalPolynomial, mul_assoc, mul_left_comm]

/-- Exterior differentiation commutes with diagonal pullback. -/
theorem curl_pullForm (a : Fin 8 → K) (p : Fin 8 → MvPolynomial (Fin 8) K) (i j : Fin 8) :
    curl (pullForm a p) i j = C (a i) * C (a j) * diagonal a (curl p i j) := by
  simp [curl, pullForm, pderiv_diagonal, ← C_mul']
  ring

/-- Diagonal pullback transports the complete homogeneous symbol problem. -/
theorem pullForm_mem_symbolSpace (a n : Fin 8 → K) (d : ℕ)
    {p : Fin 8 → MvPolynomial (Fin 8) K} (h : p ∈ symbolSpace d n) :
    pullForm a p ∈ symbolSpace d (a * n) := by
  obtain ⟨hp, α, β, he⟩ := h
  refine ⟨fun v ↦ Submodule.smul_mem _ _ (diagonal_localSymbol a d v (hp v)),
    (fun j ↦ C (a j) * diagonal a (α j)),
    (fun i j ↦ C (a i) * C (a j) * diagonal a (β i j)), ?_⟩
  intro i j
  rw [curl_pullForm, he]
  simp only [map_add, map_sub, map_mul, diagonal_C, diagonal_normal, Pi.mul_apply]
  ring

/-- The regular diagonal change of coordinates on the ambient eight-space. -/
def coordinateScaling (n : Fin 8 → K) (hn : ∀ v, n v ≠ 0) :
    (Fin 8 → K) ≃ₗ[K] (Fin 8 → K) where
  toFun t := n * t
  invFun t := (fun v ↦ (n v)⁻¹) * t
  left_inv t := by ext v; simp [hn]
  right_inv t := by ext v; simp [hn]
  map_add' t u := by ext v; exact mul_add _ _ _
  map_smul' c t := by ext v; simp [mul_left_comm]

/-- The diagonal coordinate isomorphism sends the normal hyperplane onto the
uniform hyperplane; surjectivity follows from `coordinateScaling.symm`. -/
theorem diagonal_hyperplane (n : Fin 8 → K) (hn : ∀ v, n v ≠ 0) (t : Fin 8 → K) :
    (∑ v, n v * t v = 0) ↔ (∑ v, coordinateScaling n hn t v = 0) := Iff.rfl

/-- Universal N1 reduction. The coordinate isomorphism `t_v ↦ n_v t_v`
identifies `H_n` with `H_1`; the displayed forward map on one-forms is pullback
by its inverse, and the inverse map is pullback by that coordinate isomorphism. -/
def symbolDiagonalScaling (d : ℕ) (n : Fin 8 → K) (hn : ∀ v, n v ≠ 0) :
    symbolSpace d n ≃ₗ[K] symbolSpace (K := K) d 1 where
  toFun p := ⟨pullForm (fun v ↦ (n v)⁻¹) p, by
    have hi : (fun v ↦ (n v)⁻¹) * n = 1 := by ext v; exact inv_mul_cancel₀ (hn v)
    simpa only [hi] using pullForm_mem_symbolSpace (fun v ↦ (n v)⁻¹) n d p.property⟩
  invFun p := ⟨pullForm n p, by
    simpa only [mul_one] using pullForm_mem_symbolSpace n 1 d p.property⟩
  left_inv p := by
    apply Subtype.ext
    change pullForm n (pullForm (fun v ↦ (n v)⁻¹) p.val) = p.val
    rw [pullForm_pullForm, show n * (fun v ↦ (n v)⁻¹) = 1 by
      ext v; exact mul_inv_cancel₀ (hn v), pullForm_one]
  right_inv p := by
    apply Subtype.ext
    change pullForm (fun v ↦ (n v)⁻¹) (pullForm n p.val) = p.val
    rw [pullForm_pullForm, show (fun v ↦ (n v)⁻¹) * n = 1 by
      ext v; exact inv_mul_cancel₀ (hn v), pullForm_one]
  map_add' p q := Subtype.ext ((pullForm _).map_add p.val q.val)
  map_smul' c p := Subtype.ext ((pullForm _).map_smul c p.val)

/-- Explicit coefficient formula for the forward symbol isomorphism. -/
theorem symbolDiagonalScaling_apply (d : ℕ) (n : Fin 8 → K) (hn : ∀ v, n v ≠ 0)
    (p : symbolSpace d n) (v : Fin 8) :
    (symbolDiagonalScaling d n hn p).val v =
      (n v)⁻¹ • diagonal (fun w ↦ (n w)⁻¹) (p.val v) := rfl

end Symbols

end IntegrableSystems.Variational.VBKP.O2CensusGluing
