module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic

/-!
# The six-triangle octahedron symbol

Vertices are the cube vertices 1 through 6, in that order. The triangles are the
six cube-square faces after deleting vertices 0 and 7. Columns are supported
quadratic one-form monomials `t_a t_b dt_v`, with `a ≤ b`, in lexicographic order.
Rows are `(i,j,k)`, `1 ≤ i < j ≤ 5`, `1 ≤ k ≤ 5`, after pulling back to
`t₀ = -t₁ - ⋯ - t₅`. Thus the entry is the coefficient of `t_k dt_i ∧ dt_j`.

The rank certificate consists of selected columns, a scaled left inverse, and
coordinates for every column. All certificate identities are checked over ℤ.
The final section gives the polynomial differentiation and Euler homotopy steps;
the tangent induction and normal-power reduction retain explicit support hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Matrix Finset

/-- The three bits of a cube vertex, using local labels 0 through 5. -/
def octBit (v axis : ℕ) : ℕ := ((v + 1) / 2 ^ axis) % 2

/-- A quadratic one-form monomial is supported on one of the six triangles. -/
def octSupported (v a b : ℕ) : Bool :=
  (List.range 3).any fun axis =>
    octBit v axis == octBit a axis && octBit a axis == octBit b axis

/-- Exact supported columns; repeated factors are retained without divided powers. -/
def octColumns : List (ℕ × ℕ × ℕ) :=
  (List.range 6).flatMap fun v => (List.range 6).flatMap fun a =>
    ((List.range 6).filter fun b => a ≤ b && octSupported v a b).map fun b => (v,a,b)

/-- The ten oriented pairs of tangent coordinates, in lexicographic order. -/
def octPairs : List (ℕ × ℕ) :=
  (List.range 5).flatMap fun i =>
    ((List.range 5).filter fun j => i < j).map fun j => (i+1,j+1)

/-- Pullback of `dt_v` to the uniform-normal hyperplane. -/
def octT (v i : ℕ) : ℤ := if v = 0 then -1 else if v = i then 1 else 0

/-- The exact 50 by 72 integer degree-two symbol matrix. -/
def octSymbolMat : Matrix (Fin 50) (Fin 72) ℤ := fun r c =>
  let (v,a,b) := octColumns[c.val]?.getD (0,0,0)
  let (i,j) := octPairs[r.val / 5]?.getD (0,0)
  let k := r.val % 5 + 1
  octT v j * (octT a i * octT b k + octT b i * octT a k) -
    octT v i * (octT a j * octT b k + octT b j * octT a k)

/-- The support generator has exactly 72 columns and ten tangent pairs. -/
theorem oct_symbol_shape : octColumns.length = 72 ∧ octPairs.length = 10 := by
  decide +kernel

private def pivotCols : Fin 36 → Fin 72 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 27, 30, 32, 33, 34, 35, 38, 41, 43, 44, 45, 46, 47, 56, 58, 59]

private def pivotMat : Matrix (Fin 50) (Fin 36) ℤ :=
  fun i j => octSymbolMat i (pivotCols j)

private def leftData : Fin 36 → List (ℕ × ℤ) :=
  ![[(18,2)],
    [(2,-2), (3,2), (8,-2), (18,2), (23,2)],
    [(2,-2), (3,2), (8,-2), (18,2), (23,2), (24,-2)],
    [(14,-2), (18,2)],
    [(10,-1), (14,1)],
    [(2,2), (6,-2), (24,2)],
    [(21,-1), (24,1)],
    [(2,2), (3,-2), (6,-2), (8,2), (11,2), (14,-2), (23,-2), (24,2)],
    [(22,1), (24,-1)],
    [(12,2), (14,-2)],
    [(13,1), (14,-1)],
    [(3,2), (8,-2), (23,2)],
    [(0,-2), (2,4), (6,-2), (10,2), (14,-2), (24,2)],
    [(2,2), (3,-2), (5,-2), (8,2), (10,2), (14,-2), (23,-2), (24,2)],
    [(10,2), (14,-2), (15,-2), (18,2)],
    [(1,-1), (3,1), (6,1), (8,-1), (21,-1), (23,1)],
    [(2,-2), (3,2), (6,2), (8,-2), (16,-2), (18,2), (23,2), (24,-2)],
    [(2,1), (3,-1), (7,-1), (8,1), (22,1), (23,-1)],
    [(17,-2), (18,2)],
    [(18,1), (19,-1)],
    [(2,4), (3,-4), (6,-2), (8,2), (11,2), (14,-2), (23,-2), (24,2)],
    [(2,-4), (3,2), (4,2), (6,2), (8,-2), (16,-2), (18,2), (23,2), (24,-2)],
    [(2,4), (3,-4), (6,-4), (8,2), (11,4), (14,-2), (21,2), (23,-2), (24,2), (26,-2)],
    [(2,-2), (3,2), (8,-2), (18,2), (21,2), (23,2), (24,-2), (31,-2)],
    [(2,2), (3,-2), (6,-1), (11,1), (13,1), (14,-1), (24,1), (28,-1)],
    [(2,-1), (3,1), (8,-1), (18,1), (23,1), (34,-1)],
    [(2,2), (3,-2), (12,2), (14,-2), (23,-2), (24,2)],
    [(2,-2), (3,2), (8,-2), (9,2), (17,-2), (18,2), (23,2), (24,-2)],
    [(8,-2), (12,4), (14,-2), (22,-2), (24,2), (37,-2)],
    [(2,-2), (3,2), (8,-2), (18,2), (22,-2), (23,2), (42,-2)],
    [(2,1), (3,-1), (8,-1), (12,1), (13,1), (14,-1), (23,-1), (24,1), (38,-1)],
    [(8,-2), (18,2), (43,-2)],
    [(2,-1), (3,1), (8,-1), (18,1), (23,1), (24,-1), (44,-1)],
    [(12,-2), (18,2), (39,2), (43,-2)],
    [(13,-2), (18,2), (48,-2)],
    [(14,-1), (18,1), (49,-1)]]

private def coordData : Fin 36 → List (ℕ × ℤ) :=
  ![[(1,2), (12,-4)],     [(2,2), (24,-4)],
    [(3,2), (36,-4)],     [(4,2), (48,-4)],
    [(5,2), (13,-1)],     [(6,2), (25,-2)],
    [(7,2), (26,-1)],     [(8,2), (49,-2)],
    [(9,2), (37,-1)],     [(10,2), (50,-2)],
    [(11,2), (51,-1)],     [(14,2), (25,-2)],
    [(16,2), (28,-4)],     [(17,2), (39,-4)],
    [(18,2), (60,-4)],     [(19,2), (29,-1)],
    [(20,2), (61,-2)],     [(21,2), (40,-1)],
    [(22,2), (62,-2)],     [(23,2), (63,-1)],
    [(27,2), (49,-2)],     [(30,2), (61,-2)],
    [(32,2), (52,-4)],     [(33,2), (64,-4)],
    [(34,2), (53,-1)],     [(35,2), (65,-1)],
    [(38,2), (50,-2)],     [(41,2), (62,-2)],
    [(43,2), (54,-4)],     [(44,2), (66,-4)],
    [(45,2), (55,-1)],     [(46,2), (67,-2)],
    [(47,2), (68,-1)],     [(56,2), (67,-2)],
    [(58,2), (69,-4)],     [(59,2), (70,-1)]]

private def leftCert : Matrix (Fin 36) (Fin 50) ℤ :=
  fun i j => ((leftData i).lookup j.val).getD 0

private def coordCert : Matrix (Fin 36) (Fin 72) ℤ :=
  fun i j => ((coordData i).lookup j.val).getD 0

private theorem left_certificate : leftCert * pivotMat = (2 : ℤ) • 1 := by
  have h : ∀ i j, (leftCert * pivotMat) i j = ((2 : ℤ) • (1 : Matrix (Fin 36) (Fin 36) ℤ)) i j := by
    decide +kernel
  exact Matrix.ext h

private theorem span_certificate : pivotMat * coordCert = (2 : ℤ) • octSymbolMat := by
  have h : ∀ i j, (pivotMat * coordCert) i j = ((2 : ℤ) • octSymbolMat) i j := by
    decide +kernel
  exact Matrix.ext h

/-- The rational matrix whose rank is certified. -/
def octSymbolRat : Matrix (Fin 50) (Fin 72) ℚ := octSymbolMat.map Int.cast

private def pivotRat : Matrix (Fin 50) (Fin 36) ℚ := pivotMat.map Int.cast
private def leftRat : Matrix (Fin 36) (Fin 50) ℚ := (1/2 : ℚ) • leftCert.map Int.cast
private def coordRat : Matrix (Fin 36) (Fin 72) ℚ := (1/2 : ℚ) • coordCert.map Int.cast

private theorem left_rational : leftRat * pivotRat = 1 := by
  rw [leftRat, pivotRat, smul_mul, ← map_mul_intCast, left_certificate]
  ext i j
  simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.ofNat_apply]

private theorem span_rational : pivotRat * coordRat = octSymbolRat := by
  rw [pivotRat, coordRat, Matrix.mul_smul, ← map_mul_intCast, span_certificate]
  ext i j
  simp [octSymbolRat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]

/-- Exact degree-two octahedron symbol rank over ℚ. -/
theorem octSymbolMat_rank : octSymbolRat.rank = 36 := by
  have hB : pivotRat.rank = 36 := by
    apply le_antisymm (rank_le_width pivotRat)
    have h := rank_mul_le_right leftRat pivotRat
    simpa [left_rational] using h
  apply le_antisymm
  · rw [← span_rational]
    exact (rank_mul_le_left _ _).trans hB.le
  · have h := rank_submatrix_le octSymbolRat id pivotCols
    change pivotRat.rank ≤ octSymbolRat.rank at h
    simpa [hB] using h

/-- Rank-nullity: the kernel has the same dimension as the degree-two trivial space. -/
theorem octSymbolMat_nullity :
    Module.finrank ℚ (LinearMap.ker octSymbolRat.mulVecLin) = 36 := by
  have h := octSymbolRat.mulVecLin.finrank_range_add_finrank_ker
  change octSymbolRat.rank + _ = _ at h
  simp only [octSymbolMat_rank, Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- Supported cubic potential monomials, each counted once across overlapping faces. -/
def octCubicColumns : List (ℕ × ℕ × ℕ) :=
  (List.range 6).flatMap fun a => (List.range 6).flatMap fun b =>
    ((List.range 6).filter fun c => a ≤ b && b ≤ c && octSupported a b c).map
      fun c => (a,b,c)

/-- The cubic-potential parameter count agrees with the certified nullity. -/
theorem oct_trivial_parameter_count : octCubicColumns.length = 36 ∧
    Module.finrank ℚ (LinearMap.ker octSymbolRat.mulVecLin) = octCubicColumns.length := by
  have h : octCubicColumns.length = 36 := by decide +kernel
  exact ⟨h, octSymbolMat_nullity.trans h.symm⟩

/-- Gradients of the 36 supported cubic monomials, in the symbol's column basis. -/
def octTrivialMat : Matrix (Fin 72) (Fin 36) ℤ := fun r c =>
  let (v,a,b) := octColumns[r.val]?.getD (0,0,0)
  let (x,y,z) := octCubicColumns[c.val]?.getD (0,0,0)
  (if v=x ∧ a=y ∧ b=z then 1 else 0) +
  (if v=y ∧ a=x ∧ b=z then 1 else 0) + (if v=z ∧ a=x ∧ b=y then 1 else 0)
private def trivialRows (i : Fin 36) : Fin 72 :=
  ⟨octColumns.idxOf (octCubicColumns[i.val]?.getD (0,0,0)) % 72, Nat.mod_lt _ (by decide)⟩
private theorem trivial_diagonal : ∀ i j,
    octTrivialMat (trivialRows i) j =
      if i=j then octTrivialMat (trivialRows i) i else 0 := by decide +kernel
private theorem trivial_nonzero : ∀ i, octTrivialMat (trivialRows i) i ≠ 0 := by decide +kernel
/-- The actual space of trivial degree-two forms has dimension 36. -/
theorem oct_trivial_rank : (octTrivialMat.map (Int.cast : ℤ → ℚ)).rank = 36 := by
  let G := octTrivialMat.map (Int.cast : ℤ → ℚ)
  have hg : G.submatrix trivialRows id = diagonal (fun i => (octTrivialMat (trivialRows i) i : ℚ)) := by
    ext i j
    simp only [G, submatrix_apply, id_eq, Matrix.map_apply, diagonal_apply]
    rw [trivial_diagonal i j]
    split_ifs <;> simp_all
  have hd : (G.submatrix trivialRows id).det ≠ 0 := by
    rw [hg, det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast trivial_nonzero i
  apply le_antisymm (rank_le_width G)
  have h := rank_submatrix_le G trivialRows id
  rw [rank_of_det_ne_zero hd] at h
  exact h
private theorem trivial_closed : octSymbolMat * octTrivialMat = 0 := by
  have h : ∀ i j, (octSymbolMat * octTrivialMat) i j = 0 := by decide +kernel
  exact Matrix.ext h
/-- The kernel is exactly the gradients of supported cubic potentials. -/
theorem oct_kernel_eq_trivial : LinearMap.ker octSymbolRat.mulVecLin =
    LinearMap.range (octTrivialMat.map (Int.cast : ℤ → ℚ)).mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    obtain ⟨w, rfl⟩ := hv
    change (octSymbolRat.mulVecLin.comp (octTrivialMat.map Int.cast).mulVecLin) w = 0
    rw [← mulVecLin_mul]
    have h : octSymbolRat * octTrivialMat.map (Int.cast : ℤ → ℚ) = 0 := by
      rw [octSymbolRat, ← map_mul_intCast, trivial_closed]
      simp
    rw [h, mulVecLin_zero]
    rfl
  · change (octTrivialMat.map (Int.cast : ℤ → ℚ)).rank = _
    rw [oct_trivial_rank, octSymbolMat_nullity]

open MvPolynomial Finset
noncomputable section
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ]

/-- Polynomial exterior derivative of a one-form, in coordinates. -/
def octExterior (p : σ → MvPolynomial σ K) (i j : σ) : MvPolynomial σ K :=
  pderiv i (p j) - pderiv j (p i)

/-- Constant-coefficient directional differentiation. -/
def octDirectional (u : σ → K) (f : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ i, C (u i) * pderiv i f

omit [CharZero K] in
/-- Tangent differentiation commutes with the exterior derivative. -/
theorem oct_tangent_exterior (u : σ → K) (p : σ → MvPolynomial σ K) (i j : σ) :
    octExterior (fun v => octDirectional u (p v)) i j =
      octDirectional u (octExterior p i j) := by
  simp only [octExterior, octDirectional, map_sum, pderiv_C_mul, map_sub, mul_sub,
    sum_sub_distrib, pderiv_comm i, pderiv_comm j]

omit [CharZero K] in
/-- Differentiation lowers homogeneous degree by one. -/
theorem oct_tangent_homogeneous (u : σ → K) {f : MvPolynomial σ K} {d : ℕ}
    (h : f.IsHomogeneous d) : (octDirectional u f).IsHomogeneous (d-1) := by
  exact IsHomogeneous.sum _ _ _ (fun i _ => h.pderiv.C_mul (u i))

/-- The normal coordinate for the hyperplane with covector `n`. -/
def octNormal (n : σ → K) : MvPolynomial σ K := ∑ i, C (n i) * X i

omit [CharZero K] in
/-- Differentiating the normal coordinate recovers the normal covector. -/
theorem octNormal_pderiv (n : σ → K) (i : σ) : pderiv i (octNormal n) = C (n i) := by
  classical
  simp [octNormal, map_sum, pderiv_X, Pi.single_apply]

omit [CharZero K] in
/-- A nonzero slope makes the normal coordinate a nonzero polynomial. -/
theorem octNormal_ne_zero (n : σ → K) (i : σ) (hi : n i ≠ 0) : octNormal n ≠ 0 := by
  intro h
  have hz := congrArg (pderiv i) h
  rw [octNormal_pderiv, map_zero] at hz
  exact (C_ne_zero.mpr hi) hz

omit [Fintype σ] in
/-- The nonzero-normal power forced by tangent invariance is killed by a missing
mixed derivative. The exponent `k+2` is exactly `d-1` when `d ≥ 3`. -/
theorem oct_normal_power_vanish (lam : MvPolynomial σ K) (n : σ → K)
    (hlam : ∀ i, pderiv i lam = C (n i)) (hne : lam ≠ 0) (a b : σ)
    (ha : n a ≠ 0) (hb : n b ≠ 0) (k : ℕ) (c : K)
    (h : pderiv a (pderiv b (lam ^ (k+2) * C c)) = 0) : c = 0 := by
  have hf : pderiv a (pderiv b (lam ^ (k+2) * C c)) =
      ((k+2 : ℕ) : MvPolynomial σ K) * ((k+1 : ℕ) : MvPolynomial σ K) * lam ^ k * C (n a) * C (n b) * C c := by
    simp only [pderiv_mul, pderiv_pow, pderiv_C, hlam, mul_zero, add_zero,
      show k+2-1 = k+1 by omega, show k+1-1 = k by omega, Derivation.map_natCast, zero_mul, zero_add]
    ring
  rw [hf] at h
  have h₂ : ((k+2 : ℕ) : MvPolynomial σ K) ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
  have h₁ : ((k+1 : ℕ) : MvPolynomial σ K) ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  have hn : ((k+2 : ℕ) : MvPolynomial σ K) * ((k+1 : ℕ) : MvPolynomial σ K) * lam ^ k * C (n a) * C (n b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₁) (pow_ne_zero _ hne))
      (C_ne_zero.mpr ha)) (C_ne_zero.mpr hb)
  exact (C_injective σ K) (by simpa using (mul_eq_zero.mp h).resolve_left hn)

/-- The audit's exact `d ≥ 3` normal-power step, over a field of characteristic zero. -/
theorem oct_degree_normal_power_vanish (d : ℕ) (hd : 3 ≤ d) (n : σ → K)
    (hn : ∀ v, n v ≠ 0) (a b : σ) (c : K)
    (h : pderiv a (pderiv b (octNormal n ^ (d-1) * C c)) = 0) : c = 0 := by
  have he : d-1 = (d-3)+2 := by omega
  rw [he] at h
  exact oct_normal_power_vanish _ n (octNormal_pderiv n)
    (octNormal_ne_zero n a (hn a)) a b (hn a) (hn b) (d-3) c h

/-- Euler's identity detects a homogeneous polynomial with all derivatives zero. -/
theorem oct_homogeneous_constant {f : MvPolynomial σ K} {m : ℕ} (hm : 0 < m)
    (hh : f.IsHomogeneous m) (hz : ∀ i, pderiv i f = 0) : f = 0 := by
  have h : (m : MvPolynomial σ K) * f = 0 := by
    simpa [hz, nsmul_eq_mul] using hh.sum_X_mul_pderiv.symm
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hm.ne')

/-- The tangent-invariance induction step, without choosing a normal coordinate.
The derivative relations are the tangent directions `n_a e_i - n_i e_a`.
A single missing mixed derivative kills the entire homogeneous polynomial. -/
theorem oct_tangent_invariant_vanish {f : MvPolynomial σ K} {m : ℕ} (hm : 2 ≤ m)
    (hh : f.IsHomogeneous m) (n : σ → K) (a b : σ)
    (ha : n a ≠ 0) (hb : n b ≠ 0)
    (ht : ∀ i, C (n a) * pderiv i f = C (n i) * pderiv a f)
    (hab : pderiv a (pderiv b f) = 0) : f = 0 := by
  have haa : pderiv a (pderiv a f) = 0 := by
    have h := congrArg (pderiv a) (ht b)
    simp only [pderiv_C_mul, hab, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (C_ne_zero.mpr hb)
  have hai (i : σ) : pderiv a (pderiv i f) = 0 := by
    have h := congrArg (pderiv a) (ht i)
    simp only [pderiv_C_mul, haa, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha)
  have hij (i j : σ) : pderiv j (pderiv i f) = 0 := by
    have h := congrArg (pderiv j) (ht i)
    simp only [pderiv_C_mul, pderiv_comm j a, hai, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha)
  apply oct_homogeneous_constant (by omega) hh
  intro i
  exact oct_homogeneous_constant (by omega) hh.pderiv (hij i)

omit [CharZero K] in
/-- Full tangent differentiation implies the coordinate relations used above. -/
theorem oct_tangent_relations (n : σ → K) (a : σ) (f : MvPolynomial σ K)
    (ht : ∀ u : σ → K, (∑ i, n i * u i) = 0 → octDirectional u f = 0) (i : σ) :
    C (n a) * pderiv i f = C (n i) * pderiv a f := by
  classical
  have h := ht (fun j => (if j = i then n a else 0) - (if j = a then n i else 0))
  have hu : (∑ j, n j * ((if j = i then n a else 0) -
      (if j = a then n i else 0))) = 0 := by
    simp [mul_sub, mul_ite, sum_sub_distrib, mul_comm]
  have hd := h hu
  simp only [octDirectional, map_sub, sub_mul, sum_sub_distrib] at hd
  have hs (r : σ) (c : K) :
      (∑ j, C (if j = r then c else 0) * pderiv j f) = C c * pderiv r f := by
    simp only [apply_ite (C : K → MvPolynomial σ K), map_zero, ite_mul, zero_mul]
    simp
  rw [hs i, hs a] at hd
  exact sub_eq_zero.mp hd

/-- Euler's homogeneous primitive for a closed polynomial one-form. -/
def octEulerPrimitive (d : ℕ) (p : σ → MvPolynomial σ K) : MvPolynomial σ K :=
  C ((d+1 : K)⁻¹) * ∑ v, X v * p v

/-- Exact Euler homotopy, including division by `d+1`. -/
theorem oct_euler_homotopy (d : ℕ) (p : σ → MvPolynomial σ K)
    (hh : ∀ v, (p v).IsHomogeneous d) (hc : ∀ i j, octExterior p i j = 0) (i : σ) :
    pderiv i (octEulerPrimitive d p) = p i := by
  classical
  have hclosed (j : σ) : pderiv i (p j) = pderiv j (p i) := sub_eq_zero.mp (hc i j)
  have hs : pderiv i (∑ v, X v * p v) = (d+1 : K) • p i := by
    simp only [map_sum, pderiv_mul, pderiv_X, hclosed, sum_add_distrib]
    rw [(hh i).sum_X_mul_pderiv]
    simp [Pi.single_apply, Algebra.smul_def]
    ring
  rw [octEulerPrimitive, pderiv_C_mul, hs]
  have hd : (d+1 : K) ≠ 0 := by exact_mod_cast (show d+1 ≠ 0 by omega)
  simp [MvPolynomial.C_mul', hd]

omit [CharZero K] [Fintype σ] in
/-- Antipode independence gives the missing mixed derivative componentwise. -/
theorem oct_antipode_mixed (bar : σ → σ) (p : σ → MvPolynomial σ K)
    (hp : ∀ v, pderiv (bar v) (p v) = 0) (v w : σ) :
    pderiv (bar v) (pderiv (bar w) (octExterior p v w)) = 0 := by
  simp only [octExterior, map_sub]
  rw [pderiv_comm (bar w) v, hp w, map_zero, map_zero,
    pderiv_comm (bar v) (bar w), pderiv_comm (bar v) w, hp v]
  simp

/-- In the audit's normal-power reduction, every constant two-form component
vanishes. Antipode independence supplies exactly the two missing derivatives. -/
theorem oct_normal_exterior_zero (d : ℕ) (hd : 3 ≤ d)
    (p : σ → MvPolynomial σ K) (n : σ → K) (hn : ∀ v, n v ≠ 0)
    (bar : σ → σ) (hp : ∀ v, pderiv (bar v) (p v) = 0) (omega0 : σ → σ → K)
    (hpower : ∀ i j, octExterior p i j = octNormal n ^ (d-1) * C (omega0 i j)) :
    omega0 = 0 := by
  funext i j
  apply oct_degree_normal_power_vanish d hd n hn (bar i) (bar j)
  rw [← hpower i j]
  exact oct_antipode_mixed bar p hp i j

/-- Higher-degree induction: exact tangent derivatives of a supported form imply
ambient exactness. Every normal component must be nonzero. The support assumption
here is the antipode independence implied by the six-triangle stencil. -/
theorem oct_higher_degree_exact (d : ℕ) (hd : 3 ≤ d)
    (p : σ → MvPolynomial σ K) (hh : ∀ v, (p v).IsHomogeneous d)
    (n : σ → K) (hn : ∀ v, n v ≠ 0) (bar : σ → σ)
    (hp : ∀ v, pderiv (bar v) (p v) = 0)
    (ht : ∀ u : σ → K, (∑ i, n i * u i) = 0 →
      ∀ i j, octExterior (fun v => octDirectional u (p v)) i j = 0) :
    ∀ i, pderiv i (octEulerPrimitive d p) = p i := by
  apply oct_euler_homotopy d p hh
  intro i j
  apply oct_tangent_invariant_vanish (by omega)
    ((hh j).pderiv.sub (hh i).pderiv) n (bar i) (bar j) (hn _) (hn _)
  · apply oct_tangent_relations
    intro u hu
    exact (oct_tangent_exterior u p i j).symm.trans (ht u hu i j)
  · exact oct_antipode_mixed bar p hp i j

omit [CharZero K] in
/-- Euler's primitive retains a face support, expressed by missing derivatives.
The hypothesis `p i = 0` outside the face ensures that multiplication by `X i`
does not enlarge the support. -/
theorem oct_euler_face_support (d : ℕ) (p : σ → MvPolynomial σ K) (S : Set σ)
    (hp : ∀ i, i ∉ S → p i = 0)
    (hs : ∀ j, j ∉ S → ∀ i, pderiv j (p i) = 0) (j : σ) (hj : j ∉ S) :
    pderiv j (octEulerPrimitive d p) = 0 := by
  classical
  simp [octEulerPrimitive, map_sum, hs j hj,
    pderiv_X, Pi.single_apply, hp j hj]

omit [CharZero K] in
/-- The homotopy respects sums of face-supported one-forms. Combined with
`oct_euler_face_support`, this is the two-face primitive assertion. -/
theorem oct_euler_face_sum {ι : Type*} [Fintype ι] (d : ℕ)
    (q : ι → σ → MvPolynomial σ K) :
    octEulerPrimitive d (fun v => ∑ s, q s v) = ∑ s, octEulerPrimitive d (q s) := by
  simp only [octEulerPrimitive, mul_sum]
  rw [sum_comm]


end
end IntegrableSystems.Variational.VBKP
