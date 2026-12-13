module

public import IntegrableSystems.Variational.VBKP.UniversalSymbolLemma

/-!
# Polynomial coordinates for the quadratic cell symbol

Second derivatives give coordinates without divided-power conventions: the coefficient
of a square is half its diagonal second derivative. All closedness identities below
are polynomial identities, including their restriction to the tangent hyperplane.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace UniversalSymbol
namespace SymbolBaseBridge

open MvPolynomial Finset Matrix

variable {K V : Type*} [Field K] [CharZero K] [Fintype V] [DecidableEq V]

abbrev Triple (V : Type*) := V × V × V

def swap (t : Triple V) : Triple V := (t.1, t.2.2, t.2.1)

def allowed (faces : Fin 6 → Set V) (t : Triple V) : Prop :=
  ∃ f, t.1 ∈ faces f ∧ t.2.1 ∈ faces f ∧ t.2.2 ∈ faces f

def atom (t : Triple V) : V → MvPolynomial V K :=
  fun v ↦ if v = t.1 then X t.2.1 * X t.2.2 else 0

def jet : (V → MvPolynomial V K) →ₗ[K] (Triple V → K) where
  toFun p t := constantCoeff (pderiv t.2.1 (pderiv t.2.2 (p t.1)))
  map_add' p q := by ext t; simp
  map_smul' a p := by ext t; simp

def delta (i j : V) : ℤ := if i = j then 1 else 0

def jetEntry (s t : Triple V) : ℤ :=
  delta s.1 t.1 * (delta s.2.1 t.2.1 * delta s.2.2 t.2.2 +
    delta s.2.1 t.2.2 * delta s.2.2 t.2.1)

omit [Fintype V] in
private theorem jet_atom (s t : Triple V) :
    jet (atom t : V → MvPolynomial V K) s = (jetEntry s t : K) := by
  classical
  simp only [jet, LinearMap.coe_mk, AddHom.coe_mk, atom, jetEntry, delta]
  split_ifs <;> simp_all
  norm_num

omit [CharZero K] [Fintype V] [DecidableEq V] in
private theorem jet_swap (p : V → MvPolynomial V K) (t : Triple V) :
    jet p (swap t) = jet p t := by simp [jet, swap, pderiv_comm]

omit [DecidableEq V] in
private theorem quadratic_ext (p q : V → MvPolynomial V K)
    (hp : ∀ v, (p v).IsHomogeneous 2) (hq : ∀ v, (q v).IsHomogeneous 2)
    (h : jet p = jet q) : p = q := by
  funext v
  apply sub_eq_zero.mp
  apply oct_homogeneous_constant (by decide) ((hp v).sub (hq v))
  intro a
  apply oct_homogeneous_constant (by decide) ((hp v).sub (hq v)).pderiv
  intro b
  rw [homogeneous_zero ((hp v).sub (hq v)).pderiv.pderiv]
  have ht := congrFun h (v, b, a)
  simpa [jet, map_sub, constantCoeff] using
    congrArg (C : K → MvPolynomial V K) (sub_eq_zero.mpr ht)

omit [CharZero K] [Fintype V] [DecidableEq V] in
private theorem jet_support_zero (faces : Fin 6 → Set V)
    (p : V → MvPolynomial V K) (hp : Supported faces 2 p) (t : Triple V)
    (ht : ¬ allowed faces t) : jet p t = 0 := by
  obtain ⟨q, he, hq⟩ := hp
  simp only [jet, LinearMap.coe_mk, AddHom.coe_mk, he, map_sum]
  apply sum_eq_zero
  intro f _
  by_cases hv : t.1 ∈ faces f
  · by_cases ha : t.2.1 ∈ faces f
    · have hb : t.2.2 ∉ faces f := fun hb ↦ ht ⟨f, hv, ha, hb⟩
      simp [(hq f t.1).2.2 _ hb]
    · rw [pderiv_comm, (hq f t.1).2.2 _ ha]; simp
  · simp [(hq f t.1).2.1 hv]

omit [CharZero K] [Fintype V] in
private theorem atom_supported (faces : Fin 6 → Set V) (t : Triple V)
    (ht : allowed faces t) : Supported faces 2 (atom t : V → MvPolynomial V K) := by
  classical
  obtain ⟨f, hv, ha, hb⟩ := ht
  refine ⟨fun g v ↦ if g = f then atom t v else 0, ?_, ?_⟩
  · intro v; simp
  · intro g v
    by_cases hg : g = f
    · subst g
      by_cases hx : v = t.1
      · subst v
        simp only [ite_true, atom]
        refine ⟨(isHomogeneous_X K _).mul (isHomogeneous_X K _), ?_, ?_⟩
        · exact fun h ↦ (h hv).elim
        · intro j hj
          have hja : j ≠ t.2.1 := fun h ↦ hj (h ▸ ha)
          have hjb : j ≠ t.2.2 := fun h ↦ hj (h ▸ hb)
          simp [hja, hjb]
      · simp only [ite_true, atom, hx, ite_false]
        exact ⟨isHomogeneous_zero V K _, by simp, by simp [OnFace]⟩
    · simp only [hg, ite_false]
      exact ⟨isHomogeneous_zero V K _, by simp, by simp [OnFace]⟩

def encode {c : ℕ} (cols : Fin c → Triple V) :
    (Fin c → K) →ₗ[K] (V → MvPolynomial V K) where
  toFun x := ∑ i, x i • atom (cols i)
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [mul_smul, Finset.smul_sum]

omit [Fintype V] in
private theorem jet_encode {c : ℕ} (cols : Fin c → Triple V) (x : Fin c → K)
    (t : Triple V) : jet (encode cols x) t = ∑ i, (jetEntry t (cols i) : K) * x i := by
  change jet (∑ i, x i • atom (cols i)) t = _
  simp [map_sum, jet_atom, mul_comm]

omit [CharZero K] [Fintype V] in
private theorem encode_supported {c : ℕ} (faces : Fin 6 → Set V)
    (cols : Fin c → Triple V) (ha : ∀ i, allowed faces (cols i)) (x : Fin c → K) :
    Supported faces 2 (encode cols x) := by
  change Supported faces 2 (∑ i, x i • atom (cols i))
  exact supported_sum univ _ (fun i _ ↦ supported_smul _ (atom_supported faces _ (ha i)))

/-- The homogeneous degree-two space with the original decomposition into face forms. -/
def quadraticSpace (faces : Fin 6 → Set V) : Submodule K (V → MvPolynomial V K) where
  carrier := {p | Supported faces 2 p}
  zero_mem' := supported_zero faces 2
  add_mem' := supported_add
  smul_mem' := fun a _ hp ↦ supported_smul a hp

structure Frame (faces : Fin 6 → Set V) (c : ℕ) where
  cols : Fin c → Triple V
  supported : ∀ i, allowed faces (cols i)
  diagonal : ∀ i j, jetEntry (cols i) (cols j) =
    if i = j then jetEntry (cols i) (cols i) else 0
  nonzero : ∀ i, jetEntry (cols i) (cols i) ≠ 0
  cover : ∀ t, allowed faces t → ∃ i, t = cols i ∨ t = swap (cols i)

def coefficients {faces : Fin 6 → Set V} {c : ℕ} (F : Frame faces c)
    (p : V → MvPolynomial V K) (i : Fin c) : K :=
  jet p (F.cols i) / (jetEntry (F.cols i) (F.cols i) : K)

omit [Fintype V] in
private theorem coefficients_encode {faces : Fin 6 → Set V} {c : ℕ}
    (F : Frame faces c) (x : Fin c → K) : coefficients F (encode F.cols x) = x := by
  funext i
  rw [coefficients, jet_encode, sum_eq_single i]
  · have hn : (jetEntry (F.cols i) (F.cols i) : K) ≠ 0 := by
      exact_mod_cast F.nonzero i
    exact mul_div_cancel_left₀ (x i) hn
  · intro j _ hj
    rw [F.diagonal i j, ite_eq_right (Ne.symm hj)]
    simp
  · simp

private theorem encode_coefficients {faces : Fin 6 → Set V} {c : ℕ}
    (F : Frame faces c) (p : quadraticSpace (K := K) faces) :
    encode F.cols (coefficients F p.val) = p.val := by
  have hs := encode_supported faces F.cols F.supported (coefficients F p.val)
  apply quadratic_ext _ _ (supported_homogeneous hs) (supported_homogeneous p.property)
  funext t
  by_cases ht : allowed faces t
  · obtain ⟨i, rfl | rfl⟩ := F.cover t ht
    · have h := congrFun (coefficients_encode F (coefficients F p.val)) i
      change _ / _ = _ / _ at h
      exact (div_left_inj₀ (by exact_mod_cast F.nonzero i)).mp h
    · rw [jet_swap, jet_swap]
      have h := congrFun (coefficients_encode F (coefficients F p.val)) i
      exact (div_left_inj₀ (by exact_mod_cast F.nonzero i)).mp h
  · rw [jet_support_zero faces _ hs t ht, jet_support_zero faces _ p.property t ht]

def coefficientEquiv {faces : Fin 6 → Set V} {c : ℕ} (F : Frame faces c) :
    quadraticSpace (K := K) faces ≃ₗ[K] (Fin c → K) where
  toFun p := coefficients F p.val
  invFun x := ⟨encode F.cols x, by exact encode_supported faces F.cols F.supported x⟩
  left_inv p := by exact Subtype.ext (encode_coefficients F p)
  right_inv := by exact coefficients_encode F
  map_add' p q := by ext i; simp [coefficients, map_add, add_div]
  map_smul' a p := by ext i; simp [coefficients, map_smul, smul_eq_mul, mul_div_assoc]

def cubeCols (i : Fin 176) : Triple (Fin 8) :=
  let (v,a,b) := cubeColumns[i.val]?.getD (0,0,0)
  (Fin.ofNat 8 v, Fin.ofNat 8 a, Fin.ofNat 8 b)

def octCols (i : Fin 72) : Triple (Fin 6) :=
  let (v,a,b) := octColumns[i.val]?.getD (0,0,0)
  (Fin.ofNat 6 v, Fin.ofNat 6 a, Fin.ofNat 6 b)

private theorem blocks {a b : ℕ} {P : Fin (a*b) → Prop}
    (h : ∀ g : Fin a, ∀ i : Fin b, P (finProdFinEquiv (g,i))) : ∀ k, P k := by
  intro k
  obtain ⟨⟨g,i⟩, rfl⟩ := finProdFinEquiv.surjective k
  exact h g i

set_option maxHeartbeats 2000000 in
def cubeFrame : Frame cubeFaces 176 where
  cols := cubeCols
  supported := by unfold allowed cubeFaces; decide +kernel
  diagonal := by
    refine blocks (a := 8) (b := 22) ?_
    intro g
    fin_cases g <;> (as_aux_lemma => decide +kernel)
  nonzero := by decide +kernel
  cover := by unfold allowed cubeFaces; decide +kernel

def octFrame : Frame octFaces 72 where
  cols := octCols
  supported := by unfold allowed octFaces; decide +kernel
  diagonal := by
    refine blocks (a := 6) (b := 12) ?_
    intro g
    fin_cases g <;> (as_aux_lemma => decide +kernel)
  nonzero := by decide +kernel
  cover := by unfold allowed octFaces; decide +kernel

/-- The coefficient vector in the 176 ordinary monomial columns is linearly
equivalent to all supported homogeneous quadratic cube one-forms over a
characteristic-zero field `K`.
No closedness hypothesis is imposed on either side. -/
def cubeCoefficients : quadraticSpace (K := K) cubeFaces ≃ₗ[K] (Fin 176 → K) :=
  coefficientEquiv cubeFrame

/-- The 72 ordinary monomial coefficients identify all supported homogeneous
quadratic six-triangle one-forms over a characteristic-zero field `K`;
squares have their usual coefficients. -/
def octCoefficients : quadraticSpace (K := K) octFaces ≃ₗ[K] (Fin 72 → K) :=
  coefficientEquiv octFrame

private def wedge {R : Type*} [AddGroup R] (h : Triple V → R) (i j k : V) : R :=
  h (j,i,k) - h (i,j,k)

private def tangent {R : Type*} [AddGroup R] (h : Triple V → R) (z : V)
    (t : Triple V) : R :=
  wedge h t.1 t.2.1 t.2.2 - wedge h t.1 t.2.1 z -
    wedge h t.1 z t.2.2 + wedge h t.1 z z -
    wedge h z t.2.1 t.2.2 + wedge h z t.2.1 z

private def tangentCurl (z : V) (p : V → MvPolynomial V K) (i j : V) :=
  octExterior p i j - octExterior p i z - octExterior p z j

omit [CharZero K] [Fintype V] [DecidableEq V] in
private theorem tangent_jet (z : V) (p : V → MvPolynomial V K) (t : Triple V) :
    tangent (jet p) z t = constantCoeff (pderiv t.2.2 (tangentCurl z p t.1 t.2.1)) -
      constantCoeff (pderiv z (tangentCurl z p t.1 t.2.1)) := by
  simp [tangent, wedge, jet, tangentCurl, octExterior, pderiv_comm]
  ring

omit [CharZero K] in
private theorem tangent_closed (z : V) (p : V → MvPolynomial V K)
    (hc : ClosedOn 1 p) (t : Triple V) : tangent (jet p) z t = 0 := by
  obtain ⟨α, β, he⟩ := hc
  rw [tangent_jet]
  simp only [tangentCurl, he, Pi.one_apply, map_one, one_mul]
  simp [octNormal]
  ring

omit [CharZero K] [DecidableEq V] in
private theorem closed_of_tangent (z : V) (p : V → MvPolynomial V K)
    (hp : ∀ v, (p v).IsHomogeneous 2) (ht : ∀ t, tangent (jet p) z t = 0) :
    ClosedOn 1 p := by
  have hf (i j : V) : (tangentCurl z p i j).IsHomogeneous 1 :=
    (((hp j).pderiv.sub (hp i).pderiv).sub
      ((hp z).pderiv.sub (hp i).pderiv)).sub
        ((hp j).pderiv.sub (hp z).pderiv)
  have he (i j : V) : tangentCurl z p i j = octNormal (1 : V → K) *
      C (constantCoeff (pderiv z (tangentCurl z p i j))) := by
    have hd (k : V) : constantCoeff (pderiv k (tangentCurl z p i j)) =
        constantCoeff (pderiv z (tangentCurl z p i j)) := by
      exact sub_eq_zero.mp ((tangent_jet z p (i,j,k)).symm.trans (ht (i,j,k)))
    conv_lhs => rw [← linear_expansion (hf i j)]
    simp only [← constantCoeff_eq, hd]
    simp [octNormal, sum_mul, mul_comm]
  refine ⟨fun j ↦ octExterior p z j,
    fun i j ↦ C (constantCoeff (pderiv z (tangentCurl z p i j))), ?_⟩
  intro i j
  simp only [Pi.one_apply, map_one, one_mul]
  rw [← he]
  simp [tangentCurl, octExterior]
  ring

omit [CharZero K] [Fintype V] [DecidableEq V] in
private theorem tangent_degenerate (h : Triple V → K) (z : V) (t : Triple V)
    (ht : t.1 = z ∨ t.2.1 = z ∨ t.1 = t.2.1 ∨ t.2.2 = z) :
    tangent h z t = 0 := by
  rcases t with ⟨i,j,k⟩
  rcases ht with h | h | h | h <;> dsimp at h <;> subst_vars <;>
    simp [tangent, wedge]

omit [CharZero K] [Fintype V] [DecidableEq V] in
private theorem tangent_reverse (h : Triple V → K) (z i j k : V) :
    tangent h z (j,i,k) = -tangent h z (i,j,k) := by
  simp [tangent, wedge]; ring

private def tangentMat {c r : ℕ} (cols : Fin c → Triple V)
    (rows : Fin r → Triple V) (z : V) : Matrix (Fin r) (Fin c) ℤ :=
  fun i j ↦ tangent (fun t ↦ jetEntry t (cols j)) z (rows i)

omit [Fintype V] in
private theorem tangent_encode {c r : ℕ} (cols : Fin c → Triple V)
    (rows : Fin r → Triple V) (z : V) (x : Fin c → K) (i : Fin r) :
    tangent (jet (encode cols x)) z (rows i) =
      ((tangentMat cols rows z).map (Int.cast : ℤ → K) *ᵥ x) i := by
  simp only [tangent, wedge, jet_encode, tangentMat, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Int.cast_sub, Int.cast_add, sub_mul, add_mul, sum_sub_distrib,
    sum_add_distrib]

private theorem matrix_closed_iff {faces : Fin 6 → Set V} {c r : ℕ}
    (F : Frame faces c) (rows : Fin r → Triple V) (z : V)
    (hcover : ∀ t : Triple V,
      t.1 = z ∨ t.2.1 = z ∨ t.1 = t.2.1 ∨ t.2.2 = z ∨
        ∃ i, t = rows i ∨ t = ((rows i).2.1, (rows i).1, (rows i).2.2))
    (p : quadraticSpace (K := K) faces) : ClosedOn 1 p.val ↔
      coefficients F p.val ∈ LinearMap.ker
        ((tangentMat F.cols rows z).map (Int.cast : ℤ → K)).mulVecLin := by
  have he := encode_coefficients F p
  constructor
  · intro hc
    ext i
    change (((tangentMat F.cols rows z).map (Int.cast : ℤ → K)) *ᵥ
      coefficients F p.val) i = 0
    rw [← tangent_encode F.cols rows z _ i, he]
    exact tangent_closed z p.val hc _
  · intro hm
    apply closed_of_tangent z p.val (supported_homogeneous p.property)
    intro t
    rcases hcover t with h | h | h | h | ⟨i, rfl | rfl⟩
    · exact tangent_degenerate _ _ _ (Or.inl h)
    · exact tangent_degenerate _ _ _ (Or.inr (Or.inl h))
    · exact tangent_degenerate _ _ _ (Or.inr (Or.inr (Or.inl h)))
    · exact tangent_degenerate _ _ _ (Or.inr (Or.inr (Or.inr h)))
    · rw [← he, tangent_encode]
      exact congrFun hm i
    · rw [tangent_reverse]
      change -tangent (jet p.val) z (rows i) = 0
      rw [← he, tangent_encode F.cols rows z _ i]
      exact neg_eq_zero.mpr (congrFun hm i)

/-- A rational matrix has the same rank after its entries are mapped to any
characteristic-zero field. The proof transfers a rank factorization and its
left and right inverses, so no ordering on the target field is needed. -/
theorem rational_rank_transfer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    (A.map (Rat.cast : ℚ → K)).rank = A.rank := by
  let f := A.mulVecLin
  let e := (Module.finBasis ℚ (LinearMap.range f)).equivFun
  let b := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let y := e.toLinearMap.comp f.rangeRestrict
  obtain ⟨l, hl⟩ := b.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((Submodule.injective_subtype _).comp e.symm.injective))
  obtain ⟨s, hs⟩ := y.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp f.surjective_rangeRestrict))
  have hby : b.comp y = f := by ext x; simp [b, y]
  have hfs : f.comp s = b := by
    calc f.comp s = (b.comp y).comp s :=
        congrArg (fun u : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) ↦ u.comp s) hby.symm
      _ = b := by rw [LinearMap.comp_assoc, hs, b.comp_id]
  let B := b.toMatrix'
  let Y := y.toMatrix'
  let L := l.toMatrix'
  let S := s.toMatrix'
  have hBY : B * Y = A := by
    have h := congrArg LinearMap.toMatrix' hby
    rw [LinearMap.toMatrix'_comp] at h
    change B * Y = LinearMap.toMatrix' (Matrix.toLin' A) at h
    simpa only [LinearMap.toMatrix'_toLin'] using h
  have hLB : L * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    simpa only [L, B, Matrix.toLin'_toMatrix'] using hl
  have hAS : A * S = B := by
    have h := congrArg LinearMap.toMatrix' hfs
    rw [LinearMap.toMatrix'_comp] at h
    change LinearMap.toMatrix' (Matrix.toLin' A) * S = B at h
    simpa only [LinearMap.toMatrix'_toLin'] using h
  have hLBK : L.map (Rat.cast : ℚ → K) * B.map (Rat.cast : ℚ → K) = 1 := by
    rw [← Matrix.map_mul_ratCast, hLB]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hBK : (B.map (Rat.cast : ℚ → K)).rank = A.rank := by
    apply le_antisymm (Matrix.rank_le_width _)
    have h := Matrix.rank_mul_le_right (L.map (Rat.cast : ℚ → K)) (B.map (Rat.cast : ℚ → K))
    simpa only [hLBK, Matrix.rank_one, Fintype.card_fin] using h
  apply le_antisymm
  · conv_lhs => rw [← hBY, Matrix.map_mul_ratCast]
    exact (Matrix.rank_mul_le_left _ _).trans hBK.le
  · have h := Matrix.rank_mul_le_left (A.map (Rat.cast : ℚ → K)) (S.map (Rat.cast : ℚ → K))
    rw [← Matrix.map_mul_ratCast, hAS, hBK] at h
    exact h

/-- An exact rational matrix pair remains exact over every characteristic-zero
field: its quadratic kernel is the range of the same mapped gradient matrix. -/
theorem rational_kernel_transfer {m n g : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (G : Matrix (Fin n) (Fin g) ℚ)
    (h : LinearMap.ker A.mulVecLin = LinearMap.range G.mulVecLin) :
    LinearMap.ker (A.map (Rat.cast : ℚ → K)).mulVecLin =
      LinearMap.range (G.map (Rat.cast : ℚ → K)).mulVecLin := by
  have hz : A * G = 0 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, map_zero]
    exact LinearMap.range_le_ker_iff.mp h.symm.le
  have hzK : A.map (Rat.cast : ℚ → K) * G.map (Rat.cast : ℚ → K) = 0 := by
    rw [← Matrix.map_mul_ratCast, hz]; ext i j; simp
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply LinearMap.range_le_ker_iff.mpr
    rw [← Matrix.mulVecLin_mul, hzK, Matrix.mulVecLin_zero]
  · change (G.map (Rat.cast : ℚ → K)).rank = _
    rw [rational_rank_transfer]
    have hQ := A.mulVecLin.finrank_range_add_finrank_ker
    have hK := (A.map (Rat.cast : ℚ → K)).mulVecLin.finrank_range_add_finrank_ker
    rw [h] at hQ
    change A.rank + G.rank = _ at hQ
    change (A.map (Rat.cast : ℚ → K)).rank + _ = _ at hK
    rw [rational_rank_transfer] at hK
    simp only [Module.finrank_pi, Fintype.card_fin] at hQ hK
    omega

private def ambientMat {c : ℕ} (cols : Fin c → Triple V) :
    Matrix (Triple V) (Fin c) ℤ :=
  fun t i ↦ wedge (fun s ↦ jetEntry s (cols i)) t.1 t.2.1 t.2.2

omit [Fintype V] in
private theorem ambient_encode {c : ℕ} (cols : Fin c → Triple V) (x : Fin c → K)
    (t : Triple V) : wedge (jet (encode cols x)) t.1 t.2.1 t.2.2 =
      ((ambientMat cols).map (Int.cast : ℤ → K) *ᵥ x) t := by
  simp only [wedge, jet_encode, ambientMat, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Int.cast_sub, sub_mul, sum_sub_distrib]

omit [DecidableEq V] in
private theorem exterior_zero_of_jet (p : V → MvPolynomial V K)
    (hp : ∀ v, (p v).IsHomogeneous 2)
    (hz : ∀ t : Triple V, wedge (jet p) t.1 t.2.1 t.2.2 = 0) :
    ∀ i j, octExterior p i j = 0 := by
  intro i j
  apply oct_homogeneous_constant (by decide) ((hp j).pderiv.sub (hp i).pderiv)
  intro k
  rw [homogeneous_zero ((hp j).pderiv.sub (hp i).pderiv).pderiv]
  have h := hz (i,j,k)
  simpa [wedge, jet, octExterior, constantCoeff, pderiv_comm] using
    congrArg (C : K → MvPolynomial V K) h

omit [Fintype V] in
private theorem gradient_closed {c g : ℕ} (cols : Fin c → Triple V)
    (G : Matrix (Fin c) (Fin g) ℤ) (ix : Fin 3 → Fin g → Fin c)
    (pot : Fin g → Triple V)
    (hs : ∀ i j, G i j = (if i = ix 0 j then 1 else 0) +
      (if i = ix 1 j then 1 else 0) + (if i = ix 2 j then 1 else 0))
    (hk : ∀ j, cols (ix 0 j) = pot j ∧
      cols (ix 1 j) = ((pot j).2.1,(pot j).1,(pot j).2.2) ∧
      cols (ix 2 j) = ((pot j).2.2,(pot j).1,(pot j).2.1)) :
    ambientMat cols * G = 0 := by
  classical
  ext t j
  simp only [Matrix.mul_apply, hs, mul_add, mul_ite, mul_one, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true, Matrix.zero_apply]
  rw [ambientMat, ambientMat, ambientMat, (hk j).1, (hk j).2.1, (hk j).2.2]
  simp only [wedge, jetEntry]
  ring

private def cubeGradIndex (k : Fin 3) (c : Fin 80) : Fin 176 :=
  let (x,y,z) := cubeCubicColumns[c.val]?.getD (0,0,0)
  ⟨cubeColumns.idxOf (![ (x,y,z), (y,x,z), (z,x,y) ] k) % 176,
    Nat.mod_lt _ (by decide)⟩

private def octGradIndex (k : Fin 3) (c : Fin 36) : Fin 72 :=
  let (x,y,z) := octCubicColumns[c.val]?.getD (0,0,0)
  ⟨octColumns.idxOf (![ (x,y,z), (y,x,z), (z,x,y) ] k) % 72,
    Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000 in
private theorem cube_gradient_ambient : ambientMat cubeCols * cubeGradientMat = 0 := by
  apply gradient_closed cubeCols cubeGradientMat cubeGradIndex
    (fun c ↦ let (x,y,z) := cubeCubicColumns[c.val]?.getD (0,0,0)
      (Fin.ofNat 8 x, Fin.ofNat 8 y, Fin.ofNat 8 z))
  · intro i
    refine blocks (a := 8) (b := 10) ?_
    intro g
    fin_cases g <;> (as_aux_lemma =>
      revert i; unfold cubeGradientMat cubeGradIndex; decide +kernel)
  · decide +kernel

private theorem oct_gradient_ambient : ambientMat octCols * octTrivialMat = 0 := by
  apply gradient_closed octCols octTrivialMat octGradIndex
    (fun c ↦ let (x,y,z) := octCubicColumns[c.val]?.getD (0,0,0)
      (Fin.ofNat 6 x, Fin.ofNat 6 y, Fin.ofNat 6 z))
  · intro i
    refine blocks (a := 6) (b := 6) ?_
    intro g
    fin_cases g <;> (as_aux_lemma =>
      revert i; unfold octTrivialMat octGradIndex; decide +kernel)
  · decide +kernel

private def cubeRows (r : Fin 147) : Triple (Fin 8) :=
  let (i,j) := cubePairs[r.val / 7]?.getD (0,0)
  (Fin.ofNat 8 i, Fin.ofNat 8 j, Fin.ofNat 8 (r.val % 7 + 1))

private def octRows (r : Fin 50) : Triple (Fin 6) :=
  let (i,j) := octPairs[r.val / 5]?.getD (0,0)
  (Fin.ofNat 6 i, Fin.ofNat 6 j, Fin.ofNat 6 (r.val % 5 + 1))

private theorem cube_rows_cover : ∀ t : Triple (Fin 8),
    t.1 = 0 ∨ t.2.1 = 0 ∨ t.1 = t.2.1 ∨ t.2.2 = 0 ∨
      ∃ i, t = cubeRows i ∨ t = ((cubeRows i).2.1,(cubeRows i).1,(cubeRows i).2.2) := by
  decide +kernel

private theorem oct_rows_cover : ∀ t : Triple (Fin 6),
    t.1 = 0 ∨ t.2.1 = 0 ∨ t.1 = t.2.1 ∨ t.2.2 = 0 ∨
      ∃ i, t = octRows i ∨ t = ((octRows i).2.1,(octRows i).1,(octRows i).2.2) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem cube_matrix : tangentMat cubeCols cubeRows 0 = cubeSymbolMat := by
  apply Matrix.ext
  refine blocks (a := 7) (b := 21) ?_
  intro g
  fin_cases g <;> (as_aux_lemma => unfold tangentMat cubeSymbolMat; decide +kernel)

private theorem oct_matrix : tangentMat octCols octRows 0 = octSymbolMat := by
  apply Matrix.ext
  refine blocks (a := 5) (b := 10) ?_
  intro g
  fin_cases g <;> (as_aux_lemma => unfold tangentMat octSymbolMat; decide +kernel)

/-- Polynomial hyperplane closedness of a supported quadratic cube form is
exactly the certified 147-row kernel condition on its ordinary coefficients. -/
theorem cube_closed_iff (p : quadraticSpace (K := K) cubeFaces) :
    ClosedOn 1 p.val ↔ cubeCoefficients p ∈
      LinearMap.ker (cubeSymbolMat.map (Int.cast : ℤ → K)).mulVecLin := by
  change ClosedOn 1 p.val ↔ coefficients cubeFrame p.val ∈
    LinearMap.ker (cubeSymbolMat.map (Int.cast : ℤ → K)).mulVecLin
  rw [← cube_matrix]
  exact matrix_closed_iff cubeFrame cubeRows 0 cube_rows_cover p

/-- Polynomial hyperplane closedness for the six-triangle quadratic support
is exactly membership in the mapped 50-row symbol matrix kernel. -/
theorem oct_closed_iff (p : quadraticSpace (K := K) octFaces) :
    ClosedOn 1 p.val ↔ octCoefficients p ∈
      LinearMap.ker (octSymbolMat.map (Int.cast : ℤ → K)).mulVecLin := by
  change ClosedOn 1 p.val ↔ coefficients octFrame p.val ∈
    LinearMap.ker (octSymbolMat.map (Int.cast : ℤ → K)).mulVecLin
  rw [← oct_matrix]
  exact matrix_closed_iff octFrame octRows 0 oct_rows_cover p

/-- The cube symbol rank is 96 over every characteristic-zero field. -/
theorem cube_rank_charZero : (cubeSymbolMat.map (Int.cast : ℤ → K)).rank = 96 := by
  have h := rational_rank_transfer (K := K) cubeSymbolRat
  rw [cubeSymbolMat_rank] at h
  simpa [cubeSymbolRat, Matrix.map_map, Function.comp_def] using h

/-- The six-triangle symbol rank is 36 over every characteristic-zero field. -/
theorem oct_rank_charZero : (octSymbolMat.map (Int.cast : ℤ → K)).rank = 36 := by
  have h := rational_rank_transfer (K := K) octSymbolRat
  rw [octSymbolMat_rank] at h
  simpa [octSymbolRat, Matrix.map_map, Function.comp_def] using h

/-- Over every characteristic-zero field, the cube coefficient kernel equals
the range of the mapped supported cubic gradient matrix. -/
theorem cube_kernel_charZero :
    LinearMap.ker (cubeSymbolMat.map (Int.cast : ℤ → K)).mulVecLin =
      LinearMap.range (cubeGradientMat.map (Int.cast : ℤ → K)).mulVecLin := by
  simpa [cubeSymbolRat, Matrix.map_map, Function.comp_def] using
    rational_kernel_transfer (K := K) cubeSymbolRat
      (cubeGradientMat.map Int.cast) cube_kernel_eq_gradient

/-- The six-triangle coefficient kernel equals the supported cubic gradient
range after extension to any characteristic-zero field. -/
theorem oct_kernel_charZero :
    LinearMap.ker (octSymbolMat.map (Int.cast : ℤ → K)).mulVecLin =
      LinearMap.range (octTrivialMat.map (Int.cast : ℤ → K)).mulVecLin := by
  simpa [octSymbolRat, Matrix.map_map, Function.comp_def] using
    rational_kernel_transfer (K := K) octSymbolRat
      (octTrivialMat.map Int.cast) oct_kernel_eq_trivial

private theorem curl_of_gradient {faces : Fin 6 → Set V} {c g : ℕ}
    (F : Frame faces c) (G : Matrix (Fin c) (Fin g) ℤ)
    (hg : ambientMat F.cols * G = 0) (p : quadraticSpace (K := K) faces)
    (hp : coefficients F p.val ∈ LinearMap.range (G.map (Int.cast : ℤ → K)).mulVecLin) :
    ∀ i j, octExterior p.val i j = 0 := by
  obtain ⟨w, hw⟩ := hp
  change (G.map (Int.cast : ℤ → K) *ᵥ w) = coefficients F p.val at hw
  have hmap : (ambientMat F.cols).map (Int.cast : ℤ → K) *
      G.map (Int.cast : ℤ → K) = 0 := by
    rw [← Matrix.map_mul_intCast, hg]; ext i j; simp
  have hz : (ambientMat F.cols).map (Int.cast : ℤ → K) *ᵥ coefficients F p.val = 0 := by
    rw [← hw, Matrix.mulVec_mulVec, hmap, Matrix.zero_mulVec]
  apply exterior_zero_of_jet p.val (supported_homogeneous p.property)
  intro t
  rw [← encode_coefficients F p, ambient_encode]
  exact congrFun hz t

private theorem cube_uniform_base (p : Fin 8 → MvPolynomial (Fin 8) K)
    (hp : Supported cubeFaces 2 p) (hc : ClosedOn 1 p) :
    ∀ i j, octExterior p i j = 0 := by
  apply curl_of_gradient cubeFrame cubeGradientMat cube_gradient_ambient ⟨p, hp⟩
  rw [← cube_kernel_charZero]
  exact (cube_closed_iff ⟨p, hp⟩).mp hc

private theorem oct_uniform_base (p : Fin 6 → MvPolynomial (Fin 6) K)
    (hp : Supported octFaces 2 p) (hc : ClosedOn 1 p) :
    ∀ i j, octExterior p i j = 0 := by
  apply curl_of_gradient octFrame octTrivialMat oct_gradient_ambient ⟨p, hp⟩
  rw [← oct_kernel_charZero]
  exact (oct_closed_iff ⟨p, hp⟩).mp hc

omit [DecidableEq V] in
private theorem base_at (faces : Fin 6 → Set V)
    (hbase : ∀ p : V → MvPolynomial V K, Supported faces 2 p → ClosedOn 1 p →
      ∀ i j, octExterior p i j = 0)
    (n : V → K) (hn : ∀ v, n v ≠ 0) (p : V → MvPolynomial V K)
    (hp : Supported faces 2 p) (hc : ClosedOn n p) : ∀ i j, octExterior p i j = 0 := by
  let s : Solution faces 2 n := ⟨p, hp, hc⟩
  let q := scaling faces 2 n hn s
  have hq : Trivial faces q.val := ⟨octEulerPrimitive 2 q.val,
    euler_facePotential q.property.1, oct_euler_homotopy 2 q.val
      (supported_homogeneous q.property.1) (hbase q.val q.property.1 q.property.2)⟩
  obtain ⟨M, _, hm⟩ := (scaling_trivial_iff faces 2 n hn s).mp hq
  have he : p = fun v ↦ pderiv v M := by funext v; exact (hm v).symm
  rw [he]
  exact exterior_gradient M

/-- Supported homogeneous quadratic cube forms closed on a regular-normal
hyperplane have zero ambient curl over every characteristic-zero field. -/
theorem cube_quadratic_base (n : Fin 8 → K) (hn : ∀ v, n v ≠ 0)
    (p : Fin 8 → MvPolynomial (Fin 8) K) (hp : Supported cubeFaces 2 p)
    (hc : ClosedOn n p) : ∀ i j, octExterior p i j = 0 :=
  base_at cubeFaces cube_uniform_base n hn p hp hc

/-- The same ambient quadratic exactness holds for the specified six-triangle
support, with every normal component assumed nonzero. -/
theorem oct_quadratic_base (n : Fin 6 → K) (hn : ∀ v, n v ≠ 0)
    (p : Fin 6 → MvPolynomial (Fin 6) K) (hp : Supported octFaces 2 p)
    (hc : ClosedOn n p) : ∀ i j, octExterior p i j = 0 :=
  base_at octFaces oct_uniform_base n hn p hp hc

omit [CharZero K] [DecidableEq V] in
private theorem trivial_closed (faces : Fin 6 → Set V) (n : V → K)
    (p : V → MvPolynomial V K) (hp : Trivial faces p) : ClosedOn n p := by
  obtain ⟨M, _, hm⟩ := hp
  refine ⟨0, 0, ?_⟩
  intro i j
  rw [octExterior, ← hm j, ← hm i, pderiv_comm i j]
  simp

/-- Unconditional cube universal symbol lemma over a characteristic-zero field `K`:
at every nonzero normal,
all supported homogeneous forms of degree at least two are hyperplane closed
exactly when they are ambient face gradients. The Euler primitive realizes each
closed form on the same faces. In degree one the quotient has dimension three,
and its kernel is identified with actual face gradients. -/
theorem cube_universal_symbol (n : Fin 8 → K) (hn : ∀ v, n v ≠ 0) :
    (∀ d, 2 ≤ d → ∀ p : Fin 8 → MvPolynomial (Fin 8) K,
      Supported cubeFaces d p → (ClosedOn n p ↔ Trivial cubeFaces p)) ∧
    (∀ d, 2 ≤ d → ∀ p : Fin 8 → MvPolynomial (Fin 8) K,
      Supported cubeFaces d p → ClosedOn n p →
        FacePotential cubeFaces (octEulerPrimitive d p) ∧
          ∀ i, pderiv i (octEulerPrimitive d p) = p i) ∧
    (Module.finrank K (space (K := K) cubeFaces 1 n ⧸
      LinearMap.ker (firstMapAt cubeFaces cubeRep n hn)) = 3 ∧
      ∀ p : space (K := K) cubeFaces 1 n,
        p ∈ LinearMap.ker (firstMapAt cubeFaces cubeRep n hn) ↔ Trivial cubeFaces p.val) := by
  have he := (cube_symbol_reduction n hn).2.2.2 (cube_quadratic_base n hn)
  refine ⟨?_, he, (cube_symbol_reduction n hn).2.2.1⟩
  intro d hd p hp
  exact ⟨fun hc ↦ ⟨octEulerPrimitive d p, he d hd p hp hc⟩,
    trivial_closed cubeFaces n p⟩

/-- Unconditional six-triangle universal symbol lemma: every supported closed
homogeneous form in degree at least two is an ambient face gradient, explicitly
given by Euler homotopy; the degree-one quotient by those gradients has dimension
two. The field has characteristic zero and all normal components are nonzero. -/
theorem oct_universal_symbol (n : Fin 6 → K) (hn : ∀ v, n v ≠ 0) :
    (∀ d, 2 ≤ d → ∀ p : Fin 6 → MvPolynomial (Fin 6) K,
      Supported octFaces d p → (ClosedOn n p ↔ Trivial octFaces p)) ∧
    (∀ d, 2 ≤ d → ∀ p : Fin 6 → MvPolynomial (Fin 6) K,
      Supported octFaces d p → ClosedOn n p →
        FacePotential octFaces (octEulerPrimitive d p) ∧
          ∀ i, pderiv i (octEulerPrimitive d p) = p i) ∧
    (Module.finrank K (space (K := K) octFaces 1 n ⧸
      LinearMap.ker (firstMapAt octFaces octRep n hn)) = 2 ∧
      ∀ p : space (K := K) octFaces 1 n,
        p ∈ LinearMap.ker (firstMapAt octFaces octRep n hn) ↔ Trivial octFaces p.val) := by
  have he := (oct_symbol_reduction n hn).2.2.2 (oct_quadratic_base n hn)
  refine ⟨?_, he, (oct_symbol_reduction n hn).2.2.1⟩
  intro d hd p hp
  exact ⟨fun hc ↦ ⟨octEulerPrimitive d p, he d hd p hp hc⟩,
    trivial_closed octFaces n p⟩

end SymbolBaseBridge
end UniversalSymbol
end IntegrableSystems.Variational.VBKP
