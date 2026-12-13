module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic

/-!
# Off-shell stencil exactness on the four-cube

A face density is an arbitrary function of a field on the sixteen vertices, subject
only to `Function.DependsOn` for its eight face vertices. Two-face densities depend
only on the four vertices in the intersection of adjacent three-faces.

Anchored coordinate projections give a finite telescoping homotopy. No equation of
motion or regularity hypothesis enters the construction. The result is algebraic
exactness for functions; analytic regularity of the primitive is a separate matter.
The source is N5, §2.4(d), of the V-BKP audit dossier dated 2026-12-10.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP

open Function Finset

section Projections

variable {V I K : Type*} [AddCommGroup K]

/-- Keep the coordinates in a stencil and freeze the others at the base field. -/
noncomputable def freeze (b : V → K) (s : Set V) (x : V → K) : V → K :=
  by
    classical
    exact fun v ↦ if v ∈ s then x v else b v

omit [AddCommGroup K] in
@[simp] theorem freeze_base (b : V → K) (s : Set V) : freeze b s b = b := by
  classical
  ext v
  simp [freeze]

/-- Pullback along the anchored coordinate projection. -/
noncomputable def stencilProject (b : V → K) (s : Set V) :
    ((V → K) → K) →+ ((V → K) → K) where
  toFun F := fun x ↦ F (freeze b s x)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem stencilProject_apply (b : V → K) (s : Set V)
    (F : (V → K) → K) (x : V → K) : stencilProject b s F x = F (freeze b s x) := rfl

/-- Freezing outside a stencil fixes every function supported on that stencil. -/
theorem stencilProject_eq_self (b : V → K) {s : Set V} {F : (V → K) → K}
    (hF : DependsOn F s) : stencilProject b s F = F := by
  classical
  ext x
  exact hF fun v hv ↦ by simp [freeze, hv]

/-- Projecting a local function makes it local on the intersection of stencils. -/
theorem dependsOn_stencilProject (b : V → K) (s : Set V) {t : Set V}
    {F : (V → K) → K} (hF : DependsOn F t) :
    DependsOn (stencilProject b s F) (s ∩ t) := by
  classical
  intro x y hxy
  apply hF
  intro v hv
  by_cases hs : v ∈ s
  · simpa [freeze, hs] using hxy v ⟨hs, hv⟩
  · simp [freeze, hs]

private lemma dependsOn_sub_aux {s : Set V} {F G : (V → K) → K}
    (hF : DependsOn F s) (hG : DependsOn G s) : DependsOn (F - G) s :=
  fun _ _ h ↦ congrArg₂ (· - ·) (hF h) (hG h)

/-- Explicit elimination homotopy: project the remaining summands onto the first
stencil, record the pair terms, and recurse on the projection remainders. -/
noncomputable def pairHomotopy [DecidableEq I] (b : V → K) (S : I → Set V) :
    List I → (I → (V → K) → K) → I → I → (V → K) → K
  | [], _ => 0
  | a :: l, N =>
    let B : I → (V → K) → K := fun j ↦ stencilProject b (S a) (N j)
    let A := pairHomotopy b S l (fun j ↦ N j - B j)
    fun i j ↦ if i = a then (if j = a then 0 else -B j)
      else if j = a then B i else A i j

private def splicePairs [DecidableEq I] (a : I) (B : I → (V → K) → K)
    (A : I → I → (V → K) → K) (i j : I) : (V → K) → K :=
  if i = a then (if j = a then 0 else -B j) else if j = a then B i else A i j

private lemma splicePairs_local_aux [DecidableEq I] (S : I → Set V) {a : I} {s : Finset I}
    (ha : a ∉ s) (B : I → (V → K) → K) (A : I → I → (V → K) → K)
    (hB : ∀ j ∈ s, DependsOn (B j) (S a ∩ S j))
    (hAl : ∀ i ∈ s, ∀ j ∈ s, DependsOn (A i j) (S i ∩ S j)) :
    ∀ i ∈ insert a s, ∀ j ∈ insert a s,
      DependsOn (splicePairs a B A i j) (S i ∩ S j) := by
  intro i hi j hj
  rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
  · subst i; subst j; simp [splicePairs, DependsOn]
  · subst i
    simpa [splicePairs, ne_of_mem_of_not_mem hj ha, DependsOn] using
      (show DependsOn (-B j) (S a ∩ S j) from fun _ _ h ↦ congrArg Neg.neg (hB j hj h))
  · subst j
    simpa [splicePairs, ne_of_mem_of_not_mem hi ha, Set.inter_comm] using hB i hi
  · simpa [splicePairs, ne_of_mem_of_not_mem hi ha, ne_of_mem_of_not_mem hj ha] using hAl i hi j hj

private lemma splicePairs_base_aux [DecidableEq I] (b : V → K) {a : I} {s : Finset I}
    (ha : a ∉ s) (B : I → (V → K) → K) (A : I → I → (V → K) → K)
    (hBb : ∀ j ∈ s, B j b = 0) (hAb : ∀ i ∈ s, ∀ j ∈ s, A i j b = 0) :
    ∀ i ∈ insert a s, ∀ j ∈ insert a s, splicePairs a B A i j b = 0 := by
  intro i hi j hj
  rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
  · subst i; subst j; simp [splicePairs]
  · subst i
    simp [splicePairs, ne_of_mem_of_not_mem hj ha, hBb j hj]
  · subst j
    simp [splicePairs, ne_of_mem_of_not_mem hi ha, hBb i hi]
  · simpa [splicePairs, ne_of_mem_of_not_mem hi ha, ne_of_mem_of_not_mem hj ha] using hAb i hi j hj

private lemma splicePairs_skew_aux [DecidableEq I] {a : I} {s : Finset I}
    (ha : a ∉ s) (B : I → (V → K) → K) (A : I → I → (V → K) → K)
    (hAs : ∀ i ∈ s, ∀ j ∈ s, A i j = -A j i) :
    ∀ i ∈ insert a s, ∀ j ∈ insert a s, splicePairs a B A i j = -splicePairs a B A j i := by
  intro i hi j hj
  rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
  · subst i; subst j; simp [splicePairs]
  · subst i
    simp [splicePairs, ne_of_mem_of_not_mem hj ha]
  · subst j
    simp [splicePairs, ne_of_mem_of_not_mem hi ha]
  · simpa [splicePairs, ne_of_mem_of_not_mem hi ha, ne_of_mem_of_not_mem hj ha] using hAs i hi j hj

private lemma splicePairs_diag_aux [DecidableEq I] {a : I} {s : Finset I}
    (ha : a ∉ s) (B : I → (V → K) → K) (A : I → I → (V → K) → K)
    (hAd : ∀ i ∈ s, A i i = 0) : ∀ i ∈ insert a s, splicePairs a B A i i = 0 := by
  intro i hi
  rcases mem_insert.mp hi with hi | hi
  · subst i; simp [splicePairs]
  · simpa [splicePairs, ne_of_mem_of_not_mem hi ha] using hAd i hi

private lemma splicePairs_sum_aux [DecidableEq I] {a : I} {s : Finset I}
    (ha : a ∉ s) (B N : I → (V → K) → K) (A : I → I → (V → K) → K)
    (hBsum : ∑ j ∈ s, B j = -N a) (hAr : ∀ i ∈ s, ∑ j ∈ s, A i j = N i - B i) :
    ∀ i ∈ insert a s, ∑ j ∈ insert a s, splicePairs a B A i j = N i := by
  intro i hi
  rcases mem_insert.mp hi with hi | hi
  · subst i
    rw [sum_insert ha]
    simp only [splicePairs, ite_true]
    rw [show (∑ j ∈ s, if j = a then 0 else -B j) = -∑ j ∈ s, B j by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      simp [ne_of_mem_of_not_mem hj ha], hBsum]
    simp
  · rw [sum_insert ha]
    have he : ∑ j ∈ s, splicePairs a B A i j = ∑ j ∈ s, A i j := by
      apply sum_congr rfl
      intro j hj
      simp [splicePairs, ne_of_mem_of_not_mem hi ha, ne_of_mem_of_not_mem hj ha]
    rw [he, hAr i hi]
    simp [splicePairs, ne_of_mem_of_not_mem hi ha]

/-- A finite relation between stencil-local functions splits into pairwise
intersection terms. The induction constructs a primitive by freezing one stencil
and subtracting its projection from every remaining summand. -/
private theorem split_relation_aux [DecidableEq I] (b : V → K) (S : I → Set V)
    (l : List I) (hl : l.Nodup) (N : I → (V → K) → K)
    (hlocal : ∀ i ∈ l.toFinset, DependsOn (N i) (S i)) (hbase : ∀ i ∈ l.toFinset, N i b = 0)
    (hsum : ∑ i ∈ l.toFinset, N i = 0) :
    ∃ A : I → I → (V → K) → K,
      (∀ i ∈ l.toFinset, ∀ j ∈ l.toFinset, DependsOn (A i j) (S i ∩ S j)) ∧
      (∀ i ∈ l.toFinset, ∀ j ∈ l.toFinset, A i j b = 0) ∧
      (∀ i ∈ l.toFinset, ∀ j ∈ l.toFinset, A i j = -A j i) ∧
      (∀ i ∈ l.toFinset, A i i = 0) ∧ (∀ i ∈ l.toFinset, ∑ j ∈ l.toFinset, A i j = N i) ∧
      A = pairHomotopy b S l N := by
  classical
  induction l generalizing N with
  | nil => exact ⟨0, by simp [pairHomotopy]⟩
  | cons a l ih =>
    have ha : a ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
    have htail := (List.nodup_cons.mp hl).2
    simp only [List.toFinset_cons] at hlocal hbase hsum ⊢
    let P := stencilProject b (S a)
    let B : I → (V → K) → K := fun j ↦ P (N j)
    have hB (j) (hj : j ∈ l.toFinset) : DependsOn (B j) (S a ∩ S j) :=
      dependsOn_stencilProject b _ (hlocal j (mem_insert_of_mem hj))
    have hBb (j) (hj : j ∈ l.toFinset) : B j b = 0 := by
      simpa [B, P] using hbase j (mem_insert_of_mem hj)
    have hNa : P (N a) = N a := stencilProject_eq_self b (hlocal a (mem_insert_self ..))
    have hsum' : ∑ j ∈ l.toFinset, (N j - B j) = 0 := by
      have ht : ∑ j ∈ l.toFinset, N j = -N a := by
        rw [sum_insert ha] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      rw [sum_sub_distrib, show ∑ j ∈ l.toFinset, B j = P (∑ j ∈ l.toFinset, N j) by
        simp [B, map_sum], ht, map_neg, hNa, sub_self]
    obtain ⟨A, hAl, hAb, hAs, hAd, hAr, hAe⟩ := ih htail (fun j ↦ N j - B j)
      (fun j hj ↦ dependsOn_sub_aux (hlocal j (mem_insert_of_mem hj))
        ((hB j hj).mono Set.inter_subset_right))
      (fun j hj ↦ by simp [hbase j (mem_insert_of_mem hj), hBb j hj]) hsum'
    have hBsum : ∑ j ∈ l.toFinset, B j = -N a := by
      have ht : ∑ j ∈ l.toFinset, N j = -N a := by
        rw [sum_insert ha] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      simp [B, ← map_sum, ht, hNa]
    refine ⟨splicePairs a B A, splicePairs_local_aux S ha B A hB hAl,
      splicePairs_base_aux b ha B A hBb hAb, splicePairs_skew_aux ha B A hAs,
      splicePairs_diag_aux ha B A hAd, splicePairs_sum_aux ha B N A hBsum hAr, ?_⟩
    simp only [pairHomotopy]
    dsimp [splicePairs, B, P]
    rw [hAe]
    rfl

end Projections

/-- Vertices of the four-cube. -/
abbrev CubeVertex := Fin 4 → Bool

/-- A three-face fixes one coordinate and its Boolean side. -/
abbrev ThreeFace := Fin 4 × Bool

/-- The eight vertices of a three-face. -/
def threeFaceVertices (f : ThreeFace) : Set CubeVertex := {v | v f.1 = f.2}

/-- A two-face fixes two distinct coordinates, listed in increasing order. -/
abbrev TwoFace := {p : ThreeFace × ThreeFace // p.1.1 < p.2.1}

/-- The four vertices of a two-face. -/
def twoFaceVertices (q : TwoFace) : Set CubeVertex :=
  threeFaceVertices q.1.1 ∩ threeFaceVertices q.1.2

section Cube

variable {K : Type*} [Field K]

/-- The boundary orientation of a three-face in the oriented four-cube. -/
def faceSign (f : ThreeFace) : K := (-1) ^ f.1.val * if f.2 then 1 else -1

@[simp] theorem faceSign_sq (f : ThreeFace) : faceSign (K := K) f * faceSign f = 1 := by
  obtain ⟨i, t⟩ := f
  fin_cases i <;> cases t <;> norm_num [faceSign]

/-- Face-local three-cochains. -/
def IsThreeCochain (M : ThreeFace → (CubeVertex → K) → K) : Prop :=
  ∀ f, DependsOn (M f) (threeFaceVertices f)

/-- Two-cochains with exactly the prescribed four-vertex locality. -/
def IsTwoCochain (m : TwoFace → (CubeVertex → K) → K) : Prop :=
  ∀ q, DependsOn (m q) (twoFaceVertices q)

/-- Extend two-face values antisymmetrically to pairs of adjacent three-faces. -/
def pairExtension (m : TwoFace → (CubeVertex → K) → K)
    (f g : ThreeFace) : (CubeVertex → K) → K :=
  if h : f.1 < g.1 then m ⟨(f, g), h⟩
  else if h : g.1 < f.1 then -m ⟨(g, f), h⟩ else 0

/-- Horizontal differential. The two-face orientation is chosen so its incidence
in the three-face with smaller fixed axis equals that three-face's `faceSign`. -/
def d_h (m : TwoFace → (CubeVertex → K) → K) (f : ThreeFace) :
    (CubeVertex → K) → K := faceSign (K := K) f • ∑ g, pairExtension m f g

/-- The alternating eight-face sum on the four-cell. -/
def d_top (M : ThreeFace → (CubeVertex → K) → K) : (CubeVertex → K) → K :=
  ∑ f, faceSign (K := K) f • M f

/-- Canonical order of the eight oriented three-faces. -/
def threeFaceOrder : List ThreeFace :=
  [(0, false), (0, true), (1, false), (1, true),
   (2, false), (2, true), (3, false), (3, true)]

private lemma threeFaceOrder_nodup_aux : threeFaceOrder.Nodup := by decide

private lemma threeFaceOrder_toFinset_aux : threeFaceOrder.toFinset = univ := by decide

/-- The explicit two-face primitive of a three-cochain, normalized at `b`. -/
noncomputable def stencilPrimitive (b : CubeVertex → K)
    (M : ThreeFace → (CubeVertex → K) → K) (q : TwoFace) : (CubeVertex → K) → K :=
  pairHomotopy b threeFaceVertices threeFaceOrder
    (fun f ↦ faceSign (K := K) f • (M f - fun _ ↦ M f b)) q.1.1 q.1.2

private lemma pairExtension_local_aux (m : TwoFace → (CubeVertex → K) → K)
    (hm : IsTwoCochain m) (f g : ThreeFace) :
    DependsOn (pairExtension m f g) (threeFaceVertices f ∩ threeFaceVertices g) := by
  unfold pairExtension
  split_ifs with h h'
  · exact hm ⟨(f, g), h⟩
  · intro x y hxy
    exact congrArg Neg.neg (hm ⟨(g, f), h'⟩ fun v hv ↦ hxy v ⟨hv.2, hv.1⟩)
  · simp [DependsOn]

/-- The horizontal differential preserves face locality. -/
theorem d_h_local (m : TwoFace → (CubeVertex → K) → K) (hm : IsTwoCochain m) :
    IsThreeCochain (d_h m) := by
  intro f x y hxy
  simp only [d_h, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro g _
  exact ((pairExtension_local_aux m hm f g).mono Set.inter_subset_left) hxy

private lemma pairExtension_skew_aux (m : TwoFace → (CubeVertex → K) → K)
    (f g : ThreeFace) : pairExtension m f g = -pairExtension m g f := by
  rcases lt_trichotomy f.1 g.1 with h | h | h
  · simp [pairExtension, h, not_lt_of_gt h]
  · simp [pairExtension, h]
  · simp [pairExtension, h, not_lt_of_gt h]

/-- The horizontal differential squares to zero in degrees two to four. -/
theorem d_top_d_h (m : TwoFace → (CubeVertex → K) → K) : d_top (d_h m) = 0 := by
  simp only [d_top, d_h, smul_smul, faceSign_sq, one_smul]
  rw [← Fintype.sum_prod_type (fun p : ThreeFace × ThreeFace ↦ pairExtension m p.1 p.2)]
  refine sum_involution (fun p _ ↦ p.swap) ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  · intro p _
    exact add_eq_zero_iff_eq_neg.mpr (pairExtension_skew_aux m p.1 p.2)
  · intro p _ hp he
    have heq : p.2 = p.1 := congrArg Prod.fst he
    exact hp (by simp [heq, pairExtension])

private lemma pairExtension_recover_aux (A : ThreeFace → ThreeFace → (CubeVertex → K) → K)
    (hskew : ∀ f g, A f g = -A g f) (hsame : ∀ f g, f.1 = g.1 → A f g = 0)
    (f g : ThreeFace) :
    pairExtension (fun q ↦ A q.1.1 q.1.2) f g = A f g := by
  rcases lt_trichotomy f.1 g.1 with h | h | h
  · simp [pairExtension, h]
  · simp [pairExtension, h, hsame f g h]
  · simpa [pairExtension, h, not_lt_of_gt h] using (hskew f g).symm

private lemma same_axis_zero_aux (b : CubeVertex → K)
    (A : ThreeFace → ThreeFace → (CubeVertex → K) → K)
    (hlocal : ∀ f g, DependsOn (A f g) (threeFaceVertices f ∩ threeFaceVertices g))
    (hbase : ∀ f g, A f g b = 0) (hdiag : ∀ f, A f f = 0)
    (f g : ThreeFace) (h : f.1 = g.1) : A f g = 0 := by
  by_cases ht : f.2 = g.2
  · have hfg : f = g := Prod.ext h ht
    simpa [hfg] using hdiag g
  · have he : threeFaceVertices f ∩ threeFaceVertices g = ∅ := by
      ext v
      simp only [Set.mem_inter_iff, threeFaceVertices, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hvf hvg
      exact ht (hvf.symm.trans ((congrArg v h).trans hvg))
    ext x
    exact (he ▸ hlocal f g).empty x b |>.trans (hbase f g)

/-- Off-shell exactness: a constant alternating sum has a two-face primitive,
up to the facewise constants obtained by evaluation at any chosen base field. -/
theorem stencilPrimitive_exact (b : CubeVertex → K)
    (M : ThreeFace → (CubeVertex → K) → K) (hM : IsThreeCochain M)
    (c : K) (hc : ∀ x, d_top M x = c) :
    IsTwoCochain (stencilPrimitive b M) ∧
      ∀ f x, M f x = d_h (stencilPrimitive b M) f x + M f b := by
  let N : ThreeFace → (CubeVertex → K) → K :=
    fun f ↦ faceSign (K := K) f • (M f - fun _ ↦ M f b)
  have hlocal (f) : DependsOn (N f) (threeFaceVertices f) := by
    intro x y hxy
    simp only [N, Pi.smul_apply, Pi.sub_apply]
    rw [hM f hxy]
  have hbase (f) : N f b = 0 := by simp [N]
  have hsum : ∑ f, N f = 0 := by
    ext x
    have hx := hc x
    have hb := hc b
    simp only [d_top, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx hb
    simp only [N, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Pi.zero_apply]
    rw [sum_sub_distrib, hx, hb, sub_self]
  obtain ⟨A, hAl, hAb, hAs, hAd, hAr, hAe⟩ := split_relation_aux b threeFaceVertices
    threeFaceOrder threeFaceOrder_nodup_aux N
    (fun f _ ↦ hlocal f) (fun f _ ↦ hbase f) (by
      simpa only [threeFaceOrder_toFinset_aux] using hsum)
  simp only [threeFaceOrder_toFinset_aux, mem_univ, forall_const] at hAl hAb hAs hAd hAr
  have hsame := same_axis_zero_aux b A hAl hAb hAd
  have hm : stencilPrimitive b M = fun q ↦ A q.1.1 q.1.2 := by
    rw [hAe]
    rfl
  rw [hm]
  refine ⟨fun q ↦ hAl _ _, ?_⟩
  intro f x
  have he : d_h (fun q ↦ A q.1.1 q.1.2) f = M f - fun _ ↦ M f b := by
    simp only [d_h, pairExtension_recover_aux A hAs hsame, hAr, N, smul_smul,
      faceSign_sq, one_smul]
  have hh := congrFun he x
  dsimp at hh
  exact (sub_eq_iff_eq_add).mp hh.symm

/-- Existence form of off-shell degree-three stencil exactness. -/
theorem stencil_exactness (b : CubeVertex → K)
    (M : ThreeFace → (CubeVertex → K) → K) (hM : IsThreeCochain M)
    (c : K) (hc : ∀ x, d_top M x = c) :
    ∃ m : TwoFace → (CubeVertex → K) → K,
      IsTwoCochain m ∧ ∀ f x, M f x = d_h m f x + M f b :=
  ⟨stencilPrimitive b M, stencilPrimitive_exact b M hM c hc⟩

/-- Closedness modulo constants is equivalent to exactness modulo face constants. -/
theorem stencil_closed_iff_exact (b : CubeVertex → K)
    (M : ThreeFace → (CubeVertex → K) → K) (hM : IsThreeCochain M) :
    (∃ c : K, ∀ x, d_top M x = c) ↔
      ∃ (m : TwoFace → (CubeVertex → K) → K) (cf : ThreeFace → K),
        IsTwoCochain m ∧ ∀ f x, M f x = d_h m f x + cf f := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨m, hm, he⟩ := stencil_exactness b M hM c hc
    exact ⟨m, fun f ↦ M f b, hm, he⟩
  · rintro ⟨m, cf, _, he⟩
    refine ⟨∑ f, faceSign f * cf f, fun x ↦ ?_⟩
    have hz := congrFun (d_top_d_h m) x
    simp only [d_top, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz ⊢
    simp_rw [he, mul_add]
    rw [sum_add_distrib, hz, zero_add]

end Cube

end IntegrableSystems.Variational.VBKP
