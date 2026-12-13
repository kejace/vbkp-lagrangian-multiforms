module

public import IntegrableSystems.Variational.VBKP.ConjH.MaskCharts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Sym.Card
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ambient homogeneous boundary blocks

The domain consists of eight unrestricted homogeneous face polynomials. The
ambient boundary block is the kernel of their signed sum after renaming into
one polynomial ring on the sixteen global vertices. This definition retains
the ambient variables: no tangent restriction or formal chart is involved.

The rank computation uses the ordinary monomial basis. A global monomial
occurs in the image exactly when it is supported in at least one face. Thus
each distinct supported monomial contributes one independent equation, even
when it is contained in several faces. Finite symmetric powers enumerate
monomials without introducing an arbitrary ordering of equal factors.

The dimension identity below applies in every degree, including degree zero.
The explicit positive-degree dimensions are obtained from the same finite
monomial count; they are dimensions of the kernel of the semantic map.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.AmbientBlocks

open MvPolynomial Module

noncomputable section

variable {K : Type*} [Field K]

/-- Homogeneous polynomials in the ordinary centered coordinates. -/
abbrev Homogeneous (r d : ℕ) := homogeneousSubmodule (Fin r) K d

/-- Eight independent homogeneous face inputs, before imposing any equation. -/
abbrev FaceInputs (d : ℕ) := Fin 8 → Homogeneous (K := K) 8 d

/-- Signed ambient summation, using increasing decimal-mask face coordinates. -/
def signedSum (d : ℕ) : FaceInputs (K := K) d →ₗ[K] MvPolynomial (Fin 16) K where
  toFun p := ∑ f, MaskCharts.faceSign (K := K) f • rename (MaskCharts.faceMask f) (p f).val
  map_add' p q := by simp [Finset.sum_add_distrib, smul_add]
  map_smul' c p := by
    simp [Pi.smul_apply, Finset.smul_sum, smul_smul, mul_comm]

/-- The actual ambient degree-`d` kernel from design §2. -/
def ambientKernel (d : ℕ) : Submodule K (FaceInputs (K := K) d) :=
  LinearMap.ker (signedSum d)

/-- Membership is precisely the signed polynomial identity in sixteen variables. -/
theorem mem_ambientKernel_iff (d : ℕ) (p : FaceInputs (K := K) d) :
    p ∈ ambientKernel d ↔
      ∑ f, MaskCharts.faceSign (K := K) f • rename (MaskCharts.faceMask f) (p f).val = 0 :=
  Iff.rfl

/-- A multiset of `d` variables is equivalent to a total-degree-`d` exponent. -/
def exponentEquiv (r d : ℕ) : Sym (Fin r) d ≃ {e : Fin r →₀ ℕ // e.degree = d} :=
  { toFun := fun s ↦ ⟨s.val.toFinsupp, by
      change s.val.toFinsupp.sum (fun _ ↦ id) = d
      rw [Multiset.toFinsupp_sum_eq, s.property]⟩
    invFun := fun e ↦ ⟨Finsupp.toMultiset e.val, by
      rw [Finsupp.card_toMultiset]
      exact e.property⟩
    left_inv := fun s ↦ Subtype.ext (Multiset.toFinsupp_toMultiset s.val)
    right_inv := fun e ↦ Subtype.ext (Finsupp.toMultiset_toFinsupp e.val) }

/-- The ordinary monomial attached to an unordered list of variables. -/
def symMonomial {r d : ℕ} (s : Sym (Fin r) d) : MvPolynomial (Fin r) K :=
  monomial (exponentEquiv r d s).val 1

/-- These are genuinely homogeneous monomials. -/
theorem symMonomial_homogeneous {r d : ℕ} (s : Sym (Fin r) d) :
    (symMonomial (K := K) s).IsHomogeneous d :=
  isHomogeneous_monomial 1 (exponentEquiv r d s).property

/-- The homogeneous subspace has the usual monomial basis, indexed by multisets. -/
def homogeneousBasis (r d : ℕ) : Basis (Sym (Fin r) d) K (Homogeneous (K := K) r d) :=
  ((basisRestrictSupport K {e : Fin r →₀ ℕ | e.degree = d}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin r) K d).symm)).reindex
      (exponentEquiv r d).symm

instance homogeneousFinite (r d : ℕ) : Module.Finite K (Homogeneous (K := K) r d) :=
  Module.Finite.of_basis (homogeneousBasis r d)

/-- The dimension of one unrestricted homogeneous face. -/
theorem finrank_homogeneous (r d : ℕ) :
    finrank K (Homogeneous (K := K) r d) = (r + d - 1).choose d := by
  rw [Module.finrank_eq_card_basis (homogeneousBasis r d), Sym.card_sym_eq_choose]
  simp

/-- The entire ambient domain has eight copies of the face dimension. -/
theorem finrank_faceInputs (d : ℕ) :
    finrank K (FaceInputs (K := K) d) = 8 * (d + 7).choose d := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_homogeneous, Nat.add_comm]

/-- Rename a multiset's exponent by renaming each of its entries. -/
theorem exponent_map {r t d : ℕ} (g : Fin r → Fin t) (s : Sym (Fin r) d) :
    (exponentEquiv t d (s.map g)).val = (exponentEquiv r d s).val.mapDomain g := by
  apply Multiset.toFinsupp.symm.injective
  change Finsupp.toMultiset ((exponentEquiv t d (s.map g)).val) =
    Finsupp.toMultiset ((exponentEquiv r d s).val.mapDomain g)
  rw [← Finsupp.toMultiset_map]
  change Finsupp.toMultiset (Multiset.toFinsupp (s.map g).val) =
    Multiset.map g (Finsupp.toMultiset (Multiset.toFinsupp s.val))
  rw [Multiset.toFinsupp_toMultiset, Multiset.toFinsupp_toMultiset]
  rfl

/-- The semantic polynomial renaming agrees with the multiset enumeration. -/
theorem rename_symMonomial {r t d : ℕ} (g : Fin r → Fin t) (s : Sym (Fin r) d) :
    rename g (symMonomial (K := K) s) = symMonomial (s.map g) := by
  simp only [symMonomial, rename_monomial, exponent_map]

/-- Distinct multisets give independent global monomials. -/
theorem symMonomial_linearIndependent (r d : ℕ) :
    LinearIndependent K (symMonomial (K := K) (r := r) (d := d)) :=
  (basisMonomials (Fin r) K).linearIndependent.comp
    (fun s ↦ (exponentEquiv r d s).val)
    (Subtype.val_injective.comp (exponentEquiv r d).injective)

end

/-- All degree-`d` global monomials occurring in at least one ambient face. -/
def supportedMonomials (d : ℕ) : Finset (Sym (Fin 16) d) :=
  Finset.univ.biUnion fun f : Fin 8 ↦ Finset.univ.image (Sym.map (MaskCharts.faceMask f))

/-- Enumeration membership means being the renaming of a local face monomial. -/
theorem mem_supportedMonomials_iff {d : ℕ} (s : Sym (Fin 16) d) :
    s ∈ supportedMonomials d ↔ ∃ f : Fin 8, ∃ t : Sym (Fin 8) d,
      t.map (MaskCharts.faceMask f) = s := by
  simp [supportedMonomials]

noncomputable section

variable {K : Type*} [Field K]

/-- The coordinate subspace spanned by exactly the supported global monomials. -/
def supportedSpan (d : ℕ) : Submodule K (MvPolynomial (Fin 16) K) :=
  Submodule.span K (Set.range fun s : {s // s ∈ supportedMonomials d} ↦
    symMonomial (K := K) s.val)

/-- Every renamed homogeneous face polynomial lies in that coordinate subspace. -/
theorem rename_mem_supportedSpan (d : ℕ) (f : Fin 8) (p : Homogeneous (K := K) 8 d) :
    rename (MaskCharts.faceMask f) p.val ∈ supportedSpan d := by
  classical
  rw [← p.val.support_sum_monomial_coeff, map_sum]
  apply Submodule.sum_mem
  intro e he
  have hd : e.degree = d := by
    by_contra h
    exact (mem_support_iff.mp he) (p.property.coeff_eq_zero h)
  let t := (exponentEquiv 8 d).symm ⟨e, hd⟩
  have ht : (exponentEquiv 8 d t).val = e :=
    congrArg Subtype.val ((exponentEquiv 8 d).apply_symm_apply ⟨e, hd⟩)
  have hm : symMonomial (K := K) (t.map (MaskCharts.faceMask f)) ∈ supportedSpan d := by
    apply Submodule.subset_span
    exact ⟨⟨_, (mem_supportedMonomials_iff _).mpr ⟨f, t, rfl⟩⟩, rfl⟩
  have hscalar := (supportedSpan (K := K) d).smul_mem (p.val.coeff e) hm
  rw [← rename_symMonomial] at hscalar
  simpa only [symMonomial, ht, ← map_smul,
    smul_monomial, smul_eq_mul, mul_one] using hscalar

/-- Every supported monomial is realized by a single signed face input. -/
theorem symMonomial_mem_range (d : ℕ) (s : Sym (Fin 16) d)
    (hs : s ∈ supportedMonomials d) :
    symMonomial (K := K) s ∈ LinearMap.range (signedSum d) := by
  classical
  obtain ⟨f, t, rfl⟩ := (mem_supportedMonomials_iff s).mp hs
  let p : Homogeneous (K := K) 8 d :=
    ⟨symMonomial t, symMonomial_homogeneous t⟩
  let q : FaceInputs (K := K) d := fun x ↦
    if x = f then MaskCharts.faceSign (K := K) f • p else 0
  refine ⟨q, ?_⟩
  change (∑ x, MaskCharts.faceSign (K := K) x •
    rename (MaskCharts.faceMask x) (q x).val) = _
  rw [Finset.sum_eq_single f]
  · have hq : (q f).val = MaskCharts.faceSign (K := K) f • symMonomial t := by
      simp only [q, ite_true, Submodule.coe_smul, p]
    rw [hq, map_smul, smul_smul, MaskCharts.faceSign_sq, one_smul]
    exact rename_symMonomial _ t
  · intro b _ hb
    have hq : q b = 0 := ite_eq_right hb
    rw [hq, Submodule.coe_zero, map_zero, smul_zero]
  · simp

/-- The range is exactly the monomial coordinate subspace, over the original field. -/
theorem range_signedSum (d : ℕ) :
    LinearMap.range (signedSum (K := K) d) = supportedSpan d := by
  classical
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change (∑ f, MaskCharts.faceSign (K := K) f •
      rename (MaskCharts.faceMask f) (p f).val) ∈ supportedSpan d
    exact Submodule.sum_mem _ fun f _ ↦
      Submodule.smul_mem _ _ (rename_mem_supportedSpan d f (p f))
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact symMonomial_mem_range d s.val s.property

/-- The semantic range has one dimension for each distinct supported monomial. -/
theorem finrank_range_signedSum (d : ℕ) :
    finrank K (LinearMap.range (signedSum (K := K) d)) = (supportedMonomials d).card := by
  classical
  rw [range_signedSum, supportedSpan]
  simpa only [Function.comp_def, Fintype.card_coe] using finrank_span_eq_card
    ((symMonomial_linearIndependent (K := K) 16 d).comp
      (fun s : {s // s ∈ supportedMonomials d} ↦ s.val) Subtype.val_injective)

/-- Rank-nullity for the actual signed ambient map, with a finite combinatorial rank. -/
theorem finrank_ambientKernel_add (d : ℕ) :
    finrank K (ambientKernel (K := K) d) + (supportedMonomials d).card =
      8 * (d + 7).choose d := by
  have h := (signedSum (K := K) d).finrank_range_add_finrank_ker
  rw [finrank_range_signedSum, finrank_faceInputs] at h
  change finrank K (signedSum (K := K) d).ker + _ = _
  exact (Nat.add_comm _ _).trans h

/-- The ambient dimension as a subtraction of monomial counts. -/
theorem finrank_ambientKernel (d : ℕ) :
    finrank K (ambientKernel (K := K) d) =
      8 * (d + 7).choose d - (supportedMonomials d).card := by
  have h := finrank_ambientKernel_add (K := K) d
  omega

end

/-- The eight ambient vertices of a face, forgetting their local order. -/
def faceVertices (f : Fin 8) : Finset (Fin 16) :=
  Finset.univ.image (MaskCharts.faceMask f)

/-- Nonempty families of faces, used for inclusion and exclusion. -/
def faceFamilies : Finset (Finset (Fin 8)) :=
  Finset.univ.powerset.filter Finset.Nonempty

/-- Intersection of the vertex sets of a nonempty family of faces. -/
def vertexIntersection (t : faceFamilies) : Finset (Fin 16) :=
  t.val.inf' (Finset.mem_filter.mp t.property).2 faceVertices

/-- The size of a vertex intersection, bounded by sixteen. -/
def intersectionSize (t : faceFamilies) : Fin 17 :=
  ⟨(vertexIntersection t).card, by
    have h := Finset.card_le_univ (vertexIntersection t)
    simp only [Fintype.card_fin] at h
    omega⟩

/-- Inclusion-exclusion coefficient grouped by the size of the vertex intersection. -/
def intersectionWeight (k : Fin 17) : ℤ :=
  ∑ t : faceFamilies, if intersectionSize t = k then (-1 : ℤ) ^ (t.val.card + 1) else 0

/-- The cube's intersection coefficients. Empty intersections have weight one;
positive intersections have sizes one, two, four or eight. -/
theorem intersectionWeight_table : ∀ k : Fin 17,
    intersectionWeight k = ![1, -16, 32, 0, -24, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0] k := by
  decide +kernel

/-- Renamed local monomials are exactly multisets of vertices of that face. -/
theorem faceMonomials_eq_sym (d : ℕ) (f : Fin 8) :
    Finset.univ.image (Sym.map (MaskCharts.faceMask f)) = (faceVertices f).sym d := by
  let g : Fin 8 ↪ Fin 16 := ⟨MaskCharts.faceMask f, MaskCharts.faceMask_injective f⟩
  have h := Finset.sym_map g (Finset.univ : Finset (Fin 8)) (n := d)
  simpa only [Finset.map_eq_image, Finset.sym_univ, g, faceVertices,
    Function.Embedding.coeFn_mk] using h.symm

/-- Stars and bars for multisets drawn from a specified finite set of vertices. -/
theorem card_vertex_sym (s : Finset (Fin 16)) (d : ℕ) :
    (s.sym d).card = (s.card + d - 1).choose d := by
  let g : s ↪ Fin 16 := ⟨Subtype.val, Subtype.val_injective⟩
  have hg : (Finset.univ : Finset s).map g = s := by
    ext v
    simp [g]
  have h := congrArg Finset.card (Finset.sym_map g (Finset.univ : Finset s) (n := d))
  rw [hg, Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose] at h
  simpa only [Fintype.card_coe] using h

/-- Taking a symmetric power commutes with a nonempty intersection. -/
theorem sym_vertexIntersection (d : ℕ) (t : faceFamilies) :
    (vertexIntersection t).sym d =
      t.val.inf' (Finset.mem_filter.mp t.property).2 (fun f ↦ (faceVertices f).sym d) := by
  ext m
  simp only [vertexIntersection, Finset.mem_sym_iff, Finset.mem_inf']
  exact ⟨fun h f hf v hv ↦ h v hv f hf, fun h v hv f hf ↦ h f hf v hv⟩

/-- Group a weighted face-family sum by the size of its vertex intersection. -/
theorem sum_intersectionWeight (F : Fin 17 → ℤ) :
    ∑ k, intersectionWeight k * F k =
      ∑ t : faceFamilies, (-1 : ℤ) ^ (t.val.card + 1) * F (intersectionSize t) := by
  simp only [intersectionWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_mul, zero_mul]
  simp

/-- Inclusion-exclusion reduces every homogeneous count to the same seventeen
integer coefficients, independently of the degree. -/
theorem supportedMonomials_card_weighted (d : ℕ) :
    ((supportedMonomials d).card : ℤ) =
      ∑ k : Fin 17, intersectionWeight k * ((k.val + d - 1).choose d : ℤ) := by
  rw [sum_intersectionWeight]
  have h := Finset.inclusion_exclusion_card_biUnion (Finset.univ : Finset (Fin 8))
    (fun f ↦ (faceVertices f).sym d)
  have hu : (Finset.univ.biUnion fun f : Fin 8 ↦ (faceVertices f).sym d) =
      supportedMonomials d := by
    simp only [supportedMonomials, faceMonomials_eq_sym]
  rw [hu] at h
  change ((supportedMonomials d).card : ℤ) =
    ∑ t : faceFamilies, (-1 : ℤ) ^ (t.val.card + 1) *
      ((vertexIntersection t).card + d - 1).choose d
  convert h using 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← sym_vertexIntersection, card_vertex_sym]

/-- All positive-degree supported monomials, counted by inclusion and exclusion. -/
theorem supportedMonomials_card_formula (d : ℕ) (hd : 0 < d) :
    ((supportedMonomials d).card : ℤ) =
      8 * ((d + 7).choose d : ℤ) - 24 * ((d + 3).choose d : ℤ) +
        32 * (d + 1) - 16 := by
  rw [supportedMonomials_card_weighted]
  simp only [intersectionWeight_table]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, add_zero]
  have hzero : (d - 1).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have htwo : (2 + d - 1).choose d = d + 1 := by
    rw [show 2 + d - 1 = d + 1 by omega, Nat.choose_succ_self_right]
  have hone : (1 + d - 1).choose d = 1 := by
    rw [show 1 + d - 1 = d by omega, Nat.choose_self]
  rw [show 0 + d - 1 = d - 1 by omega, hzero, htwo, hone]
  have hfour : 4 + d - 1 = d + 3 := by omega
  have height : 8 + d - 1 = d + 7 := by omega
  rw [hfour, height]
  push_cast
  ring

noncomputable section

variable {K : Type*} [Field K]

/-- An all-degree integer identity for the actual ambient kernel dimension.
The characteristic of the coefficient field plays no role in this count. -/
theorem finrank_ambientKernel_balance (d : ℕ) (hd : 0 < d) :
    (finrank K (ambientKernel (K := K) d) : ℤ) + 32 * (d + 1) =
      24 * ((d + 3).choose 3 : ℤ) + 16 := by
  have h := finrank_ambientKernel_add (K := K) d
  have hz : (finrank K (ambientKernel (K := K) d) : ℤ) + (supportedMonomials d).card =
      8 * ((d + 7).choose d : ℤ) := by exact_mod_cast h
  rw [supportedMonomials_card_formula d hd,
    show (d + 3).choose d = (d + 3).choose 3 from Nat.choose_symm_add] at hz
  linarith

/-- The all-degree ambient dimension formula, with ordinary integer subtraction. -/
theorem finrank_ambientKernel_formula (d : ℕ) (hd : 0 < d) :
    (finrank K (ambientKernel (K := K) d) : ℤ) =
      24 * ((d + 3).choose 3 : ℤ) - 32 * (d + 1) + 16 := by
  have h := finrank_ambientKernel_balance (K := K) d hd
  linarith

/-- A natural-number version with the positive terms collected before subtraction. -/
theorem finrank_ambientKernel_nat (d : ℕ) (hd : 0 < d) :
    finrank K (ambientKernel (K := K) d) =
      24 * (d + 3).choose 3 + 16 - 32 * (d + 1) := by
  have h := finrank_ambientKernel_balance (K := K) d hd
  have hn : finrank K (ambientKernel (K := K) d) + 32 * (d + 1) =
      24 * (d + 3).choose 3 + 16 := by exact_mod_cast h
  omega

/-- Degree one of the signed ambient kernel. -/
theorem finrank_ambientKernel_one : finrank K (ambientKernel (K := K) 1) = 48 := by
  have h := finrank_ambientKernel_balance (K := K) 1 (by decide)
  norm_num [Nat.choose] at h
  omega

/-- Degree two of the signed ambient kernel. -/
theorem finrank_ambientKernel_two : finrank K (ambientKernel (K := K) 2) = 160 := by
  have h := finrank_ambientKernel_balance (K := K) 2 (by decide)
  norm_num [Nat.choose] at h
  omega

/-- Degree three of the signed ambient kernel, used by the restriction block R. -/
theorem finrank_ambientKernel_three : finrank K (ambientKernel (K := K) 3) = 368 := by
  have h := finrank_ambientKernel_balance (K := K) 3 (by decide)
  norm_num [Nat.choose] at h
  omega

/-- Degree four of the signed ambient kernel, used by the jet block J. -/
theorem finrank_ambientKernel_four : finrank K (ambientKernel (K := K) 4) = 696 := by
  have h := finrank_ambientKernel_balance (K := K) 4 (by decide)
  norm_num [Nat.choose] at h
  omega

/-- Degree five, included for comparison with the prolongation dimensions. -/
theorem finrank_ambientKernel_five : finrank K (ambientKernel (K := K) 5) = 1168 := by
  have h := finrank_ambientKernel_balance (K := K) 5 (by decide)
  norm_num [Nat.choose] at h
  omega

end

end IntegrableSystems.Variational.VBKP.ConjH.AmbientBlocks
