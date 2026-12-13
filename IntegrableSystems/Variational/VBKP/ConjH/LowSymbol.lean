module

public import IntegrableSystems.Variational.VBKP.ConjH.QuarticBase

/-!
# Surjectivity of the actual low-degree BKP symbols

The star variables have increasing decimal masks
`0,1,2,3,4,5,6,8,9,10,12`, and local coordinates exclude local mask seven.
This module works directly with `QuarticBase.symbol`, hence with the actual
first jets of the formal witness charts and the prescribed boundary signs.

Every star variable occurs among the seven free coordinates on a lower face.
Pairs of star variables occur together there except for the three unordered
pairs of complementary doubletons. For each exception an upper-face product
of a shared doubleton with a triple tangent row gives a nonzero scalar times
the missing product, plus products already covered by lower faces.

Span induction then proves that the degree-one and degree-two symbol images
are exactly their homogeneous submodules. In particular their ranks are
exactly eleven and sixty-six. No normal minor, modular rank transfer, or
assumption about a boundary or obstruction space enters these conclusions.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.LowSymbol

open MvPolynomial Module
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The actual first face jets agree with the committed integer tangent table. -/
theorem linearPart_eq_cast (f : Fin 8) (a : Fin 7) :
    WebSymbols.linearPart (K := K) f a =
      ChartEntries.cast (ChartEntries.linear (MaskCharts.faceMask f a.castSucc)) := by
  apply MvPolynomial.coe_injective
  rw [WebSymbols.linearPart, HomogeneousJets.coe_jet, ChartEntries.pi_component_one]
  rfl

/-- A local coordinate representing a free global mask evaluates to that star variable. -/
theorem linearPart_free (f : Fin 8) (a : Fin 7) (i : Fin 11)
    (h : MaskCharts.faceMask f a.castSucc = MaskCharts.starMask i) :
    WebSymbols.linearPart (K := K) f a = X i := by
  rw [linearPart_eq_cast, h, ChartEntries.linear_free]
  simp [ChartEntries.cast]

/-- An unsigned evaluation on any one face is in the actual signed symbol image.
The orientation is absorbed into the input on that face. -/
theorem face_eval_mem_range (d : ℕ) (f : Fin 8)
    (p : MvPolynomial (Fin 7) K) (hp : p.IsHomogeneous d) :
    aeval (WebSymbols.linearPart (K := K) f) p ∈
      LinearMap.range (QuarticBase.symbol (K := K) d) := by
  classical
  let q : BaseDimension.FaceBlock (K := K) d := fun g =>
    if g = f then MaskCharts.faceSign (K := K) f • ⟨p, hp⟩ else 0
  refine ⟨q, ?_⟩
  change (∑ g, MaskCharts.faceSign (K := K) g •
    aeval (WebSymbols.linearPart g) (q g).val) = _
  rw [Finset.sum_eq_single f]
  · have hq : (q f).val = MaskCharts.faceSign (K := K) f • p := by
      simp [q]
    rw [hq, map_smul, smul_smul, MaskCharts.faceSign_sq, one_smul]
  · intro g _ hg
    have hq : q g = 0 := ite_eq_right hg
    rw [hq, Submodule.coe_zero, map_zero, smul_zero]
  · simp

/-- Every actual face tangent row is in the linear symbol image. -/
theorem face_linear_mem_range (f : Fin 8) (a : Fin 7) :
    WebSymbols.linearPart (K := K) f a ∈
      LinearMap.range (QuarticBase.symbol (K := K) 1) := by
  simpa only [aeval_X] using
    face_eval_mem_range 1 f (X a) (isHomogeneous_X K a)

/-- Products of any two actual tangent rows on one face are quadratic symbol values. -/
theorem face_product_mem_range (f : Fin 8) (a b : Fin 7) :
    WebSymbols.linearPart (K := K) f a * WebSymbols.linearPart f b ∈
      LinearMap.range (QuarticBase.symbol (K := K) 2) := by
  simpa only [map_mul, aeval_X] using
    face_eval_mem_range 2 f (X a * X b)
      ((isHomogeneous_X K a).mul (isHomogeneous_X K b))

/-- All eleven star variables occur among the free coordinates of lower faces. -/
theorem variable_coverage (i : Fin 11) :
    ∃ (f : Fin 8) (a : Fin 7), f.val % 2 = 0 ∧
      MaskCharts.faceMask f a.castSucc = MaskCharts.starMask i := by
  revert i
  decide

/-- Every star variable belongs to the actual linear symbol image. -/
theorem X_mem_range_one (i : Fin 11) :
    (X i : MvPolynomial (Fin 11) K) ∈
      LinearMap.range (QuarticBase.symbol (K := K) 1) := by
  obtain ⟨f, a, _, h⟩ := variable_coverage i
  rw [← linearPart_free f a i h]
  exact face_linear_mem_range f a

/-- Two star variables covered by the free coordinates of the same face. -/
abbrev Covered (i j : Fin 11) : Prop :=
  ∃ (f : Fin 8) (a b : Fin 7), f.val % 2 = 0 ∧
    MaskCharts.faceMask f a.castSucc = MaskCharts.starMask i ∧
    MaskCharts.faceMask f b.castSucc = MaskCharts.starMask j

/-- A covered product is the evaluation of a single quadratic on that lower face. -/
theorem covered_product_mem_range (i j : Fin 11) (h : Covered i j) :
    (X i * X j : MvPolynomial (Fin 11) K) ∈
      LinearMap.range (QuarticBase.symbol (K := K) 2) := by
  obtain ⟨f, a, b, _, ha, hb⟩ := h
  rw [← linearPart_free f a i ha, ← linearPart_free f b j hb]
  exact face_product_mem_range f a b

/-- The only uncovered pairs are complementary doubletons, in either order. -/
theorem pair_coverage (i j : Fin 11) :
    Covered i j ∨
      (i = 3 ∧ j = 10) ∨ (i = 10 ∧ j = 3) ∨
      (i = 5 ∧ j = 9) ∨ (i = 9 ∧ j = 5) ∨
      (i = 6 ∧ j = 8) ∨ (i = 8 ∧ j = 6) := by
  revert i j
  decide

variable [CharZero K]

/-- The masks 3 and 12 are complementary; upper face 1 supplies their product. -/
theorem complementary_three_ten :
    (X 3 * X 10 : MvPolynomial (Fin 11) K) ∈
      LinearMap.range (QuarticBase.symbol (K := K) 2) := by
  let S := LinearMap.range (QuarticBase.symbol (K := K) 2)
  have hu := face_product_mem_range (K := K) 1 1 6
  simp [linearPart_eq_cast, ChartEntries.cast, ChartEntries.linear,
    MaskCharts.faceMask] at hu
  have he :
      (-112 : K) • (X 3 * X 0) + (29 : K) • (X 3 * X 1) +
      (-19 : K) • (X 3 * X 4) + (17 : K) • (X 3 * X 5) +
      (11 : K) • (X 3 * X 7) + (-7 : K) • (X 3 * X 8) ∈ S := by
    repeat first
    | apply Submodule.add_mem
    | apply Submodule.smul_mem
    | exact covered_product_mem_range _ _ (by decide)
  have h : (2 : K) • (X 3 * X 10) ∈ S := by
    convert S.sub_mem hu he using 1
    simp only [smul_eq_C_mul, map_neg, map_ofNat]
    ring
  exact (S.smul_mem_iff (by norm_num : (2 : K) ≠ 0)).mp h

/-- The masks 5 and 10 are complementary; another row on upper face 1 suffices. -/
theorem complementary_five_nine :
    (X 5 * X 9 : MvPolynomial (Fin 11) K) ∈
      LinearMap.range (QuarticBase.symbol (K := K) 2) := by
  let S := LinearMap.range (QuarticBase.symbol (K := K) 2)
  have hu := face_product_mem_range (K := K) 1 2 5
  simp [linearPart_eq_cast, ChartEntries.cast, ChartEntries.linear,
    MaskCharts.faceMask] at hu
  have he :
      (-74 : K) • (X 5 * X 0) + (23 : K) • (X 5 * X 1) +
      (-19 : K) • (X 5 * X 2) + (17 : K) • (X 5 * X 3) +
      (5 : K) • (X 5 * X 7) + (-3 : K) • (X 5 * X 8) ∈ S := by
    repeat first
    | apply Submodule.add_mem
    | apply Submodule.smul_mem
    | exact covered_product_mem_range _ _ (by decide)
  have h : (2 : K) • (X 5 * X 9) ∈ S := by
    convert S.sub_mem hu he using 1
    simp only [smul_eq_C_mul, map_neg, map_ofNat]
    ring
  exact (S.smul_mem_iff (by norm_num : (2 : K) ≠ 0)).mp h

/-- The masks 6 and 9 are complementary; upper face 3 has coefficient minus three. -/
theorem complementary_six_eight :
    (X 6 * X 8 : MvPolynomial (Fin 11) K) ∈
      LinearMap.range (QuarticBase.symbol (K := K) 2) := by
  let S := LinearMap.range (QuarticBase.symbol (K := K) 2)
  have hu := face_product_mem_range (K := K) 3 2 5
  simp [linearPart_eq_cast, ChartEntries.cast, ChartEntries.linear,
    MaskCharts.faceMask] at hu
  have he :
      (-74 : K) • (X 6 * X 0) + (23 : K) • (X 6 * X 1) +
      (-19 : K) • (X 6 * X 2) + (17 : K) • (X 6 * X 3) +
      (5 : K) • (X 6 * X 7) + (2 : K) • (X 6 * X 9) ∈ S := by
    repeat first
    | apply Submodule.add_mem
    | apply Submodule.smul_mem
    | exact covered_product_mem_range _ _ (by decide)
  have h : (-3 : K) • (X 6 * X 8) ∈ S := by
    convert S.sub_mem hu he using 1
    simp only [smul_eq_C_mul, map_neg, map_ofNat]
    ring
  exact (S.smul_mem_iff (by norm_num : (-3 : K) ≠ 0)).mp h

/-- Every quadratic variable product belongs to the actual quadratic symbol image. -/
theorem X_mul_X_mem_range_two (i j : Fin 11) :
    (X i * X j : MvPolynomial (Fin 11) K) ∈
      LinearMap.range (QuarticBase.symbol (K := K) 2) := by
  rcases pair_coverage i j with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact covered_product_mem_range i j h
  · exact complementary_three_ten
  · simpa only [mul_comm] using complementary_three_ten (K := K)
  · exact complementary_five_nine
  · simpa only [mul_comm] using complementary_five_nine (K := K)
  · exact complementary_six_eight
  · simpa only [mul_comm] using complementary_six_eight (K := K)

omit [CharZero K] in
/-- The actual symbol always takes homogeneous degree `d` inputs to degree `d`. -/
theorem range_le_homogeneous (d : ℕ) :
    LinearMap.range (QuarticBase.symbol (K := K) d) ≤
      homogeneousSubmodule (Fin 11) K d := by
  rintro _ ⟨h, rfl⟩
  change (∑ f, MaskCharts.faceSign (K := K) f •
    WebSymbols.linearEval (MaskCharts.pi f) (h f).val).IsHomogeneous d
  apply IsHomogeneous.sum
  intro f _
  exact (homogeneousSubmodule (Fin 11) K d).smul_mem _
    (WebSymbols.linearEval_homogeneous _ (h f).property)

omit [CharZero K] in
/-- The actual linear symbol contains the whole eleven-dimensional linear subspace. -/
theorem homogeneous_one_le_range :
    homogeneousSubmodule (Fin 11) K 1 ≤
      LinearMap.range (QuarticBase.symbol (K := K) 1) := by
  rw [homogeneousSubmodule_one_eq_span_X]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact X_mem_range_one i

/-- Products of linear generators span all homogeneous quadratics. -/
theorem homogeneous_two_le_range :
    homogeneousSubmodule (Fin 11) K 2 ≤
      LinearMap.range (QuarticBase.symbol (K := K) 2) := by
  rw [← homogeneousSubmodule_one_pow, pow_two,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact X_mul_X_mem_range_two i j

omit [CharZero K] in
/-- The actual degree-one symbol image is exactly the linear homogeneous submodule. -/
theorem range_one :
    LinearMap.range (QuarticBase.symbol (K := K) 1) =
      homogeneousSubmodule (Fin 11) K 1 :=
  le_antisymm (range_le_homogeneous 1) homogeneous_one_le_range

/-- The actual degree-two symbol image is exactly the quadratic homogeneous submodule. -/
theorem range_two :
    LinearMap.range (QuarticBase.symbol (K := K) 2) =
      homogeneousSubmodule (Fin 11) K 2 :=
  le_antisymm (range_le_homogeneous 2) homogeneous_two_le_range

omit [CharZero K] in
/-- Every homogeneous linear polynomial has an actual homogeneous face-block preimage. -/
theorem exists_preimage_one (p : MvPolynomial (Fin 11) K) (hp : p.IsHomogeneous 1) :
    ∃ h : BaseDimension.FaceBlock (K := K) 1, QuarticBase.symbol 1 h = p :=
  homogeneous_one_le_range hp

/-- Every homogeneous quadratic has an actual homogeneous face-block preimage. -/
theorem exists_preimage_two (p : MvPolynomial (Fin 11) K) (hp : p.IsHomogeneous 2) :
    ∃ h : BaseDimension.FaceBlock (K := K) 2, QuarticBase.symbol 2 h = p :=
  homogeneous_two_le_range hp

omit [CharZero K] in
/-- Exact rank of the actual linear symbol at the rational witness. -/
theorem finrank_symbol_one :
    finrank K (LinearMap.range (QuarticBase.symbol (K := K) 1)) = 11 := by
  rw [range_one, AmbientBlocks.finrank_homogeneous]
  decide

/-- Exact rank of the actual quadratic symbol at the rational witness. -/
theorem finrank_symbol_two :
    finrank K (LinearMap.range (QuarticBase.symbol (K := K) 2)) = 66 := by
  rw [range_two, AmbientBlocks.finrank_homogeneous]
  decide

omit [CharZero K] in
/-- Unconditional lower rank bound required for the degree-one block. -/
theorem finrank_symbol_one_ge :
    11 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 1)) := by
  rw [finrank_symbol_one]

/-- Unconditional lower rank bound required for the degree-two block. -/
theorem finrank_symbol_two_ge :
    66 ≤ finrank K (LinearMap.range (QuarticBase.symbol (K := K) 2)) := by
  rw [finrank_symbol_two]

end IntegrableSystems.Variational.VBKP.ConjH.LowSymbol
