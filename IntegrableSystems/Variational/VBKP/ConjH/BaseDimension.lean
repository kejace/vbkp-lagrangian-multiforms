module

public import IntegrableSystems.Variational.VBKP.ConjH.AmbientBlocks
public import IntegrableSystems.Variational.VBKP.ConjH.StarSymbol

/-!
# The positive four-jet dimension argument at the BKP star

The positive jet space is the product of the eight-face homogeneous blocks
in degrees one, two, three and four. Its dimension is 2632. Extraction uses
the ordinary homogeneous components of the actual seven-variable series.

`N4` is the image of the concrete square differential on normalized formal
primitives, followed by positive jet extraction. In particular its definition
does not replace the nonlinear differential by its homogeneous symbol.

The finite argument has three explicit inputs: a lower bound 1272 for the
dimension of this actual image, a lower bound 1360 for the rank of a linear
test map on positive jets, and vanishing of that map on actual closed
normalized forms. The latter is a semantic obligation, including the
degree-five tests on low-degree inputs (review R3). No kernel equality is
assumed. Rank-nullity proves it and produces an actual normalized primitive
whose residual has order at least five.

The final theorems combine this finite argument with the committed leading
degree criterion and formal assembly at the rational star. They retain the
finite rank and semantic vanishing inputs and the all-degree polynomial
criterion explicitly; no certificate or prolongation is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.BaseDimension

noncomputable section

open Module

variable {K : Type*} [Field K]

/-- One homogeneous block on all eight faces in increasing local mask order. -/
abbrev FaceBlock (d : ℕ) := Fin 8 → AmbientBlocks.Homogeneous (K := K) 7 d

/-- Positive face coefficients through degree four, without a closure equation. -/
abbrev PositiveJets (K : Type*) [Field K] :=
  FaceBlock (K := K) 1 × FaceBlock (K := K) 2 ×
    FaceBlock (K := K) 3 × FaceBlock (K := K) 4

/-- The polynomial homogeneous component, packaged in its homogeneous subspace. -/
def homogeneousJet (d : ℕ) :
    MvPowerSeries (Fin 7) K →ₗ[K] AmbientBlocks.Homogeneous (K := K) 7 d where
  toFun r := ⟨HomogeneousJets.jet d r, HomogeneousJets.jet_homogeneous d r⟩
  map_add' r s := Subtype.ext ((HomogeneousJets.jet d).map_add r s)
  map_smul' a r := Subtype.ext ((HomogeneousJets.jet d).map_smul a r)

/-- Extraction in every face uses the same ordinary degree convention. -/
def faceJet (d : ℕ) : FormalClosure.FaceForms K →ₗ[K] FaceBlock (K := K) d :=
  LinearMap.pi fun f ↦ (homogeneousJet d).comp (LinearMap.proj f)

/-- Actual positive four-jet extraction as a linear map. -/
def positiveJet : FormalClosure.FaceForms K →ₗ[K] PositiveJets K :=
  (faceJet 1).prod ((faceJet 2).prod ((faceJet 3).prod (faceJet 4)))

/-- The extraction is the formal homogeneous component after polynomial inclusion. -/
theorem coe_faceJet (d : ℕ) (r : FormalClosure.FaceForms K) (f : Fin 8) :
    ((faceJet d r f).val : MvPowerSeries (Fin 7) K) =
      MvPowerSeries.homogeneousComponent d (r f) :=
  HomogeneousJets.coe_jet d (r f)

/-- Coefficients retain exactly their total-degree block. -/
theorem coeff_faceJet (d : ℕ) (r : FormalClosure.FaceForms K)
    (f : Fin 8) (e : Fin 7 →₀ ℕ) :
    (faceJet d r f).val.coeff e =
      if e.degree = d then MvPowerSeries.coeff e (r f) else 0 :=
  HomogeneousJets.coeff_jet d (r f) e

/-- Dimensions of the eight-face homogeneous blocks. -/
theorem finrank_faceBlock (d : ℕ) :
    finrank K (FaceBlock (K := K) d) = 8 * (d + 6).choose d := by
  rw [Module.finrank_pi_fintype]
  simp [AmbientBlocks.finrank_homogeneous, Nat.add_comm]

/-- The positive input count is `56 + 224 + 672 + 1680 = 2632`. -/
theorem finrank_positiveJets : finrank K (PositiveJets K) = 2632 := by
  simp only [PositiveJets, Module.finrank_prod, finrank_faceBlock]
  norm_num [Nat.choose]

/-- A positive jet vanishes exactly when all four homogeneous blocks vanish. -/
theorem positiveJet_eq_zero_iff (r : FormalClosure.FaceForms K) :
    positiveJet r = 0 ↔ ∀ d, 1 ≤ d → d ≤ 4 → faceJet d r = 0 := by
  constructor
  · intro h d hd hd'
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun x : PositiveJets K ↦ x.2.1) h
    have h₃ := congrArg (fun x : PositiveJets K ↦ x.2.2.1) h
    have h₄ := congrArg (fun x : PositiveJets K ↦ x.2.2.2) h
    interval_cases d <;> assumption
  · intro h
    change (faceJet 1 r, faceJet 2 r, faceJet 3 r, faceJet 4 r) = 0
    rw [h 1 (by omega) (by omega), h 2 (by omega) (by omega),
      h 3 (by omega) (by omega), h 4 (by omega) (by omega)]
    rfl

/-- An order bound annihilates every smaller homogeneous face block. -/
theorem faceJet_eq_zero_of_order {n d : ℕ} {r : FormalClosure.FaceForms K}
    (hr : FormalClosure.OrderAtLeast n r) (hd : d < n) : faceJet d r = 0 := by
  funext f
  apply Subtype.ext
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = d
  · simp [coeff_faceJet, he, hr f e (by omega)]
  · simp [coeff_faceJet, he]

/-- An actual order-five residual has zero positive four-jet. -/
theorem positiveJet_eq_zero_of_order {r : FormalClosure.FaceForms K}
    (hr : FormalClosure.OrderAtLeast 5 r) : positiveJet r = 0 := by
  rw [positiveJet_eq_zero_iff]
  intro d _ hd
  exact faceJet_eq_zero_of_order hr (by omega)

/-- Positive jets and normalization together detect order at least five. -/
theorem order_five_iff_positiveJet_zero {r : FormalClosure.FaceForms K}
    (hr : FormalClosure.OrderAtLeast 1 r) :
    FormalClosure.OrderAtLeast 5 r ↔ positiveJet r = 0 := by
  constructor
  · exact positiveJet_eq_zero_of_order
  · intro hj f e he
    by_cases hzero : e.degree = 0
    · exact hr f e (by omega)
    · have hb := (positiveJet_eq_zero_iff r).mp hj e.degree (by omega) (by omega)
      have hc := congrArg (fun p : FaceBlock (K := K) e.degree ↦ (p f).val.coeff e) hb
      simpa [coeff_faceJet] using hc

/-- Two normalized forms have the same positive jet exactly when their
difference has order at least five. -/
theorem order_sub_five_iff {r s : FormalClosure.FaceForms K}
    (hr : FormalClosure.OrderAtLeast 1 r) (hs : FormalClosure.OrderAtLeast 1 s) :
    FormalClosure.OrderAtLeast 5 (r - s) ↔ positiveJet r = positiveJet s := by
  rw [order_five_iff_positiveJet_zero (hr.sub hs), map_sub, sub_eq_zero]

/-- Actual square primitives with zero constant term on each square. -/
def normalizedPrimitives : Submodule K (FormalClosure.SquarePotentials K) :=
  LinearMap.ker FormalClosure.constantValues

/-- The submodule condition is precisely the formal order-one normalization. -/
theorem mem_normalizedPrimitives_iff (p : FormalClosure.SquarePotentials K) :
    p ∈ normalizedPrimitives ↔ FormalClosure.OrderAtLeast 1 p := by
  rw [FormalClosure.orderAtLeast_one_iff]
  change FormalClosure.constantValues p = 0 ↔ _
  simp only [funext_iff, FormalClosure.constantValues, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.zero_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

section ActualDifferential

variable [CharZero K]

/-- Positive jets of the actual nonlinear differential on normalized primitives. -/
def normalizedBoundaryJet : normalizedPrimitives (K := K) →ₗ[K] PositiveJets K where
  toFun p := positiveJet (SquarePullbacks.D p.val)
  map_add' p q := by simp only [Submodule.coe_add, map_add]
  map_smul' a p := by simp only [SetLike.val_smul, map_smul, RingHom.id_apply]

/-- Evaluation keeps the concrete differential visible without unfolding its columns. -/
theorem normalizedBoundaryJet_apply (p : normalizedPrimitives (K := K)) :
    normalizedBoundaryJet p = positiveJet (SquarePullbacks.D p.val) := rfl

/-- The actual boundary image through degree four from design §4. -/
def N4 : Submodule K (PositiveJets K) := LinearMap.range normalizedBoundaryJet

/-- Membership supplies an actual normalized formal primitive. -/
theorem mem_N4_iff (j : PositiveJets K) :
    j ∈ N4 ↔ ∃ p : FormalClosure.SquarePotentials K,
      FormalClosure.OrderAtLeast 1 p ∧ positiveJet (SquarePullbacks.D p) = j := by
  change (∃ p : normalizedPrimitives (K := K), normalizedBoundaryJet p = j) ↔ _
  simp only [normalizedBoundaryJet_apply]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.val, (mem_normalizedPrimitives_iff p.val).mp p.property, hp⟩
  · rintro ⟨p, hp, heq⟩
    exact ⟨⟨p, (mem_normalizedPrimitives_iff p).mpr hp⟩, heq⟩

/-- The semantic vanishing obligation concerns actual closed normalized forms.
It must include all entries of the degree-five tests, also on degrees one and two. -/
def VanishesOnClosed {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) : Prop :=
  ∀ r : FormalClosure.FaceForms K, SquarePullbacks.C r = 0 →
    FormalClosure.OrderAtLeast 1 r → J (positiveJet r) = 0

/-- Closedness and order preservation give the image-to-kernel inclusion. -/
theorem N4_le_ker {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) (hvanish : VanishesOnClosed J) :
    N4 ≤ LinearMap.ker J := by
  intro j hj
  obtain ⟨p, hp, rfl⟩ := (mem_N4_iff j).mp hj
  exact hvanish _ (SquarePullbacks.C_D p) (SquarePullbacks.D_preservesOrder 1 p hp)

omit [CharZero K] in
/-- Rank-nullity bounds the actual test kernel by 1272. -/
theorem finrank_ker_le {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) (hJ : 1360 ≤ finrank K (LinearMap.range J)) :
    finrank K (LinearMap.ker J) ≤ 1272 := by
  have h := J.finrank_range_add_finrank_ker
  rw [finrank_positiveJets] at h
  omega

/-- The two numerical lower bounds force equality; no kernel equality is input. -/
theorem N4_eq_ker_of_ranks {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) (hvanish : VanishesOnClosed J)
    (hN : 1272 ≤ finrank K (N4 (K := K)))
    (hJ : 1360 ≤ finrank K (LinearMap.range J)) : N4 = LinearMap.ker J := by
  exact Submodule.eq_of_le_of_finrank_le (N4_le_ker J hvanish)
    ((finrank_ker_le J hJ).trans hN)

/-- In the saturated case the actual boundary image has dimension exactly 1272. -/
theorem finrank_N4_of_ranks {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) (hvanish : VanishesOnClosed J)
    (hN : 1272 ≤ finrank K (N4 (K := K)))
    (hJ : 1360 ≤ finrank K (LinearMap.range J)) : finrank K (N4 (K := K)) = 1272 := by
  apply le_antisymm _ hN
  rw [N4_eq_ker_of_ranks J hvanish hN hJ]
  exact finrank_ker_le J hJ

/-- Every closed normalized form has the positive jet of an actual boundary. -/
theorem positiveJet_mem_N4_of_ranks {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) (hvanish : VanishesOnClosed J)
    (hN : 1272 ≤ finrank K (N4 (K := K)))
    (hJ : 1360 ≤ finrank K (LinearMap.range J))
    (r : FormalClosure.FaceForms K) (hc : SquarePullbacks.C r = 0)
    (hr : FormalClosure.OrderAtLeast 1 r) : positiveJet r ∈ N4 := by
  rw [N4_eq_ker_of_ranks J hvanish hN hJ]
  exact hvanish r hc hr

/-- The dimension argument discharges the concrete finite lifting obligation. -/
theorem baseLifting_of_ranks {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) (hvanish : VanishesOnClosed J)
    (hN : 1272 ≤ finrank K (N4 (K := K)))
    (hJ : 1360 ≤ finrank K (LinearMap.range J)) :
    FormalClosure.BaseLifting (SquarePullbacks.D (K := K)) SquarePullbacks.C := by
  intro r hc hr
  obtain ⟨p, hp, heq⟩ := (mem_N4_iff (positiveJet r)).mp
    (positiveJet_mem_N4_of_ranks J hvanish hN hJ r hc hr)
  refine ⟨p, hp, ?_⟩
  exact (order_sub_five_iff hr (SquarePullbacks.D_preservesOrder 1 p hp)).mpr heq.symm

/-- Finite rank inputs plus the all-degree symbol criterion give formal
exactness modulo the original face constants at the rational star. -/
theorem formalClosureExactAtStar_of_ranks {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) (hvanish : VanishesOnClosed J)
    (hN : 1272 ≤ finrank K (N4 (K := K)))
    (hJ : 1360 ≤ finrank K (LinearMap.range J))
    (hdegree : WebSymbols.LeadingDegreeCriterion (StarSymbol.starData (K := K)))
    (r : FormalClosure.FaceForms K) (c : K)
    (hclosed : SquarePullbacks.C r = MvPowerSeries.C c) :
    ∃ (m : FormalClosure.SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = MvPowerSeries.constantCoeff (r f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, r f = MvPowerSeries.C (b f) + SquarePullbacks.D m f) :=
  StarSymbol.formalClosureExactAtStar_of_symbol
    (baseLifting_of_ranks J hvanish hN hJ) hdegree r c hclosed

/-- Zero closure gives a literal primitive, including the cellular constant lift. -/
theorem formalClosureLiterallyExactAtStar_of_ranks
    {W : Type*} [AddCommGroup W] [Module K W]
    (J : PositiveJets K →ₗ[K] W) (hvanish : VanishesOnClosed J)
    (hN : 1272 ≤ finrank K (N4 (K := K)))
    (hJ : 1360 ≤ finrank K (LinearMap.range J))
    (hdegree : WebSymbols.LeadingDegreeCriterion (StarSymbol.starData (K := K)))
    (r : FormalClosure.FaceForms K) (hclosed : SquarePullbacks.C r = 0) :
    ∃ m : FormalClosure.SquarePotentials K, SquarePullbacks.D m = r :=
  StarSymbol.formalClosureLiterallyExactAtStar_of_symbol
    (baseLifting_of_ranks J hvanish hN hJ) hdegree r hclosed

end ActualDifferential

end

end IntegrableSystems.Variational.VBKP.ConjH.BaseDimension
