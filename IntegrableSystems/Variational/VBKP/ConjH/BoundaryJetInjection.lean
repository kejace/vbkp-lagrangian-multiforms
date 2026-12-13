module

public import IntegrableSystems.Variational.VBKP.ConjH.BaseDimension
public import IntegrableSystems.Variational.VBKP.ConjH.AmbientExact
public import IntegrableSystems.Variational.VBKP.ConjH.JetRestriction
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Actual boundary jets contain the four ambient blocks

The map here restricts ambient polynomials using the nonlinear local charts,
then extracts their positive four-jets. Its source has dimension 1272.
Ambient polynomial exactness supplies normalized actual square primitives.

The injection uses two finite inputs: injectivity of the semantic multiplier
map `JetRestriction.W`, and injectivity of the degree-four local leading
restriction on the actual ambient kernel. Neither input asserts a dimension
bound for the nonlinear image. All local coordinates use increasing masks.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.BoundaryJetInjection

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The four positive ambient kernel blocks, before nonlinear restriction. -/
abbrev Blocks (K : Type*) [Field K] :=
  AmbientBlocks.ambientKernel (K := K) 1 ×
    AmbientBlocks.ambientKernel (K := K) 2 ×
      AmbientBlocks.ambientKernel (K := K) 3 ×
        AmbientBlocks.ambientKernel (K := K) 4

/-- Inclusion of a homogeneous ambient tuple into ordinary face polynomials. -/
def blockPolynomials (d : ℕ) :
    AmbientBlocks.ambientKernel (K := K) d →ₗ[K] AmbientExact.FacePolynomials K where
  toFun p f := (p.val f).val
  map_add' p q := by ext f; rfl
  map_smul' a p := by ext f; rfl

/-- Actual local restriction of an arbitrary tuple of ambient polynomials. -/
def restrictPolynomials : AmbientExact.FacePolynomials K →ₗ[K]
    FormalClosure.FaceForms K where
  toFun p f := MaskCharts.rhoPull f (p f : MvPowerSeries (Fin 8) K)
  map_add' p q := by ext f e; simp
  map_smul' a p := by ext f e; simp

/-- Restriction of one homogeneous ambient block retains all nonlinear terms. -/
def restrictBlock (d : ℕ) : AmbientBlocks.ambientKernel (K := K) d →ₗ[K]
    FormalClosure.FaceForms K := restrictPolynomials.comp (blockPolynomials d)

/-- The first three ambient blocks as an ordinary polynomial tuple. -/
def lowerPolynomials (p : Blocks K) : AmbientExact.FacePolynomials K :=
  blockPolynomials 1 p.1 + blockPolynomials 2 p.2.1 + blockPolynomials 3 p.2.2.1

/-- Sum of the actual restrictions in degrees one through four. -/
def boundarySeries : Blocks K →ₗ[K] FormalClosure.FaceForms K where
  toFun p := restrictBlock 1 p.1 + restrictBlock 2 p.2.1 +
    restrictBlock 3 p.2.2.1 + restrictBlock 4 p.2.2.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' a p := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

/-- The concrete ambient-to-positive-jet linear map. -/
def boundaryJet : Blocks K →ₗ[K] BaseDimension.PositiveJets K :=
  BaseDimension.positiveJet.comp boundarySeries

/-- The degree-four local leading restriction, on the genuine ambient kernel. -/
def degreeFourLeading : AmbientBlocks.ambientKernel (K := K) 4 →ₗ[K]
    BaseDimension.FaceBlock (K := K) 4 :=
  (BaseDimension.faceJet 4).comp (restrictBlock 4)

/-- Leading restriction is evaluation on the linear part of the actual chart. -/
theorem degreeFourLeading_apply (p : AmbientBlocks.ambientKernel (K := K) 4)
    (f : Fin 8) :
    (degreeFourLeading p f).val =
      MvPolynomial.aeval (fun i ↦ HomogeneousJets.jet 1 (MaskCharts.rho f i))
        (p.val f).val := by
  change HomogeneousJets.jet 4
    (MaskCharts.rhoPull f ((p.val f).val : MvPowerSeries (Fin 8) K)) = _
  rw [MaskCharts.rhoPull, MvPowerSeries.substAlgHom_apply]
  exact HomogeneousJets.jet_subst_homogeneous _ (MaskCharts.rho_constant f)
    (p.val f).property

/-- Centered restriction preserves the order of a homogeneous input block. -/
theorem restrictBlock_order (d : ℕ) (p : AmbientBlocks.ambientKernel (K := K) d) :
    FormalClosure.OrderAtLeast d (restrictBlock d p) := by
  rw [FormalClosure.orderAtLeast_iff]
  intro f
  change (d : ℕ∞) ≤
    (MaskCharts.rhoPull f ((p.val f).val : MvPowerSeries (Fin 8) K)).order
  rw [MaskCharts.rhoPull, MvPowerSeries.substAlgHom_apply]
  exact (HomogeneousJets.order_coe (p.val f).property).trans
    (HomogeneousJets.order_subst _ (MaskCharts.rho_constant f) _)

/-- Jets below the input degree vanish, including its constant block. -/
theorem faceJet_restrictBlock_eq_zero (d k : ℕ)
    (p : AmbientBlocks.ambientKernel (K := K) d) (hkd : k < d) :
    BaseDimension.faceJet k (restrictBlock d p) = 0 :=
  BaseDimension.faceJet_eq_zero_of_order (restrictBlock_order d p) hkd

omit [CharZero K] in
/-- The first three blocks have polynomial degree at most three. -/
theorem lowerPolynomials_degree (p : Blocks K) (f : Fin 8) :
    (lowerPolynomials p f).totalDegree ≤ 3 := by
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((p.1.val f).property.totalDegree_le.trans (by omega))
      ((p.2.1.val f).property.totalDegree_le.trans (by omega))))
    (p.2.2.1.val f).property.totalDegree_le)

omit [CharZero K] in
/-- The first three blocks still satisfy the full ambient signed identity. -/
theorem lowerPolynomials_sum (p : Blocks K) :
    JetRestriction.ambientSum (lowerPolynomials p) = 0 := by
  have h₁ := p.1.property
  have h₂ := p.2.1.property
  have h₃ := p.2.2.1.property
  change AmbientBlocks.signedSum 1 p.1.val = 0 at h₁
  change AmbientBlocks.signedSum 2 p.2.1.val = 0 at h₂
  change AmbientBlocks.signedSum 3 p.2.2.1.val = 0 at h₃
  simp only [JetRestriction.ambientSum, lowerPolynomials, Pi.add_apply,
    map_add, smul_add, Finset.sum_add_distrib]
  change AmbientBlocks.signedSum 1 p.1.val + AmbientBlocks.signedSum 2 p.2.1.val +
    AmbientBlocks.signedSum 3 p.2.2.1.val = 0
  rw [h₁, h₂, h₃, add_zero, add_zero]

/-- The lower sum as an element of the committed restriction-jet domain. -/
def lowerBoundary (p : Blocks K) : JetRestriction.AmbientBoundaryJets K :=
  ⟨lowerPolynomials p, lowerPolynomials_degree p, lowerPolynomials_sum p⟩

/-- The zero ambient tuple in the same domain. -/
def zeroBoundary : JetRestriction.AmbientBoundaryJets K :=
  ⟨0, by intro f; simp, by simp [JetRestriction.ambientSum]⟩

/-- The lower restriction is normalized without any choice of primitive. -/
theorem lowerRestriction_order (p : Blocks K) :
    FormalClosure.OrderAtLeast 1 (restrictPolynomials (lowerPolynomials p)) := by
  rw [lowerPolynomials, map_add, map_add]
  change FormalClosure.OrderAtLeast 1
    (restrictBlock 1 p.1 + restrictBlock 2 p.2.1 + restrictBlock 3 p.2.2.1)
  exact ((restrictBlock_order 1 p.1).add
    ((restrictBlock_order 2 p.2.1).mono (by omega))).add
      ((restrictBlock_order 3 p.2.2.1).mono (by omega))

/-- A zero positive four-jet forces the lower restriction to vanish through three. -/
theorem lowerRestriction_jet_zero (p : Blocks K) (hp : boundaryJet p = 0) :
    JetRestriction.restrictionJet (lowerBoundary p) =
      JetRestriction.restrictionJet (zeroBoundary (K := K)) := by
  have hj := (BaseDimension.positiveJet_eq_zero_iff (boundarySeries p)).mp hp
  have hl (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 3) :
      BaseDimension.faceJet d (restrictPolynomials (lowerPolynomials p)) = 0 := by
    have h := hj d hd (by omega)
    have he : boundarySeries p =
        restrictPolynomials (lowerPolynomials p) + restrictBlock 4 p.2.2.2 := by
      simp only [boundarySeries, LinearMap.coe_mk, AddHom.coe_mk,
        lowerPolynomials, map_add]
      rfl
    rw [he] at h
    rw [map_add, faceJet_restrictBlock_eq_zero 4 d _ (by omega), add_zero] at h
    exact h
  funext f
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree < 4
  · rw [JetRestriction.restrictionJet, MvPowerSeries.coeff_truncTotal _ he]
    have hz : MvPowerSeries.coeff e (restrictPolynomials (lowerPolynomials p) f) = 0 := by
      by_cases hzero : e.degree = 0
      · exact lowerRestriction_order p f e (by omega)
      · have hc := congrArg
          (fun q : BaseDimension.FaceBlock (K := K) e.degree ↦ (q f).val.coeff e)
          (hl e.degree (by omega) (by omega))
        simpa [BaseDimension.coeff_faceJet] using hc
    simpa [JetRestriction.restrictionJet, lowerBoundary, zeroBoundary,
      restrictPolynomials] using hz
  · simp [JetRestriction.restrictionJet,
      MvPowerSeries.coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt he)]

omit [CharZero K] in
/-- Extracting an ambient homogeneous block from the lower sum recovers it. -/
theorem lowerPolynomials_component (p : Blocks K) (f : Fin 8) :
    HomogeneousJets.jet 1 (lowerPolynomials p f : MvPowerSeries (Fin 8) K) =
        (p.1.val f).val ∧
    HomogeneousJets.jet 2 (lowerPolynomials p f : MvPowerSeries (Fin 8) K) =
        (p.2.1.val f).val ∧
    HomogeneousJets.jet 3 (lowerPolynomials p f : MvPowerSeries (Fin 8) K) =
        (p.2.2.1.val f).val := by
  simp only [lowerPolynomials, Pi.add_apply, blockPolynomials, LinearMap.coe_mk,
    AddHom.coe_mk, MvPolynomial.coe_add, map_add]
  simp [HomogeneousJets.jet_coe (p.1.val f).property,
    HomogeneousJets.jet_coe (p.2.1.val f).property,
    HomogeneousJets.jet_coe (p.2.2.1.val f).property,
    HomogeneousJets.jet_coe_of_ne (p.1.val f).property,
    HomogeneousJets.jet_coe_of_ne (p.2.1.val f).property,
    HomogeneousJets.jet_coe_of_ne (p.2.2.1.val f).property]

/-- The two finite injectivity inputs give injectivity of actual four-jets. -/
theorem boundaryJet_injective
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hfour : Function.Injective (degreeFourLeading (K := K))) :
    Function.Injective (boundaryJet (K := K)) := by
  suffices hz : ∀ p : Blocks K, boundaryJet p = 0 → p = 0 by
    intro p q hpq
    exact sub_eq_zero.mp (hz (p - q)
      (((boundaryJet (K := K)).map_sub p q).trans (sub_eq_zero.mpr hpq)))
  intro p hp
  have he := JetRestriction.restrictionThroughThree_injective hW
    (lowerRestriction_jet_zero p hp)
  have hlow : lowerPolynomials p = 0 := congrArg Subtype.val he
  have h₁ : p.1 = 0 := by
    apply Subtype.ext
    funext f
    apply Subtype.ext
    have h := (lowerPolynomials_component p f).1
    rw [congrFun hlow f] at h
    simpa using h.symm
  have h₂ : p.2.1 = 0 := by
    apply Subtype.ext
    funext f
    apply Subtype.ext
    have h := (lowerPolynomials_component p f).2.1
    rw [congrFun hlow f] at h
    simpa using h.symm
  have h₃ : p.2.2.1 = 0 := by
    apply Subtype.ext
    funext f
    apply Subtype.ext
    have h := (lowerPolynomials_component p f).2.2
    rw [congrFun hlow f] at h
    simpa using h.symm
  have h₄ : p.2.2.2 = 0 := by
    apply hfour
    have h := congrArg (fun j : BaseDimension.PositiveJets K ↦ j.2.2.2) hp
    simpa [boundaryJet, boundarySeries, degreeFourLeading, BaseDimension.positiveJet,
      h₁, h₂, h₃] using h
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))

/-- Square polynomial rename followed by actual restriction is actual square pullback. -/
theorem rhoPull_square_rename (f : Fin 8) (k : Fin 6) (p : MvPolynomial (Fin 4) K) :
    MaskCharts.rhoPull f
      (MvPolynomial.rename (SquarePullbacks.slotMask k) p : MvPowerSeries (Fin 8) K) =
    SquarePullbacks.squarePull f k (p : MvPowerSeries (Fin 4) K) := by
  simp only [MaskCharts.rhoPull, SquarePullbacks.squarePull,
    MvPowerSeries.substAlgHom_coe, MvPolynomial.aeval_rename]
  rfl

/-- Actual restriction intertwines the polynomial and formal square differentials. -/
theorem restrictPolynomials_D (m : AmbientExact.SquarePolynomials K) :
    restrictPolynomials (AmbientExact.D m) =
      SquarePullbacks.D (fun q ↦ (m q : MvPowerSeries (Fin 4) K)) := by
  funext f
  rw [SquarePullbacks.D_apply]
  change MaskCharts.rhoPull f (AmbientExact.D m f : MvPowerSeries (Fin 8) K) = _
  simp only [AmbientExact.D, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_sum, map_add]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h₁ : f = SquarePullbacks.firstFace q
  · subst f
    simp [rhoPull_square_rename, SquarePullbacks.incident_faces_ne]
  · by_cases h₂ : f = SquarePullbacks.secondFace q
    · subst f
      simp [h₁, rhoPull_square_rename]
    · simp [h₁, h₂]

/-- Every positive homogeneous ambient block has a normalized actual primitive. -/
theorem exists_normalized_primitive (d : ℕ) (hd : 1 ≤ d)
    (p : AmbientBlocks.ambientKernel (K := K) d) :
    ∃ m : FormalClosure.SquarePotentials K,
      FormalClosure.OrderAtLeast 1 m ∧ SquarePullbacks.D m = restrictBlock d p := by
  obtain ⟨m, hm, hD⟩ := AmbientExact.homogeneous_ambient_exact d
    (blockPolynomials d p) (fun f ↦ (p.val f).property) p.property
  refine ⟨fun q ↦ (m q : MvPowerSeries (Fin 4) K), ?_, ?_⟩
  · rw [FormalClosure.orderAtLeast_iff]
    intro q
    exact (by exact_mod_cast hd : (1 : ℕ∞) ≤ d).trans (HomogeneousJets.order_coe (hm q))
  · rw [← restrictPolynomials_D, funext hD]
    rfl

/-- The full sum has an actual normalized primitive, before jet extraction. -/
theorem boundarySeries_has_primitive (p : Blocks K) :
    ∃ m : FormalClosure.SquarePotentials K,
      FormalClosure.OrderAtLeast 1 m ∧ SquarePullbacks.D m = boundarySeries p := by
  obtain ⟨m₁, hm₁, h₁⟩ := exists_normalized_primitive 1 (by omega) p.1
  obtain ⟨m₂, hm₂, h₂⟩ := exists_normalized_primitive 2 (by omega) p.2.1
  obtain ⟨m₃, hm₃, h₃⟩ := exists_normalized_primitive 3 (by omega) p.2.2.1
  obtain ⟨m₄, hm₄, h₄⟩ := exists_normalized_primitive 4 (by omega) p.2.2.2
  refine ⟨m₁ + m₂ + m₃ + m₄, ((hm₁.add hm₂).add hm₃).add hm₄, ?_⟩
  simp only [map_add, h₁, h₂, h₃, h₄]
  rfl

/-- The actual four-jet map lands in the actual normalized boundary image. -/
theorem boundaryJet_mem_N4 (p : Blocks K) : boundaryJet p ∈ BaseDimension.N4 := by
  obtain ⟨m, hm, hD⟩ := boundarySeries_has_primitive p
  exact (BaseDimension.mem_N4_iff _).mpr ⟨m, hm, congrArg BaseDimension.positiveJet hD⟩

/-- The same concrete map, with its target restricted to `N4`. -/
def boundaryJetToN4 : Blocks K →ₗ[K] BaseDimension.N4 (K := K) :=
  boundaryJet.codRestrict _ boundaryJet_mem_N4

/-- Restricting the codomain preserves the proved injectivity. -/
theorem boundaryJetToN4_injective
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hfour : Function.Injective (degreeFourLeading (K := K))) :
    Function.Injective (boundaryJetToN4 (K := K)) := by
  intro p q h
  exact boundaryJet_injective hW hfour (congrArg Subtype.val h)

omit [CharZero K] in
/-- The four ambient dimensions add to 1272. -/
theorem finrank_blocks : Module.finrank K (Blocks K) = 1272 := by
  have (d : ℕ) : Module.Free K (AmbientBlocks.ambientKernel (K := K) d) := by
    exact Module.Free.of_basis
      (Module.Basis.ofVectorSpace K (AmbientBlocks.ambientKernel (K := K) d))
  unfold Blocks
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
  simp only [AmbientBlocks.finrank_ambientKernel_one,
    AmbientBlocks.finrank_ambientKernel_two, AmbientBlocks.finrank_ambientKernel_three,
    AmbientBlocks.finrank_ambientKernel_four]

/-- Lower bound for the actual nonlinear four-jet image from the two finite inputs. -/
theorem finrank_N4_ge
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hfour : Function.Injective (degreeFourLeading (K := K))) :
    1272 ≤ Module.finrank K (BaseDimension.N4 (K := K)) := by
  rw [← finrank_blocks (K := K)]
  exact LinearMap.finrank_le_finrank_of_injective (boundaryJetToN4_injective hW hfour)

end

end IntegrableSystems.Variational.VBKP.ConjH.BoundaryJetInjection
