module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeDimensions
public import IntegrableSystems.Variational.VBKP.ConjH.FourthRestriction
public import IntegrableSystems.Variational.VBKP.ConjH.SymbolTail

/-!
# The quartic base of the actual BKP symbol tail

Homogeneous evaluation identifies the seven-variable face blocks with the
actual face polynomial spaces. Its restriction identifies the kernel of the
actual signed symbol with `SymbolTail.Z`. Rank-nullity therefore turns a
rank lower bound of 948 into an upper bound of 732 for the quartic symbols.

The opposite presentation is injective because its three linear generators
are a basis of the actual opposite cotangent intersection. Thus `O 4` has
dimension 60. Ambient cycles inject into `B 4` under semantic W injectivity,
giving at least 696 boundary dimensions. The committed cubic intersection
argument identifies their quartic intersection with the 24-dimensional power
space. These bounds force the actual quartic equality, and discharge the
quartic input of the all-degree symbol tail.

The remaining assumptions are exactly W injectivity, the cubic containment,
and the rank lower bound on the actual homogeneous degree-four symbol map.
No numerical certificate or matrix calculation is asserted here. All local
and star coordinates retain increasing decimal-mask order.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.QuarticBase

open MvPolynomial Module
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Independent homogeneous linear forms give an injective polynomial
substitution. A linear retraction on their span extends to the ambient vector
space; its values on the variables supply a polynomial left inverse. -/
theorem aeval_injective_of_independent {n r : ℕ}
    (b : Fin n → MvPolynomial (Fin r) K)
    (hb : ∀ i, (b i).IsHomogeneous 1) (hi : LinearIndependent K b) :
    Function.Injective (aeval (R := K) b) := by
  classical
  let f := Fintype.linearCombination K b
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hi)
  let L : MvPolynomial (Fin r) K →ₗ[K] MvPolynomial (Fin n) K :=
    (Fintype.linearCombination K (fun i : Fin n => (X i : MvPolynomial (Fin n) K))).comp
      f.leftInverse
  have hLb (i : Fin n) : L (b i) = X i := by
    have he : f (Pi.single i 1) = b i := by simp [f, Fintype.linearCombination]
    change Fintype.linearCombination K _ (f.leftInverse (b i)) = _
    rw [← he, LinearMap.leftInverse_apply_of_inj hf]
    simp [Fintype.linearCombination]
  have hL (p : MvPolynomial (Fin r) K) (hp : p.IsHomogeneous 1) :
      aeval (fun j => L (X j)) p = L p := by
    rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X] at hp
    induction hp using Submodule.span_induction with
    | mem p hp => obtain ⟨j, rfl⟩ := hp; simp
    | zero => simp
    | add p q _ _ hp hq => simp only [map_add, hp, hq]
    | smul a p _ hp => simp only [map_smul, hp]
  have hcomp : (aeval (fun j => L (X j))).comp (aeval b) =
      AlgHom.id K (MvPolynomial (Fin n) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    rw [hL _ (hb i), hLb]
  intro p q hpq
  have he := congrArg (aeval (fun j => L (X j))) hpq
  simpa only [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] using he

variable [CharZero K]

/-- The actual seven linear face coordinates span the actual face cotangent space. -/
theorem linearPart_span (f : Fin 8) :
    Submodule.span K (Set.range (WebSymbols.linearPart (K := K) f)) =
      DirectionLink.faceSpan f := by
  rw [show WebSymbols.linearPart (K := K) f =
    (fun i => SixDirections.tangent (MaskCharts.faceMask f i.castSucc)) from
      funext (SymbolTail.linearPart_eq_tangent f)]
  exact (DirectionLink.faceSpan_eq_seven f).symm

/-- Independence of the seven polynomial chart rows follows from the actual
witness tangent geometry, with no numerical rank assumption. -/
theorem linearPart_independent (f : Fin 8) :
    LinearIndependent K (WebSymbols.linearPart (K := K) f) := by
  have hi := TangentPolynomialSpaces.localSeven_independent (WitnessTangent.dx (K := K))
    WitnessTangent.dx_injective WitnessTangent.slope WitnessTangent.slope_ne_zero
    WitnessTangent.tangentEquations f
  simpa only [WitnessTangent.faceVertex_eq, OppositeDimensions.vertexForm_eq_tangent,
    ← SymbolTail.linearPart_eq_tangent] using hi

/-- Each actual seven-variable linear face substitution is injective. -/
theorem face_aeval_injective (f : Fin 8) :
    Function.Injective (aeval (R := K) (WebSymbols.linearPart (K := K) f)) :=
  aeval_injective_of_independent _
    (fun i => HomogeneousJets.jet_homogeneous 1 (MaskCharts.pi f i))
    (linearPart_independent f)

/-- The actual homogeneous face space has homogeneous seven-variable preimages. -/
theorem face_polynomialSpace_eq_map (f : Fin 8) (d : ℕ) :
    OppositeIntersection.polynomialSpace (DirectionLink.faceSpan (K := K) f) d =
      (homogeneousSubmodule (Fin 7) K d).map
        (aeval (WebSymbols.linearPart f)).toLinearMap :=
  OppositeDimensions.polynomialSpace_eq_map _ _
    (fun i => HomogeneousJets.jet_homogeneous 1 (MaskCharts.pi f i))
    (linearPart_span f) d

/-- Forget the homogeneous subtype in each actual seven-variable face block. -/
def faceCoe (d : ℕ) : BaseDimension.FaceBlock (K := K) d →ₗ[K]
    WebSymbols.FacePolynomials K :=
  LinearMap.pi fun f => (homogeneousSubmodule (Fin 7) K d).subtype.comp
    (LinearMap.proj f)

/-- Actual signed closure restricted to homogeneous degree `d` inputs. -/
def symbol (d : ℕ) : BaseDimension.FaceBlock (K := K) d →ₗ[K]
    MvPolynomial (Fin 11) K := WebSymbols.s.comp (faceCoe d)

/-- Evaluate each homogeneous face polynomial on its actual seven chart rows. -/
def evaluateBlock (d : ℕ) : BaseDimension.FaceBlock (K := K) d →ₗ[K]
    WitnessBoundary.StarTuple K :=
  LinearMap.pi fun f => ((aeval (WebSymbols.linearPart f)).toLinearMap.comp
    (homogeneousSubmodule (Fin 7) K d).subtype).comp (LinearMap.proj f)

omit [CharZero K] in
/-- The packaged evaluation retains the actual symbol evaluation formula. -/
theorem evaluateBlock_eq (d : ℕ) (h : BaseDimension.FaceBlock (K := K) d) :
    evaluateBlock d h = SymbolTail.evaluate (faceCoe d h) := rfl

/-- Evaluation preserves all information in the local homogeneous face blocks. -/
theorem evaluateBlock_injective (d : ℕ) :
    Function.Injective (evaluateBlock (K := K) d) := by
  intro h k he
  funext f
  apply Subtype.ext
  exact face_aeval_injective f (congrFun he f)

/-- The actual symbol kernel maps into the actual global symbol subspace. -/
def kernelToZ (d : ℕ) : LinearMap.ker (symbol (K := K) d) →ₗ[K]
    SymbolTail.Z (K := K) d :=
  ((evaluateBlock d).comp (LinearMap.ker (symbol d)).subtype).codRestrict _ (by
    intro h
    exact (SymbolTail.evaluate_mem_Z_iff (fun f => (h.val f).property)).mpr h.property)

/-- Every actual global symbol has homogeneous preimages on all eight faces.
Signed summation of those preimages is zero by the semantic symbol identity. -/
theorem kernelToZ_surjective (d : ℕ) :
    Function.Surjective (kernelToZ (K := K) d) := by
  intro w
  have hp : ∀ f, ∃ q : AmbientBlocks.Homogeneous (K := K) 7 d,
      aeval (WebSymbols.linearPart f) q.val = w.val f := by
    intro f
    have hf := (SymbolTail.mem_Z_iff.mp w.property).1 f
    rw [face_polynomialSpace_eq_map] at hf
    obtain ⟨q, hq, he⟩ := hf
    exact ⟨⟨q, hq⟩, he⟩
  choose q hq using hp
  have he : evaluateBlock d q = w.val := funext hq
  have hs : symbol d q = 0 := by
    change SymbolTail.signedSum (evaluateBlock d q) = 0
    rw [he]
    exact (SymbolTail.mem_Z_iff.mp w.property).2
  exact ⟨⟨q, hs⟩, Subtype.ext he⟩

/-- Homogeneous evaluation is an isomorphism from the actual kernel to `Z`. -/
theorem kernelToZ_injective (d : ℕ) :
    Function.Injective (kernelToZ (K := K) d) := by
  intro h k he
  apply Subtype.ext
  exact evaluateBlock_injective d (congrArg Subtype.val he)

/-- Actual symbol spaces are finite dimensional in every degree. -/
instance symbolFinite (d : ℕ) : Module.Finite K (SymbolTail.Z (K := K) d) :=
  Module.Finite.of_surjective (kernelToZ d) (kernelToZ_surjective d)

/-- Kernel and actual global symbol dimensions agree in each degree. -/
theorem finrank_Z_eq_kernel (d : ℕ) :
    finrank K (SymbolTail.Z (K := K) d) = finrank K (LinearMap.ker (symbol (K := K) d)) :=
  (LinearEquiv.ofBijective (kernelToZ d)
    ⟨kernelToZ_injective d, kernelToZ_surjective d⟩).finrank_eq.symm

omit [CharZero K] in
/-- Eight local quartic blocks have dimension 1680. -/
theorem finrank_faceBlock_four :
    finrank K (BaseDimension.FaceBlock (K := K) 4) = 1680 := by
  simp [BaseDimension.FaceBlock, Module.finrank_pi_fintype,
    AmbientBlocks.finrank_homogeneous, Nat.choose]

/-- A rank bound on the actual homogeneous symbol bounds the actual quartic
symbol space. No rank of a surrogate matrix appears in the statement. -/
theorem finrank_Z_four_le
    (hrank : 948 ≤ finrank K (LinearMap.range (symbol (K := K) 4))) :
    finrank K (SymbolTail.Z (K := K) 4) ≤ 732 := by
  have hn := (symbol (K := K) 4).finrank_range_add_finrank_ker
  rw [finrank_faceBlock_four] at hn
  rw [finrank_Z_eq_kernel]
  omega

/-- The three opposite generators are independent as eleven-variable polynomials. -/
theorem oppositeGenerators_independent (l : Fin 4) :
    LinearIndependent K (OppositeDimensions.oppositeGenerators (K := K) l) :=
  (OppositeDimensions.oppositeBasis l).linearIndependent.map'
    (DirectionLink.oppositeSpan l).subtype (Submodule.ker_subtype _)

/-- Opposite generators supply an injective three-variable polynomial substitution. -/
theorem opposite_aeval_injective (l : Fin 4) :
    Function.Injective (aeval (R := K) (OppositeDimensions.oppositeGenerators (K := K) l)) :=
  aeval_injective_of_independent _ (OppositeDimensions.oppositeGenerators_homogeneous l)
    (oppositeGenerators_independent l)

/-- The actual opposite presentation is injective in every degree. -/
theorem oppositePresentation_injective (d : ℕ) :
    Function.Injective (OppositeDimensions.oppositePresentation (K := K) d) := by
  intro p q he
  change WitnessIntersection.toFaces (fun l =>
    aeval (OppositeDimensions.oppositeGenerators l) (p l).val) =
      WitnessIntersection.toFaces (fun l =>
        aeval (OppositeDimensions.oppositeGenerators l) (q l).val) at he
  have h := WitnessIntersection.toFaces_injective he
  funext l
  apply Subtype.ext
  exact opposite_aeval_injective l (congrFun h l)

/-- The actual opposite space has its full homogeneous dimension in every degree. -/
theorem finrank_O (d : ℕ) :
    finrank K (WitnessIntersection.O (K := K) d) = 4 * Nat.choose (d + 2) 2 := by
  rw [← OppositeDimensions.range_oppositePresentation,
    LinearMap.finrank_range_of_inj (oppositePresentation_injective d),
    Module.finrank_pi_fintype]
  simp [AmbientBlocks.finrank_homogeneous, show 3 + d - 1 = d + 2 by omega,
    Nat.choose_symm_of_eq_add (show d + 2 = d + 2 from rfl)]

/-- In particular, the actual opposite quartics have dimension sixty. -/
theorem finrank_O_four : finrank K (WitnessIntersection.O (K := K) 4) = 60 := by
  simpa [Nat.choose] using finrank_O (K := K) 4

/-- Restrict a genuine homogeneous ambient cycle to the actual global star. -/
def ambientToB (d : ℕ) : AmbientBlocks.ambientKernel (K := K) d →ₗ[K]
    WitnessBoundary.B (K := K) d :=
  ((evaluateBlock d).comp (FourthRestriction.leadingRestriction d)).codRestrict _ (by
    intro p
    have he : evaluateBlock d (FourthRestriction.leadingRestriction d p) =
        fun f => BoundaryProlongation.restriction WitnessTangent.dx
          (BoundaryJetInjection.blockPolynomials d p) f := by
      funext f
      change aeval (WebSymbols.linearPart f) _ = _
      rw [show WebSymbols.linearPart (K := K) f =
        CubicRestriction.freeLinear
          (BoundaryProlongation.slopeMatrix WitnessTangent.dx) f from
            funext (CubicRestriction.jet_pi_eq_freeLinear _
              WitnessBoundary.linearIdentification f)]
      exact FourthRestriction.leadingRestriction_reconstruction d p f
    change evaluateBlock d (FourthRestriction.leadingRestriction d p) ∈ WitnessBoundary.B d
    rw [he]
    exact WitnessBoundary.restriction_mem_B (FourthRestriction.blockPolynomials_cycle d p))

/-- Semantic W injectivity makes the ambient-to-boundary map injective in the tail. -/
theorem ambientToB_injective
    (hW : Function.Injective (JetRestriction.W (K := K)))
    {d : ℕ} (hd : 3 ≤ d) : Function.Injective (ambientToB (K := K) d) := by
  intro p q he
  apply FourthRestriction.leadingRestriction_injective hW hd
  exact evaluateBlock_injective d (congrArg Subtype.val he)

/-- Boundary spaces are finite dimensional, as subspaces of the actual symbols. -/
instance boundaryFinite (d : ℕ) : Module.Finite K (WitnessBoundary.B (K := K) d) :=
  Module.Finite.of_injective (Submodule.inclusion (SymbolTail.B_le_Z d))
    (Submodule.inclusion_injective _)

/-- The 696-dimensional ambient quartic cycle space injects into actual boundaries. -/
theorem finrank_B_four_ge
    (hW : Function.Injective (JetRestriction.W (K := K))) :
    696 ≤ finrank K (WitnessBoundary.B (K := K) 4) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (ambientToB_injective hW (d := 4) (by decide))
  simpa only [AmbientBlocks.finrank_ambientKernel_four] using h

/-- The cubic intersection input gives exactly twenty-four quartic intersection
 dimensions via the committed all-degree intersection theorem. -/
theorem finrank_B_inf_O_four
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3) :
    finrank K ↥(WitnessBoundary.B (K := K) 4 ⊓ WitnessIntersection.O 4) = 24 := by
  rw [WitnessIntersection.B_inf_O_eq_D_of_cubic hcubic (by decide : 3 ≤ 4)]
  exact OppositeDimensions.finrank_D (by decide : 2 ≤ 4)

/-- The actual boundary-plus-opposite quartics have at least 732 dimensions. -/
theorem finrank_sup_four_ge
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3) :
    732 ≤ finrank K ↥(WitnessBoundary.B (K := K) 4 ⊔ WitnessIntersection.O 4) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (WitnessBoundary.B (K := K) 4) (WitnessIntersection.O 4)
  rw [finrank_B_inf_O_four hcubic, finrank_O_four] at h
  have hb := finrank_B_four_ge hW
  omega

/-- Actual quartic symbol equality from the three finite semantic inputs. -/
theorem quartic_eq
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hrank : 948 ≤ finrank K (LinearMap.range (symbol (K := K) 4))) :
    SymbolTail.Z (K := K) 4 = WitnessBoundary.B 4 ⊔ WitnessIntersection.O 4 := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (SymbolTail.sup_le_Z 4)
  exact (finrank_Z_four_le hrank).trans (finrank_sup_four_ge hW hcubic)

/-- The upper and lower bounds give the exact actual quartic symbol dimension. -/
theorem finrank_Z_four
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hrank : 948 ≤ finrank K (LinearMap.range (symbol (K := K) 4))) :
    finrank K (SymbolTail.Z (K := K) 4) = 732 := by
  apply Nat.le_antisymm (finrank_Z_four_le hrank)
  exact (finrank_sup_four_ge hW hcubic).trans
    (Submodule.finrank_mono (SymbolTail.sup_le_Z 4))

/-- The actual quartic boundary dimension is exactly the ambient dimension. -/
theorem finrank_B_four
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hrank : 948 ≤ finrank K (LinearMap.range (symbol (K := K) 4))) :
    finrank K (WitnessBoundary.B (K := K) 4) = 696 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (WitnessBoundary.B (K := K) 4) (WitnessIntersection.O 4)
  rw [← quartic_eq hW hcubic hrank, finrank_Z_four hW hcubic hrank,
    finrank_B_inf_O_four hcubic, finrank_O_four] at h
  omega

/-- The lower rank bound is sharp for the actual homogeneous quartic symbol. -/
theorem finrank_symbol_four
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hrank : 948 ≤ finrank K (LinearMap.range (symbol (K := K) 4))) :
    finrank K (LinearMap.range (symbol (K := K) 4)) = 948 := by
  have h := (symbol (K := K) 4).finrank_range_add_finrank_ker
  rw [finrank_faceBlock_four, ← finrank_Z_eq_kernel, finrank_Z_four hW hcubic hrank] at h
  omega

/-- The quartic containment needed by the constructive symbol-tail induction. -/
theorem quartic_le
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hrank : 948 ≤ finrank K (LinearMap.range (symbol (K := K) 4))) :
    SymbolTail.Z (K := K) 4 ≤ WitnessBoundary.B 4 ⊔ WitnessIntersection.O 4 :=
  (quartic_eq hW hcubic hrank).le

/-- All-degree equality now retains a quartic rank bound instead of assuming the
quartic containment that the dimension argument proves. -/
theorem symbol_tail_eq
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hrank : 948 ≤ finrank K (LinearMap.range (symbol (K := K) 4)))
    (d : ℕ) (hd : 4 ≤ d) :
    SymbolTail.Z (K := K) d = WitnessBoundary.B d ⊔ WitnessIntersection.O d :=
  SymbolTail.symbol_tail_eq hW hcubic (quartic_le hW hcubic hrank) d hd

end IntegrableSystems.Variational.VBKP.ConjH.QuarticBase
