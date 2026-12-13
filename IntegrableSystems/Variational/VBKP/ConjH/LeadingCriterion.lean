module

public import IntegrableSystems.Variational.VBKP.ConjH.SymbolTail
public import IntegrableSystems.Variational.VBKP.ConjH.LocalBoundary
public import IntegrableSystems.Variational.VBKP.ConjH.OppositeDimensions

/-!
# The actual leading-degree criterion from the finite inputs

The sum of the actual homogeneous face polynomial spaces is exactly the
image of the signed local symbol. The proof uses homogeneous preimages under
the seven linear chart coordinates and the squares of the actual face signs.

The quartic leading criterion therefore gives the degree-four opposite
obstruction kernel. The committed derivative-error argument propagates that
kernel to every higher degree. For a symbol cocycle, the committed symbol tail
then splits its globalization into an ambient boundary and an opposite tuple.
Subtracting a local boundary representative preserves vanishing of the
projected first correction, so the opposite tuple is a power tuple and hence
also a boundary. Finally the committed local boundary equivalence supplies
the required homogeneous square primitive.

The remaining inputs are stated explicitly: injectivity of the semantic W
map, cubic intersection containment, quartic symbol containment, the quartic
leading criterion, and the opposite correction formula with quadratic factors.
The correction formula only describes homogeneous representatives of opposite
tuples and their actual first corrections. It assumes no obstruction kernel
or lifting conclusion. This module concerns the fixed rational star.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.LeadingCriterion

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- Homogeneous local face tuples, with local masks zero through six. -/
def localSpace (d : ℕ) : Submodule K (WebSymbols.FacePolynomials K) :=
  Submodule.pi Set.univ (fun _ => homogeneousSubmodule (Fin 7) K d)

omit [CharZero K] in
/-- Local homogeneous-space membership is componentwise homogeneity. -/
theorem mem_localSpace {d : ℕ} {h : WebSymbols.FacePolynomials K} :
    h ∈ localSpace d ↔ ∀ f, (h f).IsHomogeneous d := by
  simp only [localSpace, Submodule.mem_pi, Set.mem_univ, forall_const,
    mem_homogeneousSubmodule]

/-- The seven actual linear chart coordinates span the full face space. -/
theorem linearPart_span (f : Fin 8) :
    Submodule.span K (Set.range (WebSymbols.linearPart (K := K) f)) =
      DirectionLink.faceSpan f := by
  rw [DirectionLink.faceSpan_eq_seven]
  exact congrArg (fun b : Fin 7 → MvPolynomial (Fin 11) K =>
    Submodule.span K (Set.range b)) (funext (SymbolTail.linearPart_eq_tangent f))

/-- Every homogeneous actual face polynomial has a homogeneous local preimage. -/
theorem exists_local_face {d : ℕ} {f : Fin 8} {p : MvPolynomial (Fin 11) K}
    (hp : p ∈ OppositeIntersection.polynomialSpace (DirectionLink.faceSpan f) d) :
    ∃ q : MvPolynomial (Fin 7) K, q.IsHomogeneous d ∧
      aeval (WebSymbols.linearPart f) q = p := by
  rw [OppositeDimensions.polynomialSpace_eq_map _ (WebSymbols.linearPart f)
    (fun i => HomogeneousJets.jet_homogeneous 1 (MaskCharts.pi f i))
    (linearPart_span f) d] at hp
  exact hp

omit [CharZero K] in
/-- A local tuple supported on one slot cancels that slot's sign twice. -/
theorem s_single_signed (f : Fin 8) (q : MvPolynomial (Fin 7) K) :
    WebSymbols.s (Pi.single f (MaskCharts.faceSign (K := K) f • q)) =
      aeval (WebSymbols.linearPart f) q := by
  classical
  rw [WebSymbols.s_apply, Finset.sum_eq_single f]
  · simp only [Pi.single_eq_same, map_smul, smul_smul, MaskCharts.faceSign_sq, one_smul]
  · intro g _ hgf
    simp only [Pi.single_eq_of_ne hgf, map_zero, smul_zero]
  · simp

omit [CharZero K] in
/-- Every homogeneous local symbol lies in the sum of the actual face spaces. -/
theorem s_mem_faceSum {d : ℕ} {h : WebSymbols.FacePolynomials K}
    (hh : ∀ f, (h f).IsHomogeneous d) :
    WebSymbols.s h ∈ OppositeIntersection.faceSum (DirectionLink.faceSpan (K := K)) d := by
  rw [WebSymbols.s_apply]
  exact Submodule.sum_mem _ (fun f _ => Submodule.smul_mem _ _
    (OppositeIntersection.mem_faceSum f (SymbolTail.evaluate_mem_polynomialSpace hh f)))

/-- The actual face sum is the image of the signed homogeneous local symbol. -/
theorem faceSum_eq_map (d : ℕ) :
    OppositeIntersection.faceSum (DirectionLink.faceSpan (K := K)) d =
      (localSpace d).map WebSymbols.s := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro f p hp
    obtain ⟨q, hq, he⟩ := exists_local_face hp
    refine ⟨Pi.single f (MaskCharts.faceSign (K := K) f • q), ?_, ?_⟩
    · apply mem_localSpace.mpr
      intro g
      by_cases hg : g = f
      · subst g
        simp only [Pi.single_eq_same]
        exact (homogeneousSubmodule (Fin 7) K d).smul_mem (MaskCharts.faceSign f) hq
      · simpa only [Pi.single_eq_of_ne hg] using
          (isHomogeneous_zero (σ := Fin 7) (R := K) d)
    · exact (s_single_signed f q).trans he
  · rintro p ⟨h, hh, rfl⟩
    exact s_mem_faceSum (mem_localSpace.mp hh)

/-- Membership in the face sum provides an actual homogeneous local symbol preimage. -/
theorem mem_faceSum_iff {d : ℕ} {p : MvPolynomial (Fin 11) K} :
    p ∈ OppositeIntersection.faceSum (DirectionLink.faceSpan (K := K)) d ↔
      ∃ h : WebSymbols.FacePolynomials K,
        (∀ f, (h f).IsHomogeneous d) ∧ WebSymbols.s h = p := by
  rw [faceSum_eq_map]
  constructor
  · rintro ⟨h, hh, he⟩
    exact ⟨h, mem_localSpace.mp hh, he⟩
  · rintro ⟨h, hh, he⟩
    exact ⟨h, mem_localSpace.mpr hh, he⟩

/-- Opposite face spans exhaust all linear star forms, in the actual slot order. -/
theorem opposite_span (l : Fin 4) :
    homogeneousSubmodule (Fin 11) K 1 ≤
      DirectionLink.faceSpan (OppositeIntersection.minusFace l) ⊔
        DirectionLink.faceSpan (OppositeIntersection.plusFace l) := by
  simp_rw [OppositeDimensions.faceSpan_eq_F]
  exact TangentPolynomialSpaces.opposite_span WitnessTangent.dx
    WitnessTangent.dx_injective WitnessTangent.slope WitnessTangent.slope_ne_zero
    WitnessTangent.tangentEquations l

omit [CharZero K] in
/-- Globalized opposite representatives are closed for the actual local symbol. -/
theorem s_eq_zero_of_globalize_toFaces {h : WebSymbols.FacePolynomials K}
    {p : OppositeIntersection.Tuple K}
    (he : LocalBoundary.globalize h = WitnessIntersection.toFaces p) :
    WebSymbols.s h = 0 := by
  change SymbolTail.signedSum (LocalBoundary.globalize h) = 0
  rw [he]
  exact SymbolTail.signedSum_toFaces p

section Correction

variable
    (hcubic : WitnessBoundary.B (K := K) 3 ⊓ WitnessIntersection.O 3 ≤
      WitnessIntersection.D 3)
    (hfour : ∀ h k : WebSymbols.FacePolynomials K,
      (∀ f, (h f).IsHomogeneous 4) → (∀ f, (k f).IsHomogeneous 5) →
      WebSymbols.s h = 0 → WebSymbols.c h = -WebSymbols.s k →
      LocalBoundary.globalize h ∈ WitnessBoundary.B 4)
    (Δ : Fin 4 → Fin 3 → MvPolynomial (Fin 11) K)
    (w : Fin 4 → Fin 3 → Fin 11 → K)
    (hformula : ∀ d (p : OppositeIntersection.Tuple K),
      p ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d →
      ∃ h : WebSymbols.FacePolynomials K,
        (∀ f, (h f).IsHomogeneous d) ∧
        LocalBoundary.globalize h = WitnessIntersection.toFaces p ∧
        WebSymbols.c h = OppositeIntersection.correction Δ w p)

include hcubic hfour hformula

/-- The quartic local criterion gives the base opposite obstruction kernel. -/
theorem quartic_obstruction_kernel (p : OppositeIntersection.Tuple K)
    (hp : p ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan 4)
    (hc : OppositeIntersection.correction Δ w p ∈
      OppositeIntersection.faceSum DirectionLink.faceSpan 5) :
    p ∈ OppositeIntersection.powerTuples SixDirections.u 4 := by
  obtain ⟨h, hh, he, hcorr⟩ := hformula 4 p hp
  obtain ⟨k, hk, hsk⟩ := mem_faceSum_iff.mp hc
  have hb : WitnessIntersection.toFaces p ∈ WitnessBoundary.B 4 := by
    rw [← he]
    apply hfour h (-k) hh (fun f => (hk f).neg)
      (s_eq_zero_of_globalize_toFaces he)
    simpa only [map_neg, neg_neg] using hcorr.trans hsk.symm
  have hD : WitnessIntersection.toFaces p ∈ WitnessIntersection.D 4 := by
    rw [← WitnessIntersection.B_inf_O_eq_D_of_cubic hcubic (by omega)]
    exact ⟨hb, WitnessIntersection.toFaces_mem_O_iff.mpr hp⟩
  obtain ⟨q, hq, heq⟩ := WitnessIntersection.mem_D_iff.mp hD
  exact WitnessIntersection.toFaces_injective heq ▸ hq

/-- The actual opposite obstruction kernel in every degree at least four. -/
theorem opposite_obstruction_kernel
    (hΔ : ∀ l k, (Δ l k).IsHomogeneous 2)
    {d : ℕ} (hd : 4 ≤ d) {p : OppositeIntersection.Tuple K}
    (hp : p ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d)
    (hc : OppositeIntersection.correction Δ w p ∈
      OppositeIntersection.faceSum DirectionLink.faceSpan (d + 1)) :
    p ∈ OppositeIntersection.powerTuples SixDirections.u d := by
  exact OppositeIntersection.opposite_obstruction_kernel
    DirectionLink.faceSpan_le_homogeneous (fun _ => le_rfl) opposite_span
    SixDirections.u_homogeneous SixDirections.linearIndependent_squares Δ hΔ w
    (quartic_obstruction_kernel hcubic hfour Δ w hformula) hd hp hc

/-- The actual homogeneous leading criterion, with the finite and geometric
inputs exposed. The conclusion is the local homogeneous square-symbol lift. -/
theorem leadingDegreeCriterion
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hquartic : SymbolTail.Z (K := K) 4 ≤ WitnessBoundary.B 4 ⊔ WitnessIntersection.O 4)
    (hΔ : ∀ l k, (Δ l k).IsHomogeneous 2) :
    WebSymbols.LeadingDegreeCriterion (StarSymbol.starData (K := K)) := by
  intro d hd h hh hclosed hnext
  obtain ⟨k, hk, hck⟩ := hnext
  obtain ⟨b, hb, o, ho, hsum⟩ := SymbolTail.exists_boundary_add_opposite
    hW hcubic hquartic (by omega) hh hclosed
  obtain ⟨p, hp, hpo⟩ := WitnessIntersection.mem_O_iff.mp ho
  obtain ⟨a, ha, hea, hca⟩ := hformula d p hp
  have hglobal : LocalBoundary.globalize h = b + LocalBoundary.globalize a := by
    exact hsum.symm.trans (congrArg (b + ·) (hpo.symm.trans hea.symm))
  have hboundary : LocalBoundary.globalize (h - a) ∈ WitnessBoundary.B d := by
    rw [map_sub, hglobal, add_sub_cancel_right]
    exact hb
  obtain ⟨q, hq, hqeq⟩ := LocalBoundary.exists_square_of_globalize_mem_B hboundary
  have hlocal : h = WebSymbols.squareSymbol StarSymbol.starData q + a := by
    rw [hqeq, sub_add_cancel]
  obtain ⟨t, ht, hst⟩ := StarSymbol.c_squareSymbol_mem_next_image hq
  have hch : WebSymbols.c h ∈
      OppositeIntersection.faceSum DirectionLink.faceSpan (d + 1) := by
    rw [hck]
    exact neg_mem (s_mem_faceSum hk)
  have hcb : WebSymbols.c (WebSymbols.squareSymbol StarSymbol.starData q) ∈
      OppositeIntersection.faceSum DirectionLink.faceSpan (d + 1) := by
    rw [← hst]
    exact s_mem_faceSum ht
  have hcp : OppositeIntersection.correction Δ w p ∈
      OppositeIntersection.faceSum DirectionLink.faceSpan (d + 1) := by
    have he : OppositeIntersection.correction Δ w p =
        WebSymbols.c h - WebSymbols.c (WebSymbols.squareSymbol StarSymbol.starData q) := by
      rw [hlocal, map_add, add_sub_cancel_left, hca]
    rw [he]
    exact sub_mem hch hcb
  have hpD := opposite_obstruction_kernel hcubic hfour Δ w hformula hΔ (by omega) hp hcp
  have haB : LocalBoundary.globalize a ∈ WitnessBoundary.B d := by
    rw [hea]
    exact WitnessIntersection.D_le_B d ⟨p, hpD, rfl⟩
  apply LocalBoundary.exists_square_of_globalize_mem_B
  rw [hglobal]
  exact add_mem hb haB

end Correction

end IntegrableSystems.Variational.VBKP.ConjH.LeadingCriterion
