module

public import IntegrableSystems.Variational.VBKP.ConjH.AmbientExact
public import IntegrableSystems.Variational.VBKP.ConjH.WitnessBoundary
public import IntegrableSystems.Variational.VBKP.ConjH.StarSymbol
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Local face polynomials and the actual homogeneous boundary space

`globalize` embeds the seven local face variables in the eleven star variables
by the first jets of the actual centered charts. Its injectivity follows from
the proved surjectivity of the seven-coordinate witness tangent projection.

The square symbol uses the actual nonlinear square restrictions. Composing
their first jets with the face first jets gives precisely the ambient tangent
rows, by the all-orders reconstruction identity. Unique square incidence then
identifies the globalized square symbol with the restriction of `AmbientExact.D`.

Consequently membership in `WitnessBoundary.B d` is equivalent to existence of
a degree-d homogeneous local square primitive. The forward implication uses
the ambient polynomial contraction and injectivity of `globalize`; the reverse
implication checks square support and signed cancellation directly. Neither
direction assumes a finite rank certificate or any lifting criterion.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.LocalBoundary

noncomputable section

open MvPolynomial Finset

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluate each local face polynomial on its actual seven linear chart jets. -/
def globalize : WebSymbols.FacePolynomials K →ₗ[K] WitnessBoundary.StarTuple K where
  toFun h f := aeval (R := K) (WebSymbols.linearPart (K := K) f) (h f)
  map_add' h k := by
    funext f
    exact map_add (aeval (R := K) _) _ _
  map_smul' c h := by
    funext f
    exact map_smul (aeval (R := K) _) c (h f)

omit [CharZero K] in
/-- Componentwise evaluation formula for the local-to-star map. -/
theorem globalize_apply (h : WebSymbols.FacePolynomials K) (f : Fin 8) :
    globalize h f = aeval (R := K) (WebSymbols.linearPart (K := K) f) (h f) := rfl

omit [CharZero K] in
/-- The actual first jet at an ambient vertex is the committed tangent row. -/
theorem jet_one_x (v : Fin 16) :
    HomogeneousJets.jet 1 (MaskCharts.x (K := K) v) =
      ChartEntries.cast (ChartEntries.linear v) := by
  apply MvPolynomial.coe_injective
  rw [HomogeneousJets.coe_jet, ChartEntries.x_component_one]
  rfl

omit [CharZero K] in
/-- Local face coordinates retain the increasing local masks zero through six. -/
theorem linearPart_eq_row (f : Fin 8) (i : Fin 7) :
    WebSymbols.linearPart (K := K) f i =
      ChartEntries.cast (ChartEntries.linear (MaskCharts.faceMask f i.castSucc)) :=
  jet_one_x _

omit [CharZero K] in
/-- Evaluation of each local linear coordinate is the actual tangent projection. -/
theorem eval_linearPart (f : Fin 8) (t : Fin 11 → K) (i : Fin 7) :
    aeval (R := K) t (WebSymbols.linearPart (K := K) f i) = WitnessTangent.localSeven f t i := by
  rw [linearPart_eq_row]
  exact WitnessTangent.eval_cast_linear t _

omit [CharZero K] in
/-- Ordinary polynomial evaluation commutes with the actual local projection. -/
theorem eval_globalize (h : WebSymbols.FacePolynomials K) (f : Fin 8)
    (t : Fin 11 → K) :
    aeval (R := K) t (globalize h f) = aeval (R := K) (WitnessTangent.localSeven f t) (h f) := by
  rw [globalize_apply, comp_aeval_apply]
  simp_rw [eval_linearPart]

/-- The linear face pullback is injective because its tangent projection is onto. -/
theorem face_aeval_injective (f : Fin 8) :
    Function.Injective (aeval (R := K) (WebSymbols.linearPart (K := K) f)) := by
  intro p q hpq
  apply MvPolynomial.funext
  intro y
  obtain ⟨t, ht⟩ := WitnessTangent.localSeven_surjective (K := K) f y
  have h := congrArg (fun p : MvPolynomial (Fin 11) K => aeval (R := K) t p) hpq
  simp only [comp_aeval_apply] at h
  simp_rw [eval_linearPart, ht] at h
  exact h

/-- Local face polynomials are faithfully represented in common star coordinates. -/
theorem globalize_injective : Function.Injective (globalize (K := K)) := by
  intro h k heq
  funext f
  exact face_aeval_injective f (congrFun heq f)

/-- Equality of globalized face tuples is exactly equality of the local tuples. -/
theorem globalize_eq_iff (h k : WebSymbols.FacePolynomials K) :
    globalize h = globalize k ↔ h = k :=
  globalize_injective.eq_iff

omit [CharZero K] in
/-- Globalization preserves the homogeneous degree componentwise. -/
theorem globalize_homogeneous {d : ℕ} {h : WebSymbols.FacePolynomials K}
    (hh : ∀ f, (h f).IsHomogeneous d) (f : Fin 8) :
    (globalize h f).IsHomogeneous d :=
  WebSymbols.linearEval_homogeneous (MaskCharts.pi f) (hh f)

omit [CharZero K] in
/-- The actual closure symbol is signed summation after globalization. -/
theorem s_eq_signed_globalize (h : WebSymbols.FacePolynomials K) :
    WebSymbols.s h = ∑ f, MaskCharts.faceSign (K := K) f • globalize h f := rfl

omit [CharZero K] in
/-- Ambient linear restriction uses exactly the same actual first-jet rows. -/
theorem restriction_eq_aeval (P : AmbientExact.FacePolynomials K) (f : Fin 8) :
    BoundaryProlongation.restriction WitnessTangent.dx P f =
      aeval (R := K) (fun i => ChartEntries.cast (ChartEntries.linear (MaskCharts.faceMask f i)))
        (P f) := by
  unfold BoundaryProlongation.restriction NormalPowers.ambientRestriction
  apply congrArg (fun u : Fin 8 → MvPolynomial (Fin 11) K => aeval (R := K) u (P f))
  funext i
  exact WitnessBoundary.linearCoordinates_eq_cast _

/-- Reconstruction of centered charts identifies the composed square first jet. -/
theorem square_first_jet_comp (f : Fin 8) (k : Fin 6) (i : Fin 4) :
    aeval (R := K) (WebSymbols.linearPart (K := K) f)
      (HomogeneousJets.jet 1 (SquarePullbacks.squareEntries (K := K) f k i)) =
        ChartEntries.cast
          (ChartEntries.linear (MaskCharts.faceMask f (SquarePullbacks.slotMask k i))) := by
  have hj := HomogeneousJets.jet_substAlgHom_leading
    (MaskCharts.pi (K := K) f) (MaskCharts.pi_constant f)
    (SquarePullbacks.squareEntries f k i) (d := 1)
    (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
      (SquarePullbacks.squareEntries_constant f k i))
  change HomogeneousJets.jet 1
    (MaskCharts.piPull f (MaskCharts.rho f (SquarePullbacks.slotMask k i))) = _ at hj
  rw [MaskCharts.rho_comp_pi, jet_one_x] at hj
  exact hj.symm

/-- Composition of square and face symbols is ambient square renaming followed
by actual tangent restriction. This identity holds for every polynomial. -/
theorem square_eval_comp (f : Fin 8) (k : Fin 6) (p : MvPolynomial (Fin 4) K) :
    aeval (R := K) (WebSymbols.linearPart (K := K) f)
      (WebSymbols.linearEval (SquarePullbacks.squareEntries f k) p) =
      aeval (R := K) (fun i => ChartEntries.cast (ChartEntries.linear (MaskCharts.faceMask f i)))
        (rename (SquarePullbacks.slotMask k) p) := by
  change aeval (R := K) (WebSymbols.linearPart (K := K) f)
    (aeval (R := K) (fun i => HomogeneousJets.jet 1 (SquarePullbacks.squareEntries f k i)) p) = _
  rw [comp_aeval_apply, aeval_rename]
  simp_rw [square_first_jet_comp]
  rfl

omit [CharZero K] in
/-- A common square has exactly its two declared face-slot occurrences. -/
theorem incidence_sum (f : Fin 8) (q : Fin 24)
    (v : Fin 8 → Fin 6 → MvPolynomial (Fin 8) K) :
    (∑ k : Fin 6, if StarSymbol.squareIndex f k = q then v f k else 0) =
      (if f = SquarePullbacks.firstFace q then
        v (SquarePullbacks.firstFace q) (SquarePullbacks.firstSlot q) else 0) +
      (if f = SquarePullbacks.secondFace q then
        v (SquarePullbacks.secondFace q) (SquarePullbacks.secondSlot q) else 0) := by
  classical
  have hsplit : ∀ k : Fin 6,
      (if StarSymbol.squareIndex f k = q then v f k else 0) =
        (if f = SquarePullbacks.firstFace q ∧ k = SquarePullbacks.firstSlot q
          then v f k else 0) +
        (if f = SquarePullbacks.secondFace q ∧ k = SquarePullbacks.secondSlot q
          then v f k else 0) := by
    intro k
    simp only [StarSymbol.squareIndex_eq_iff]
    have hne := SquarePullbacks.incident_faces_ne q
    by_cases h₁ : f = SquarePullbacks.firstFace q ∧ k = SquarePullbacks.firstSlot q
    · have h₂ : ¬(f = SquarePullbacks.secondFace q ∧
          k = SquarePullbacks.secondSlot q) := fun h => hne (h₁.1.symm.trans h.1)
      rw [ite_eq_left (Or.inl h₁), ite_eq_left h₁, ite_eq_right h₂, add_zero]
    · by_cases h₂ : f = SquarePullbacks.secondFace q ∧ k = SquarePullbacks.secondSlot q
      · rw [ite_eq_left (Or.inr h₂), ite_eq_right h₁, ite_eq_left h₂, zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨h₁, h₂⟩), ite_eq_right h₁,
          ite_eq_right h₂, add_zero]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : f = SquarePullbacks.firstFace q
    · subst f; simp
    · simp [h]
  · by_cases h : f = SquarePullbacks.secondFace q
    · subst f; simp
    · simp [h]

omit [CharZero K] in
/-- The ambient differential can equally be indexed by the six local slots. -/
theorem ambient_D_apply_slots (p : AmbientExact.SquarePolynomials K) (f : Fin 8) :
    AmbientExact.D p f = ∑ k : Fin 6,
      SquarePullbacks.slotSign (K := K) k •
        rename (SquarePullbacks.slotMask k) (p (StarSymbol.squareIndex f k)) := by
  classical
  unfold AmbientExact.D
  have hi := fun q => incidence_sum f q (fun _ k =>
    SquarePullbacks.slotSign (K := K) k • rename (SquarePullbacks.slotMask k) (p q))
  simp_rw [← hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

/-- The actual local square symbol globalizes to restriction of the ambient
square differential, with the same indices, signs and increasing mask order. -/
theorem globalize_squareSymbol (p : WebSymbols.SquarePolynomials K) (f : Fin 8) :
    globalize (WebSymbols.squareSymbol StarSymbol.starData p) f =
      BoundaryProlongation.restriction WitnessTangent.dx (AmbientExact.D p) f := by
  rw [globalize_apply, restriction_eq_aeval, ambient_D_apply_slots]
  change aeval (R := K) (WebSymbols.linearPart (K := K) f)
    (∑ k : Fin 6, SquarePullbacks.slotSign (K := K) k •
      WebSymbols.linearEval (SquarePullbacks.squareEntries f k)
        (p (StarSymbol.squareIndex f k))) = _
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [square_eval_comp]

/-- Ambient homogeneous exactness gives a homogeneous square lift of every
globalized boundary member. No finite injectivity input is needed. -/
theorem exists_square_of_globalize_mem_B {d : ℕ} {h : WebSymbols.FacePolynomials K}
    (hb : globalize h ∈ WitnessBoundary.B d) :
    ∃ p : WebSymbols.SquarePolynomials K,
      (∀ q, (p q).IsHomogeneous d) ∧ WebSymbols.squareSymbol StarSymbol.starData p = h := by
  obtain ⟨P, hP, hr⟩ := WitnessBoundary.mem_B_iff.mp hb
  have hz : AmbientExact.signedSum P = 0 := by
    simpa only [AmbientExact.signedSum, AmbientCancellation.signedSum] using
      BoundaryProlongation.cycle_signedSum hP
  obtain ⟨p, hp, hDp⟩ := AmbientExact.homogeneous_ambient_exact d P hP.1 hz
  refine ⟨p, hp, globalize_injective ?_⟩
  funext f
  rw [globalize_squareSymbol]
  have he : AmbientExact.D p = P := funext hDp
  rw [he, hr f]

/-- Every local square parametrization is supported on one coordinate square. -/
theorem slotMask_inSquare (k : Fin 6) :
    FacePrimitiveSupport.InSquare (univ.image (SquarePullbacks.slotMask k)) := by
  revert k
  decide

omit [CharZero K] in
/-- Renaming a four-variable polynomial to any local square gives square support. -/
theorem squareSupported_slot (k : Fin 6) (p : MvPolynomial (Fin 4) K) :
    FacePrimitiveSupport.SquareSupported (rename (SquarePullbacks.slotMask k) p) := by
  intro m hm
  apply (slotMask_inSquare k).mono
  intro i hi
  have hv : i ∈ (rename (SquarePullbacks.slotMask k) p).vars :=
    (mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩
  obtain ⟨j, _, hj⟩ := mem_vars_rename (SquarePullbacks.slotMask k) p hv
  exact mem_image.mpr ⟨j, mem_univ j, hj⟩

omit [CharZero K] in
/-- The ambient square differential has actual square support on every face. -/
theorem ambient_D_squareSupported (p : AmbientExact.SquarePolynomials K) (f : Fin 8) :
    FacePrimitiveSupport.SquareSupported (AmbientExact.D p f) := by
  rw [ambient_D_apply_slots]
  apply BoundaryProlongation.squareSupported_sum
  intro k _
  exact BoundaryProlongation.squareSupported_smul (squareSupported_slot k _) _

omit [CharZero K] in
/-- Homogeneous square potentials give actual square-supported ambient cycles. -/
theorem ambient_D_cycle {d : ℕ} {p : AmbientExact.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    BoundaryProlongation.Cycle d (AmbientExact.D p) := by
  apply BoundaryProlongation.cycle_of_signedSum (AmbientExact.D_homogeneous hp)
    (ambient_D_squareSupported p)
  simpa only [AmbientExact.signedSum, AmbientCancellation.signedSum] using
    AmbientExact.signedSum_D p

/-- A homogeneous actual local square symbol belongs to the ambient boundary space. -/
theorem globalize_squareSymbol_mem_B {d : ℕ} {p : WebSymbols.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    globalize (WebSymbols.squareSymbol StarSymbol.starData p) ∈ WitnessBoundary.B d := by
  exact WitnessBoundary.mem_B_iff.mpr
    ⟨AmbientExact.D p, ambient_D_cycle hp, fun f => (globalize_squareSymbol p f).symm⟩

/-- The global boundary definition and the actual local homogeneous square image
agree in every degree, including degree zero. -/
theorem globalize_mem_B_iff {d : ℕ} (h : WebSymbols.FacePolynomials K) :
    globalize h ∈ WitnessBoundary.B d ↔
      ∃ p : WebSymbols.SquarePolynomials K,
        (∀ q, (p q).IsHomogeneous d) ∧ WebSymbols.squareSymbol StarSymbol.starData p = h := by
  constructor
  · exact exists_square_of_globalize_mem_B
  · rintro ⟨p, hp, rfl⟩
    exact globalize_squareSymbol_mem_B hp

end

end IntegrableSystems.Variational.VBKP.ConjH.LocalBoundary
