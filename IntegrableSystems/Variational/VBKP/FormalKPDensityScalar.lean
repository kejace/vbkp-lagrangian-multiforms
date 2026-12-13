module

public import IntegrableSystems.Variational.VBKP.FormalKPPrimitiveIntegration
import all IntegrableSystems.Variational.VBKP.KPCurlGluing

/-!
# The scalar of the bare concrete KP density decomposition

A difference of antipodal second derivatives on the first face annihilates
jointly active square coboundaries, constants, and equation-square multiples.
Its value on the reference primitive is a nonzero product of pair parameters.
Thus the density identity itself determines the scalar, without retaining any
auxiliary derivative representatives or their decomposition witnesses.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace FormalKPDensityScalar

open Finset MvPowerSeries FormalOctahedron FormalKP FormalKPPrimitive

variable {K : Type*} [Field K] [CharZero K]

/-- An antipodal mixed Hessian entry in normalized local variables. -/
def antiJet (P : Series K) (i : Fin 6) : K :=
  constantCoeff (pderiv (UniversalSymbol.octBar i) (pderiv i P))

/-- The difference of two antipodal entries kills the common normal square. -/
def localProbe : Series K →ₗ[K] K where
  toFun P := antiJet P 0 - antiJet P 3
  map_add' P Q := by simp [antiJet, map_add]; ring
  map_smul' a P := by
    simp [antiJet, Derivation.map_smul, constantCoeff_smul, smul_eq_mul, mul_sub]

/-- Apply the local probe after undoing the first face's diagonal scaling. -/
def probe : Ambient K →ₗ[K] K :=
  localProbe.comp (FormalKPCharts.retract 0).toLinearMap

/-- The concrete embedding and its retraction cancel before probing. -/
theorem probe_embed (P : Series K) :
    probe (FormalKPCharts.embed 0 P) = localProbe P := by
  simp [probe, FormalKPCharts.retract_embed]

omit [CharZero K] in
/-- The probe annihilates face constants. -/
theorem localProbe_C (b : K) : localProbe (C b) = 0 := by
  simp [localProbe, antiJet]

omit [CharZero K] in
/-- Ambient constants are also annihilated. -/
theorem probe_C (b : K) : probe (C b) = 0 := by
  change localProbe ((FormalKPCharts.retract 0) (C b)) = 0
  rw [show (FormalKPCharts.retract 0) (C b) = C b from
    (FormalKPCharts.retract 0).commutes b]
  exact localProbe_C b

omit [CharZero K] in
/-- Every antipodal Hessian entry of a normalized equation square has the same
value, including for arbitrary formal multipliers. -/
theorem antiJet_square {F : Series K} (hF : Normalized F)
    (g : Series K) (i : Fin 6) : antiJet (F ^ 2 * g) i = 2 * constantCoeff g := by
  simp [antiJet, pow_two, Derivation.leibniz, smul_eq_mul, hF.constant, hF.slope]
  ring

omit [CharZero K] in
/-- The local probe vanishes on the full equation-square ideal. -/
theorem localProbe_square {F : Series K} (hF : Normalized F) (g : Series K) :
    localProbe (F ^ 2 * g) = 0 := by
  simp [localProbe, antiJet_square hF]

/-- The ambient probe kills precisely the square remainder occurring in the
bare concrete density decomposition on its first face. -/
theorem probe_square (g : Series K) :
    probe ((FormalKPCharts.embed 0 (FormalKPCharts.data.equation 0)) ^ 2 *
      FormalKPCharts.embed 0 g) = 0 := by
  rw [← map_pow, ← map_mul, probe_embed]
  exact localProbe_square (FormalKPCharts.data.normalized 0) g

/-- No geometric square contains an antipodal pair of the first octahedron.
The finite check uses the binary slot convention, including its middle swap. -/
theorem square_excludes_antipodes :
    ∀ (t : TwoFace) (i : Fin 6),
      ¬ (vertex (slot 0 i) ∈ twoFaceVertices t ∧
        vertex (slot 0 (UniversalSymbol.octBar i)) ∈ twoFaceVertices t) := by
  unfold twoFaceVertices threeFaceVertices vertex slot kpFaceSlot orderedSlot
    UniversalSymbol.octBar
  decide +kernel

omit [CharZero K] in
/-- A square-supported series has no antipodal quadratic coefficient after
restriction and inverse scaling to the first face. -/
theorem retract_square_coeff (t : TwoFace) (P : Ambient K)
    (hP : StencilExactnessSeries.Supported (jointlyActive t) P) (i : Fin 6) :
    coeff (Finsupp.single i 1 + Finsupp.single (UniversalSymbol.octBar i) 1)
      (FormalKPCharts.retract 0 P) = 0 := by
  classical
  let d := Finsupp.single i 1 + Finsupp.single (UniversalSymbol.octBar i) 1
  have hi : i ∈ d.support := by
    simp [d, Finsupp.mem_support_iff, Finsupp.single_apply]
  have hj : UniversalSymbol.octBar i ∈ d.support := by
    simp [d, Finsupp.mem_support_iff, Finsupp.single_apply]
  have hz : coeff (d.embDomain (FormalKPCharts.slotEmbedding 0)) P = 0 := by
    by_contra hn
    have hs := hP _ hn
    have hmem (a : Fin 6) (ha : a ∈ d.support) :
        vertex (slot 0 a) ∈ jointlyActive t := by
      apply hs
      rw [Finsupp.support_embDomain]
      exact mem_map.mpr ⟨a, ha, rfl⟩
    have hsub : jointlyActive t ⊆ twoFaceVertices t := by
      intro v hv
      exact ⟨activeStencil_subset _ hv.1, activeStencil_subset _ hv.2⟩
    exact square_excludes_antipodes t i ⟨hsub (hmem i hi),
      hsub (hmem _ hj)⟩
  simp only [FormalKPCharts.retract, AlgHom.comp_apply, rescaleAlgHom_apply,
    coeff_rescale, coeff_killCompl]
  change _ * coeff (d.embDomain (FormalKPCharts.slotEmbedding 0)) P = 0
  rw [hz, mul_zero]

/-- Square support forces every antipodal second derivative at the origin to
vanish, with no hypothesis on the square's incidence with the first facet. -/
theorem antiJet_retract_square (t : TwoFace) (P : Ambient K)
    (hP : StencilExactnessSeries.Supported (jointlyActive t) P) (i : Fin 6) :
    antiJet (FormalKPCharts.retract 0 P) i = 0 := by
  rw [antiJet, ← coeff_zero_eq_constantCoeff_apply]
  simp only [coeff_pderiv, zero_add]
  rw [add_comm (Finsupp.single (UniversalSymbol.octBar i) 1),
    retract_square_coeff t P hP i]
  simp

/-- The scalar probe annihilates every allowed square term. -/
theorem probe_square_supported (t : TwoFace) (P : Ambient K)
    (hP : StencilExactnessSeries.Supported (jointlyActive t) P) : probe P = 0 := by
  change antiJet (FormalKPCharts.retract 0 P) 0 -
    antiJet (FormalKPCharts.retract 0 P) 3 = 0
  rw [antiJet_retract_square t P hP, antiJet_retract_square t P hP, sub_self]

/-- Consequently every jointly active horizontal coboundary is invisible to
the probe, with all incidence signs preserved. -/
theorem probe_boundary (m : TwoFace → Ambient K)
    (hm : ∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t))
    (f : ThreeFace) : probe (StencilExactnessSeries.boundaryTwo (K := K) m f) = 0 := by
  rw [StencilExactnessSeries.map_boundaryTwo]
  have hz : (fun t ↦ probe (m t)) = 0 := by
    funext t
    exact probe_square_supported t (m t) (hm t)
  change StencilExactnessSeries.boundaryTwo (K := K) (fun t ↦ probe (m t)) f = 0
  rw [hz]
  simp [StencilExactnessSeries.boundaryTwo, StencilExactnessSeries.pairValue]

omit [CharZero K] in
/-- The reference one-form has zero antipodal entries in its linear jet. -/
theorem reference_antipodal (k : Fin 3 → K) (i : Fin 6) :
    constantCoeff (pderiv (UniversalSymbol.octBar i) (reference k i)) = 0 := by
  fin_cases i <;>
    simp [reference, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
      UniversalSymbol.octBar, pair, UniversalSymbol.octPair, orderedSlot,
      Equiv.swap_apply_def, lnqGradMat]

/-- The second-jet functional detects any primitive realizing the normalized
reference modulo its equation. Its value does not depend on the primitive. -/
theorem localProbe_reference (D : CellData K) (f : Fin 8) (P : Series K)
    (hP : ∀ i, D.equation f ∣ pderiv i P - reference (D.kappa f) i) :
    localProbe P = D.kappa f 0 * D.kappa f 2 := by
  choose a ha using hP
  have he (i j : Fin 6) :
      constantCoeff (pderiv j (pderiv i P)) =
        constantCoeff (pderiv j (reference (D.kappa f) i)) + constantCoeff (a i) := by
    have h := congrArg (fun R : Series K ↦ constantCoeff (pderiv j R)) (ha i)
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      (D.normalized f).constant, (D.normalized f).slope, mul_one, zero_mul,
      zero_add] at h
    linear_combination h
  have hc := reference_curl (D.kappa f)
    (homogeneous_relation _ (D.nonzero f) (D.homogeneous f)) 0 3
  have hc' := congrArg constantCoeff hc
  simp only [curl, map_sub, constantCoeff_C] at hc'
  have hsym := congrArg constantCoeff (formalPderiv_comm 0 3 P)
  have h03 := he 0 3
  have h30 := he 3 0
  simp only [localProbe, LinearMap.coe_mk, AddHom.coe_mk, antiJet,
    he, reference_antipodal, zero_add]
  have hv : lnqPair (D.kappa f) (pair 3) - lnqPair (D.kappa f) (pair 0) =
      D.kappa f 0 * D.kappa f 2 := by
    simp [lnqPair, pair, UniversalSymbol.octPair]
  rw [hv] at hc'
  linear_combination hc' - h03 + h30 - hsym

/-- The reference density is detected by a nonzero value of the ambient probe. -/
theorem probe_concreteDensity :
    probe (FormalKPCharts.embed 0 (concreteDensity (K := K) 0)) =
      FormalKPCharts.kappa 0 0 * FormalKPCharts.kappa 0 2 := by
  rw [probe_embed]
  exact localProbe_reference FormalKPCharts.data 0 _ (concreteDensity_derivative 0)

/-- The bare conclusion of concrete density recovery: its only witnesses are
one jointly active two-cochain, face constants and equation-square multipliers. -/
def BareDecomposition (L : Fin 8 → Series K) (c : K) : Prop :=
  ∃ (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
    (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
    ∀ f, FormalKPCharts.embed f (L f) =
      c • FormalKPCharts.embed f (concreteDensity (K := K) f) +
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        (FormalKPCharts.embed f (FormalKPCharts.data.equation f)) ^ 2 *
          FormalKPCharts.embed f (g f)

/-- The bare identity on the first face already determines its scalar. -/
theorem scalar_detected (L : Fin 8 → Series K) {c : K}
    (hc : BareDecomposition L c) :
    probe (FormalKPCharts.embed 0 (L 0)) =
      c * (FormalKPCharts.kappa 0 0 * FormalKPCharts.kappa 0 2) := by
  obtain ⟨m, b, g, hm, he⟩ := hc
  have h := congrArg (probe (K := K)) (he 0)
  simpa only [map_add, map_smul, probe_boundary m hm, probe_C, probe_square,
    probe_concreteDensity, add_zero, smul_eq_mul] using h

/-- Uniqueness holds for arbitrary bare decompositions, independently of
stationarity or any choice of supported derivative representatives. -/
theorem scalar_unique (L : Fin 8 → Series K) {c d : K}
    (hc : BareDecomposition L c) (hd : BareDecomposition L d) : c = d := by
  exact mul_right_cancel₀
    (mul_ne_zero (FormalKPCharts.kappa_ne 0 0) (FormalKPCharts.kappa_ne 0 2))
    ((scalar_detected L hc).symm.trans (scalar_detected L hd))

/-- The scalar is recovered by a concrete second-jet formula on the first face. -/
theorem scalar_formula (L : Fin 8 → Series K) {c : K}
    (hc : BareDecomposition L c) :
    c = probe (FormalKPCharts.embed 0 (L 0)) /
      (FormalKPCharts.kappa 0 0 * FormalKPCharts.kappa 0 2) := by
  rw [scalar_detected L hc, mul_div_cancel_right₀ _
    (mul_ne_zero (FormalKPCharts.kappa_ne 0 0) (FormalKPCharts.kappa_ne 0 2))]

/-- Scalar multiples of the reference have their evident bare decomposition. -/
theorem reference_decomposition (c : K) :
    BareDecomposition (fun f ↦ c • concreteDensity (K := K) f) c := by
  refine ⟨0, 0, 0, ?_, ?_⟩
  · intro t d hd
    exact False.elim (hd (map_zero _))
  · intro f
    simp [StencilExactnessSeries.boundaryTwo, StencilExactnessSeries.pairValue]

/-- Even allowing all three classes of remainder, no other scalar can represent
a scalar multiple of the concrete reference. -/
theorem reference_scalar_iff (c d : K) :
    BareDecomposition (fun f ↦ c • concreteDensity (K := K) f) d ↔ c = d := by
  constructor
  · intro hd
    exact scalar_unique _ (reference_decomposition c) hd
  · rintro rfl
    exact reference_decomposition c

/-- The concrete reference does not vanish modulo jointly active coboundaries,
constants and arbitrary face-equation-square multiples. -/
theorem concreteDensity_nontrivial :
    ¬ BareDecomposition (concreteDensity (K := K)) 0 := by
  intro h
  have hs : BareDecomposition (concreteDensity (K := K)) 1 := by
    simpa only [one_smul] using reference_decomposition (K := K) 1
  exact one_ne_zero (scalar_unique _ hs h)

/-- The fourteen corner equations give exactly one scalar for the bare density
identity; the existential witnesses contain no one-form or curl decomposition. -/
theorem bare_decomposition_unique (L : Fin 8 → Series K)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → FormalKPCharts.pull v
      (∑ f, (kpFaceEps f : K) •
        pderiv (vertex v) (FormalKPCharts.embed f (L f))) = 0) :
    ∃! c : K, BareDecomposition L c := by
  obtain ⟨c, m, b, g, hm, he⟩ :=
    formalKP_four_cube_density_decomposition_concrete L hc
  have h : BareDecomposition L c := ⟨m, b, g, hm, he⟩
  exact ⟨c, h, fun d hd ↦ scalar_unique L hd h⟩

end FormalKPDensityScalar

open FormalKPPrimitive FormalOctahedron FormalKP MvPowerSeries in
/-- **Bare concrete formal density-level KP four-cube uniqueness.**
The fourteen active equations imply a unique scalar in exactly the density
identity of `formalKP_four_cube_density_decomposition_concrete`. Only the
jointly active two-cochain, face constants and square multipliers are witnesses.
No auxiliary derivative representative is required in the conclusion. -/
theorem formalKP_four_cube_density_scalar_unique_concrete
    {K : Type*} [Field K] [CharZero K] (L : Fin 8 → Series K)
    (hc : ∀ v : Fin 16, v ≠ 0 → v ≠ 15 → FormalKPCharts.pull v
      (∑ f, (kpFaceEps f : K) •
        pderiv (vertex v) (FormalKPCharts.embed f (L f))) = 0) :
    ∃! c : K, ∃ (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, FormalKPCharts.embed f (L f) =
        c • FormalKPCharts.embed f (concreteDensity (K := K) f) +
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        (FormalKPCharts.embed f (FormalKPCharts.data.equation f)) ^ 2 *
          FormalKPCharts.embed f (g f) := by
  exact FormalKPDensityScalar.bare_decomposition_unique L hc

open FormalKPPrimitive FormalOctahedron FormalKP MvPowerSeries in
/-- **Nontriviality under the same bare density equivalence.**
The concrete reference is not a jointly active horizontal coboundary plus face
constants plus face-equation-square multiples. The multipliers are unrestricted
formal series, exactly as in the uniqueness theorem. -/
theorem formalKP_concreteDensity_not_boundary_square
    {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ (m : TwoFace → Ambient K) (b : Fin 8 → K) (g : Fin 8 → Series K),
      (∀ t, StencilExactnessSeries.Supported (jointlyActive t) (m t)) ∧
      ∀ f, FormalKPCharts.embed f (concreteDensity (K := K) f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (b f) +
        (FormalKPCharts.embed f (FormalKPCharts.data.equation f)) ^ 2 *
          FormalKPCharts.embed f (g f) := by
  simpa only [FormalKPDensityScalar.BareDecomposition, zero_smul, zero_add] using
    (FormalKPDensityScalar.concreteDensity_nontrivial (K := K))

end IntegrableSystems.Variational.VBKP
