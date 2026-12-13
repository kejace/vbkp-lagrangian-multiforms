module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianEight

/-!
# Descent for simultaneous Schwarzian star charts

The face embeddings are constructed from the actual slopes at a simultaneous
regular point. The chart interface contains only algebra homomorphisms fixing
all eleven free variables and solving all eight translated cleared equations.
Straightening derives seven-variable locality, including incident-variable
locality, without an additional continuity or locality assumption. Restriction
kernels and square descent then produce supported derivative extensions.
-/

@[expose] public section
noncomputable section
namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianGluing

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (free slot slotEmbedding)
open FormalSchwarzianEight (face)

variable {K : Type*} [Field K]
variable (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x)

/-- Actual face slopes of the cleared Schwarzian equation. -/
def slope (f i : Fin 8) : K := FormalSchwarzianNormalization.slope (face x f) i

/-- The exact inverse-slope normalized translated equation. -/
def equation (f : Fin 8) : FormalCell.Series K :=
  FormalSchwarzianNormalization.equation (face x f)

include hx in
/-- Every simultaneous regular face has a unit normal in every slot. -/
theorem equation_normalized [CharZero K] (f : Fin 8) : FormalCell.Normalized (equation x f)
    (FormalSchwarzianNormalization.hessian (face x f)) :=
  FormalSchwarzianNormalization.normalized _ (FormalSchwarzianEight.solution hx f)
    (FormalSchwarzianEight.regular hx f)

include hx in
/-- None of the constructed normalization factors vanish. -/
theorem slope_ne (f i : Fin 8) : slope x f i ≠ 0 :=
  FormalSchwarzianEight.regular hx f i

/-- Normalize the local deviations by the actual face normal. -/
def embed (f : Fin 8) : FormalCell.Series K →ₐ[K] Ambient K :=
  (rename (slotEmbedding f)).comp (rescaleAlgHom (slope x f))

/-- Substitution variables of the normalized face embedding. -/
def faceVariables (f i : Fin 8) : Ambient K :=
  C (slope x f i) * X (slot f i)

/-- The embedding is substitution by its explicit normalized variables. -/
theorem embed_eq_subst (f : Fin 8) (R : FormalCell.Series K) :
    embed x f R = subst (faceVariables x f) R := by
  rw [embed, AlgHom.comp_apply, rescaleAlgHom_apply, rescale_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X (slope x f))
      (HasSubst.X_comp (slotEmbedding f))]
  congr 1
  funext i
  change subst (X (R := K) ∘ slotEmbedding f)
    (slope x f i • (X i : FormalCell.Series K)) = _
  rw [subst_smul (HasSubst.X_comp (slotEmbedding f)),
    subst_X (HasSubst.X_comp (slotEmbedding f)), smul_eq_C_mul]
  rfl

/-- Coefficient restriction followed by inverse normalization. -/
def retract (f : Fin 8) : Ambient K →ₐ[K] FormalCell.Series K :=
  (rescaleAlgHom (fun i ↦ (slope x f i)⁻¹)).comp (killCompl (slotEmbedding f))

include hx in
/-- Retraction recovers arbitrary normalized local series. -/
theorem retract_embed (f : Fin 8)
    (R : FormalCell.Series K) : retract x f (embed x f R) = R := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [killCompl_rename_app, rescale_rescale]
  have hs : slope x f * (fun i ↦ (slope x f i)⁻¹) = 1 := by
    funext i
    exact mul_inv_cancel₀ (slope_ne x hx f i)
  rw [hs, rescale_one, RingHom.id_apply]

/-- Faithful normalized face coordinates, in the common O2/cell slot order. -/
def coordinates : FaceCoordinates K where
  embed := embed x
  injective f := Function.LeftInverse.injective (retract_embed x hx f)
  slot := slot
  slots := FormalBKPCharts.slots
  slope := slope x
  slope_ne := slope_ne x hx
  variable_eq f i := by
    rw [embed_eq_subst, subst_X (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))]
    rfl
  local_series f R := by
    intro d hd
    rw [← (FormalBKPCharts.slots f).2]
    exact FormalBKPCharts.rename_support (slotEmbedding f) _ d hd
  derivative f R v := by
    classical
    simp_rw [embed_eq_subst]
    rw [FormalBKPCharts.substitution_chain_rule _ (by simp [faceVariables])]
    apply sum_congr rfl
    intro i _
    by_cases hi : slot f i = v
    · simp [faceVariables, Derivation.leibniz, hi, smul_eq_mul, smul_eq_C_mul, mul_comm]
    · simp [faceVariables, Derivation.leibniz, pderiv_X_of_ne hi, hi]

include hx in
/-- Constructed face embeddings differentiate by their actual slopes. -/
theorem embed_derivative (f : Fin 8) (R : FormalCell.Series K) (v : CubeVertex) :
    pderiv v (embed x f R) =
      ∑ i, if slot f i = v then slope x f i • embed x f (pderiv i R) else 0 :=
  (coordinates x hx).derivative f R v

include hx in
/-- Embedding the normalized equation recovers the original cleared equation
in ambient deviations from `x`. -/
theorem embed_equation (f : Fin 8) : embed x f (equation x f) =
    FormalSchwarzianCell.cleared (fun i ↦ C (face x f i) + X (slot f i)) := by
  rw [equation, FormalSchwarzianNormalization.equation_series]
  have hX (i : Fin 8) : embed x f (X i) = C (slope x f i) * X (slot f i) :=
    (coordinates x hx).variable_eq f i
  have hC (a : K) : embed x f (C a) = C a := (embed x f).commutes a
  simp only [FormalSchwarzianCell.cleared, map_sub, map_mul, map_add, hC, hX]
  have hi (i : Fin 8) : C ((FormalSchwarzianNormalization.slope (face x f) i)⁻¹) *
      (C (slope x f i) * (X (slot f i) : Ambient K)) = X (slot f i) := by
    change C ((slope x f i)⁻¹) * (C (slope x f i) * X (slot f i)) = _
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (slope_ne x hx f i), map_one, one_mul]
  simp only [hi]

/-- Density-independent formal solution charts. All locality is derived below. -/
structure Charts (x : Fin 16 → K) (_hx : FormalSchwarzianEight.Locus x) where
  pull : CubeVertex → Ambient K →ₐ[K] FormalCorner.Star K
  free_identity : ∀ v R, pull v (rename (free v) R) = R
  solution : ∀ v f, pull v (embed x f (equation x f)) = 0

variable (T : Charts x hx)

include hx in
/-- Re-embedding recovers every ambient series supported on the chosen facet. -/
theorem embed_retract (f : Fin 8) (R : Ambient K)
    (hR : StencilExactnessSeries.Supported (threeFaceVertices (facet f)) R) :
    embed x f (retract x f R) = R := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [rescale_rescale]
  have hs : (fun i ↦ (slope x f i)⁻¹) * slope x f = 1 := by
    funext i
    exact inv_mul_cancel₀ (slope_ne x hx f i)
  rw [hs, rescale_one, RingHom.id_apply]
  apply rename_killCompl_of_support (slotEmbedding f) R
  intro d hd
  rw [FormalBKPCharts.slotEmbedding_coe, (FormalBKPCharts.slots f).2]
  exact hR d hd

/-- Embedded square series retain their actual geometric square support. -/
theorem embed_square_supported (f : Fin 8) (F : FormalCell.Face)
    (R : FormalCell.Series K) (hR : FormalCell.OnFace F R) :
    FormalSupported (F.val.image (slot f)) (embed x f R) := by
  simpa only [embed, AlgHom.comp_apply, rescaleAlgHom_apply,
    FormalBKPCharts.slotEmbedding_coe] using
    FormalBKPCharts.rename_supported (slotEmbedding f) _ _
      (FormalBKPCharts.rescale_supported F.val (slope x f) R hR)

/-- Every square through a differential slot lies in that slot's free star. -/
theorem square_local (f : Fin 8) (F : FormalCell.Face) (i : Fin 8)
    (hi : i ∈ F.val) (R : FormalCell.Series K) (hR : FormalCell.OnFace F R) :
    ∃ S : FormalCorner.Star K, embed x f R = rename (free (slot f i)) S := by
  refine ⟨killCompl (free (slot f i)) (embed x f R), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact FormalBKPCharts.square_in_star f F _ w (mem_image.mpr ⟨i, hi, rfl⟩)
    (embed_square_supported x f F R hR d hd hw)

/-- Derivatives of arbitrary square potentials use only the centre's free variables. -/
theorem potential_local (v : CubeVertex) (f : Fin 8)
    (M : FormalCell.Series K) (hM : FormalCell.Potential M) :
    ∃ R : FormalCorner.Star K, pderiv v (embed x f M) = rename (free v) R := by
  classical
  obtain ⟨m, rfl, hm⟩ := hM
  let s : Finset CubeVertex := univ.filter (fun w ↦ w ∈ starVertices v)
  have hterm (F : FormalCell.Face) : FormalSupported s (pderiv v (embed x f (m F))) := by
    have hF := embed_square_supported x f F (m F) (hm F)
    by_cases hv : v ∈ F.val.image (slot f)
    · intro d hd w hw
      exact mem_filter.mpr ⟨mem_univ _, FormalBKPCharts.square_in_star f F v w hv
        (FormalBKPCharts.derivative_supported _ _ hF v d hd hw)⟩
    · rw [formalSupported_pderiv_eq_zero hF hv]
      intro d hd
      exact False.elim (hd (map_zero _))
  have hall : FormalSupported s (pderiv v (embed x f (∑ F, m F))) := by
    simpa only [map_sum] using FormalBKPCharts.sum_supported s _ hterm
  refine ⟨killCompl (free v) (pderiv v (embed x f (∑ F, m F))), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact (mem_filter.mp (hall d hd hw)).2

/-- Retraction preserves a square's coefficient support. -/
theorem retract_square_supported (f : Fin 8) (F : FormalCell.Face)
    (R : Ambient K) (hR : FormalSupported (F.val.image (slot f)) R) :
    FormalCell.OnFace F (retract x f R) := by
  intro d hd i hi
  change coeff d (rescaleAlgHom (fun j ↦ (slope x f j)⁻¹)
    (killCompl (slotEmbedding f) R)) ≠ 0 at hd
  rw [rescaleAlgHom_apply, coeff_rescale, coeff_killCompl] at hd
  have hc := (mul_ne_zero_iff.mp hd).2
  have hmem : slot f i ∈ F.val.image (slot f) := by
    apply hR _ hc
    rw [Finsupp.support_embDomain]
    exact mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨k, hk, he⟩ := mem_image.mp hmem
  exact (FormalBKPCharts.slots f).1 he ▸ hk

/-- Every separated abstract star square has an actual local square lift.
The lifted square contains the differentiated slot. -/
theorem squareChartDescent  (f i : Fin 8) (j : Fin 3) :
    ∃ F : FormalCell.Face, i ∈ F.val ∧
      ∀ g : FormalCorner.Star K, FormalSupported (formalBKPLowerFace (facet f).1 j) g →
        ∃ R : FormalCell.Series K, FormalCell.OnFace F R ∧
          T.pull (slot f i) (embed x f R) = g := by
  obtain ⟨F, hi, hF⟩ := FormalBKPCharts.square_geometry f i j
  refine ⟨F, hi, ?_⟩
  intro g hg
  have hs : FormalSupported (F.val.image (slot f)) (rename (free (slot f i)) g) := by
    rw [hF]
    exact FormalBKPCharts.rename_supported _ _ g hg
  have hf : StencilExactnessSeries.Supported (threeFaceVertices (facet f))
      (rename (free (slot f i)) g) := by
    intro d hd w hw
    obtain ⟨k, _, rfl⟩ := mem_image.mp (hs d hd hw)
    rw [← (FormalBKPCharts.slots f).2]
    exact ⟨k, rfl⟩
  exact ⟨retract x f (rename (free (slot f i)) g),
    retract_square_supported x f F _ hs,
    (congrArg (T.pull (slot f i)) (embed_retract x hx f _ hf)).trans
      (T.free_identity (slot f i) g)⟩

variable [CharZero K]

include hx in
/-- Straightening gives a remainder independent of any prescribed transverse slot. -/
theorem tangential_remainder (f a : Fin 8) (R : FormalCell.Series K) :
    ∃ S : FormalCell.Series K, pderiv a S = 0 ∧ equation x f ∣ R - S := by
  classical
  let : UniformSpace K := ⊥
  have hc : constantCoeff (equation x f : FormalCell.Series K) = 0 :=
    (equation_normalized x hx f).constant
  have hu := FormalCell.normalized_unit (equation_normalized x hx f) a
  let e := formalStraightening a (equation x f : FormalCell.Series K) hc hu
  let B := formalCoefficientPart (fun d ↦ d a = 0) (e.symm R)
  have hB : pderiv a B = 0 := by
    ext d
    simp [coeff_pderiv, B, coeff_formalCoefficientPart, Finsupp.add_apply]
  have hdiv : (X a : FormalCell.Series K) ∣ e.symm R - B := by
    apply X_dvd_iff.mpr
    intro d hd
    simp [B, coeff_formalCoefficientPart, hd]
  refine ⟨e B, ?_, ?_⟩
  · change pderiv a (e.toAlgHom B) = 0
    rw [continuous_endomorphism_chain_rule e.toAlgHom
      (formalStraightening_continuous a (equation x f : FormalCell.Series K) hc hu).1 B a]
    apply sum_eq_zero
    intro j _
    by_cases hj : j = a
    · subst j
      rw [hB, map_zero, zero_mul]
    · change e (pderiv j B) * pderiv a (e (X j)) = 0
      rw [show e (X j) = X j from formalStraightening_X_of_ne _ _ _ _ j hj,
        pderiv_X_of_ne hj, mul_zero]
  · obtain ⟨b, hb⟩ := hdiv
    refine ⟨e b, ?_⟩
    have he := congrArg e hb
    simpa only [map_sub, AlgEquiv.apply_symm_apply, map_mul,
      e, formalStraightening_X] using he

include hx in
/-- A tangential local series uses only the free star at the differential slot. -/
theorem tangential_free (f i a : Fin 8)
    (ha : ∀ j, j ≠ a → slot f j ∈ starVertices (slot f i))
    (S : FormalCell.Series K) (hS : pderiv a S = 0) :
    ∃ U : FormalCorner.Star K, embed x f S = rename (free (slot f i)) U := by
  classical
  let s : Finset CubeVertex := univ.filter (fun w ↦ w ∈ starVertices (slot f i))
  have hs : FormalSupported s (embed x f S) := by
    apply (formalSupported_iff_pderiv s _).mpr
    intro w hw
    have hw' : w ∉ starVertices (slot f i) := by simpa [s] using hw
    rw [embed_derivative x hx]
    apply sum_eq_zero
    intro j _
    split_ifs with hj
    · have hja : j = a := by
        by_contra hn
        exact hw' (hj ▸ ha j hn)
      subst j
      rw [hS, map_zero, smul_zero]
    · rfl
  refine ⟨killCompl (free (slot f i)) (embed x f S), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact (mem_filter.mp (hs d hd hw)).2

/-- Restriction to a slot-centred star detects exactly the principal equation ideal. -/
theorem restriction_zero_iff
    (f i : Fin 8) (R : FormalCell.Series K) :
    T.pull (slot f i) (embed x f R) = 0 ↔ equation x f ∣ R := by
  constructor
  · intro hR
    obtain ⟨a, ha⟩ := exists_transverse_slot (coordinates x hx) f i
    obtain ⟨S, hS, hd⟩ := tangential_remainder x hx f a R
    have hz : T.pull (slot f i) (embed x f (R-S)) = 0 := by
      obtain ⟨b, hb⟩ := hd
      rw [hb, map_mul, map_mul, T.solution, zero_mul]
    rw [map_sub, map_sub, hR, zero_sub, neg_eq_zero] at hz
    obtain ⟨U, hU⟩ := tangential_free x hx f i a ha S hS
    rw [hU, T.free_identity] at hz
    have hamb : embed x f S = 0 := by rw [hU, hz, map_zero]
    have hSz : S = 0 := (coordinates x hx).injective f (hamb.trans (map_zero _).symm)
    simpa only [hSz, sub_zero] using hd
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_mul, T.solution, zero_mul]

/-- A free coordinate belongs to an incident face exactly when its index is
in the seven-coordinate lower stencil. -/
theorem free_incident_geometry : ∀ v : CubeVertex, ∀ l : Fin 4, ∀ k : Fin 11,
    free v k l = v l ↔ k ∈ bkpLowerStencil l := by
  unfold FormalBKPCharts.free FormalBKPCharts.reflect FormalBKPCharts.vertex
    bkpStarVertex bkpLowerStencil bkpLowerSlot
  decide +kernel

/-- Every series on an incident face has seven-variable locality after restriction.
Straightening removes its sole nonstar slot, and the free identity determines
its pullback. No topological property of the supplied algebra maps is used. -/
theorem incident_series_supported (v : CubeVertex) (l : Fin 4)
    (R : FormalCell.Series K) :
    FormalSupported (bkpLowerStencil l) (T.pull v (embed x (incident v l) R)) := by
  let f := incident v l
  have hfacet : facet f = (l, v l) := facet_inverse (l, v l)
  have hv : v ∈ threeFaceVertices (facet f) := by
    rw [hfacet]
    rfl
  obtain ⟨i, hi⟩ := (show v ∈ Set.range (slot f) from
    (FormalBKPCharts.slots f).2.symm ▸ hv)
  obtain ⟨a, ha⟩ := exists_transverse_slot (coordinates x hx) f i
  obtain ⟨S, hS, hd⟩ := tangential_remainder x hx f a R
  obtain ⟨U, hU⟩ := tangential_free x hx f i a ha S hS
  rw [hi] at hU
  have hp : T.pull v (embed x f R) = U := by
    have hz : T.pull v (embed x f (R - S)) = 0 := by
      obtain ⟨b, hb⟩ := hd
      rw [hb, map_mul, map_mul, T.solution, zero_mul]
    simpa only [map_sub, hU, T.free_identity, sub_eq_zero] using hz
  change FormalSupported (bkpLowerStencil l) (T.pull v (embed x f R))
  rw [hp]
  intro d hd k hk
  have hcoeff : coeff (Finsupp.embDomain (free v) d) (embed x f S) ≠ 0 := by
    rw [hU, coeff_embDomain_rename]
    exact hd
  have hmem : free v k ∈ threeFaceVertices (facet f) := by
    apply (coordinates x hx).local_series f S _ hcoeff
    rw [Finsupp.support_embDomain]
    exact mem_map.mpr ⟨k, hk, rfl⟩
  rw [hfacet] at hmem
  exact (free_incident_geometry v l k).mp hmem

/-- In particular the actual normalized incident chart variables are local.
Thus the variable-locality clause need not be assumed in `Charts`. -/
theorem incident_variable_supported (v : CubeVertex) (l : Fin 4) (i : Fin 8) :
    FormalSupported (bkpLowerStencil l)
      (C (slope x (incident v l) i) * T.pull v (X (slot (incident v l) i))) := by
  have h := incident_series_supported x hx T v l (X i)
  have he : embed x (incident v l) (X i) =
      C (slope x (incident v l) i) * X (slot (incident v l) i) :=
    (coordinates x hx).variable_eq _ _
  have hC : T.pull v (C (slope x (incident v l) i)) = C (slope x (incident v l) i) :=
    (T.pull v).commutes _
  rw [he, map_mul, hC] at h
  exact h

/-- Oriented incident derivative in the lower-face convention. -/
def starTerm (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) (l : Fin 4) :
    FormalCorner.Star K :=
  bkpFaceSign (K := K) (l, false) • (faceSign (K := K) (l, v l) •
    T.pull v (pderiv v (embed x (incident v l) (L (incident v l)))))

/-- Corner stationarity on all sixteen charts, for the constructed embeddings. -/
def CornerEquations (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v : CubeVertex, (∑ l : Fin 4, faceSign (K := K) (l, v l) •
    T.pull v (pderiv v (embed x (incident v l) (L (incident v l))))) = 0

/-- The three-square separation in every incident face. -/
def Separated (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v l, FormalFaceSum (formalBKPLowerFace l) (starTerm x hx T L v l)

/-- Seven-variable locality for the actual corner derivatives. -/
theorem cornerLocality (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) (l : Fin 4) :
    FormalSupported (bkpLowerStencil l) (starTerm x hx T L v l) := by
  apply formalSupported_smul
  apply formalSupported_smul
  rw [embed_derivative x hx, map_sum]
  apply FormalBKPCharts.sum_supported
  intro i
  split_ifs
  · rw [map_smul]
    exact formalSupported_smul (incident_series_supported x hx T v l _) _
  · simp only [map_zero]
    intro d hd
    exact False.elim (hd (map_zero _))

/-- Actual corner stationarity implies the three-square separation at every centre. -/
theorem corners_separate
    (L : Fin 8 → FormalCell.Series K) (hc : CornerEquations x hx T L) :
    Separated x hx T L := by
  intro v
  apply formalBKP4Cube_separation (starTerm x hx T L v) (cornerLocality x hx T L v)
  change (∑ l, bkpFaceSign (K := K) (l, false) • starTerm x hx T L v l) = 0
  simpa only [starTerm, smul_smul, ← mul_assoc, bkpFaceSign_sq, one_mul] using hc v

/-- Separated chart derivatives have actual square-supported representatives modulo
 the normalized equation, with all normalization and orientation factors included. -/
theorem separated_slot_lift
    (L : Fin 8 → FormalCell.Series K) (hs : Separated x hx T L) (f i : Fin 8) :
    ∃ (F : Fin 3 → FormalCell.Face) (R : Fin 3 → FormalCell.Series K),
      (∀ j, i ∈ (F j).val ∧ FormalCell.OnFace (F j) (R j)) ∧
      equation x f ∣ pderiv i (L f) - ∑ j, R j := by
  classical
  let l := (facet f).1
  have hl : incident (slot f i) l = f := slot_incident (coordinates x hx) f i
  obtain ⟨g, hg, hgs⟩ := hs (slot f i) l
  have hdesc (j : Fin 3) : ∃ (F : FormalCell.Face) (R : FormalCell.Series K),
      i ∈ F.val ∧ FormalCell.OnFace F R ∧ T.pull (slot f i) (embed x f R) = g j := by
    obtain ⟨F, hi, hf⟩ := squareChartDescent x hx T f i j
    obtain ⟨R, hR, he⟩ := hf (g j) (hgs j)
    exact ⟨F, R, hi, hR, he⟩
  choose F R hi hR he using hdesc
  let c := derivativeScale (coordinates x hx) f i l
  have hc : c ≠ 0 := derivativeScale_ne (coordinates x hx) f i l
  refine ⟨F, fun j ↦ c⁻¹ • R j, fun j ↦ ⟨hi j, formalSupported_smul (hR j) c⁻¹⟩, ?_⟩
  apply (restriction_zero_iff x hx T f i _).mp
  rw [map_sub, map_sub, map_sum, map_sum]
  simp only [map_smul, he]
  apply sub_eq_zero.mpr
  have hg' : c • T.pull (slot f i) (embed x f (pderiv i (L f))) = ∑ j, g j := by
    have hterm : starTerm x hx T L (slot f i) l =
        c • T.pull (slot f i) (embed x f (pderiv i (L f))) := by
      change bkpFaceSign (K := K) (l, false) • (faceSign (K := K) (l, slot f i l) •
        T.pull (slot f i) (pderiv (slot f i) (embed x (incident (slot f i) l)
          (L (incident (slot f i) l))))) = _
      rw [hl]
      have hder : pderiv (slot f i) (embed x f (L f)) =
          slope x f i • embed x f (pderiv i (L f)) :=
        slot_derivative (coordinates x hx) f i (L f)
      rw [hder, map_smul, smul_smul, smul_smul]
      rfl
    rw [← hterm]
    exact hg
  have hscaled := congrArg (fun x : FormalCorner.Star K ↦ c⁻¹ • x) hg'
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_sum] using hscaled

/-- Derivative-extension bridge for arbitrary formal densities. The hypothesis is
separation alone; there is no cell classification or gluing hypothesis. -/
theorem separationLift
    (L : Fin 8 → FormalCell.Series K) (hs : Separated x hx T L) :
    ∃ a : Fin 8 → Fin 8 → FormalCell.Series K,
      ∀ f, FormalCell.Supported (a f) ∧ ∀ i, equation x f ∣ pderiv i (L f) - a f i := by
  classical
  choose F R hR hd using separated_slot_lift x hx T L hs
  refine ⟨fun f i ↦ ∑ j, R f i j, fun f ↦ ⟨?_, hd f⟩⟩
  exact supported_slot_sum (F f) (R f) (fun i j ↦ (hR f i j).1)
    (fun i j ↦ (hR f i j).2)

/-- Concrete derivative extensions from the sixteen actual corner equations.
This concludes only the extension step; it does not classify or glue cell forms. -/
theorem corner_derivative_extensions
    (L : Fin 8 → FormalCell.Series K) (hc : CornerEquations x hx T L) :
    ∃ a : Fin 8 → Fin 8 → FormalCell.Series K,
      ∀ f, FormalCell.Supported (a f) ∧ ∀ i, equation x f ∣ pderiv i (L f) - a f i :=
  separationLift x hx T L (corners_separate x hx T L hc)

end IntegrableSystems.Variational.VBKP.FormalSchwarzianGluing
