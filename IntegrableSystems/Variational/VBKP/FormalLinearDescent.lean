module

public import IntegrableSystems.Variational.VBKP.FormalLinearCharts

/-!
# Square descent and derivative extensions for the linear star charts

Every separated chart derivative lifts to actual local squares containing its
slot, modulo the exact normalized linear equation. Coefficient restriction,
free-star injectivity and formal straightening prove the restriction kernel;
no density classification or four-cube gluing is assumed or concluded.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.FormalLinearCharts

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (vertex vertexEquiv reflect free slot slotEmbedding)

noncomputable section

variable {K : Type*} [Field K]

/-- The scalar tensor completion is used coefficientwise to define actual formal series. -/
def chartVariables (p q r : K) (v w : CubeVertex) : FormalCorner.Star K :=
  ∑ i : Fin 11, C (completion p q r (vertexEquiv.symm v) (Pi.single i 1)
    (vertexEquiv.symm (reflect v w))) * X i

/-- All chart coordinates are centered formal deviations. -/
theorem chartVariables_constant (p q r : K) (v w : CubeVertex) :
    constantCoeff (chartVariables p q r v w) = 0 := by
  simp [chartVariables]

/-- Pullback in each of the sixteen concrete star charts. -/
def pull (p q r : K) (v : CubeVertex) : Ambient K →ₐ[K] FormalCorner.Star K :=
  substAlgHom (hasSubst_of_constantCoeff_zero (chartVariables_constant p q r v))

/-- An ambient deviation pulls back to the explicit tensor completion. -/
theorem pull_X (p q r : K) (v w : CubeVertex) :
    pull p q r v (X w) = chartVariables p q r v w := substAlgHom_X _ w

/-- The eleven prescribed free deviations are independent at every centre. -/
theorem chartVariables_free (p q r : K) (v : CubeVertex) (i : Fin 11) :
    chartVariables p q r v (free v i) = X i := by
  have he : vertexEquiv.symm (reflect v (free v i)) = bkpStarVertex i := by
    change vertexEquiv.symm (reflect v (reflect v (vertex (bkpStarVertex i)))) = _
    rw [FormalBKPCharts.reflect_involutive]
    exact vertexEquiv.symm_apply_apply _
  simp [chartVariables, he, completion_free, Pi.single_apply]

/-- Free-variable substitution is the identity on arbitrary formal series. -/
theorem free_identity (p q r : K) (v : CubeVertex) (R : FormalCorner.Star K) :
    pull p q r v (rename (free v) R) = R := by
  change substAlgHom _ (rename (free v) R) = R
  rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply
    (HasSubst.X_comp (free v))
    (hasSubst_of_constantCoeff_zero (chartVariables_constant p q r v))]
  simp only [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero
    (chartVariables_constant p q r v)), chartVariables_free, subst_self, id_eq]

private theorem ell_sum {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (p q r : R) (x : ι → Fin 8 → R) :
    O2CensusGluing.ell p q r (fun i ↦ ∑ k, x k i) =
      ∑ k, O2CensusGluing.ell p q r (x k) := by
  simp only [O2CensusGluing.ell, mul_sum, sum_add_distrib]

private theorem ell_term (p q r : K) (a : Fin 8 → K) (k : Fin 11) :
    O2CensusGluing.ell (C p) (C q) (C r) (fun i ↦ C (a i) * (X k : FormalCorner.Star K)) =
      C (O2CensusGluing.ell p q r a) * X k := by
  simp only [O2CensusGluing.ell, map_add, map_mul]
  ring

/-- All eight exact face equations vanish under every concrete star pullback. -/
theorem pull_solution (p q r : K) (h : p*q*r ≠ 0) (v : CubeVertex) (f : Fin 8) :
    pull p q r v (embed p q r f equation) = 0 := by
  obtain ⟨n, rfl⟩ := FormalBKPCharts.vertex_bijective.2 v
  rw [embed_equation]
  have hC (a : K) : pull p q r (vertex n) (C a) = C a := (pull p q r (vertex n)).commutes a
  simp only [O2CensusGluing.ell, map_add, map_mul, pull_X, hC]
  change O2CensusGluing.ell (C p) (C q) (C r)
    (fun i ↦ chartVariables p q r (vertex n) (slot f i)) = 0
  simp only [chartVariables, FormalBKPCharts.slot, FormalBKPCharts.flipIndex_vertex,
    show vertexEquiv.symm (vertex n) = n from vertexEquiv.symm_apply_apply n]
  rw [ell_sum]
  apply sum_eq_zero
  intro k _
  rw [ell_term, completion_solution p q r h, map_zero, zero_mul]

/-- Exact equations on actual tau values, translated by any common centered solution. -/
theorem translated_solution (p q r : K) (h : p*q*r ≠ 0) (a : CubeVertex → K)
    (ha : CenteredSolution p q r a) (v : CubeVertex) (f : Fin 8) :
    O2CensusGluing.ell (C p) (C q) (C r)
      (fun i ↦ C (a (slot f i)) + chartVariables p q r v (slot f i)) = 0 := by
  have hz := congrArg (C : K →+* FormalCorner.Star K) (ha f)
  have hs := pull_solution p q r h v f
  rw [embed_equation] at hs
  have hC (b : K) : pull p q r v (C b) = C b := (pull p q r v).commutes b
  simp only [O2CensusGluing.ell, map_add, map_mul, map_zero, pull_X, hC] at hz hs ⊢
  linear_combination hz + hs

/-- The normalized equation has derivative one in every slot. -/
theorem equation_derivative (i : Fin 8) :
    pderiv i (equation : FormalCell.Series K) = 1 := by
  simp [equation, pderiv_X, Pi.single_apply]

/-- The original residual is an explicit product of three two-point contractions. -/
theorem tensor_factorization {R : Type*} [CommRing R] (p q r : R) (x : Fin 8 → R) :
    O2CensusGluing.ell p q r x =
      (x 0 + p*x 1) + q*(x 2 + p*x 4) +
        r*((x 3 + p*x 5) + q*(x 6 + p*x 7)) := by
  dsimp [O2CensusGluing.ell]
  ring

/-- The exact normalized residual has unit first jet and zero Hessian. -/
theorem equation_normalized :
    FormalCell.Normalized (equation : FormalCell.Series K) (fun _ _ ↦ 0) := by
  refine ⟨by simp [equation], fun i ↦ by rw [equation_derivative]; simp, ?_⟩
  ext d
  rw [FormalCell.coeff_jet]
  simp only [equation, map_sum, coeff_X, tripleQuadratic, MvPolynomial.C_0,
    zero_mul, sum_const_zero, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hd
  · apply sum_eq_zero
    intro i _
    have hn : d ≠ Finsupp.single i 1 := by
      intro he
      rw [he, Finsupp.degree_single] at hd
      omega
    simp [hn]
  · rfl

set_option maxHeartbeats 800000 in
/-- A lower-face tensor completion does not use any coordinate outside that face. -/
theorem completion_lower_zero (p q r : K) (n : Fin 16) (l : Fin 4) (i : Fin 8)
    (k : Fin 11) (hk : k ∉ bkpLowerStencil l) :
    completion p q r n (Pi.single k 1)
      (sm (l, false) (FormalBKPCharts.binarySlot i)) = 0 := by
  fin_cases l <;> fin_cases i <;> fin_cases k <;>
    simp_all [completion, tensorSolve, sm, FormalBKPCharts.binarySlot,
      bkpLowerStencil, bkpLowerSlot, Fin.forall_fin_succ]

/-- Each chart coordinate is linear, with its explicit reconstruction coefficients. -/
theorem chartVariables_derivative (p q r : K) (v w : CubeVertex) (k : Fin 11) :
    pderiv k (chartVariables p q r v w) =
      C (completion p q r (vertexEquiv.symm v) (Pi.single k 1)
        (vertexEquiv.symm (reflect v w))) := by
  simp [chartVariables, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply]

/-- Every incident-face coordinate has precisely the required seven-variable locality. -/
theorem incident_variable_supported [CharZero K]
    (p q r : K) (v : CubeVertex) (l : Fin 4) (i : Fin 8) :
    FormalSupported (bkpLowerStencil l)
      (C (slope p q r i) * chartVariables p q r v (slot (incident v l) i)) := by
  obtain ⟨k, hk⟩ := FormalBKPCharts.incident_reflection v l i
  rw [← smul_eq_C_mul]
  apply formalSupported_smul
  apply (formalSupported_iff_pderiv _ _).mpr
  intro w hw
  rw [chartVariables_derivative, hk, completion_lower_zero p q r _ l k w hw, map_zero]

/-- Pullback of any normalized face series is the explicit zero-constant substitution. -/
theorem pull_embed_subst (p q r : K) (v : CubeVertex) (f : Fin 8)
    (R : FormalCell.Series K) :
    pull p q r v (embed p q r f R) =
      subst (fun i ↦ C (slope p q r i) * chartVariables p q r v (slot f i)) R := by
  change substAlgHom _ (embed p q r f R) = _
  rw [substAlgHom_apply, embed_eq_subst, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (by simp [faceVariables]))
    (hasSubst_of_constantCoeff_zero (chartVariables_constant p q r v))]
  congr 1
  funext i
  simp [faceVariables, subst_mul (hasSubst_of_constantCoeff_zero
    (chartVariables_constant p q r v)), subst_C,
    subst_X (hasSubst_of_constantCoeff_zero (chartVariables_constant p q r v))]

/-- Oriented incident derivative in the common lower-face convention. -/
def starTerm (p q r : K) (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) (l : Fin 4) : FormalCorner.Star K :=
  bkpFaceSign (K := K) (l, false) • (faceSign (K := K) (l, v l) •
    pull p q r v (pderiv v (embed p q r (incident v l) (L (incident v l)))))

/-- Separated chart derivatives, expressed on the three abstract star squares. -/
def Separated (p q r : K) (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v l, FormalFaceSum (formalBKPLowerFace l) (starTerm p q r L v l)

/-- The normalized face embedding obeys its explicit ambient derivative rule. -/
theorem embed_derivative (p q r : K) (h : p*q*r ≠ 0) (f : Fin 8)
    (R : FormalCell.Series K) (v : CubeVertex) :
    pderiv v (embed p q r f R) =
      ∑ i, if slot f i = v then slope p q r i • embed p q r f (pderiv i R) else 0 :=
  (coordinates p q r h).derivative f R v

/-- Arbitrary formal densities have seven-variable corner locality in these charts. -/
theorem cornerLocality [CharZero K] (p q r : K) (h : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) (l : Fin 4) :
    FormalSupported (bkpLowerStencil l) (starTerm p q r L v l) := by
  apply formalSupported_smul
  apply formalSupported_smul
  rw [embed_derivative p q r h, map_sum]
  apply FormalBKPCharts.sum_supported
  intro i
  split_ifs
  · rw [map_smul]
    apply formalSupported_smul
    rw [pull_embed_subst]
    exact FormalBKPCharts.substitution_supported _ _
      (by intro i; simp [chartVariables_constant]) (incident_variable_supported p q r v l) _
  · simp only [map_zero]
    intro d hd
    exact False.elim (hd (map_zero _))


/-- Re-embedding recovers every ambient series supported on the chosen facet. -/
theorem embed_retract (p q r : K) (h : p*q*r ≠ 0) (f : Fin 8) (R : Ambient K)
    (hR : StencilExactnessSeries.Supported (threeFaceVertices (facet f)) R) :
    embed p q r f (retract p q r f R) = R := by
  simp only [retract, embed, AlgHom.comp_apply, rescaleAlgHom_apply]
  rw [rescale_rescale]
  have hs : (fun i ↦ (slope p q r i)⁻¹) * slope p q r = 1 := by
    funext i
    exact inv_mul_cancel₀ (slope_ne p q r h i)
  rw [hs, rescale_one, RingHom.id_apply]
  apply rename_killCompl_of_support (slotEmbedding f) R
  intro d hd
  rw [FormalBKPCharts.slotEmbedding_coe, (FormalBKPCharts.slots f).2]
  exact hR d hd

/-- Embedded square series retain their actual geometric square support. -/
theorem embed_square_supported (p q r : K) (f : Fin 8) (F : FormalCell.Face)
    (R : FormalCell.Series K) (hR : FormalCell.OnFace F R) :
    FormalSupported (F.val.image (slot f)) (embed p q r f R) := by
  simpa only [embed, AlgHom.comp_apply, rescaleAlgHom_apply,
    FormalBKPCharts.slotEmbedding_coe] using
    FormalBKPCharts.rename_supported (slotEmbedding f) _ _
      (FormalBKPCharts.rescale_supported F.val (slope p q r) R hR)

/-- Every square through a differential slot lies in that slot's free star. -/
theorem square_local (p q r : K) (f : Fin 8) (F : FormalCell.Face) (i : Fin 8)
    (hi : i ∈ F.val) (R : FormalCell.Series K) (hR : FormalCell.OnFace F R) :
    ∃ S : FormalCorner.Star K, embed p q r f R = rename (free (slot f i)) S := by
  refine ⟨killCompl (free (slot f i)) (embed p q r f R), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact FormalBKPCharts.square_in_star f F _ w (mem_image.mpr ⟨i, hi, rfl⟩)
    (embed_square_supported p q r f F R hR d hd hw)

/-- Derivatives of arbitrary square potentials use only the centre's free variables. -/
theorem potential_local (p q r : K) (v : CubeVertex) (f : Fin 8)
    (M : FormalCell.Series K) (hM : FormalCell.Potential M) :
    ∃ R : FormalCorner.Star K, pderiv v (embed p q r f M) = rename (free v) R := by
  classical
  obtain ⟨m, rfl, hm⟩ := hM
  let s : Finset CubeVertex := univ.filter (fun w ↦ w ∈ starVertices v)
  have hterm (F : FormalCell.Face) : FormalSupported s (pderiv v (embed p q r f (m F))) := by
    have hF := embed_square_supported p q r f F (m F) (hm F)
    by_cases hv : v ∈ F.val.image (slot f)
    · intro d hd w hw
      exact mem_filter.mpr ⟨mem_univ _, FormalBKPCharts.square_in_star f F v w hv
        (FormalBKPCharts.derivative_supported _ _ hF v d hd hw)⟩
    · rw [formalSupported_pderiv_eq_zero hF hv]
      intro d hd
      exact False.elim (hd (map_zero _))
  have hall : FormalSupported s (pderiv v (embed p q r f (∑ F, m F))) := by
    simpa only [map_sum] using FormalBKPCharts.sum_supported s _ hterm
  refine ⟨killCompl (free v) (pderiv v (embed p q r f (∑ F, m F))), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact (mem_filter.mp (hall d hd hw)).2

/-- Density-independent solution-chart interface for the exact linear equations. -/
structure Charts (A : FaceCoordinates K) where
  free : CubeVertex → Fin 11 ↪ CubeVertex
  free_range : ∀ v, Set.range (free v) = starVertices v
  pull : CubeVertex → Ambient K →ₐ[K] FormalCorner.Star K
  free_identity : ∀ v R, pull v (rename (free v) R) = R
  solution : ∀ v f, pull v (A.embed f equation) = 0
  potential_local : ∀ v f M, FormalCell.Potential M →
    ∃ R : FormalCorner.Star K, pderiv v (A.embed f M) = rename (free v) R
  square_local : ∀ f (F : FormalCell.Face) i, i ∈ F.val →
    ∀ R : FormalCell.Series K, FormalCell.OnFace F R →
      ∃ S : FormalCorner.Star K, A.embed f R = rename (free (A.slot f i)) S

/-- The sixteen formal star charts, requiring only nonzero tensor parameters. -/
def charts (p q r : K) (h : p*q*r ≠ 0) : Charts (coordinates p q r h) where
  free := free
  free_range := FormalBKPCharts.free_range
  pull := pull p q r
  free_identity := free_identity p q r
  solution := pull_solution p q r h
  potential_local := potential_local p q r
  square_local := square_local p q r

/-- Retraction preserves a square's coefficient support. -/
theorem retract_square_supported (p q r : K) (f : Fin 8) (F : FormalCell.Face)
    (R : Ambient K) (hR : FormalSupported (F.val.image (slot f)) R) :
    FormalCell.OnFace F (retract p q r f R) := by
  intro d hd i hi
  change coeff d (rescaleAlgHom (fun j ↦ (slope p q r j)⁻¹)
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
theorem squareChartDescent (p q r : K) (h : p*q*r ≠ 0) (f i : Fin 8) (j : Fin 3) :
    ∃ F : FormalCell.Face, i ∈ F.val ∧
      ∀ g : FormalCorner.Star K, FormalSupported (formalBKPLowerFace (facet f).1 j) g →
        ∃ R : FormalCell.Series K, FormalCell.OnFace F R ∧
          pull p q r (slot f i) (embed p q r f R) = g := by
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
  exact ⟨retract p q r f (rename (free (slot f i)) g),
    retract_square_supported p q r f F _ hs,
    (congrArg (pull p q r (slot f i)) (embed_retract p q r h f _ hf)).trans
      (free_identity p q r (slot f i) g)⟩

/-- Straightening gives a remainder independent of any prescribed transverse slot. -/
theorem tangential_remainder (a : Fin 8) (R : FormalCell.Series K) :
    ∃ S : FormalCell.Series K, pderiv a S = 0 ∧ equation ∣ R - S := by
  classical
  let : UniformSpace K := ⊥
  have hc : constantCoeff (equation : FormalCell.Series K) = 0 := by simp [equation]
  have hu := FormalCell.normalized_unit (equation_normalized (K := K)) a
  let e := formalStraightening a (equation : FormalCell.Series K) hc hu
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
      (formalStraightening_continuous a (equation : FormalCell.Series K) hc hu).1 B a]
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

/-- A tangential local series uses only the free star at the differential slot. -/
theorem tangential_free [CharZero K] (p q r : K) (h : p*q*r ≠ 0) (f i a : Fin 8)
    (ha : ∀ j, j ≠ a → slot f j ∈ starVertices (slot f i))
    (S : FormalCell.Series K) (hS : pderiv a S = 0) :
    ∃ U : FormalCorner.Star K, embed p q r f S = rename (free (slot f i)) U := by
  classical
  let s : Finset CubeVertex := univ.filter (fun w ↦ w ∈ starVertices (slot f i))
  have hs : FormalSupported s (embed p q r f S) := by
    apply (formalSupported_iff_pderiv s _).mpr
    intro w hw
    have hw' : w ∉ starVertices (slot f i) := by simpa [s] using hw
    rw [embed_derivative p q r h]
    apply sum_eq_zero
    intro j _
    split_ifs with hj
    · have hja : j = a := by
        by_contra hn
        exact hw' (hj ▸ ha j hn)
      subst j
      rw [hS, map_zero, smul_zero]
    · rfl
  refine ⟨killCompl (free (slot f i)) (embed p q r f S), ?_⟩
  symm
  apply rename_killCompl_of_support
  intro d hd w hw
  rw [FormalBKPCharts.free_range]
  exact (mem_filter.mp (hs d hd hw)).2

/-- Restriction to a slot-centred star detects exactly the principal equation ideal. -/
theorem restriction_zero_iff [CharZero K] (p q r : K) (h : p*q*r ≠ 0)
    (f i : Fin 8) (R : FormalCell.Series K) :
    pull p q r (slot f i) (embed p q r f R) = 0 ↔ equation ∣ R := by
  constructor
  · intro hR
    obtain ⟨a, ha⟩ := exists_transverse_slot (coordinates p q r h) f i
    obtain ⟨S, hS, hd⟩ := tangential_remainder a R
    have hz : pull p q r (slot f i) (embed p q r f (R-S)) = 0 := by
      obtain ⟨b, hb⟩ := hd
      rw [hb, map_mul, map_mul, pull_solution p q r h, zero_mul]
    rw [map_sub, map_sub, hR, zero_sub, neg_eq_zero] at hz
    obtain ⟨U, hU⟩ := tangential_free p q r h f i a ha S hS
    rw [hU, free_identity] at hz
    have hamb : embed p q r f S = 0 := by rw [hU, hz, map_zero]
    have hSz : S = 0 := (coordinates p q r h).injective f (hamb.trans (map_zero _).symm)
    simpa only [hSz, sub_zero] using hd
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_mul, pull_solution p q r h, zero_mul]

/-- The sixteen corner equations in the explicit linear solution charts. -/
def CornerEquations (p q r : K) (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v : CubeVertex, (∑ l : Fin 4, faceSign (K := K) (l, v l) •
    pull p q r v (pderiv v (embed p q r (incident v l) (L (incident v l))))) = 0

/-- Actual corner stationarity implies the three-square separation at every centre. -/
theorem corners_separate [CharZero K] (p q r : K) (h : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) (hc : CornerEquations p q r L) :
    Separated p q r L := by
  intro v
  apply formalBKP4Cube_separation (starTerm p q r L v) (cornerLocality p q r h L v)
  change (∑ l, bkpFaceSign (K := K) (l, false) • starTerm p q r L v l) = 0
  simpa only [starTerm, smul_smul, ← mul_assoc, bkpFaceSign_sq, one_mul] using hc v

/-- Separated chart derivatives have actual square-supported representatives modulo
 the normalized equation, with all normalization and orientation factors included. -/
theorem separated_slot_lift [CharZero K] (p q r : K) (h : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) (hs : Separated p q r L) (f i : Fin 8) :
    ∃ (F : Fin 3 → FormalCell.Face) (R : Fin 3 → FormalCell.Series K),
      (∀ j, i ∈ (F j).val ∧ FormalCell.OnFace (F j) (R j)) ∧
      equation ∣ pderiv i (L f) - ∑ j, R j := by
  classical
  let l := (facet f).1
  have hl : incident (slot f i) l = f := slot_incident (coordinates p q r h) f i
  obtain ⟨g, hg, hgs⟩ := hs (slot f i) l
  have hdesc (j : Fin 3) : ∃ (F : FormalCell.Face) (R : FormalCell.Series K),
      i ∈ F.val ∧ FormalCell.OnFace F R ∧ pull p q r (slot f i) (embed p q r f R) = g j := by
    obtain ⟨F, hi, hf⟩ := squareChartDescent p q r h f i j
    obtain ⟨R, hR, he⟩ := hf (g j) (hgs j)
    exact ⟨F, R, hi, hR, he⟩
  choose F R hi hR he using hdesc
  let c := derivativeScale (coordinates p q r h) f i l
  have hc : c ≠ 0 := derivativeScale_ne (coordinates p q r h) f i l
  refine ⟨F, fun j ↦ c⁻¹ • R j, fun j ↦ ⟨hi j, formalSupported_smul (hR j) c⁻¹⟩, ?_⟩
  apply (restriction_zero_iff p q r h f i _).mp
  rw [map_sub, map_sub, map_sum, map_sum]
  simp only [map_smul, he]
  apply sub_eq_zero.mpr
  have hg' : c • pull p q r (slot f i) (embed p q r f (pderiv i (L f))) = ∑ j, g j := by
    have hterm : starTerm p q r L (slot f i) l =
        c • pull p q r (slot f i) (embed p q r f (pderiv i (L f))) := by
      change bkpFaceSign (K := K) (l, false) • (faceSign (K := K) (l, slot f i l) •
        pull p q r (slot f i) (pderiv (slot f i) (embed p q r (incident (slot f i) l)
          (L (incident (slot f i) l))))) = _
      rw [hl]
      have hder : pderiv (slot f i) (embed p q r f (L f)) =
          slope p q r i • embed p q r f (pderiv i (L f)) :=
        slot_derivative (coordinates p q r h) f i (L f)
      rw [hder, map_smul, smul_smul, smul_smul]
      rfl
    rw [← hterm]
    exact hg
  have hscaled := congrArg (fun x : FormalCorner.Star K ↦ c⁻¹ • x) hg'
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_sum] using hscaled

/-- Derivative-extension bridge for arbitrary formal densities. The hypothesis is
separation alone; there is no cell classification or gluing hypothesis. -/
theorem separationLift [CharZero K] (p q r : K) (h : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) (hs : Separated p q r L) :
    ∃ a : Fin 8 → Fin 8 → FormalCell.Series K,
      ∀ f, FormalCell.Supported (a f) ∧ ∀ i, equation ∣ pderiv i (L f) - a f i := by
  classical
  choose F R hR hd using separated_slot_lift p q r h L hs
  refine ⟨fun f i ↦ ∑ j, R f i j, fun f ↦ ⟨?_, hd f⟩⟩
  exact supported_slot_sum (F f) (R f) (fun i j ↦ (hR f i j).1)
    (fun i j ↦ (hR f i j).2)

/-- Concrete derivative extensions from the sixteen actual corner equations.
This concludes only the extension step; it does not classify or glue cell forms. -/
theorem corner_derivative_extensions [CharZero K] (p q r : K) (h : p*q*r ≠ 0)
    (L : Fin 8 → FormalCell.Series K) (hc : CornerEquations p q r L) :
    ∃ a : Fin 8 → Fin 8 → FormalCell.Series K,
      ∀ f, FormalCell.Supported (a f) ∧ ∀ i, equation ∣ pderiv i (L f) - a f i :=
  separationLift p q r h L (corners_separate p q r h L hc)

end
end IntegrableSystems.Variational.VBKP.FormalLinearCharts
