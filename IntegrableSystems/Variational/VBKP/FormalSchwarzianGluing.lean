module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianDescent

/-!
# Formal Schwarzian corner no-go on the simultaneous regular locus

For arbitrary formal densities, the sixteen actual corner equations imply a
single square-supported two-cochain, eight constants, and eight multiples of
the squares of the translated cleared equations. The only geometric input is
`Charts`: solution pullbacks fixing the eleven independent star variables.
Locality, square descent, the restriction kernel, derivative representatives,
closedness, face rigidity, off-shell gluing, and square division are proved.
This is a formal statement; existence or convergence of the charts is separate.
-/

@[expose] public section
noncomputable section
namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianGluing

open Finset MvPowerSeries FormalCorner
open FormalBKPCharts (free slot)

variable {K : Type*} [Field K] [CharZero K]
variable (x : Fin 16 → K) (hx : FormalSchwarzianEight.Locus x) (T : Charts x hx)

/-- Geometric facet cochain of the constructed normalized embeddings. -/
def ambientFaces (L : Fin 8 → FormalCell.Series K) (f : ThreeFace) : Ambient K :=
  embed x (faceEquiv.symm f) (L (faceEquiv.symm f))

/-- The chart expression used by `CornerEquations`. -/
def chartCorner (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) : FormalCorner.Star K :=
  ∑ l, faceSign (K := K) (l, v l) •
    T.pull v (pderiv v (embed x (incident v l) (L (incident v l))))

/-- Supported derivative extensions are closed, hence all eight normalized
Schwarzian cells supply supported potentials simultaneously. -/
theorem face_potentials (L : Fin 8 → FormalCell.Series K)
    (hc : CornerEquations x hx T L) :
    ∃ M : Fin 8 → FormalCell.Series K, (∀ f, FormalCell.Potential (M f)) ∧
      ∀ f i, equation x f ∣ pderiv i (L f - M f) := by
  obtain ⟨p, hp⟩ := corner_derivative_extensions x hx T L hc
  obtain ⟨M, hM⟩ := FormalSchwarzianEight.simultaneous_formal_rigidity hx p
    (fun f ↦ (hp f).1)
    (fun f ↦ representatives_closed _ _ _ (hp f).2)
  refine ⟨M, fun f ↦ (hM f).1, ?_⟩
  intro f i
  simpa only [map_sub, (hM f).2 i] using (hp f).2 i

omit [CharZero K] in
/-- Multiples of the face equation have zero pulled-back ambient derivatives whenever
all their local first derivatives are multiples of that equation. This follows from
the stated coordinate differentiation rule and the eight chart equations. -/
theorem chart_derivative_zero (f : Fin 8) (R : FormalCell.Series K)
    (h : ∀ i, equation x f ∣ pderiv i R) (v : CubeVertex) :
    T.pull v (pderiv v (embed x f R)) = 0 := by
  rw [embed_derivative x hx, map_sum]
  apply sum_eq_zero
  intro i _
  split_ifs
  · obtain ⟨b, hb⟩ := h i
    simp only [map_smul, hb, map_mul, T.solution, zero_mul, smul_zero]
  · exact map_zero _

omit [CharZero K] in
/-- The chart expression is exactly the restriction of the ambient derivative of
the signed action. The four nonincident faces vanish by their vertex stencils. -/
theorem ambient_corner_eq (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) :
    T.pull v (pderiv v (StencilExactnessSeries.boundaryTop (K := K) (ambientFaces x L))) =
      chartCorner x hx T L v := by
  simp only [StencilExactnessSeries.boundaryTop, map_sum,
    Fintype.sum_prod_type, chartCorner, ambientFaces]
  apply sum_congr rfl
  intro l _
  have hoff (b : Bool) (hb : v l ≠ b) :
      pderiv v (embed x (faceEquiv.symm (l, b)) (L (faceEquiv.symm (l, b)))) = 0 := by
    apply derivative_off_face (coordinates x hx)
    simpa only [facet_inverse, threeFaceVertices, Set.mem_ofPred_eq] using hb
  cases hv : v l <;> simp [incident, hv, hoff]

omit [CharZero K] in
/-- Local gradient congruences imply equality of all chart corner expressions. -/
theorem corners_congr (L M : Fin 8 → FormalCell.Series K)
    (h : ∀ f i, equation x f ∣ pderiv i (L f - M f)) (v : CubeVertex) :
    chartCorner x hx T L v = chartCorner x hx T M v := by
  have he (f : Fin 8) : T.pull v (pderiv v (embed x f (L f))) =
      T.pull v (pderiv v (embed x f (M f))) := by
    apply sub_eq_zero.mp
    simpa only [map_sub] using chart_derivative_zero x hx T f (L f - M f) (h f) v
  simp only [chartCorner, he]

omit [CharZero K] in
/-- A chart that fixes all eleven free variables is injective on their embedded series.
Thus an ambient series in the free-variable image vanishes if its chart restriction does. -/
theorem free_star_descent (v : CubeVertex) (R : Ambient K)
    (hfree : ∃ S : FormalCorner.Star K, R = rename (free v) S) (hz : T.pull v R = 0) : R = 0 := by
  obtain ⟨S, rfl⟩ := hfree
  have hS : S = 0 := (T.free_identity v S).symm.trans hz
  rw [hS, map_zero]

omit [CharZero K] in
/-- The derivative of the signed sum of face potentials is itself a series in the
eleven free variables. This uses the proved geometric locality of square potentials. -/
theorem potential_action_local (M : Fin 8 → FormalCell.Series K)
    (hM : ∀ f, FormalCell.Potential (M f)) (v : CubeVertex) :
    ∃ S : FormalCorner.Star K,
      pderiv v (StencilExactnessSeries.boundaryTop (K := K) (ambientFaces x M)) =
        rename (free v) S := by
  have hl (f : ThreeFace) : ∃ S : FormalCorner.Star K,
      pderiv v (ambientFaces x M f) = rename (free v) S :=
    potential_local x v _ _ (hM _)
  choose S hS using hl
  refine ⟨∑ f, faceSign (K := K) f • S f, ?_⟩
  simp only [StencilExactnessSeries.boundaryTop, map_sum, Derivation.map_smul,
    map_smul, hS]

/-- Once the face gradients represent the density gradients modulo `Q`, the sixteen
corners of the potentials vanish *off shell*. Characteristic zero then makes their
signed ambient action a constant. No closure or constant-action bridge is assumed. -/
theorem potential_action_constant (L M : Fin 8 → FormalCell.Series K)
    (hM : ∀ f, FormalCell.Potential (M f))
    (h : ∀ f i, equation x f ∣ pderiv i (L f - M f))
    (hc : CornerEquations x hx T L) :
    ∃ c : K, StencilExactnessSeries.boundaryTop (K := K) (ambientFaces x M) = C c := by
  have hzero (v : CubeVertex) :
      pderiv v (StencilExactnessSeries.boundaryTop (K := K) (ambientFaces x M)) = 0 := by
    apply free_star_descent x hx T v _ (potential_action_local x M hM v)
    rw [ambient_corner_eq, ← corners_congr x hx T L M h v]
    exact hc v
  refine ⟨constantCoeff (StencilExactnessSeries.boundaryTop (K := K) (ambientFaces x M)), ?_⟩
  apply MvPowerSeries.pderiv.ext
  · intro v
    rw [hzero, pderiv_C]
  · simp

/-- Constructed straightening and its proved continuous chain rule give Taylor
division by the square of any normalized equation. The only density input is
that every first derivative is divisible by that equation. -/
theorem square_division {F : FormalCell.Series K}
    {H : Fin 8 → Fin 8 → K} (hF : FormalCell.Normalized F H)
    (R : FormalCell.Series K) (h : ∀ i, F ∣ pderiv i R) :
    ∃ (c : K) (g : FormalCell.Series K), R = C c + F ^ 2 * g := by
  let : UniformSpace K := ⊥
  let e := formalStraightening 0 F hF.constant (FormalCell.normalized_unit hF 0)
  have hX : e.symm F = X 0 := by
    apply e.injective
    simp [e]
  have hd (i : Fin 8) : (X 0 : FormalCell.Series K) ∣ pderiv i (e.symm R) := by
    change X 0 ∣ pderiv i (e.symm.toAlgHom R)
    rw [continuous_endomorphism_chain_rule e.symm.toAlgHom
      (formalStraightening_continuous 0 F hF.constant
        (FormalCell.normalized_unit hF 0)).2 R i]
    apply dvd_sum
    intro j _
    obtain ⟨b, hb⟩ := h j
    change X 0 ∣ e.symm (pderiv j R) * _
    rw [hb, map_mul, hX]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  let c := constantCoeff (e.symm R)
  have hlow := low_jet_zero (e.symm R) hd
  have hC : e.symm (C c) = C c := e.symm.commutes c
  obtain ⟨g, hg⟩ := exists_formal_square_quotient 0 F (R - C c) hF.constant
    (FormalCell.normalized_unit hF 0) (by
      change ∀ d, d 0 < 2 → coeff d (e.symm (R - C c)) = 0
      simpa only [map_sub, hC] using hlow)
  exact ⟨c, g, (sub_eq_iff_eq_add.mp hg).trans (add_comm _ _)⟩

/-- **Schwarzian corner no-go on the simultaneous regular locus.**
The decomposition uses one common ambient two-cochain. The remainder is the
square of each actual cleared equation, as identified by `embed_equation`.
No density-dependent descent, gluing or division hypothesis is assumed. -/
theorem corner_no_go (L : Fin 8 → FormalCell.Series K)
    (hc : CornerEquations x hx T L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, embed x f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (embed x f (equation x f)) ^ 2 * embed x f (g f) := by
  obtain ⟨M, hM, hLM⟩ := face_potentials x hx T L hc
  obtain ⟨C₀, hC₀⟩ := potential_action_constant x hx T L M hM hLM hc
  have hloc (f : ThreeFace) : StencilExactnessSeries.Supported
      (threeFaceVertices f) (ambientFaces x M f) := by
    simpa only [ambientFaces, facet_inverse, coordinates] using
      (coordinates x hx).local_series (faceEquiv.symm f) (M (faceEquiv.symm f))
  obtain ⟨m, b, hm, hb, _⟩ :=
    StencilExactnessSeries.stencil_exactness_series (ambientFaces x M) hloc C₀ hC₀
  have hdiv (f : Fin 8) : ∃ (c : K) (g : FormalCell.Series K),
      L f - M f = C c + equation x f ^ 2 * g :=
    square_division (equation_normalized x hx f) (L f - M f) (hLM f)
  choose c g hcg using hdiv
  refine ⟨m, fun f ↦ b (facet f) + c f, g, hm, ?_⟩
  intro f
  have hL : L f = M f + C (c f) + equation x f ^ 2 * g f := by
    linear_combination hcg f
  have hMf := hb (facet f)
  simp only [ambientFaces, inverse_facet] at hMf
  have hconst : embed x f (C (c f)) = C (c f) := (embed x f).commutes (c f)
  rw [hL, map_add, map_add, hconst, hMf, map_mul, map_pow, map_add]
  ring

/-- The same conclusion written with the original translated cleared equations,
rather than their normalized local presentation. -/
theorem corner_no_go_cleared (L : Fin 8 → FormalCell.Series K)
    (hc : CornerEquations x hx T L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, embed x f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (FormalSchwarzianCell.cleared (fun i ↦
            C (FormalSchwarzianEight.face x f i) + X (slot f i))) ^ 2 *
              embed x f (g f) := by
  simpa only [embed_equation x hx] using corner_no_go x hx T L hc

end IntegrableSystems.Variational.VBKP.FormalSchwarzianGluing
