module

public import IntegrableSystems.Variational.VBKP.FormalSeparation
public import IntegrableSystems.Variational.VBKP.FormalCellRigidity
public import IntegrableSystems.Variational.VBKP.FormalStraightening
public import IntegrableSystems.Variational.VBKP.FormalTaylorDivision
public import IntegrableSystems.Variational.VBKP.StencilExactnessSeries

/-!
# Conditional formal BKP/Miwa four-cube corner rigidity

Headline for `VBKPAxiomAudit`: `formalBKP_miwa_corner_no_go`.

This module assembles formal separation, conditional cell rigidity, constructed
transverse division, and off-shell stencil exactness. Everything is over a
characteristic-zero field; there is no convergence assertion.

The remaining inputs are deliberately visible. `FaceCoordinates` specifies the
normalized face embeddings and their differentiation rule. `StarCharts` specifies
all sixteen solution charts, their eleven free variables, and locality of face
potential derivatives in those variables. `CornerLocality` is the seven-variable
locality used by `FormalSeparation`. Two additional bridge Props are exposed:
`SeparationLift` transports separated chart derivatives to ambient face-supported
extensions modulo the face equation; `InverseChainRule` is the formal chain rule
for the inverse of the constructed straightening. Neither bridge is proved here.
The quadratic polynomial hypothesis `hbase` has exactly the type required by
`FormalCell.miwa_formal_rigidity`; its discharge is a separate module's task.

The implications after these inputs are proved: separated extensions are closed,
cell rigidity gives face potentials, the chain rule gives vanishing of the first
transverse jet, Taylor division gives equation squares, and free-star injectivity
upgrades the potential corners to ambient identities. Stencil exactness then
produces a single square-supported formal two-cochain. In particular, no gluing,
constant-action, division, or final decomposition conclusion is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace FormalCorner

open Finset MvPowerSeries
open Finsupp (single)

noncomputable section

variable {K : Type*} [Field K]

/-- The ambient sixteen-variable ring. Its variables are deviations from the base point. -/
abbrev Ambient (K : Type*) := MvPowerSeries CubeVertex K

/-- The eleven independent variables in a vertex-centred star chart. -/
abbrev Star (K : Type*) := MvPowerSeries (Fin 11) K

/-- Face label `2l+s`, with the side varying fastest. -/
def facet (f : Fin 8) : ThreeFace :=
  (⟨f.val / 2, by omega⟩, decide (f.val % 2 = 1))

/-- The eight labels enumerate exactly the eight geometric facets. -/
theorem facet_bijective : Function.Bijective facet := by decide

/-- Convert between the paper's eight labels and the stencil complex's facet indices. -/
def faceEquiv : Fin 8 ≃ ThreeFace := Equiv.ofBijective facet facet_bijective

/-- The four faces incident to a vertex, indexed by their fixed direction. -/
def incident (v : CubeVertex) (l : Fin 4) : Fin 8 := faceEquiv.symm (l, v l)

/-- The radius-two star is the set of eleven vertices at distance at most two. -/
def starVertices (v : CubeVertex) : Set CubeVertex :=
  {w | (univ.filter fun i : Fin 4 ↦ v i ≠ w i).card ≤ 2}

/-- Normalized Miwa quadrics at a torus point. `normalized` specifies slopes one
and the Miwa Hessian; `quadric` excludes higher Taylor terms. Nonzero original
slopes are specified separately in `FaceCoordinates`. The base point is recorded
explicitly, although only the normalized formal data enter the algebraic proof. -/
structure MiwaData (K : Type*) [Field K] where
  point : CubeVertex → K
  torus : ∀ v, point v ≠ 0
  equation : Fin 8 → FormalCell.Series K
  kappa : Fin 8 → Fin 4 → K
  kappa_ne : ∀ f i, kappa f i ≠ 0
  normalized : ∀ f, FormalCell.Normalized (equation f) (tripleMiwaH (kappa f))
  quadric : ∀ f, equation f =
    ((tripleLinear (fun _ ↦ (1 : K)) + tripleQuadratic (tripleMiwaH (kappa f)) :
      TriplePoly K) : FormalCell.Series K)

/-- Formal normalized face coordinates. The local variables have the slot order
of `FormalCell`; `slope` is the nonzero diagonal normalization factor. The explicit
chain rule is an interface hypothesis for the given algebra embeddings. -/
structure FaceCoordinates (K : Type*) [Field K] where
  embed : Fin 8 → FormalCell.Series K →ₐ[K] Ambient K
  injective : ∀ f, Function.Injective (embed f)
  slot : Fin 8 → Fin 8 → CubeVertex
  slots : ∀ f, Function.Injective (slot f) ∧ Set.range (slot f) = threeFaceVertices (facet f)
  slope : Fin 8 → Fin 8 → K
  slope_ne : ∀ f i, slope f i ≠ 0
  variable_eq : ∀ f i, embed f (X i) = C (slope f i) * X (slot f i)
  local_series : ∀ f R, StencilExactnessSeries.Supported
    (threeFaceVertices (facet f)) (embed f R)
  derivative : ∀ f R v, pderiv v (embed f R) =
    ∑ i, if slot f i = v then slope f i • embed f (pderiv i R) else 0

/-- Formal charts at all sixteen vertices. `free_identity` is an identity for
arbitrary series, so the eleven star variables really are free. `solution` imposes
all eight equations. `potential_local` states the exact radius-two locality needed
to descend a face-potential corner to an ambient identity. It is an explicit chart
interface obligation, rather than a claimed construction of these charts. -/
structure StarCharts (D : MiwaData K) (A : FaceCoordinates K) where
  free : CubeVertex → Fin 11 ↪ CubeVertex
  free_range : ∀ v, Set.range (free v) = starVertices v
  pull : CubeVertex → Ambient K →ₐ[K] Star K
  free_identity : ∀ v R, pull v (rename (free v) R) = R
  solution : ∀ v f, pull v (A.embed f (D.equation f)) = 0
  potential_local : ∀ v f M, FormalCell.Potential M →
    ∃ R : Star K, pderiv v (A.embed f M) = rename (free v) R

variable (D : MiwaData K) (A : FaceCoordinates K) (T : StarCharts D A)

/-- Embed the local densities as a facet-indexed ambient three-cochain. -/
def ambientFaces (L : Fin 8 → FormalCell.Series K) (f : ThreeFace) : Ambient K :=
  A.embed (faceEquiv.symm f) (L (faceEquiv.symm f))

/-- The signed four-term corner expression in the chart at `v`. -/
def chartCorner (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) : Star K :=
  ∑ l, faceSign (K := K) (l, v l) •
    T.pull v (pderiv v (A.embed (incident v l) (L (incident v l))))

/-- Sixteen formal ambient corner equations, restricted to the sixteen star charts. -/
def CornerEquations (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v, chartCorner D A T L v = 0

/-- Change only the orientation of each incident summand to the lower-face convention
used by `FormalSeparation`. Each of the two sign factors has square one. -/
def starTerm (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) (l : Fin 4) : Star K :=
  bkpFaceSign (K := K) (l, false) • (faceSign (K := K) (l, v l) •
    T.pull v (pderiv v (A.embed (incident v l) (L (incident v l)))))

/-- Seven-variable locality of the extended derivatives in each free star chart.
This is precisely the coefficient locality assumed by formal lower-face separation. -/
def CornerLocality (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v l, FormalSupported (bkpLowerStencil l) (starTerm D A T L v l)

/-- All the separated square decompositions, with their actual star coordinates. -/
def Separated (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v l, FormalFaceSum (formalBKPLowerFace l) (starTerm D A T L v l)

/-- First remaining bridge: separated chart derivatives admit square-supported
ambient face extensions representing the actual derivatives of `L` modulo `Q`.
It includes the diagonal slope conversion and the local slot relabelling; neither
of those identifications follows merely from a chart-local support decomposition. -/
def SeparationLift (L : Fin 8 → FormalCell.Series K) : Prop :=
  Separated D A T L → ∃ p : Fin 8 → Fin 8 → FormalCell.Series K,
    ∀ f, FormalCell.Supported (p f) ∧
      ∀ i, D.equation f ∣ pderiv i (L f) - p f i

/-- Constructed transverse coordinate on a normalized face, with slot zero transverse. -/
def normalChart (f : Fin 8) : FormalCell.Series K ≃ₐ[K] FormalCell.Series K :=
  formalStraightening 0 (D.equation f) (D.normalized f).constant
    (FormalCell.normalized_unit (D.normalized f) 0)

/-- Second remaining bridge: the chain rule for the inverse of the *constructed*
formal straightening. This is an identity for every series, independent of the
density and of the corner equations; it assumes no first-jet vanishing or division. -/
def InverseChainRule : Prop :=
  ∀ f R i, pderiv i ((normalChart D f).symm R) =
    ∑ j, (normalChart D f).symm (pderiv j R) *
      pderiv i ((normalChart D f).symm (X j))

/-- Orienting the chart summands by the lower-face signs recovers the corner expression. -/
theorem starTerm_sum (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) :
    ∑ l, bkpFaceSign (K := K) (l, false) • starTerm D A T L v l =
      chartCorner D A T L v := by
  simp only [starTerm, smul_smul, ← mul_assoc, bkpFaceSign_sq, one_mul, chartCorner]

/-- Sixteen chart corner equations and their locality imply all four-face
Stanley–Reisner separations at every centre, without any symmetry reduction. -/
theorem corners_separate (L : Fin 8 → FormalCell.Series K)
    (hl : CornerLocality D A T L) (hc : CornerEquations D A T L) :
    Separated D A T L := by
  intro v
  apply formalBKP4Cube_separation (starTerm D A T L v) (hl v)
  exact (starTerm_sum D A T L v).trans (hc v)

/-- Derivative representatives modulo a hypersurface equation form a closed one-form
on that hypersurface. The exterior witnesses are extracted from divisibility. -/
theorem representatives_closed (Q L : FormalCell.Series K)
    (p : Fin 8 → FormalCell.Series K) (h : ∀ i, Q ∣ pderiv i L - p i) :
    FormalCell.Closed Q p := by
  choose a ha using h
  have hp (i : Fin 8) : p i = pderiv i L - Q * a i := by
    linear_combination -(ha i)
  refine ⟨fun i ↦ -a i, fun i j ↦ pderiv j (a i) - pderiv i (a j), ?_⟩
  intro i j
  simp only [FormalCell.curl, hp, map_sub, Derivation.leibniz, smul_eq_mul]
  rw [formalPderiv_comm i j L]
  ring

/-- Multiples of the face equation have zero pulled-back ambient derivatives whenever
all their local first derivatives are multiples of that equation. This follows from
the stated coordinate differentiation rule and the eight chart equations. -/
theorem chart_derivative_zero (f : Fin 8) (R : FormalCell.Series K)
    (h : ∀ i, D.equation f ∣ pderiv i R) (v : CubeVertex) :
    T.pull v (pderiv v (A.embed f R)) = 0 := by
  rw [A.derivative, map_sum]
  apply sum_eq_zero
  intro i _
  split_ifs
  · obtain ⟨b, hb⟩ := h i
    simp only [map_smul, hb, map_mul, T.solution, zero_mul, smul_zero]
  · exact map_zero _

/-- Slot zero in the constructed chart is exactly the normalized face equation. -/
theorem normalChart_X (f : Fin 8) : normalChart D f (X 0) = D.equation f := by
  exact formalStraightening_X _ _ _ _

/-- The chain-rule bridge transports equation-divisible derivatives to derivatives
divisible by the straightened transverse variable. -/
theorem inverse_derivatives_divisible (hchain : InverseChainRule D) (f : Fin 8)
    (R : FormalCell.Series K) (h : ∀ i, D.equation f ∣ pderiv i R) :
    ∀ i, (X 0 : FormalCell.Series K) ∣ pderiv i ((normalChart D f).symm R) := by
  intro i
  rw [hchain f R i]
  apply dvd_sum
  intro j _
  obtain ⟨b, hb⟩ := h j
  have hQ : (normalChart D f).symm (D.equation f) = X 0 := by
    rw [← normalChart_X D f, AlgEquiv.symm_apply_apply]
  rw [hb, map_mul, hQ]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- In characteristic zero, if all first derivatives are divisible by one coordinate,
subtracting the constant term kills every coefficient of transverse degree below two. -/
theorem low_jet_zero [CharZero K] (R : FormalCell.Series K)
    (h : ∀ i, (X 0 : FormalCell.Series K) ∣ pderiv i R) :
    ∀ d, d 0 < 2 → coeff d (R - C (constantCoeff R)) = 0 := by
  intro d hd
  by_cases hd0 : d = 0
  · subst d
    simp
  have hcoeff : coeff d R = 0 := by
    obtain ⟨i, hi, htrans⟩ :
        ∃ i : Fin 8, d i ≠ 0 ∧ (d - single i 1 : Fin 8 →₀ ℕ) 0 = 0 := by
      by_cases ht : d 0 = 0
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd0
        change d i ≠ 0 at hi
        exact ⟨i, hi, by simp [ht]⟩
      · have ht1 : d 0 = 1 := by omega
        exact ⟨0, by omega, by simp [ht1]⟩
    have hle : single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hz := X_dvd_iff.mp (h i) (d - single i 1) htrans
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hz
    let e : Fin 8 →₀ ℕ := d - single i 1
    have hn : (e i : K) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (e i)
    exact (mul_eq_zero.mp hz).resolve_right hn
  simp [map_sub, hcoeff, coeff_C_of_ne_zero hd0]

/-- Facewise Taylor division is derived from the chain-rule bridge and actual
derivative congruences. The quotient is a formal series, with no degree bound. -/
theorem face_square_division [CharZero K] (hchain : InverseChainRule D) (f : Fin 8)
    (R : FormalCell.Series K) (h : ∀ i, D.equation f ∣ pderiv i R) :
    ∃ (c : K) (g : FormalCell.Series K), R = C c + D.equation f ^ 2 * g := by
  let c := constantCoeff ((normalChart D f).symm R)
  have hlow := low_jet_zero _ (inverse_derivatives_divisible D hchain f R h)
  have hC : (normalChart D f).symm (C c) = C c :=
    (normalChart D f).symm.commutes c
  obtain ⟨g, hg⟩ := exists_formal_square_quotient 0 (D.equation f) (R - C c)
    (D.normalized f).constant (FormalCell.normalized_unit (D.normalized f) 0)
    (by
      change ∀ d, d 0 < 2 → coeff d ((normalChart D f).symm (R - C c)) = 0
      simpa only [map_sub, hC] using hlow)
  exact ⟨c, g, (sub_eq_iff_eq_add.mp hg).trans (add_comm _ _)⟩

/-- Taking the inverse label and then its geometric facet recovers the facet. -/
theorem facet_inverse (f : ThreeFace) : facet (faceEquiv.symm f) = f :=
  faceEquiv.apply_symm_apply f

/-- Taking the geometric facet and then its label recovers the label. -/
theorem inverse_facet (f : Fin 8) : faceEquiv.symm (facet f) = f :=
  faceEquiv.symm_apply_apply f

/-- A face-local density has zero ambient derivative at every vertex outside its facet. -/
theorem derivative_off_face (f : Fin 8) (R : FormalCell.Series K) (v : CubeVertex)
    (hv : v ∉ threeFaceVertices (facet f)) : pderiv v (A.embed f R) = 0 := by
  rw [A.derivative]
  apply sum_eq_zero
  intro i _
  have hi : A.slot f i ≠ v := by
    intro he
    apply hv
    rw [← (A.slots f).2, ← he]
    exact ⟨i, rfl⟩
  simp only [ite_eq_right hi]

/-- The chart expression is exactly the restriction of the ambient derivative of
the signed action. The four nonincident faces vanish by their vertex stencils. -/
theorem ambient_corner_eq (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) :
    T.pull v (pderiv v (StencilExactnessSeries.boundaryTop (K := K) (ambientFaces A L))) =
      chartCorner D A T L v := by
  simp only [StencilExactnessSeries.boundaryTop, map_sum,
    Fintype.sum_prod_type, chartCorner, ambientFaces]
  apply sum_congr rfl
  intro l _
  have hoff (b : Bool) (hb : v l ≠ b) :
      pderiv v (A.embed (faceEquiv.symm (l, b)) (L (faceEquiv.symm (l, b)))) = 0 := by
    apply derivative_off_face A
    simpa only [facet_inverse, threeFaceVertices, Set.mem_ofPred_eq] using hb
  cases hv : v l <;> simp [incident, hv, hoff]

/-- Local gradient congruences imply equality of all chart corner expressions. -/
theorem corners_congr (L M : Fin 8 → FormalCell.Series K)
    (h : ∀ f i, D.equation f ∣ pderiv i (L f - M f)) (v : CubeVertex) :
    chartCorner D A T L v = chartCorner D A T M v := by
  have he (f : Fin 8) : T.pull v (pderiv v (A.embed f (L f))) =
      T.pull v (pderiv v (A.embed f (M f))) := by
    apply sub_eq_zero.mp
    simpa only [map_sub] using chart_derivative_zero D A T f (L f - M f) (h f) v
  simp only [chartCorner, he]

/-- A chart that fixes all eleven free variables is injective on their embedded series.
Thus an ambient series in the free-variable image vanishes if its chart restriction does. -/
theorem free_star_descent (v : CubeVertex) (R : Ambient K)
    (hfree : ∃ S : Star K, R = rename (T.free v) S) (hz : T.pull v R = 0) : R = 0 := by
  obtain ⟨S, rfl⟩ := hfree
  have hS : S = 0 := (T.free_identity v S).symm.trans hz
  rw [hS, map_zero]

/-- The derivative of the signed sum of face potentials is itself a series in the
eleven free variables. This uses only the explicit potential-locality chart input. -/
theorem potential_action_local (M : Fin 8 → FormalCell.Series K)
    (hM : ∀ f, FormalCell.Potential (M f)) (v : CubeVertex) :
    ∃ S : Star K,
      pderiv v (StencilExactnessSeries.boundaryTop (K := K) (ambientFaces A M)) =
        rename (T.free v) S := by
  have hl (f : ThreeFace) : ∃ S : Star K,
      pderiv v (ambientFaces A M f) = rename (T.free v) S :=
    T.potential_local v _ _ (hM _)
  choose S hS using hl
  refine ⟨∑ f, faceSign (K := K) f • S f, ?_⟩
  simp only [StencilExactnessSeries.boundaryTop, map_sum, Derivation.map_smul,
    map_smul, hS]

/-- Once the face gradients represent the density gradients modulo `Q`, the sixteen
corners of the potentials vanish *off shell*. Characteristic zero then makes their
signed ambient action a constant. No closure or constant-action bridge is assumed. -/
theorem potential_action_constant [CharZero K] (L M : Fin 8 → FormalCell.Series K)
    (hM : ∀ f, FormalCell.Potential (M f))
    (h : ∀ f i, D.equation f ∣ pderiv i (L f - M f))
    (hc : CornerEquations D A T L) :
    ∃ c : K, StencilExactnessSeries.boundaryTop (K := K) (ambientFaces A M) = C c := by
  have hzero (v : CubeVertex) :
      pderiv v (StencilExactnessSeries.boundaryTop (K := K) (ambientFaces A M)) = 0 := by
    apply free_star_descent D A T v _ (potential_action_local D A T M hM v)
    rw [ambient_corner_eq, ← corners_congr D A T L M h v]
    exact hc v
  refine ⟨constantCoeff (StencilExactnessSeries.boundaryTop (K := K) (ambientFaces A M)), ?_⟩
  apply MvPowerSeries.pderiv.ext
  · intro v
    rw [hzero, pderiv_C]
  · simp

/-- Separation, the extension bridge, and conditional Miwa cell rigidity give one
six-square potential on each of the eight faces, with actual gradient congruences.
Closedness of the lifted one-forms is proved from those congruences. -/
theorem face_potentials [CharZero K] (L : Fin 8 → FormalCell.Series K)
    (hl : CornerLocality D A T L) (hc : CornerEquations D A T L)
    (hlift : SeparationLift D A T L)
    (hbase : ∀ q : Fin 8 → TriplePoly K,
      UniversalSymbol.Supported FormalCell.faceSet 2 q → UniversalSymbol.ClosedOn 1 q →
      ∀ i j, octExterior q i j = 0) :
    ∃ M : Fin 8 → FormalCell.Series K, (∀ f, FormalCell.Potential (M f)) ∧
      ∀ f i, D.equation f ∣ pderiv i (L f - M f) := by
  obtain ⟨p, hp⟩ := hlift (corners_separate D A T L hl hc)
  have hm (f : Fin 8) : ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, pderiv i M = p f i :=
    FormalCell.miwa_formal_rigidity (D.kappa f) (D.kappa_ne f) (D.normalized f)
      (hp f).1 (representatives_closed _ _ _ (hp f).2) hbase
  choose M hM hgrad using hm
  refine ⟨M, hM, ?_⟩
  intro f i
  simpa only [map_sub, hgrad] using (hp f).2 i

end
end FormalCorner

open FormalCorner MvPowerSeries in
/-- **Formal BKP/Miwa four-cube corner rigidity, with explicit bridges.**
Over a characteristic-zero field, let the eight normalized face equations be Miwa
quadrics with nonzero `kappa`, and let the recorded base point be a torus point.
Assume the injective face embeddings and their nonzero normalization slopes in `A`,
all sixteen eleven-variable solution charts in `T` (including free-variable and
potential-locality identities), and seven-variable corner locality `hlocal`.
If the sixteen formal corner equations `hcorner` hold, then the derivative-extension
bridge `hlift`, the inverse-straightening chain rule `hchain`, and the polynomial
quadratic base `hbase` imply the displayed decomposition by a *single* square-supported
formal two-cochain, facewise constants, and face-equation squares.

The equality is in the common ambient sixteen-variable ring: `A.embed` identifies
each local density with its faithful ambient realization, and `boundaryTwo` is the
existing horizontal differential with its prescribed incidence signs. The quotients
are local eight-variable formal series. The bridges and the construction of the
coordinate/chart data remain hypotheses; this is not an unconditional geometric
no-go theorem or an analytic convergence theorem. -/
theorem formalBKP_miwa_corner_no_go {K : Type*} [Field K] [CharZero K]
    (D : MiwaData K) (A : FaceCoordinates K) (T : StarCharts D A)
    (L : Fin 8 → FormalCell.Series K)
    (hlocal : CornerLocality D A T L) (hcorner : CornerEquations D A T L)
    (hlift : SeparationLift D A T L) (hchain : InverseChainRule D)
    (hbase : ∀ q : Fin 8 → TriplePoly K,
      UniversalSymbol.Supported FormalCell.faceSet 2 q → UniversalSymbol.ClosedOn 1 q →
      ∀ i j, octExterior q i j = 0) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, A.embed f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (A.embed f (D.equation f)) ^ 2 * A.embed f (g f) := by
  obtain ⟨M, hM, hLM⟩ := face_potentials D A T L hlocal hcorner hlift hbase
  obtain ⟨C₀, hC₀⟩ := potential_action_constant D A T L M hM hLM hcorner
  have hloc (f : ThreeFace) : StencilExactnessSeries.Supported
      (threeFaceVertices f) (ambientFaces A M f) := by
    simpa only [ambientFaces, facet_inverse] using
      A.local_series (faceEquiv.symm f) (M (faceEquiv.symm f))
  obtain ⟨m, b, hm, hb, _⟩ :=
    StencilExactnessSeries.stencil_exactness_series (ambientFaces A M) hloc C₀ hC₀
  have hdiv (f : Fin 8) : ∃ (c : K) (g : FormalCell.Series K),
      L f - M f = C c + D.equation f ^ 2 * g :=
    face_square_division D hchain f (L f - M f) (hLM f)
  choose c g hcg using hdiv
  refine ⟨m, fun f ↦ b (facet f) + c f, g, hm, ?_⟩
  intro f
  have hL : L f = M f + C (c f) + D.equation f ^ 2 * g f := by
    linear_combination hcg f
  have hMf := hb (facet f)
  simp only [ambientFaces, inverse_facet] at hMf
  have hconst : A.embed f (C (c f)) = C (c f) := (A.embed f).commutes (c f)
  rw [hL, map_add, map_add, hconst, hMf, map_mul, map_pow, map_add]
  ring

end IntegrableSystems.Variational.VBKP
