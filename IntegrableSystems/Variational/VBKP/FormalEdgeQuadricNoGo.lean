module

public import IntegrableSystems.Variational.VBKP.FormalRigidityUnconditional
public import IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert
public import IntegrableSystems.Variational.VBKP.FormalBKPCharts
public import Mathlib.RingTheory.PowerSeries.Log

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Formal edge-quadric four-cube corner rigidity

Headline for the audit: `formal_edge_quadric_corner_no_go`.

The equations are the actual families `E(1,r,0)`, with `r ≠ 0`, and `E(1,-1,1)`.
Their normalized Hessian is `tripleEdgeH k`, with `k ≠ 0`. The triple tests put the
first jet of every supported closed cell form on the alternating line modulo
square gradients. The universal cube symbol eliminates every higher degree once
that first jet is trivial. Neither a polynomial symbol base nor any bound on the
degree of the density is assumed.

The cell quotient is also realized: formal logarithms construct the supported
closed form `2 Q dP - 2 P dQ`, whose ambient curl is nonzero. Every supported
closed form is a unique scalar multiple of it modulo a supported formal gradient.

The four-cube geometry is an explicit interface. It records compatible slot labels,
solution charts fixing the eleven free variables, and descent of local squares
into those free variables. Corner locality and the separated derivative extension
are additional, explicitly named hypotheses, as in `FormalCornerNoGo`. In particular,
the interface does not assume a gluing equation, a vanished cell coefficient, a
potential, constant action, or Taylor division. Those conclusions are proved here.

Square locality descends the extended corners to ambient identities. Their
antisymmetric first derivatives give exactly the eight rows of the universal
diagonal gluing certificate. All eight coefficients therefore vanish. Formal
integration, constructed straightening, Taylor division, and stencil exactness
then give one supported two-cochain, constants, and face-equation squares.
There is no assertion of analytic convergence or construction of the chart data.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP
namespace FormalEdgeQuadric

open Finset MvPowerSeries FormalCorner

noncomputable section

variable {K : Type*} [Field K]

/-- The edge polynomial in the local order `000,100,010,001,110,101,011,111`. -/
def polynomial {R : Type*} [CommRing R] (r c : R) (x : Fin 8 → R) : R :=
  (x 0 + r * x 2 + c) * (x 5 + r * x 7 + c) -
    (x 1 + r * x 4 + c) * (x 3 + r * x 6 + c)

/-- Exactly the two edge-quadric families covered by the census. -/
def CensusParameters (r c : K) : Prop :=
  (r ≠ 0 ∧ c = 0) ∨ (r = -1 ∧ c = 1)

/-- Interpret the gluing certificate's decimal labels as geometric cube vertices. -/
def vertex (n : Fin 16) : CubeVertex := fun d ↦ n.val.testBit d.val

/-- Decimal labels enumerate all sixteen vertices without repetition. -/
theorem vertex_bijective : Function.Bijective vertex := by decide +kernel

/-- The edge slot sign is exactly the alternating pair direction of the triple tests. -/
theorem slotSign_eq (i : Fin 8) :
    (edgeSlotSign i : K) = tripleEdgeDirection (triplePairIndex i) := by
  fin_cases i <;> simp [edgeSlotSign, tripleEdgeDirection, triplePairIndex]

/-- The geometric and decimal-label boundary orientations agree. -/
theorem orientation_eq (f : Fin 8) : (faceEps f : K) = faceSign (facet f) := by
  fin_cases f <;> norm_num [faceEps, faceSign, facet]

/-- The four centred normalized group deviations, in order `A,B,C,D`. -/
def groupShift (k : K) (g : Fin 4) : FormalCell.Series K :=
  C k⁻¹ * (![X 0 + X 2, -(X 1 + X 4), -(X 3 + X 6), X 5 + X 7] g)

/-- The normalized product quadric in the four group coordinates. -/
def canonicalEquation (k : K) : FormalCell.Series K :=
  C k * ((1 + groupShift k 0) * (1 + groupShift k 3) -
    (1 + groupShift k 1) * (1 + groupShift k 2))

/-- Exact normalized edge data relative to the supplied face coordinates.
`original` identifies the full series with the original edge polynomial, using
the inverse normalization slopes and a single shared sixteen-vertex base point.
`normalized` specifies its actual first two jets; `level_ne` excludes the singular
group level. These are hypotheses about the equations, independent of a density. -/
structure Data (A : FaceCoordinates K) where
  r : K
  offset : K
  parameters : CensusParameters r offset
  point : Fin 16 → K
  level : Fin 8 → K
  level_ne : ∀ f, level f ≠ 0
  normalized : ∀ f, FormalCell.Normalized (canonicalEquation (level f)) (tripleEdgeH (level f))
  original : ∀ f, canonicalEquation (level f) = polynomial (C r) (C offset)
    (fun i ↦ C (point (faceVerts f i)) + C ((A.slope f i)⁻¹) * X i)

/-- The exact normalized product equation on each face. -/
def Data.equation {A : FaceCoordinates K} (D : Data A) (f : Fin 8) : FormalCell.Series K :=
  canonicalEquation (D.level f)

/-- Formal four-cube chart interface. Slots use the actual labels of the gluing
certificate. Charts solve all eight equations and fix every free series.
`square_local` concerns arbitrary square series containing the differential slot;
it assumes no corner equation or conclusion about any density or cell class.
`constant_embed` is preservation of the chosen formal origin. -/
structure Charts (A : FaceCoordinates K) (D : Data A) where
  slots_eq : ∀ f i, A.slot f i = vertex (faceVerts f i)
  constant_embed : ∀ f R, constantCoeff (A.embed f R) = constantCoeff R
  free : CubeVertex → Fin 11 ↪ CubeVertex
  free_range : ∀ v, Set.range (free v) = starVertices v
  pull : CubeVertex → Ambient K →ₐ[K] FormalCorner.Star K
  free_identity : ∀ v R, pull v (rename (free v) R) = R
  solution : ∀ v f, pull v (A.embed f (D.equation f)) = 0
  square_local : ∀ f (F : FormalCell.Face) i, i ∈ F.val →
    ∀ R : FormalCell.Series K, FormalCell.OnFace F R →
      ∃ S : FormalCorner.Star K, A.embed f R = rename (free (A.slot f i)) S

variable (A : FaceCoordinates K) (D : Data A) (T : Charts A D)

/-- The facet-indexed ambient realization of the eight local densities. -/
def faces (L : Fin 8 → FormalCell.Series K) : ThreeFace → Ambient K := ambientFaces A L

/-- The ambient action, with the orientations used by stencil exactness. -/
def action (L : Fin 8 → FormalCell.Series K) : Ambient K :=
  StencilExactnessSeries.boundaryTop (K := K) (faces A L)

/-- The action also has the gluing certificate's decimal-label orientations. -/
theorem action_eq_sum (L : Fin 8 → FormalCell.Series K) :
    action A L = ∑ f, (faceEps f : K) • A.embed f (L f) := by
  rw [action, StencilExactnessSeries.boundaryTop]
  rw [← faceEquiv.sum_comp]
  simp only [faces, ambientFaces, Equiv.symm_apply_apply, orientation_eq]
  rfl

/-- The sixteen formal corner equations are the on-shell action derivatives. -/
def CornerEquations (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v, T.pull v (pderiv v (action A L)) = 0

/-- The oriented incident term used by the lower-face separation theorem. -/
def starTerm (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) (l : Fin 4) :
    FormalCorner.Star K :=
  bkpFaceSign (K := K) (l, false) • (faceSign (K := K) (l, v l) •
    T.pull v (pderiv v (A.embed (incident v l) (L (incident v l)))))

/-- The explicit seven-variable locality input for lower-face separation. -/
def CornerLocality (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v l, FormalSupported (bkpLowerStencil l) (starTerm A D T L v l)

/-- The separated three-square expressions, in their specified star coordinates. -/
def Separated (L : Fin 8 → FormalCell.Series K) : Prop :=
  ∀ v l, FormalFaceSum (formalBKPLowerFace l) (starTerm A D T L v l)

/-- Explicit derivative-extension bridge: separated chart expressions lift to
actual square-supported local one-forms congruent to density derivatives modulo
the face equation. This does not assume closedness, a potential, or gluing. -/
def SeparationLift (L : Fin 8 → FormalCell.Series K) : Prop :=
  Separated A D T L → ∃ p : Fin 8 → Fin 8 → FormalCell.Series K,
    ∀ f, FormalCell.Supported (p f) ∧
      ∀ i, D.equation f ∣ pderiv i (L f) - p f i

/-- An ambient action derivative has exactly the four incident face summands. -/
theorem action_corner (L : Fin 8 → FormalCell.Series K) (v : CubeVertex) :
    T.pull v (pderiv v (action A L)) =
      ∑ l, faceSign (K := K) (l, v l) •
        T.pull v (pderiv v (A.embed (incident v l) (L (incident v l)))) := by
  simp only [action, faces, StencilExactnessSeries.boundaryTop, map_sum,
    Fintype.sum_prod_type, ambientFaces]
  apply sum_congr rfl
  intro l _
  have hoff (b : Bool) (hb : v l ≠ b) :
      pderiv v (A.embed (faceEquiv.symm (l, b)) (L (faceEquiv.symm (l, b)))) = 0 := by
    apply derivative_off_face A
    simpa only [facet_inverse, threeFaceVertices, Set.mem_ofPred_eq] using hb
  cases hv : v l <;> simp [incident, hv, hoff]

/-- All sixteen corners separate, assuming their explicitly stated locality. -/
theorem corners_separate (L : Fin 8 → FormalCell.Series K)
    (hl : CornerLocality A D T L) (hc : CornerEquations A D T L) :
    Separated A D T L := by
  intro v
  apply formalBKP4Cube_separation (starTerm A D T L v) (hl v)
  change (∑ l, bkpFaceSign (K := K) (l, false) • starTerm A D T L v l) = 0
  have h := hc v
  rw [action_corner] at h
  simpa only [starTerm, smul_smul, ← mul_assoc, bkpFaceSign_sq, one_mul] using h

/-- Universal higher symbols in local slot order. This calls the unconditional
all-degree cube theorem and transports both polynomial and covector indices. -/
theorem symbol_exact [CharZero K] (d : ℕ) (hd : 2 ≤ d)
    (p : Fin 8 → TriplePoly K) (hp : UniversalSymbol.Supported FormalCell.faceSet d p)
    (hc : UniversalSymbol.ClosedOn 1 p) : UniversalSymbol.Trivial FormalCell.faceSet p := by
  have hb := (UniversalSymbol.SymbolBaseBridge.cube_universal_symbol
    (1 : Fin 8 → K) (fun _ ↦ one_ne_zero)).1 d hd
    (FormalCell.SlotTransport.relabel FormalCell.SlotTransport.slotEquiv p)
    (FormalCell.SlotTransport.supported_to_binary hp) |>.mp
    (FormalCell.SlotTransport.closedOn_relabel FormalCell.SlotTransport.slotEquiv hc)
  obtain ⟨M, _, hM⟩ := hb
  have hz : ∀ i j, octExterior p i j = 0 := by
    apply (FormalCell.SlotTransport.exterior_zero_iff
      FormalCell.SlotTransport.slotEquiv p).mp
    intro i j
    rw [show FormalCell.SlotTransport.relabel FormalCell.SlotTransport.slotEquiv p =
      (fun v ↦ MvPolynomial.pderiv v M) by funext v; exact (hM v).symm]
    exact UniversalSymbol.exterior_gradient M i j
  exact ⟨octEulerPrimitive d p, UniversalSymbol.euler_facePotential hp,
    oct_euler_homotopy d p (UniversalSymbol.supported_homogeneous hp) hz⟩

/-- For any normalized formal equation, a supported closed form with trivial
first jet is a square-supported ambient gradient in every degree. The equation
may have arbitrary higher Taylor terms. No polynomial-base hypothesis is used. -/
theorem integrate_of_first_jet [CharZero K] {F : FormalCell.Series K}
    {H : Fin 8 → Fin 8 → K} {p : Fin 8 → FormalCell.Series K}
    (hF : FormalCell.Normalized F H) (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed F p)
    (h1 : UniversalSymbol.Trivial FormalCell.faceSet (fun v ↦ FormalCell.jet 1 (p v))) :
    ∃ M : FormalCell.Series K, FormalCell.Potential M ∧ ∀ i, pderiv i M = p i := by
  apply FormalCell.integrate_jets p
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst d; exact FormalCell.zeroth_jet_trivial hp
    by_cases hd1 : d = 1
    · subst d; exact h1
    have hd : 2 ≤ d := by omega
    apply symbol_exact d hd _ (FormalCell.supported_jet hp d)
    apply FormalCell.leading_jet_closed hF hc d hd
    intro e he i j
    obtain ⟨M, _, hM⟩ := ih e he
    rw [show (fun v ↦ FormalCell.jet e (p v)) =
      (fun v ↦ MvPolynomial.pderiv v M) by funext v; exact (hM v).symm]
    exact UniversalSymbol.exterior_gradient M i j

/-- Trivial polynomial forms have zero ambient curl. -/
theorem trivial_curl {p : Fin 8 → TriplePoly K}
    (hp : UniversalSymbol.Trivial FormalCell.faceSet p) (i j : Fin 8) :
    octExterior p i j = 0 := by
  obtain ⟨M, _, hM⟩ := hp
  rw [octExterior, ← hM j, ← hM i, MvPolynomial.pderiv_comm]
  exact sub_self _

/-- Every actual supported closed edge-cell form has a scalar first-jet class.
The curl is `t (sign(j)-sign(i))`; if `t=0`, its first jet is an ambient square
gradient. This is a necessary line statement and does not assume that arbitrary
obstruction vectors extend to formal solutions. -/
theorem first_jet_line [CharZero K] {F : FormalCell.Series K}
    (k : K) (hk : k ≠ 0) (hF : FormalCell.Normalized F (tripleEdgeH k))
    (p : Fin 8 → FormalCell.Series K) (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed F p) :
    ∃ t : K,
      (∀ i j, constantCoeff (FormalCell.curl p i j) =
        t * ((edgeSlotSign j : K) - (edgeSlotSign i : K))) ∧
      (t = 0 → UniversalSymbol.Trivial FormalCell.faceSet
        (fun v ↦ FormalCell.jet 1 (p v))) := by
  obtain ⟨rho, hgrad, hob⟩ := FormalCell.first_order_obstruction hF hp hc
  obtain ⟨c, t, hr⟩ := triple_edge_line _ k rho hk
    (FormalCell.triple_supported_jet hp 2) hob
  have he (i j : Fin 8) : octExterior (fun v ↦ FormalCell.jet 1 (p v)) i j =
      MvPolynomial.C (t * ((edgeSlotSign j : K) - (edgeSlotSign i : K))) := by
    have h := trivial_curl hgrad i j
    have hx := UniversalSymbol.exceptional_exterior (rho ∘ triplePairIndex) i j
    simp only [octExterior, Pi.sub_apply, map_sub] at h
    have hr' : rho (triplePairIndex j) - rho (triplePairIndex i) =
        t * ((edgeSlotSign j : K) - (edgeSlotSign i : K)) := by
      rw [hr, hr, slotSign_eq, slotSign_eq]
      ring
    rw [sub_sub_sub_comm] at h
    change octExterior (fun v ↦ FormalCell.jet 1 (p v)) i j -
      octExterior (UniversalSymbol.exceptional (rho ∘ triplePairIndex)) i j = 0 at h
    rw [hx] at h
    simp only [Function.comp_apply] at h
    rw [hr'] at h
    exact sub_eq_zero.mp h
  refine ⟨t, ?_, ?_⟩
  · intro i j
    have h := he i j
    simp only [octExterior, FormalCell.jet_pderiv, FormalCell.jet_zero, ← map_sub] at h
    exact MvPolynomial.C_injective _ K h
  · intro ht
    have hz : UniversalSymbol.exceptional (rho ∘ triplePairIndex) =
        (0 : Fin 8 → TriplePoly K) := by
      funext v
      simp [UniversalSymbol.exceptional, octNormal, hr, ht, sum_mul, mul_comm]
    simpa only [hz, sub_zero] using hgrad

/-- Zero ambient curl in degree one is sufficient for complete formal cell
triviality, under normalized closedness and square support. -/
theorem cell_exact_of_curl_zero [CharZero K] {F : FormalCell.Series K}
    {H : Fin 8 → Fin 8 → K} (hF : FormalCell.Normalized F H)
    (p : Fin 8 → FormalCell.Series K) (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed F p)
    (hz : ∀ i j, constantCoeff (FormalCell.curl p i j) = 0) :
    ∃ M : FormalCell.Series K, FormalCell.Potential M ∧ ∀ i, pderiv i M = p i := by
  apply integrate_of_first_jet hF hp hc
  refine ⟨octEulerPrimitive 1 _, UniversalSymbol.euler_facePotential
    (FormalCell.supported_jet hp 1), ?_⟩
  apply oct_euler_homotopy 1 _ (fun i ↦ FormalCell.jet_homogeneous 1 (p i))
  intro i j
  simp only [octExterior, FormalCell.jet_pderiv, FormalCell.jet_zero, ← map_sub]
  change MvPolynomial.C (constantCoeff (FormalCell.curl p i j)) = 0
  rw [hz, map_zero]

section Realization

variable [CharZero K]

omit [CharZero K] in
/-- Every group deviation has zero constant coefficient. -/
theorem groupShift_constant (k : K) (g : Fin 4) :
    constantCoeff (groupShift k g) = 0 := by
  fin_cases g <;> simp [groupShift]

/-- Formal logarithms of the four normalized groups; no analytic branches occur. -/
def groupLog (k : K) (g : Fin 4) : FormalCell.Series K :=
  (PowerSeries.log K).subst (groupShift k g)

/-- The formal logarithmic group pair appearing in the cell representative. -/
def logP (k : K) : FormalCell.Series K := groupLog k 0 + groupLog k 3

/-- The second logarithmic group pair. -/
def logQ (k : K) : FormalCell.Series K := groupLog k 1 + groupLog k 2

/-- The all-orders cell representative `2 Q dP - 2 P dQ`. -/
def cellRepresentative (k : K) (i : Fin 8) : FormalCell.Series K :=
  2 * logQ k * pderiv i (logP k) - 2 * logP k * pderiv i (logQ k)

/-- Formal logarithmic differentiation, multiplied by the group unit. -/
theorem groupLog_derivative (k : K) (g : Fin 4) (i : Fin 8) :
    pderiv i (groupLog k g) * (1 + groupShift k g) = pderiv i (groupShift k g) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero (groupShift_constant k g)
  have hid := congrArg (PowerSeries.substAlgHom (R := K) hs)
    (PowerSeries.derivative_log_mul_one_add_X (A := K))
  simp only [map_mul, map_add, map_one, PowerSeries.substAlgHom_X] at hid
  rw [PowerSeries.coe_substAlgHom] at hid
  have hd := FormalBKPCharts.substitution_chain_rule
    (fun _ : Unit ↦ groupShift k g) (fun _ ↦ groupShift_constant k g)
    (PowerSeries.log K) i
  simp only [Fintype.sum_unique] at hd
  change pderiv i (groupLog k g) =
    (PowerSeries.derivative (PowerSeries.log K)).subst (groupShift k g) *
      pderiv i (groupShift k g) at hd
  rw [hd]
  linear_combination pderiv i (groupShift k g) * hid

/-- Logarithmic differentiation of `AD` and `BC`, expressed without division. -/
theorem log_product_derivatives (k : K) (i : Fin 8) :
    pderiv i (logP k) * ((1 + groupShift k 0) * (1 + groupShift k 3)) =
      pderiv i ((1 + groupShift k 0) * (1 + groupShift k 3)) ∧
    pderiv i (logQ k) * ((1 + groupShift k 1) * (1 + groupShift k 2)) =
      pderiv i ((1 + groupShift k 1) * (1 + groupShift k 2)) := by
  constructor
  · simp only [logP, map_add, Derivation.leibniz, smul_eq_mul, pderiv_one, zero_add]
    linear_combination (1 + groupShift k 3) * groupLog_derivative k 0 i +
      (1 + groupShift k 0) * groupLog_derivative k 3 i
  · simp only [logQ, map_add, Derivation.leibniz, smul_eq_mul, pderiv_one, zero_add]
    linear_combination (1 + groupShift k 2) * groupLog_derivative k 1 i +
      (1 + groupShift k 1) * groupLog_derivative k 2 i

/-- The curl identity for the actual formal representative, in every degree. -/
theorem cellRepresentative_curl (k : K) (i j : Fin 8) :
    FormalCell.curl (cellRepresentative k) i j =
      -4 * (pderiv i (logP k) * pderiv j (logQ k) -
        pderiv j (logP k) * pderiv i (logQ k)) := by
  have h2 (v : Fin 8) : pderiv v (2 : FormalCell.Series K) = 0 :=
    (pderiv v).map_natCast 2
  simp only [FormalCell.curl, cellRepresentative, map_sub, Derivation.leibniz,
    smul_eq_mul, h2]
  rw [formalPderiv_comm i j (logP k), formalPderiv_comm i j (logQ k)]
  ring

/-- The logarithmic representative is closed on the exact normalized product
quadric. Its normal-wedge witness is constructed from the unit `AD`; no analytic
logarithm identity or on-shell equality of logarithms is assumed. -/
theorem cellRepresentative_closed (k : K) (hk : k ≠ 0) :
    FormalCell.Closed (canonicalEquation k) (cellRepresentative k) := by
  let U : FormalCell.Series K := (1 + groupShift k 0) * (1 + groupShift k 3)
  let V : FormalCell.Series K := (1 + groupShift k 1) * (1 + groupShift k 2)
  have hU : constantCoeff U ≠ 0 := by simp [U, groupShift_constant]
  have hu : U⁻¹ * U = 1 := MvPowerSeries.inv_mul_cancel U hU
  have hk' : (C k⁻¹ : FormalCell.Series K) * C k = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hk, map_one]
  have hP (i : Fin 8) : pderiv i U = pderiv i (logP k) * U :=
    (log_product_derivatives k i).1.symm
  have hQ (i : Fin 8) : pderiv i V = pderiv i (logQ k) * V :=
    (log_product_derivatives k i).2.symm
  refine ⟨fun i ↦ -4 * C k⁻¹ * U⁻¹ * pderiv i (logQ k), 0, ?_⟩
  intro i j
  rw [cellRepresentative_curl]
  change _ = pderiv i (C k * (U - V)) * _ - pderiv j (C k * (U - V)) * _ + _
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_C,
    map_sub, hP, hQ, Pi.zero_apply, mul_zero, add_zero]
  linear_combination 4 *
    (pderiv i (logP k) * pderiv j (logQ k) -
    pderiv j (logP k) * pderiv i (logQ k)) * ((U⁻¹ * U) * hk' + hu)

/-- The four mixed group pairs `AB,AC,DB,DC` are actual cube squares. -/
def mixedFace (u : Fin 4) : FormalCell.Face :=
  ⟨![{0, 1, 2, 4}, {0, 2, 3, 6}, {1, 4, 5, 7}, {3, 5, 6, 7}] u,
    by fin_cases u <;> decide⟩

/-- The group from `AD` belonging to each mixed square. -/
def leftGroup : Fin 4 → Fin 4 := ![0, 0, 3, 3]

/-- The group from `BC` belonging to each mixed square. -/
def rightGroup : Fin 4 → Fin 4 := ![1, 2, 1, 2]

/-- Both logarithms associated to a mixed group pair use only its square variables. -/
theorem mixed_log_support (k : K) (u : Fin 4) (g : Fin 4)
    (hg : g = leftGroup u ∨ g = rightGroup u) :
    FormalCell.OnFace (mixedFace u) (groupLog k g) := by
  have hshift : FormalSupported (mixedFace u).val (groupShift k g) := by
    apply (formalSupported_iff_pderiv _ _).mpr
    intro i hi
    rcases hg with rfl | rfl <;> fin_cases u <;> fin_cases i <;>
      simp_all [groupShift, mixedFace, leftGroup, rightGroup, Derivation.leibniz,
        smul_eq_mul]
  exact FormalBKPCharts.substitution_supported (mixedFace u).val
    (fun _ : Unit ↦ groupShift k g) (fun _ ↦ groupShift_constant k g)
    (fun _ ↦ hshift) (PowerSeries.log K)

/-- The summand of the cell form supported on one mixed square. -/
def mixedTerm (k : K) (u : Fin 4) (i : Fin 8) : FormalCell.Series K :=
  2 * groupLog k (rightGroup u) * pderiv i (groupLog k (leftGroup u)) -
    2 * groupLog k (leftGroup u) * pderiv i (groupLog k (rightGroup u))

/-- Every mixed summand is a square form, including its differential-slot support. -/
theorem mixedTerm_support (k : K) (u : Fin 4) (i : Fin 8) :
    FormalCell.OnFace (mixedFace u) (mixedTerm k u i) ∧
      (i ∉ (mixedFace u).val → mixedTerm k u i = 0) := by
  have hL := mixed_log_support k u _ (Or.inl rfl)
  have hR := mixed_log_support k u _ (Or.inr rfl)
  constructor
  · apply (formalSupported_iff_pderiv _ _).mpr
    intro j hj
    have hLi := FormalBKPCharts.derivative_supported _ _ hL i
    have hRi := FormalBKPCharts.derivative_supported _ _ hR i
    have h2 : pderiv j (2 : FormalCell.Series K) = 0 := (pderiv j).map_natCast 2
    simp only [mixedTerm, map_sub, Derivation.leibniz, smul_eq_mul, h2,
      formalSupported_pderiv_eq_zero hL hj, formalSupported_pderiv_eq_zero hR hj,
      formalSupported_pderiv_eq_zero hLi hj, formalSupported_pderiv_eq_zero hRi hj]
    ring
  · intro hi
    simp [mixedTerm, formalSupported_pderiv_eq_zero hL hi,
      formalSupported_pderiv_eq_zero hR hi]

/-- The all-orders logarithmic representative is supported on four of the six
allowed squares. This is actual formal-series support, not a finite-jet test. -/
theorem cellRepresentative_supported (k : K) : FormalCell.Supported (cellRepresentative k) := by
  classical
  refine ⟨fun F i ↦ ∑ u, if mixedFace u = F then mixedTerm k u i else 0, ?_, ?_⟩
  · intro i
    rw [sum_comm]
    simp
    simp [Fin.sum_univ_succ, mixedTerm, leftGroup, rightGroup,
      cellRepresentative, logP, logQ, map_add]
    ring
  · intro F i
    constructor
    · intro d hd j hj
      by_contra hnot
      apply hd
      rw [map_sum]
      apply sum_eq_zero
      intro u _
      split_ifs with h
      · by_contra hn
        exact hnot (h ▸ (mixedTerm_support k u i).1 d hn hj)
      · exact map_zero _
    · intro hi
      apply sum_eq_zero
      intro u _
      split_ifs with h
      · exact (mixedTerm_support k u i).2 (h.symm ▸ hi)
      · rfl

/-- The representative has nonzero ambient curl at the formal origin, with
coefficient `4/k²`. Thus it is not an ambient gradient, even without square support. -/
theorem cellRepresentative_nonzero (k : K) (hk : k ≠ 0) :
    constantCoeff (FormalCell.curl (cellRepresentative k) 0 1) ≠ 0 := by
  have hd (g : Fin 4) (i : Fin 8) : constantCoeff (pderiv i (groupLog k g)) =
      constantCoeff (pderiv i (groupShift k g)) := by
    have h := congrArg constantCoeff (groupLog_derivative k g i)
    simpa [groupShift_constant] using h
  rw [cellRepresentative_curl]
  simp only [map_mul, map_sub, logP, logQ, map_add, hd]
  simp [groupShift, Derivation.leibniz, smul_eq_mul, hk]
  have h4 : constantCoeff (4 : FormalCell.Series K) = (4 : K) := map_ofNat _ 4
  rw [h4]
  norm_num

/-- Square-supported forms are closed under subtracting a scalar multiple. -/
theorem supported_sub_smul (p q : Fin 8 → FormalCell.Series K)
    (hp : FormalCell.Supported p) (hq : FormalCell.Supported q) (a : K) :
    FormalCell.Supported (fun i ↦ p i - a • q i) := by
  obtain ⟨u, hu, hus⟩ := hp
  obtain ⟨v, hv, hvs⟩ := hq
  refine ⟨fun F i ↦ u F i - a • v F i, ?_, ?_⟩
  · intro i
    simp only [hu, hv, sum_sub_distrib, smul_sum]
  · intro F i
    constructor
    · apply (formalSupported_iff_pderiv _ _).mpr
      intro j hj
      simp [formalSupported_pderiv_eq_zero (hus F i).1 hj,
        formalSupported_pderiv_eq_zero (hvs F i).1 hj, Derivation.map_smul]
    · intro hi
      simp [(hus F i).2 hi, (hvs F i).2 hi]

omit [CharZero K] in
/-- Curl is linear on actual formal one-forms. -/
theorem curl_sub_smul (p q : Fin 8 → FormalCell.Series K) (a : K) (i j : Fin 8) :
    FormalCell.curl (fun v ↦ p v - a • q v) i j =
      FormalCell.curl p i j - a • FormalCell.curl q i j := by
  simp only [FormalCell.curl, map_sub, Derivation.map_smul, smul_sub]
  abel

omit [CharZero K] in
/-- Formal hypersurface closedness is linear, with explicitly combined witnesses. -/
theorem closed_sub_smul (F : FormalCell.Series K) (p q : Fin 8 → FormalCell.Series K)
    (hp : FormalCell.Closed F p) (hq : FormalCell.Closed F q) (a : K) :
    FormalCell.Closed F (fun i ↦ p i - a • q i) := by
  obtain ⟨u, b, hu⟩ := hp
  obtain ⟨v, c, hv⟩ := hq
  refine ⟨fun i ↦ u i - a • v i, fun i j ↦ b i j - a • c i j, ?_⟩
  intro i j
  rw [curl_sub_smul, hu, hv]
  simp only [smul_eq_C_mul]
  ring

omit [CharZero K] in
/-- A decomposition modulo ambient gradients preserves the scalar curl. -/
theorem decomposition_curl (p q : Fin 8 → FormalCell.Series K) (a : K)
    (M : FormalCell.Series K) (h : ∀ i, p i = a • q i + pderiv i M) (i j : Fin 8) :
    FormalCell.curl p i j = a • FormalCell.curl q i j := by
  simp only [FormalCell.curl, h, map_add, Derivation.map_smul, smul_sub]
  rw [formalPderiv_comm i j M]
  abel

/-- **The normalized formal edge-cell quotient is one-dimensional.**
For a nonzero group level and the stated normalized jets of the exact product
quadric, every supported closed formal form is a *unique scalar* multiple of the
constructed all-orders representative modulo a supported ambient gradient.
The representative is itself supported, closed, and has nonzero ambient curl.
Thus this asserts equality of the cell quotient with a line, rather than merely
an obstruction-space bound or extension of arbitrary finite jets. -/
theorem cell_classification (k : K) (hk : k ≠ 0)
    (hF : FormalCell.Normalized (canonicalEquation k) (tripleEdgeH k))
    (p : Fin 8 → FormalCell.Series K) (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed (canonicalEquation k) p) :
    ∃! a : K, ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, p i = a • cellRepresentative k i + pderiv i M := by
  obtain ⟨t, ht, _⟩ := first_jet_line k hk hF p hp hc
  obtain ⟨s, hs, _⟩ := first_jet_line k hk hF (cellRepresentative k)
    (cellRepresentative_supported k) (cellRepresentative_closed k hk)
  have hsne : s ≠ 0 := by
    intro hz
    apply cellRepresentative_nonzero k hk
    rw [hs, hz, zero_mul]
  let a := t / s
  let q := fun i ↦ p i - a • cellRepresentative k i
  have hq : ∀ i j, constantCoeff (FormalCell.curl q i j) = 0 := by
    intro i j
    rw [curl_sub_smul, map_sub, constantCoeff_smul, smul_eq_mul, ht, hs]
    dsimp [a]
    field_simp
    ring
  obtain ⟨M, hM, hgrad⟩ := cell_exact_of_curl_zero hF q
    (supported_sub_smul p _ hp (cellRepresentative_supported k) a)
    (closed_sub_smul _ p _ hc (cellRepresentative_closed k hk) a) hq
  have hrepr (i : Fin 8) : p i = a • cellRepresentative k i + pderiv i M := by
    rw [hgrad]
    dsimp [q]
    abel
  refine ⟨a, ⟨M, hM, hrepr⟩, ?_⟩
  rintro b ⟨N, _, hN⟩
  have he := congrArg constantCoeff
    ((decomposition_curl p _ b N hN 0 1).symm.trans
      (decomposition_curl p _ a M hrepr 0 1))
  simp only [constantCoeff_smul, smul_eq_mul] at he
  exact mul_right_cancel₀ (cellRepresentative_nonzero k hk) he

end Realization

/-- On each actual normalized edge face in `D`, supported closed formal forms
have exactly one scalar class modulo ambient square gradients. The generator
is the constructed all-orders form, with nonzero curl because `D.level f ≠ 0`.
The normalization and original-family identification are precisely the data
specified in `D`; no chart hypothesis is needed for this cell statement. -/
theorem face_cell_classification [CharZero K] (f : Fin 8)
    (p : Fin 8 → FormalCell.Series K) (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed (D.equation f) p) :
    ∃! a : K, ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, p i = a • cellRepresentative (D.level f) i + pderiv i M :=
  cell_classification (D.level f) (D.level_ne f) (D.normalized f) p hp hc

/-- Square support gives an ambient free-star representative of each coefficient
of a local one-form. Only `square_local`, not a cell potential, is needed. -/
theorem supported_in_star (f i : Fin 8) (p : Fin 8 → FormalCell.Series K)
    (hp : FormalCell.Supported p) :
    ∃ S : FormalCorner.Star K, A.embed f (p i) = rename (T.free (A.slot f i)) S := by
  classical
  obtain ⟨q, hq, hs⟩ := hp
  have hex (F : FormalCell.Face) : ∃ S : FormalCorner.Star K,
      A.embed f (q F i) = rename (T.free (A.slot f i)) S := by
    by_cases hi : i ∈ F.val
    · exact T.square_local f F i hi _ (hs F i).1
    · exact ⟨0, by simp [(hs F i).2 hi]⟩
  choose S hS using hex
  refine ⟨∑ F, S F, ?_⟩
  simp only [hq, map_sum, hS]

/-- Ambient extension of one local covector, including its normalization slopes. -/
def embedded (p : Fin 8 → Fin 8 → FormalCell.Series K) (f : Fin 8)
    (v : CubeVertex) : Ambient K :=
  ∑ i, if A.slot f i = v then A.slope f i • A.embed f (p f i) else 0

/-- The full extended corner one-form, before restriction to any chart. -/
def extendedCorner (p : Fin 8 → Fin 8 → FormalCell.Series K) (v : CubeVertex) : Ambient K :=
  ∑ f, (faceEps f : K) • embedded A p f v

/-- The extended corner lies in the free-star variables by square support. -/
theorem extendedCorner_local (p : Fin 8 → Fin 8 → FormalCell.Series K)
    (hp : ∀ f, FormalCell.Supported (p f)) (v : CubeVertex) :
    ∃ S : FormalCorner.Star K, extendedCorner A p v = rename (T.free v) S := by
  classical
  have hex (f i : Fin 8) : ∃ S : FormalCorner.Star K,
      (if A.slot f i = v then A.slope f i • A.embed f (p f i) else 0) =
        rename (T.free v) S := by
    split_ifs with h
    · obtain ⟨S, hS⟩ := supported_in_star A D T f i (p f) (hp f)
      refine ⟨A.slope f i • S, ?_⟩
      rw [hS, h, map_smul]
    · exact ⟨0, (map_zero _).symm⟩
  choose S hS using hex
  refine ⟨∑ f, (faceEps f : K) • ∑ i, S f i, ?_⟩
  simp only [extendedCorner, embedded, hS, map_sum, map_smul]

/-- Gradient representatives modulo each equation restrict to the actual action
derivative. Closedness is not required for this chart identity. -/
theorem extendedCorner_restrict (L : Fin 8 → FormalCell.Series K)
    (p : Fin 8 → Fin 8 → FormalCell.Series K)
    (hp : ∀ f i, D.equation f ∣ pderiv i (L f) - p f i) (v : CubeVertex) :
    T.pull v (extendedCorner A p v) = T.pull v (pderiv v (action A L)) := by
  classical
  have he (f i : Fin 8) : T.pull v (A.embed f (p f i)) =
      T.pull v (A.embed f (pderiv i (L f))) := by
    obtain ⟨b, hb⟩ := hp f i
    have hz : T.pull v (A.embed f (pderiv i (L f) - p f i)) = 0 := by
      rw [hb, map_mul, map_mul, T.solution, zero_mul]
    exact (sub_eq_zero.mp (by simpa only [map_sub] using hz)).symm
  rw [action_eq_sum]
  simp only [extendedCorner, embedded, map_sum, Derivation.map_smul, map_smul,
    A.derivative, apply_ite, map_zero, he]

/-- Square support and the sixteen corners make every extended corner an
ambient zero identity. This is the geometric descent used before curl gluing. -/
theorem extendedCorner_zero (L : Fin 8 → FormalCell.Series K)
    (p : Fin 8 → Fin 8 → FormalCell.Series K)
    (hs : ∀ f, FormalCell.Supported (p f))
    (hp : ∀ f i, D.equation f ∣ pderiv i (L f) - p f i)
    (hc : CornerEquations A D T L) (v : CubeVertex) : extendedCorner A p v = 0 := by
  obtain ⟨S, hS⟩ := extendedCorner_local A D T p hs v
  have hz := (extendedCorner_restrict A D T L p hp v).trans (hc v)
  rw [hS, T.free_identity] at hz
  rw [hS, hz, map_zero]

include D T in
/-- Slot lookup agrees with the prescribed ambient embedding. -/
theorem slot_eq_iff (f i : Fin 8) (v : Fin 16) :
    A.slot f i = vertex v ↔ faceVerts f i = v := by
  rw [T.slots_eq]
  exact vertex_bijective.1.eq_iff

include D T in
/-- A failed slot lookup excludes every local slot. -/
theorem no_slot (f : Fin 8) (v : Fin 16) (h : faceSlot f v = none) (i : Fin 8) :
    A.slot f i ≠ vertex v := by
  intro he
  have hs := (faceSlot_eq_some_iff f v i).mpr ((slot_eq_iff A D T f i v).mp he)
  rw [h] at hs
  cases hs

/-- At a containing vertex, the embedded covector has just its one local coefficient. -/
theorem embedded_at_slot (p : Fin 8 → Fin 8 → FormalCell.Series K) (f i : Fin 8) :
    embedded A p f (A.slot f i) = A.slope f i • A.embed f (p f i) := by
  classical
  rw [embedded, sum_eq_single i]
  · simp
  · intro j _ hji
    simp [(A.slots f).1.ne hji]
  · simp

include D T in
/-- The complete lookup formula for an ambient covector coefficient. -/
theorem embedded_lookup (p : Fin 8 → Fin 8 → FormalCell.Series K)
    (f : Fin 8) (v : Fin 16) :
    embedded A p f (vertex v) = match faceSlot f v with
      | none => 0
      | some i => A.slope f i • A.embed f (p f i) := by
  classical
  cases hs : faceSlot f v with
  | none => simp [embedded, no_slot A D T f v hs]
  | some i =>
    have hi := (slot_eq_iff A D T f i v).mpr ((faceSlot_eq_some_iff f v i).mp hs)
    rw [← hi, embedded_at_slot]

include D T in
/-- Differentiating a face series has the same slot lookup rule. -/
theorem derivative_lookup (f : Fin 8) (R : FormalCell.Series K) (v : Fin 16) :
    pderiv (vertex v) (A.embed f R) = match faceSlot f v with
      | none => 0
      | some i => A.slope f i • A.embed f (pderiv i R) := by
  have h : pderiv (vertex v) (A.embed f R) =
      embedded A (fun _ i ↦ pderiv i R) f (vertex v) := A.derivative f R (vertex v)
  rw [h, embedded_lookup A D T]

include D T in
/-- The skew first derivative of one embedded face column is exactly the
universal gluing entry times its first-jet scalar. The slope factors come from
the actual coordinate differentiation rule and preservation of the origin. -/
theorem face_skew (p : Fin 8 → Fin 8 → FormalCell.Series K) (t : Fin 8 → K)
    (hc : ∀ f i j, constantCoeff (FormalCell.curl (p f) i j) =
      t f * ((edgeSlotSign j : K) - (edgeSlotSign i : K)))
    (f : Fin 8) (v w : Fin 16) :
    (faceEps f : K) * constantCoeff
      (pderiv (vertex w) (embedded A p f (vertex v)) -
        pderiv (vertex v) (embedded A p f (vertex w))) =
      glueEntry A.slope f v w * t f := by
  rw [embedded_lookup A D T, embedded_lookup A D T]
  cases hv : faceSlot f v <;> cases hw : faceSlot f w
  · simp [hv, hw, glueEntry]
  · simp [hv, hw, glueEntry, derivative_lookup A D T]
  · simp [hv, hw, glueEntry, derivative_lookup A D T]
  · rename_i i j
    have h := hc f i j
    simp only [FormalCell.curl, map_sub] at h
    simp only [hv, hw, Derivation.map_smul, derivative_lookup A D T,
      map_sub, constantCoeff_smul, T.constant_embed, smul_eq_mul, glueEntry, Int.cast_sub]
    linear_combination -(faceEps f : K) * A.slope f i * A.slope f j * h

/-- The actual extended corner identities force every cell coefficient to zero.
No gluing equation is an input: its eight rows are obtained by differentiating
the ambient zero identities and taking their antisymmetric constant terms. -/
theorem coefficients_vanish [CharZero K]
    (L : Fin 8 → FormalCell.Series K) (p : Fin 8 → Fin 8 → FormalCell.Series K)
    (hs : ∀ f, FormalCell.Supported (p f))
    (hp : ∀ f i, D.equation f ∣ pderiv i (L f) - p f i)
    (hcorner : CornerEquations A D T L) (t : Fin 8 → K)
    (ht : ∀ f i j, constantCoeff (FormalCell.curl (p f) i j) =
      t f * ((edgeSlotSign j : K) - (edgeSlotSign i : K))) : t = 0 := by
  apply edgeDiagGluingMat_mulVec_eq_zero A.slope (by norm_num) A.slope_ne t
  funext i
  change (∑ f, glueEntry A.slope f (diagPairs i).1 (diagPairs i).2 * t f) = 0
  simp_rw [← face_skew A D T p t ht]
  have hz : constantCoeff
      (pderiv (vertex (diagPairs i).2) (extendedCorner A p (vertex (diagPairs i).1)) -
        pderiv (vertex (diagPairs i).1) (extendedCorner A p (vertex (diagPairs i).2))) = 0 := by
    rw [extendedCorner_zero A D T L p hs hp hcorner,
      extendedCorner_zero A D T L p hs hp hcorner]
    simp
  simpa only [extendedCorner, map_sub, map_sum, Derivation.map_smul, constantCoeff_smul,
    smul_eq_mul, mul_sub, sum_sub_distrib] using hz

/-- For the lifted derivatives of actual corner-stationary densities, the
alternating cell coefficients vanish and all eight forms integrate to supported
formal potentials. All higher degrees use the unconditional universal symbol. -/
theorem face_potentials [CharZero K] (L : Fin 8 → FormalCell.Series K)
    (hl : CornerLocality A D T L) (hc : CornerEquations A D T L)
    (hlift : SeparationLift A D T L) :
    ∃ M : Fin 8 → FormalCell.Series K, (∀ f, FormalCell.Potential (M f)) ∧
      ∀ f i, D.equation f ∣ pderiv i (L f - M f) := by
  obtain ⟨p, hp⟩ := hlift (corners_separate A D T L hl hc)
  have hclosed (f : Fin 8) : FormalCell.Closed (D.equation f) (p f) :=
    representatives_closed _ _ _ (hp f).2
  have hline (f : Fin 8) := first_jet_line (D.level f) (D.level_ne f)
    (D.normalized f) (p f) (hp f).1 (hclosed f)
  choose t ht hzero using hline
  have htz := coefficients_vanish A D T L p (fun f ↦ (hp f).1)
    (fun f ↦ (hp f).2) hc t ht
  have hm (f : Fin 8) : ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, pderiv i M = p f i :=
    integrate_of_first_jet (D.normalized f) (hp f).1 (hclosed f)
      (hzero f (congrFun htz f))
  choose M hM hgrad using hm
  refine ⟨M, hM, ?_⟩
  intro f i
  simpa only [map_sub, hgrad] using (hp f).2 i

/-- Constructed straightening and its proved continuous chain rule give Taylor
division by the square of any normalized equation. The only density input is
that every first derivative is divisible by that equation. -/
theorem square_division [CharZero K] {F : FormalCell.Series K}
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

/-- Equation-square multiples have equation-divisible first derivatives. -/
theorem square_derivatives (F g : FormalCell.Series K) (i : Fin 8) :
    F ∣ pderiv i (F ^ 2 * g) := by
  refine ⟨2 * pderiv i F * g + F * pderiv i g, ?_⟩
  simp only [Derivation.leibniz, smul_eq_mul, pow_two]
  ring

/-- Once square division has removed the density remainders, square locality
upgrades the remaining potential corners to ambient identities. Their action is
constant in characteristic zero, with no closure hypothesis. -/
theorem potential_action_constant [CharZero K] (L M : Fin 8 → FormalCell.Series K)
    (hM : ∀ f, FormalCell.Potential (M f))
    (h : ∀ f i, D.equation f ∣ pderiv i (L f - M f))
    (hc : CornerEquations A D T L) : ∃ c : K, action A M = C c := by
  have hs (f : Fin 8) : FormalCell.Supported (fun i ↦ pderiv i (M f)) := by
    obtain ⟨m, hm, hmface⟩ := hM f
    refine ⟨fun F i ↦ pderiv i (m F), ?_, ?_⟩
    · intro i
      simp only [hm, map_sum]
    · intro F i
      constructor
      · intro d hd
        have hcoeff : coeff (d + Finsupp.single i 1) (m F) ≠ 0 := by
          intro hz
          exact hd (by simp [coeff_pderiv, hz])
        exact fun j hj ↦ hmface F _ hcoeff (Finsupp.support_mono
          (show d ≤ d + Finsupp.single i 1 from le_self_add) hj)
      · intro hi
        ext d
        have hz : coeff (d + Finsupp.single i 1) (m F) = 0 := by
          by_contra hne
          apply hi
          apply hmface F _ hne
          simp [Finsupp.mem_support_iff]
        simp [coeff_pderiv, hz]
  have hgrad (v : CubeVertex) : pderiv v (action A M) =
      extendedCorner A (fun f i ↦ pderiv i (M f)) v := by
    rw [action_eq_sum]
    simp only [extendedCorner, embedded, map_sum, Derivation.map_smul, A.derivative]
  refine ⟨constantCoeff (action A M), ?_⟩
  apply MvPowerSeries.pderiv.ext
  · intro v
    rw [hgrad, extendedCorner_zero A D T L _ hs, pderiv_C]
    · simpa only [map_sub] using h
    · exact hc
  · simp

end
end FormalEdgeQuadric

open FormalEdgeQuadric FormalCorner MvPowerSeries in
/-- **Formal four-cube corner no-go for the two census edge-quadric families.**
Over a characteristic-zero field, `D` specifies exactly `E(1,r,0)` with `r ≠ 0`
or `E(1,-1,1)`, at a shared base point, with all normalization slopes and group
levels nonzero. Assume the face-coordinate identities in `A` and the formal
four-cube chart interface in `T`, seven-variable corner locality `hlocal`, and the
separated derivative-extension bridge `hlift`. Then the sixteen actual corner
equations imply the displayed decomposition by one square-supported formal
two-cochain, face constants, and face-equation squares, in the common ambient ring.

The first-jet line, elimination of all eight coefficients by diagonal gluing,
every higher symbol, formal integration, inverse chain rule, square division,
and stencil exactness are proved internally. Construction of the coordinate/chart
data, locality, and the derivative-extension bridge remain explicit hypotheses.
There is no analytic convergence assertion. -/
theorem formal_edge_quadric_corner_no_go {K : Type*} [Field K] [CharZero K]
    (A : FaceCoordinates K) (D : FormalEdgeQuadric.Data A)
    (T : FormalEdgeQuadric.Charts A D) (L : Fin 8 → FormalCell.Series K)
    (hlocal : FormalEdgeQuadric.CornerLocality A D T L)
    (hcorner : FormalEdgeQuadric.CornerEquations A D T L)
    (hlift : FormalEdgeQuadric.SeparationLift A D T L) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, A.embed f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (A.embed f (D.equation f)) ^ 2 * A.embed f (g f) := by
  obtain ⟨M, hM, hLM⟩ := FormalEdgeQuadric.face_potentials A D T L hlocal hcorner hlift
  obtain ⟨C₀, hC₀⟩ := FormalEdgeQuadric.potential_action_constant A D T L M hM hLM hcorner
  have hloc (f : ThreeFace) : StencilExactnessSeries.Supported
      (threeFaceVertices f) (ambientFaces A M f) := by
    simpa only [ambientFaces, facet_inverse] using
      A.local_series (faceEquiv.symm f) (M (faceEquiv.symm f))
  obtain ⟨m, b, hm, hb, _⟩ :=
    StencilExactnessSeries.stencil_exactness_series (ambientFaces A M) hloc C₀ hC₀
  have hdiv (f : Fin 8) : ∃ (c : K) (g : FormalCell.Series K),
      L f - M f = C c + D.equation f ^ 2 * g :=
    square_division (D.normalized f) (L f - M f) (hLM f)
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
