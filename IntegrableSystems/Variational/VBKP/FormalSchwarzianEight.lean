module

public import IntegrableSystems.Variational.VBKP.FormalSchwarzianOpen
public import IntegrableSystems.Variational.VBKP.FormalBKPCharts
public import IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

import all IntegrableSystems.Variational.VBKP.EdgeQuadricGluingCert

/-!
# Eight simultaneous cleared Schwarzian cells

The slots are the normalized local slots, rather than binary slots. We check
their agreement with the geometric facet embeddings before using `faceVerts`.
The simultaneous locus is a relative principal Zariski open in the scheme
defined by the eight cleared equations. A single explicit rational point lies
in it over every characteristic-zero field.

The eleven star values, in `bkpStarVertex` order, are
`1,2,3,5,7,11,13,17,19,23,29`. Solving the four lower equations gives the
values at vertices `14,13,11,7`; solving an upper equation gives vertex `15`.
All eight equations, all slopes, both cross-ratio denominators, and both
normalized Hessian tests are checked below using exact arithmetic. The large
principal-open polynomial is never expanded to check the witness.

The conclusion applies cell rigidity separately on each face. Constructing
formal star charts, separating corner equations, and gluing face potentials
are separate obligations.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP.FormalSchwarzianEight

open Finset
open FormalSchwarzianNormalization

variable {K : Type*} [Field K]

/-- The local slots agree with the established sixteen-vertex facet table. -/
theorem slots_eq (f i : Fin 8) :
    FormalBKPCharts.slot f i = FormalBKPCharts.vertex (faceVerts f i) := by
  have h : ∀ f i, sm (FormalCorner.facet f) (FormalBKPCharts.binarySlot i) =
      faceVerts f i := by
    unfold sm FormalCorner.facet FormalBKPCharts.binarySlot faceVerts
    decide +kernel
  exact congrArg FormalBKPCharts.vertex (h f i)

/-- Restriction to a facet, in the local order used by the rigidity theorem. -/
def face (x : Fin 16 → K) (f : Fin 8) : Fin 8 → K :=
  fun i ↦ x (faceVerts f i)

omit [Field K] in
/-- Restricting geometric vertex values gives the same ordered local cell. -/
theorem face_geometric (x : CubeVertex → K) (f : Fin 8) :
    face (x ∘ FormalBKPCharts.vertex) f = x ∘ FormalBKPCharts.slot f := by
  funext i
  simp only [face, Function.comp_apply, slots_eq]

/-- The simultaneous cleared solution set, without regularity assumptions. -/
def Solution (x : Fin 16 → K) : Prop :=
  ∀ f, FormalSchwarzianCell.cleared (face x f) = 0

/-- All eight faces belong to the sufficient cell-rigidity locus. -/
def Locus (x : Fin 16 → K) : Prop :=
  ∀ f, FormalSchwarzianOpen.Locus (face x f)

/-- Membership records the actual equations and the factored local tests. -/
theorem locus_iff_conditions (x : Fin 16 → K) : Locus x ↔
    ∀ f, FormalSchwarzianCell.cleared (face x f) = 0 ∧
      (∀ i, slope (face x f) i ≠ 0) ∧
      MvPolynomial.eval (face x f) FormalSchwarzianOpen.crossDenominator ≠ 0 ∧
      FormalSchwarzianCell.GoodJet (hessian (face x f)) := by
  simp only [Locus, FormalSchwarzianOpen.locus_iff_conditions]

/-- Points in the simultaneous locus solve every cleared cell equation. -/
theorem solution {x : Fin 16 → K} (hx : Locus x) : Solution x :=
  fun f ↦ (hx f).1

/-- Every face slope is nonzero on the simultaneous locus. -/
theorem regular {x : Fin 16 → K} (hx : Locus x) (f i : Fin 8) :
    slope (face x f) i ≠ 0 :=
  FormalSchwarzianOpen.regular (hx f) i

/-- Both ordered denominators are nonzero, on every face. -/
theorem denominators {x : Fin 16 → K} (hx : Locus x) (f : Fin 8) :
    (face x f 3 - face x f 2) * (face x f 7 - face x f 1) ≠ 0 ∧
    (face x f 5 - face x f 4) * (face x f 6 - face x f 0) ≠ 0 :=
  FormalSchwarzianOpen.denominators (hx f)

/-- The cleared solutions on the open set are genuine ordered cross-ratio solutions. -/
theorem crossRatio_eq {x : Fin 16 → K} (hx : Locus x) (f : Fin 8) :
    FormalSchwarzianCell.crossRatio (face x f 1) (face x f 3)
        (face x f 2) (face x f 7) =
      FormalSchwarzianCell.crossRatio (face x f 0) (face x f 5)
        (face x f 4) (face x f 6) :=
  FormalSchwarzianOpen.crossRatio_eq (hx f)

/-- Ambient affine coordinate ring of the sixteen vertices. -/
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 16) K

/-- Pull a local polynomial back along the ordered facet embedding. -/
def onFace (f : Fin 8) : TriplePoly K →ₐ[K] Poly K :=
  MvPolynomial.rename (faceVerts f)

/-- The eight defining equations of the simultaneous affine solution scheme. -/
def facePolynomial (f : Fin 8) : Poly K := onFace f polynomial

/-- One product cuts out the simultaneous relative principal open. -/
def openPolynomial : Poly K :=
  ∏ f : Fin 8, onFace f FormalSchwarzianOpen.openPolynomial

/-- Evaluation commutes with restriction to an ordered face. -/
theorem eval_onFace (x : Fin 16 → K) (f : Fin 8) (P : TriplePoly K) :
    MvPolynomial.eval x (onFace f P) = MvPolynomial.eval (face x f) P :=
  MvPolynomial.eval_rename _ _ _

/-- Evaluation of a defining equation is the cleared equation of that face. -/
theorem eval_facePolynomial (x : Fin 16 → K) (f : Fin 8) :
    MvPolynomial.eval x (facePolynomial f) = FormalSchwarzianCell.cleared (face x f) := by
  rw [facePolynomial, eval_onFace, eval_polynomial]

/-- Nonvanishing of the ambient product is precisely simultaneous local nonvanishing. -/
theorem openPolynomial_ne (x : Fin 16 → K) :
    MvPolynomial.eval x (openPolynomial (K := K)) ≠ 0 ↔
      ∀ f, MvPolynomial.eval (face x f) FormalSchwarzianOpen.openPolynomial ≠ 0 := by
  simp only [openPolynomial, map_prod, Finset.prod_ne_zero_iff, mem_univ, forall_true_left,
    eval_onFace]

/-- Set-theoretic equation and principal-open description of the simultaneous locus. -/
theorem locus_iff (x : Fin 16 → K) : Locus x ↔
    Solution x ∧ MvPolynomial.eval x (openPolynomial (K := K)) ≠ 0 := by
  rw [openPolynomial_ne]
  simp only [Locus, Solution, FormalSchwarzianOpen.Locus, forall_and]

/-- Evaluation kernel of a sixteen-vertex point. -/
def pointPrime (x : Fin 16 → K) : PrimeSpectrum (Poly K) :=
  ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime (MvPolynomial.eval x)⟩

/-- The simultaneous affine scheme with its relative Zariski topology. -/
abbrev SolutionSpectrum (K : Type*) [Field K] :=
  {p : PrimeSpectrum (Poly K) // ∀ f, facePolynomial f ∈ p.asIdeal}

/-- Relative principal open defined by the product of the eight local tests. -/
def openLocus : Set (SolutionSpectrum K) :=
  Subtype.val ⁻¹' (PrimeSpectrum.basicOpen (openPolynomial (K := K)) :
    Set (PrimeSpectrum (Poly K)))

/-- The simultaneous rigidity locus is relatively Zariski open. -/
theorem isOpen_openLocus : IsOpen (openLocus (K := K)) :=
  PrimeSpectrum.isOpen_basicOpen.preimage continuous_subtype_val

/-- A rational point defines a point of the scheme exactly when all faces solve. -/
theorem pointPrime_on_solution (x : Fin 16 → K) :
    (∀ f, facePolynomial f ∈ (pointPrime x).asIdeal) ↔ Solution x := by
  change (∀ f, MvPolynomial.eval x (facePolynomial f) = 0) ↔ _
  simp only [eval_facePolynomial, Solution]

/-- The relative principal open has exactly the prescribed rational points. -/
theorem locus_iff_spectrum (x : Fin 16 → K) : Locus x ↔
    ∃ h : ∀ f, facePolynomial f ∈ (pointPrime x).asIdeal,
      (⟨pointPrime x, h⟩ : SolutionSpectrum K) ∈ openLocus := by
  rw [locus_iff]
  constructor
  · rintro ⟨hs, ho⟩
    exact ⟨(pointPrime_on_solution x).mpr hs, ho⟩
  · rintro ⟨hs, ho⟩
    exact ⟨(pointPrime_on_solution x).mp hs, ho⟩

/-- Factored first derivatives of the cleared equation, valid over any ring. -/
def factoredSlope {R : Type*} [CommRing R] (x : Fin 8 → R) : Fin 8 → R :=
  ![-((x 1 - x 3) * (x 2 - x 7) * (x 5 - x 4)) -
      (x 3 - x 2) * (x 7 - x 1) * (x 4 - x 6),
    (x 2 - x 7) * (x 5 - x 4) * (x 6 - x 0) +
      (x 3 - x 2) * (x 0 - x 5) * (x 4 - x 6),
    (x 1 - x 3) * (x 5 - x 4) * (x 6 - x 0) +
      (x 7 - x 1) * (x 0 - x 5) * (x 4 - x 6),
    -((x 2 - x 7) * (x 5 - x 4) * (x 6 - x 0)) -
      (x 7 - x 1) * (x 0 - x 5) * (x 4 - x 6),
    -((x 1 - x 3) * (x 2 - x 7) * (x 6 - x 0)) -
      (x 3 - x 2) * (x 7 - x 1) * (x 0 - x 5),
    (x 1 - x 3) * (x 2 - x 7) * (x 6 - x 0) +
      (x 3 - x 2) * (x 7 - x 1) * (x 4 - x 6),
    (x 1 - x 3) * (x 2 - x 7) * (x 5 - x 4) +
      (x 3 - x 2) * (x 7 - x 1) * (x 0 - x 5),
    -((x 1 - x 3) * (x 5 - x 4) * (x 6 - x 0)) -
      (x 3 - x 2) * (x 0 - x 5) * (x 4 - x 6)]

/-- Differentiate once symbolically, before substituting the eight numerical faces. -/
theorem slopePoly_factored (i : Fin 8) :
    slopePoly (K := K) i = factoredSlope MvPolynomial.X i := by
  fin_cases i <;>
    simp [slopePoly, polynomial, FormalSchwarzianCell.cleared, factoredSlope,
      Derivation.leibniz, smul_eq_mul] <;> ring

/-- The evaluated gradient keeps its cubic factorization. -/
theorem slope_factored (x : Fin 8 → K) (i : Fin 8) :
    slope x i = factoredSlope x i := by
  rw [slope, slopePoly_factored]
  fin_cases i <;> simp [factoredSlope]

/-- Hessian evaluation can differentiate a cubic slope rather than the quartic equation. -/
theorem hessianPoly_factored (i j : Fin 8) : hessianPoly (K := K) i j =
    MvPolynomial.pderiv i (factoredSlope MvPolynomial.X j) :=
  congrArg (MvPolynomial.pderiv i) (slopePoly_factored j)

variable [CharZero K]

/-- Explicit rational sixteen-vertex solution, in increasing bitmask order. -/
def point : Fin 16 → K :=
  ![1, 2, 3, 11, 5, 13, 19, 5/7, 7, 17, 23, -(37/9), 29, 37, 115, 5381/199]

/-- The eleven prescribed star coordinates are the small generic integer values. -/
theorem point_star (i : Fin 11) :
    point (K := K) (bkpStarVertex i) = ![1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29] i := by
  fin_cases i <;> norm_num [point, bkpStarVertex]

/-- All four lower and all four upper equations hold, in the verified slot order. -/
theorem point_solution : Solution (point (K := K)) := by
  intro f
  fin_cases f <;> norm_num [face, faceVerts, point, FormalSchwarzianCell.cleared]

/-- Actual gradient values, retained as a compact certificate for normalization. -/
def pointSlopes : Fin 8 → Fin 8 → K :=
  ![![480, -11880, 24192, -12320, -7392, 10080, -3168, 8],
    ![11427968/4179, 2067560/1393, -(506160/199), 2123440/1791,
      -(1994300/597), 123444/199, -(20064/1393), -(7960/63)],
    ![480, -3072, 8400, -5376, -3360, 3360, -480, 48],
    ![32588800/4179, 13721600/12537, -(1303552/199), 15564800/1791,
      -(6723584/597), 691200/199, -(38912/4179), -(203776/63)],
    ![-80, 5120/3, -(5500/3), 704/3, 3520/9, -(4400/9), 1600/9, -108],
    ![15849600/1393, 6240000/1393, -(17434560/1393), -(26822400/1393),
      -(1921920/199), -(2640000/1393), 243840/1393, 191040/7],
    ![-(48/7), 1920/7, -(1620/7), 288/7, 648/7, -(720/7), 120/7, -84],
    ![1031264/199, 696800/199, -(3463200/199), -(3569760/199),
      -(682344/199), -(385920/199), 37000/199, 31840]]

set_option maxHeartbeats 600000 in
/-- The slope certificate is checked by differentiating the factored polynomial. -/
theorem point_slopes (f i : Fin 8) :
    slope (face (point (K := K)) f) i = pointSlopes f i := by
  rw [slope_factored]
  fin_cases f <;> fin_cases i <;>
    norm_num [factoredSlope, face, faceVerts, point, pointSlopes]

/-- All sixty-four slope normalizations exist. -/
theorem point_regular (f i : Fin 8) : slope (face (point (K := K)) f) i ≠ 0 := by
  rw [point_slopes]
  fin_cases f <;> fin_cases i <;> norm_num [pointSlopes]

/-- Both ordered cross-ratio denominators are nonzero on all eight cells. -/
theorem point_denominators (f : Fin 8) :
    MvPolynomial.eval (face (point (K := K)) f)
      FormalSchwarzianOpen.crossDenominator ≠ 0 := by
  fin_cases f <;>
    norm_num [FormalSchwarzianOpen.crossDenominator, face, faceVerts, point]

set_option maxHeartbeats 800000 in
/-- Both normalized Hessian tests hold on every face, without expanding the open polynomial. -/
theorem point_goodJet (f : Fin 8) :
    FormalSchwarzianCell.GoodJet (hessian (face (point (K := K)) f)) := by
  unfold FormalSchwarzianCell.GoodJet FormalSchwarzianCell.entryA
    FormalSchwarzianCell.entryB FormalSchwarzianCell.entryC hessian
  simp only [point_slopes, hessianPoly_factored]
  fin_cases f <;>
    norm_num [factoredSlope,
      Derivation.leibniz, smul_eq_mul, face, faceVerts, point, pointSlopes]

/-- The rational witness belongs simultaneously to all eight local loci. -/
theorem point_mem : Locus (point (K := K)) := by
  apply (locus_iff_conditions _).mpr
  intro f
  exact ⟨point_solution f, point_regular f, point_denominators f, point_goodJet f⟩

/-- The simultaneous rational-point locus is nonempty in characteristic zero. -/
theorem locus_nonempty : ∃ x : Fin 16 → K, Locus x := ⟨point, point_mem⟩

/-- The simultaneous relative Zariski open is nonempty in characteristic zero. -/
theorem openLocus_nonempty : (openLocus (K := K)).Nonempty := by
  obtain ⟨h, hh⟩ := (locus_iff_spectrum _).mp (point_mem (K := K))
  exact ⟨⟨_, h⟩, hh⟩

/-- Cell rigidity on each face of the simultaneous open locus. -/
theorem formal_rigidity {x : Fin 16 → K} (hx : Locus x) (f : Fin 8)
    {p : Fin 8 → FormalCell.Series K} (hp : FormalCell.Supported p)
    (hc : FormalCell.Closed (equation (face x f)) p) :
    ∃ M : FormalCell.Series K, FormalCell.Potential M ∧
      ∀ i, MvPowerSeries.pderiv i M = p i :=
  FormalSchwarzianOpen.formal_rigidity (hx f) hp hc

/-- Eight independent supported closed forms admit eight supported potentials.
This asserts no compatibility or gluing of these potentials. -/
theorem simultaneous_formal_rigidity {x : Fin 16 → K} (hx : Locus x)
    (p : Fin 8 → Fin 8 → FormalCell.Series K)
    (hp : ∀ f, FormalCell.Supported (p f))
    (hc : ∀ f, FormalCell.Closed (equation (face x f)) (p f)) :
    ∃ M : Fin 8 → FormalCell.Series K,
      ∀ f, FormalCell.Potential (M f) ∧ ∀ i, MvPowerSeries.pderiv i (M f) = p f i := by
  choose M hM using fun f ↦ formal_rigidity hx f (hp f) (hc f)
  exact ⟨M, hM⟩

end IntegrableSystems.Variational.VBKP.FormalSchwarzianEight
