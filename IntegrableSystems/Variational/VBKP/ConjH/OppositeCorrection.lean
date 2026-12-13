module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeDimensions
public import IntegrableSystems.Variational.VBKP.ConjH.SymbolTail
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The actual opposite-face correction

The three generators of each actual opposite cotangent intersection are the
committed `OppositeDimensions.oppositeGenerators`. Linear algebra supplies
seven-coordinate representatives on both faces and three dual star directions.
All choices are made in the actual characteristic-zero polynomial spaces.

The quadratic difference `delta` is the lower representative applied to the
actual quadratic chart block minus the upper representative applied to that
block. The lower incidence sign is applied by `OppositeIntersection.correction`,
exactly once. This convention agrees with design §6 and ordinary partials.

For every homogeneous opposite tuple, polynomial presentation gives homogeneous
local face inputs. Their evaluated tuple is exactly the repeated opposite tuple,
and their actual first closure correction is the committed abstract correction.
There are no finite rank, symbol exactness or obstruction hypotheses here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeCorrection

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- The chosen actual opposite linear generators, in increasing star-mask order. -/
abbrev generators (l : Fin 4) : Fin 3 → MvPolynomial (Fin 11) K := OppositeDimensions.oppositeGenerators (K := K) l

/-- Select the lower or upper face of an actual opposite pair. -/
def face (l : Fin 4) (s : Fin 2) : Fin 8 := DirectionLink.pairFace l s

omit [CharZero K] in
/-- The two incidence signs in an opposite pair are negatives. -/
theorem face_sign (l : Fin 4) (s : Fin 2) :
    MaskCharts.faceSign (K := K) (face l s) =
      (if s = 0 then 1 else -1) * OppositeIntersection.minusSign l := by
  fin_cases l <;> fin_cases s <;>
    norm_num [face, DirectionLink.pairFace, MaskCharts.faceSign,
      OppositeIntersection.minusSign]

/-- The chosen opposite generators belong to either actual face cotangent space. -/
theorem generators_mem_face (l : Fin 4) (s : Fin 2) (k : Fin 3) :
    generators (K := K) l k ∈ DirectionLink.faceSpan (face l s) := by
  have hm := (OppositeDimensions.oppositeBasis (K := K) l k).property
  fin_cases s
  · exact hm.1
  · exact hm.2

/-- The seven actual linear chart rows span each face cotangent space. -/
theorem linearPart_span (f : Fin 8) :
    Submodule.span K (Set.range (WebSymbols.linearPart (K := K) f)) =
      DirectionLink.faceSpan f := by
  have he : WebSymbols.linearPart (K := K) f = fun i =>
      SixDirections.tangent (MaskCharts.faceMask f i.castSucc) :=
    funext (SymbolTail.linearPart_eq_tangent f)
  rw [he]
  exact (DirectionLink.faceSpan_eq_seven f).symm

/-- Every opposite generator has a coefficient lift in each seven-variable face. -/
theorem exists_coefficients (l : Fin 4) (s : Fin 2) (k : Fin 3) :
    ∃ c : Fin 7 → K, ∑ i, c i • WebSymbols.linearPart (face l s) i = generators (K := K) l k := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  rw [linearPart_span]
  exact generators_mem_face l s k

/-- Chosen local coefficient lifts; no symbolic matrix rank is assumed. -/
def coefficients (l : Fin 4) (s : Fin 2) (k : Fin 3) : Fin 7 → K :=
  (exists_coefficients (K := K) l s k).choose

/-- The coefficient lifts evaluate to the actual opposite generators. -/
theorem coefficients_spec (l : Fin 4) (s : Fin 2) (k : Fin 3) :
    ∑ i, coefficients (K := K) l s k i • WebSymbols.linearPart (face l s) i =
      generators (K := K) l k := (exists_coefficients l s k).choose_spec

/-- Local homogeneous linear representatives of the opposite basis. -/
def localGenerator (l : Fin 4) (s : Fin 2) (k : Fin 3) : MvPolynomial (Fin 7) K :=
  ∑ i, coefficients (K := K) l s k i • X i

/-- Local lifts have ordinary homogeneous degree one. -/
theorem localGenerator_homogeneous (l : Fin 4) (s : Fin 2) (k : Fin 3) :
    (localGenerator (K := K) l s k).IsHomogeneous 1 := by
  change (∑ i, coefficients (K := K) l s k i • X i) ∈ homogeneousSubmodule (Fin 7) K 1
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (isHomogeneous_X K i))

/-- Local and star linear presentations commute exactly. -/
theorem evaluate_localGenerator (l : Fin 4) (s : Fin 2) (k : Fin 3) :
    aeval (WebSymbols.linearPart (face l s)) (localGenerator (K := K) l s k) =
      generators (K := K) l k := by
  simpa only [localGenerator, map_sum, map_smul, aeval_X] using coefficients_spec l s k

/-- Coordinate functionals on the opposite intersection extend to the star ring. -/
theorem exists_coordinate_extension (l : Fin 4) (k : Fin 3) :
    ∃ t : MvPolynomial (Fin 11) K →ₗ[K] K,
      t.comp (DirectionLink.oppositeSpan l).subtype =
        (OppositeDimensions.oppositeBasis l).coord k :=
  ((OppositeDimensions.oppositeBasis (K := K) l).coord k).exists_extend

/-- A chosen extension of one opposite coordinate functional. -/
def coordinateExtension (l : Fin 4) (k : Fin 3) : MvPolynomial (Fin 11) K →ₗ[K] K :=
  (exists_coordinate_extension l k).choose

/-- The star direction associated to each opposite basis vector. -/
def direction (l : Fin 4) (k : Fin 3) (i : Fin 11) : K :=
  coordinateExtension (K := K) l k (X i)

omit [CharZero K] in
/-- A directional derivative of a linear polynomial computes its functional value. -/
theorem directional_linear (t : MvPolynomial (Fin 11) K →ₗ[K] K)
    {p : MvPolynomial (Fin 11) K} (hp : p.IsHomogeneous 1) :
    OppositeIntersection.directional (fun i => t (X i)) p = C (t p) := by
  have he := congrArg t (OppositePowers.linear_eq_sum hp)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  rw [he]
  simp only [OppositeIntersection.directional, OppositePowers.pderiv_linear hp,
    map_sum, map_mul, smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The chosen directions are dual to the actual opposite generators. -/
theorem direction_dual (l : Fin 4) (k j : Fin 3) :
    OppositeIntersection.directional (direction (K := K) l k) (generators (K := K) l j) =
      if j = k then 1 else 0 := by
  classical
  change OppositeIntersection.directional (fun i => coordinateExtension (K := K) l k (X i))
    (generators (K := K) l j) = _
  rw [directional_linear _ (OppositeDimensions.oppositeGenerators_homogeneous l j)]
  have he := LinearMap.congr_fun (exists_coordinate_extension (K := K) l k).choose_spec
    (OppositeDimensions.oppositeBasis l j)
  change coordinateExtension (K := K) l k (generators (K := K) l j) = _ at he
  rw [he]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

/-- Ordinary partials of the local linear representatives are their coefficients. -/
theorem pderiv_localGenerator (l : Fin 4) (s : Fin 2) (k : Fin 3) (i : Fin 7) :
    pderiv i (localGenerator (K := K) l s k) = C (coefficients (K := K) l s k i) := by
  classical
  simp [localGenerator, pderiv_X, Pi.single_apply, smul_eq_C_mul]

omit [CharZero K] in
/-- The ordinary polynomial chain rule for a finite substitution. -/
theorem pderiv_aeval {n r : ℕ} (b : Fin n → MvPolynomial (Fin r) K)
    (p : MvPolynomial (Fin n) K) (i : Fin r) :
    pderiv i (aeval b p) = ∑ k, aeval b (pderiv k p) * pderiv i (b k) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, pderiv_X, map_add,
      map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp only [Pi.single_apply, apply_ite, map_one, map_zero,
      mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- Iterated linear substitution is substitution by the evaluated generators. -/
theorem evaluate_presentation (l : Fin 4) (s : Fin 2) (p : MvPolynomial (Fin 3) K) :
    aeval (WebSymbols.linearPart (face l s)) (aeval (localGenerator (K := K) l s) p) =
      aeval (generators (K := K) l) p := by
  rw [comp_aeval_apply]
  simp only [evaluate_localGenerator]

/-- Chain rule along the chosen dual directions differentiates the presentation. -/
theorem directional_presentation (l : Fin 4) (k : Fin 3) (p : MvPolynomial (Fin 3) K) :
    OppositeIntersection.directional (direction (K := K) l k)
      (aeval (generators (K := K) l) p) = aeval (generators (K := K) l) (pderiv k p) := by
  classical
  unfold OppositeIntersection.directional
  simp only [pderiv_aeval, Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ j, ∑ i, direction (K := K) l k i •
      (aeval (generators (K := K) l) (pderiv j p) * pderiv i (generators (K := K) l j))) =
        ∑ j, aeval (generators (K := K) l) (pderiv j p) *
          OppositeIntersection.directional (direction (K := K) l k) (generators (K := K) l j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [OppositeIntersection.directional, Finset.mul_sum, smul_eq_C_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [direction_dual]


/-- A local coefficient lift applied to the actual quadratic chart block. -/
def quadraticLift (l : Fin 4) (s : Fin 2) (k : Fin 3) : MvPolynomial (Fin 11) K :=
  ∑ i, coefficients (K := K) l s k i • WebSymbols.quadraticPart (face l s) i

/-- Quadratic local lifts retain their actual homogeneous degree. -/
theorem quadraticLift_homogeneous (l : Fin 4) (s : Fin 2) (k : Fin 3) :
    (quadraticLift (K := K) l s k).IsHomogeneous 2 := by
  change (∑ i, coefficients (K := K) l s k i • WebSymbols.quadraticPart (face l s) i) ∈
    homogeneousSubmodule (Fin 11) K 2
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (HomogeneousJets.jet_homogeneous 2 (MaskCharts.pi (face l s) i)))

/-- Lower-minus-upper quadratic difference. The incidence sign is supplied by
`OppositeIntersection.correction`, rather than included a second time here. -/
def delta (l : Fin 4) (k : Fin 3) : MvPolynomial (Fin 11) K :=
  quadraticLift (K := K) l 0 k - quadraticLift (K := K) l 1 k

/-- The correction coefficients are homogeneous quadratics without rank assumptions. -/
theorem delta_homogeneous (l : Fin 4) (k : Fin 3) :
    (delta (K := K) l k).IsHomogeneous 2 :=
  (quadraticLift_homogeneous l 0 k).sub (quadraticLift_homogeneous l 1 k)

/-- The concrete opposite correction, using actual chart quadratics and dual directions. -/
def correction : OppositeIntersection.Tuple K →ₗ[K] MvPolynomial (Fin 11) K :=
  OppositeIntersection.correction delta direction

/-- The concrete correction has degree one higher than its positive-degree input. -/
theorem correction_homogeneous {d : ℕ} (hd : 1 ≤ d)
    {p : OppositeIntersection.Tuple K}
    (hp : p ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d) :
    (correction (K := K) p).IsHomogeneous (d + 1) :=
  OppositeIntersection.correction_homogeneous
    WitnessIntersection.oppositeSpan_le_homogeneous delta delta_homogeneous direction hd hp

/-- Local first variation of a three-variable presentation, computed by chain rule. -/
theorem quadratic_presentation (l : Fin 4) (s : Fin 2) (p : MvPolynomial (Fin 3) K) :
    (∑ i, aeval (WebSymbols.linearPart (face l s))
      (pderiv i (aeval (localGenerator (K := K) l s) p)) * WebSymbols.quadraticPart (face l s) i) =
      ∑ k, aeval (generators (K := K) l) (pderiv k p) * quadraticLift (K := K) l s k := by
  simp only [pderiv_aeval, map_sum, map_mul, pderiv_localGenerator,
    aeval_C, MvPolynomial.algebraMap_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [evaluate_presentation, quadraticLift, Finset.mul_sum, smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The signed correction on the two opposite faces is the actual pair formula. -/
theorem pair_correction (l : Fin 4) (p : MvPolynomial (Fin 3) K) :
    MaskCharts.faceSign (K := K) (face l 0) •
        (∑ k, aeval (generators (K := K) l) (pderiv k p) * quadraticLift (K := K) l 0 k) +
      MaskCharts.faceSign (K := K) (face l 1) •
        (∑ k, aeval (generators (K := K) l) (pderiv k p) * quadraticLift (K := K) l 1 k) =
      OppositeIntersection.minusSign (K := K) l •
        ∑ k, delta (K := K) l k * OppositeIntersection.directional (direction (K := K) l k)
          (aeval (generators (K := K) l) p) := by
  classical
  simp only [face_sign, ite_true, one_mul,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_one_mul,
    neg_smul, directional_presentation]
  rw [← sub_eq_add_neg, ← smul_sub, ← Finset.sum_sub_distrib]
  apply congrArg (fun x => OppositeIntersection.minusSign (K := K) l • x)
  apply Finset.sum_congr rfl
  intro k _
  simp only [delta]
  ring

/-- The opposite-pair index of an actual face. -/
def pairIndex (f : Fin 8) : Fin 4 := ⟨f.val / 2, by omega⟩

/-- The side index retains increasing face order `f = 2*l+s`. -/
def sideIndex (f : Fin 8) : Fin 2 := ⟨f.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Reassembling the pair and side indices recovers the actual face. -/
theorem face_pair_side (f : Fin 8) : face (pairIndex f) (sideIndex f) = f := by
  apply Fin.ext
  simp only [face, DirectionLink.pairFace, pairIndex, sideIndex]
  omega

/-- The pair index of either selected face is the original pair. -/
theorem pairIndex_face (l : Fin 4) (s : Fin 2) : pairIndex (face l s) = l := by
  apply Fin.ext
  simp only [pairIndex, face, DirectionLink.pairFace]
  omega

/-- The side index of a selected face is the original side. -/
theorem sideIndex_face (l : Fin 4) (s : Fin 2) : sideIndex (face l s) = s := by
  apply Fin.ext
  simp only [sideIndex, face, DirectionLink.pairFace]
  omega

/-- A family of three-variable presentations gives concrete local face inputs. -/
def localInput (q : Fin 4 → MvPolynomial (Fin 3) K) : WebSymbols.FacePolynomials K :=
  fun f => aeval (localGenerator (K := K) (pairIndex f) (sideIndex f)) (q (pairIndex f))

/-- Formula on a specified side, without implicit permutation of masks. -/
theorem localInput_face (q : Fin 4 → MvPolynomial (Fin 3) K) (l : Fin 4) (s : Fin 2) :
    localInput (K := K) q (face l s) = aeval (localGenerator (K := K) l s) (q l) := by
  simp only [localInput, pairIndex_face, sideIndex_face]

/-- Homogeneity of all local inputs constructed from homogeneous presentations. -/
theorem localInput_homogeneous {d : ℕ} {q : Fin 4 → MvPolynomial (Fin 3) K}
    (hq : ∀ l, (q l).IsHomogeneous d) (f : Fin 8) :
    (localInput (K := K) q f).IsHomogeneous d :=
  OppositeDimensions.aeval_isHomogeneous _ (localGenerator_homogeneous _ _) (hq _)

/-- These local inputs evaluate to the repeated actual opposite tuple. -/
theorem evaluate_localInput (q : Fin 4 → MvPolynomial (Fin 3) K) :
    SymbolTail.evaluate (localInput (K := K) q) =
      WitnessIntersection.toFaces (fun l => aeval (generators (K := K) l) (q l)) := by
  funext f
  change aeval (WebSymbols.linearPart f) (localInput (K := K) q f) =
    aeval (generators (K := K) (pairIndex f)) (q (pairIndex f))
  conv_lhs => rw [← face_pair_side f]
  rw [localInput_face, evaluate_presentation]

omit [CharZero K] in
/-- Summing in face order agrees with summing lower/upper opposite pairs. -/
theorem sum_faces (a : Fin 8 → MvPolynomial (Fin 11) K) :
    ∑ f, a f = ∑ l, (a (face l 0) + a (face l 1)) := by
  simp [Fin.sum_univ_succ, face, DirectionLink.pairFace]
  abel

/-- The actual first correction of a presentation equals the concrete pair correction. -/
theorem c_localInput (q : Fin 4 → MvPolynomial (Fin 3) K) :
    WebSymbols.c (localInput (K := K) q) =
      correction (K := K) (fun l => aeval (generators (K := K) l) (q l)) := by
  rw [WebSymbols.c_apply, sum_faces]
  unfold correction OppositeIntersection.correction
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro l _
  simp only [localInput_face, quadratic_presentation]
  exact pair_correction l (q l)

/-- Every actual homogeneous opposite polynomial has a homogeneous ternary presentation. -/
theorem exists_presentation {d : ℕ} {p : OppositeIntersection.Tuple K}
    (hp : p ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d) :
    ∃ q : Fin 4 → MvPolynomial (Fin 3) K,
      (∀ l, (q l).IsHomogeneous d) ∧ (∀ l, aeval (generators (K := K) l) (q l) = p l) := by
  have hpre : ∀ l, ∃ q : MvPolynomial (Fin 3) K,
      q.IsHomogeneous d ∧ aeval (generators (K := K) l) q = p l := by
    intro l
    have hm := OppositeIntersection.mem_oppositeSpace.mp hp l
    change p l ∈ OppositeIntersection.polynomialSpace (DirectionLink.oppositeSpan l) d at hm
    rw [OppositeDimensions.polynomialSpace_eq_map _ _
      (OppositeDimensions.oppositeGenerators_homogeneous l)
      (OppositeDimensions.oppositeGenerators_span l)] at hm
    exact hm
  choose q hq he using hpre
  exact ⟨q, hq, he⟩

/-- The short-route correction formula for actual opposite tuples in every degree.
All local inputs and their homogeneity are constructed from the committed actual
opposite basis. No symbolic rank or geometric correction equality is assumed. -/
theorem exists_local_inputs {d : ℕ} {p : OppositeIntersection.Tuple K}
    (hp : p ∈ OppositeIntersection.oppositeSpace DirectionLink.oppositeSpan d) :
    ∃ h : WebSymbols.FacePolynomials K,
      (∀ f, (h f).IsHomogeneous d) ∧
      SymbolTail.evaluate h = WitnessIntersection.toFaces p ∧
      WebSymbols.c h = OppositeIntersection.correction delta direction (K := K) p := by
  obtain ⟨q, hq, he⟩ := exists_presentation hp
  have hqp : (fun l => aeval (generators (K := K) l) (q l)) = p := funext he
  refine ⟨localInput (K := K) q, localInput_homogeneous hq, ?_, ?_⟩
  · rw [evaluate_localInput, hqp]
  · rw [c_localInput, hqp]
    rfl

end IntegrableSystems.Variational.VBKP.ConjH.OppositeCorrection
