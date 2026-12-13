module

public import IntegrableSystems.Variational.VBKP.ConjH.BaseDimension

/-!
# Semantic projected closure on positive four-jets

The input consists of the four positive homogeneous face blocks. We include
their polynomials in the actual seven-variable formal series, apply the
committed nonlinear chart substitutions, and retain closure degrees one
through four together with 37 linear tests of degree five.

No truncation of the chart is used in this definition. In particular the
degree-five rows on linear and quadratic inputs are the actual formal rows.
Only annihilation of the homogeneous fifth symbol is needed to prove
vanishing on every normalized closed form. No matrix or rank assertion is
an input to that result.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.ProjectedClosure

noncomputable section

variable {K : Type*} [Field K]

/-- Ambient polynomial output in the eleven increasing-mask star variables. -/
abbrev StarPolynomial (K : Type*) [Field K] := MvPolynomial (Fin 11) K

/-- Four ordinary polynomial jets, followed by the fifth-degree test values. -/
abbrev Output (K : Type*) [Field K] :=
  StarPolynomial K × StarPolynomial K × StarPolynomial K ×
    StarPolynomial K × (Fin 37 → K)

/-- The tests kill precisely the homogeneous degree-five symbol image. -/
def AnnihilatesFifthSymbol
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K)) : Prop :=
  ∀ h : WebSymbols.FacePolynomials K,
    (∀ f, (h f).IsHomogeneous 5) → tests (WebSymbols.s h) = 0

/-- Include one homogeneous face block into actual face series. -/
def blockSeries (d : ℕ) :
    BaseDimension.FaceBlock (K := K) d →ₗ[K] FormalClosure.FaceForms K where
  toFun h f := ((h f).val : MvPowerSeries (Fin 7) K)
  map_add' h k := by
    funext f
    exact MvPolynomial.coe_add _ _
  map_smul' a h := by
    funext f
    exact MvPolynomial.coe_smul _ _

/-- Evaluation of the inclusion retains the ordinary polynomial coefficients. -/
theorem blockSeries_apply (d : ℕ) (h : BaseDimension.FaceBlock (K := K) d)
    (f : Fin 8) : blockSeries d h f = ((h f).val : MvPowerSeries (Fin 7) K) := rfl

/-- The formal inclusion of a homogeneous block has its expected order. -/
theorem blockSeries_order (d : ℕ) (h : BaseDimension.FaceBlock (K := K) d) :
    FormalClosure.OrderAtLeast d (blockSeries d h) := by
  rw [FormalClosure.orderAtLeast_iff]
  intro f
  exact HomogeneousJets.order_coe (h f).property

/-- Extraction recovers the included homogeneous block. -/
theorem faceJet_blockSeries (d : ℕ) (h : BaseDimension.FaceBlock (K := K) d) :
    BaseDimension.faceJet d (blockSeries d h) = h := by
  funext f
  apply Subtype.ext
  exact HomogeneousJets.jet_coe (h f).property

/-- A different homogeneous extraction vanishes. -/
theorem faceJet_blockSeries_of_ne {d k : ℕ}
    (h : BaseDimension.FaceBlock (K := K) d) (hkd : k ≠ d) :
    BaseDimension.faceJet k (blockSeries d h) = 0 := by
  funext f
  apply Subtype.ext
  exact HomogeneousJets.jet_coe_of_ne (h f).property hkd

/-- Raw polynomial extraction also recovers the included homogeneous block. -/
theorem jets_blockSeries (d : ℕ) (h : BaseDimension.FaceBlock (K := K) d) :
    WebSymbols.jets d (blockSeries d h) = fun f ↦ (h f).val := by
  funext f
  exact HomogeneousJets.jet_coe (h f).property

/-- Raw polynomial jets vanish outside the included degree. -/
theorem jets_blockSeries_of_ne {d k : ℕ}
    (h : BaseDimension.FaceBlock (K := K) d) (hkd : k ≠ d) :
    WebSymbols.jets k (blockSeries d h) = 0 := by
  funext f
  exact HomogeneousJets.jet_coe_of_ne (h f).property hkd

/-- Polynomial representative of the four positive blocks, as actual series. -/
def positiveSeries : BaseDimension.PositiveJets K →ₗ[K] FormalClosure.FaceForms K :=
  (blockSeries 1).comp (LinearMap.fst K _ _) +
    (blockSeries 2).comp ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _)) +
    (blockSeries 3).comp ((LinearMap.fst K _ _).comp
      ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _))) +
    (blockSeries 4).comp ((LinearMap.snd K _ _).comp
      ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _)))

/-- The representative is the sum of the four included homogeneous blocks. -/
theorem positiveSeries_apply (j : BaseDimension.PositiveJets K) :
    positiveSeries j = blockSeries 1 j.1 + blockSeries 2 j.2.1 +
      blockSeries 3 j.2.2.1 + blockSeries 4 j.2.2.2 := rfl

/-- Every representative is normalized, independently of closure. -/
theorem positiveSeries_order (j : BaseDimension.PositiveJets K) :
    FormalClosure.OrderAtLeast 1 (positiveSeries j) := by
  rw [positiveSeries_apply]
  exact (((blockSeries_order 1 j.1).add
    ((blockSeries_order 2 j.2.1).mono (by omega))).add
    ((blockSeries_order 3 j.2.2.1).mono (by omega))).add
    ((blockSeries_order 4 j.2.2.2).mono (by omega))

/-- The first extracted block is unchanged by taking the representative. -/
theorem faceJet_positiveSeries_one (j : BaseDimension.PositiveJets K) :
    BaseDimension.faceJet 1 (positiveSeries j) = j.1 := by
  simp only [positiveSeries_apply, map_add, faceJet_blockSeries,
    faceJet_blockSeries_of_ne _ (by decide : 1 ≠ 2),
    faceJet_blockSeries_of_ne _ (by decide : 1 ≠ 3),
    faceJet_blockSeries_of_ne _ (by decide : 1 ≠ 4), add_zero]

/-- The second extracted block is unchanged by taking the representative. -/
theorem faceJet_positiveSeries_two (j : BaseDimension.PositiveJets K) :
    BaseDimension.faceJet 2 (positiveSeries j) = j.2.1 := by
  simp only [positiveSeries_apply, map_add, faceJet_blockSeries,
    faceJet_blockSeries_of_ne _ (by decide : 2 ≠ 1),
    faceJet_blockSeries_of_ne _ (by decide : 2 ≠ 3),
    faceJet_blockSeries_of_ne _ (by decide : 2 ≠ 4), zero_add, add_zero]

/-- The third extracted block is unchanged by taking the representative. -/
theorem faceJet_positiveSeries_three (j : BaseDimension.PositiveJets K) :
    BaseDimension.faceJet 3 (positiveSeries j) = j.2.2.1 := by
  simp only [positiveSeries_apply, map_add, faceJet_blockSeries,
    faceJet_blockSeries_of_ne _ (by decide : 3 ≠ 1),
    faceJet_blockSeries_of_ne _ (by decide : 3 ≠ 2),
    faceJet_blockSeries_of_ne _ (by decide : 3 ≠ 4), zero_add, add_zero]

/-- The fourth extracted block is unchanged by taking the representative. -/
theorem faceJet_positiveSeries_four (j : BaseDimension.PositiveJets K) :
    BaseDimension.faceJet 4 (positiveSeries j) = j.2.2.2 := by
  simp only [positiveSeries_apply, map_add, faceJet_blockSeries,
    faceJet_blockSeries_of_ne _ (by decide : 4 ≠ 1),
    faceJet_blockSeries_of_ne _ (by decide : 4 ≠ 2),
    faceJet_blockSeries_of_ne _ (by decide : 4 ≠ 3), zero_add]

/-- Extraction is a left inverse of the representative map. -/
theorem positiveJet_positiveSeries (j : BaseDimension.PositiveJets K) :
    BaseDimension.positiveJet (positiveSeries j) = j := by
  change (BaseDimension.faceJet 1 (positiveSeries j),
    BaseDimension.faceJet 2 (positiveSeries j),
    BaseDimension.faceJet 3 (positiveSeries j),
    BaseDimension.faceJet 4 (positiveSeries j)) = j
  rw [faceJet_positiveSeries_one, faceJet_positiveSeries_two,
    faceJet_positiveSeries_three, faceJet_positiveSeries_four]

/-- Subtracting the representative from a normalized form leaves order five. -/
theorem residual_order_five (r : FormalClosure.FaceForms K)
    (hr : FormalClosure.OrderAtLeast 1 r) :
    FormalClosure.OrderAtLeast 5
      (r - positiveSeries (BaseDimension.positiveJet r)) := by
  apply (BaseDimension.order_sub_five_iff hr (positiveSeries_order _)).mpr
  exact (positiveJet_positiveSeries _).symm

/-- Read the four closure components and the fifth test block. -/
def readClosure (tests : StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    MvPowerSeries (Fin 11) K →ₗ[K] Output K :=
  (HomogeneousJets.jet 1).prod ((HomogeneousJets.jet 2).prod
    ((HomogeneousJets.jet 3).prod ((HomogeneousJets.jet 4).prod
      (tests.comp (HomogeneousJets.jet 5)))))

/-- Formula for the five output blocks. -/
theorem readClosure_apply (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (r : MvPowerSeries (Fin 11) K) :
    readClosure tests r = (HomogeneousJets.jet 1 r, HomogeneousJets.jet 2 r,
      HomogeneousJets.jet 3 r, HomogeneousJets.jet 4 r,
      tests (HomogeneousJets.jet 5 r)) := rfl

/-- Semantic J: use actual centered substitution before reading its output. -/
def projectedClosure (tests : StarPolynomial K →ₗ[K] (Fin 37 → K)) :
    BaseDimension.PositiveJets K →ₗ[K] Output K :=
  (readClosure tests).comp (WebSymbols.closure.comp positiveSeries)

/-- Evaluation exposes the full formal closure of the representative. -/
theorem projectedClosure_apply (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (j : BaseDimension.PositiveJets K) :
    projectedClosure tests j = readClosure tests (WebSymbols.closure (positiveSeries j)) := rfl

/-- All closure components below the input order vanish. -/
theorem jet_closure_eq_zero_of_order {d k : ℕ} {r : FormalClosure.FaceForms K}
    (hr : FormalClosure.OrderAtLeast d r) (hkd : k < d) :
    HomogeneousJets.jet k (WebSymbols.closure r) = 0 := by
  apply HomogeneousJets.jet_eq_zero_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast hkd) (WebSymbols.closure_order hr)

/-- An order-five input has zero projected closure whenever the fifth symbol
is annihilated. Its fifth component is handled by the leading formula. -/
theorem readClosure_closure_of_order_five
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests) {r : FormalClosure.FaceForms K}
    (hr : FormalClosure.OrderAtLeast 5 r) :
    readClosure tests (WebSymbols.closure r) = 0 := by
  rw [readClosure_apply, jet_closure_eq_zero_of_order hr (by omega : 1 < 5),
    jet_closure_eq_zero_of_order hr (by omega : 2 < 5),
    jet_closure_eq_zero_of_order hr (by omega : 3 < 5),
    jet_closure_eq_zero_of_order hr (by omega : 4 < 5),
    WebSymbols.jet_closure_leading hr,
    htests _ (WebSymbols.jets_homogeneous 5 r)]
  rfl

/-- Two normalized forms with equal positive jets have equal projected output. -/
theorem readClosure_eq_of_positiveJet_eq
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests) {r t : FormalClosure.FaceForms K}
    (hr : FormalClosure.OrderAtLeast 1 r) (ht : FormalClosure.OrderAtLeast 1 t)
    (hjet : BaseDimension.positiveJet r = BaseDimension.positiveJet t) :
    readClosure tests (WebSymbols.closure r) =
      readClosure tests (WebSymbols.closure t) := by
  have ho := (BaseDimension.order_sub_five_iff hr ht).mpr hjet
  have hz := readClosure_closure_of_order_five tests htests ho
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz

/-- On every normalized input, semantic J is read directly from its closure. -/
theorem projectedClosure_positiveJet
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests) (r : FormalClosure.FaceForms K)
    (hr : FormalClosure.OrderAtLeast 1 r) :
    projectedClosure tests (BaseDimension.positiveJet r) =
      readClosure tests (WebSymbols.closure r) := by
  rw [projectedClosure_apply]
  exact readClosure_eq_of_positiveJet_eq tests htests (positiveSeries_order _) hr
    (positiveJet_positiveSeries _)

/-- The semantic vanishing obligation of the finite dimension argument is
discharged with only annihilation of the homogeneous fifth symbol. -/
theorem vanishesOnClosed (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests) :
    BaseDimension.VanishesOnClosed (projectedClosure tests) := by
  intro r hc hr
  rw [projectedClosure_positiveJet tests htests r hr, ← StarSymbol.C_eq_closure,
    hc, map_zero]

section CharacteristicZero

variable [CharZero K]

/-- In particular the actual normalized boundary image is in semantic J's kernel. -/
theorem N4_le_ker (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (htests : AnnihilatesFifthSymbol tests) :
    BaseDimension.N4 ≤ LinearMap.ker (projectedClosure tests) :=
  BaseDimension.N4_le_ker _ (vanishesOnClosed tests htests)

end CharacteristicZero

/-- A jet supported in the chosen degree, obtained by the actual jet extractor. -/
def singleDegree (d : ℕ) :
    BaseDimension.FaceBlock (K := K) d →ₗ[K] BaseDimension.PositiveJets K :=
  BaseDimension.positiveJet.comp (blockSeries d)

/-- The representative of a supported positive degree is the original block. -/
theorem positiveSeries_singleDegree {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 4)
    (h : BaseDimension.FaceBlock (K := K) d) :
    positiveSeries (singleDegree d h) = blockSeries d h := by
  interval_cases d <;>
    simp [singleDegree, BaseDimension.positiveJet, positiveSeries_apply,
      faceJet_blockSeries, faceJet_blockSeries_of_ne]

/-- A supported input is evaluated by full formal substitution of its block. -/
theorem projectedClosure_singleDegree
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K)) {d : ℕ}
    (hd : 1 ≤ d) (hd' : d ≤ 4) (h : BaseDimension.FaceBlock (K := K) d) :
    projectedClosure tests (singleDegree d h) =
      readClosure tests (WebSymbols.closure (blockSeries d h)) := by
  rw [projectedClosure_apply, positiveSeries_singleDegree hd hd']

/-- The leading row for any included homogeneous face block is its symbol. -/
theorem jet_closure_blockSeries (d : ℕ)
    (h : BaseDimension.FaceBlock (K := K) d) :
    HomogeneousJets.jet d (WebSymbols.closure (blockSeries d h)) =
      WebSymbols.s (fun f ↦ (h f).val) := by
  rw [WebSymbols.jet_closure_leading (blockSeries_order d h), jets_blockSeries]

/-- The next row is the ordinary first correction; there is no next input block. -/
theorem jet_closure_blockSeries_next (d : ℕ)
    (h : BaseDimension.FaceBlock (K := K) d) :
    HomogeneousJets.jet (d + 1) (WebSymbols.closure (blockSeries d h)) =
      WebSymbols.c (fun f ↦ (h f).val) := by
  rw [WebSymbols.jet_closure_next (blockSeries_order d h), jets_blockSeries,
    jets_blockSeries_of_ne h (by omega : d + 1 ≠ d), map_zero, add_zero]

/-- Closure rows strictly below a supported input degree are zero. -/
theorem jet_closure_blockSeries_below {d k : ℕ}
    (h : BaseDimension.FaceBlock (K := K) d) (hkd : k < d) :
    HomogeneousJets.jet k (WebSymbols.closure (blockSeries d h)) = 0 :=
  jet_closure_eq_zero_of_order (blockSeries_order d h) hkd

/-- The linear block has no higher face input, but all higher closure rows are
retained as actual formal substitutions. -/
theorem projectedClosure_linear
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 1) :
    projectedClosure tests (singleDegree 1 h) =
      (WebSymbols.s (fun f ↦ (h f).val), WebSymbols.c (fun f ↦ (h f).val),
        HomogeneousJets.jet 3 (WebSymbols.closure (blockSeries 1 h)),
        HomogeneousJets.jet 4 (WebSymbols.closure (blockSeries 1 h)),
        tests (HomogeneousJets.jet 5 (WebSymbols.closure (blockSeries 1 h)))) := by
  rw [projectedClosure_singleDegree tests (by omega : 1 ≤ 1) (by omega : 1 ≤ 4),
    readClosure_apply, jet_closure_blockSeries 1 h, jet_closure_blockSeries_next 1 h]

/-- Quadratic inputs have zero linear row and the expected symbol and correction.
Their fourth and fifth rows still use the full formal chart. -/
theorem projectedClosure_quadratic
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 2) :
    projectedClosure tests (singleDegree 2 h) =
      (0, WebSymbols.s (fun f ↦ (h f).val), WebSymbols.c (fun f ↦ (h f).val),
        HomogeneousJets.jet 4 (WebSymbols.closure (blockSeries 2 h)),
        tests (HomogeneousJets.jet 5 (WebSymbols.closure (blockSeries 2 h)))) := by
  rw [projectedClosure_singleDegree tests (by omega : 1 ≤ 2) (by omega : 2 ≤ 4),
    readClosure_apply, jet_closure_blockSeries_below h (by omega : 1 < 2),
    jet_closure_blockSeries 2 h, jet_closure_blockSeries_next 2 h]

/-- Cubic inputs have zero first two rows, then symbol and correction. -/
theorem projectedClosure_cubic
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 3) :
    projectedClosure tests (singleDegree 3 h) =
      (0, 0, WebSymbols.s (fun f ↦ (h f).val), WebSymbols.c (fun f ↦ (h f).val),
        tests (HomogeneousJets.jet 5 (WebSymbols.closure (blockSeries 3 h)))) := by
  rw [projectedClosure_singleDegree tests (by omega : 1 ≤ 3) (by omega : 3 ≤ 4),
    readClosure_apply, jet_closure_blockSeries_below h (by omega : 1 < 3),
    jet_closure_blockSeries_below h (by omega : 2 < 3),
    jet_closure_blockSeries 3 h, jet_closure_blockSeries_next 3 h]

/-- On quartics, semantic J is exactly the symbol and tested first correction.
The formula holds for arbitrary tests, without an annihilation assumption. -/
theorem projectedClosure_quartic
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) :
    projectedClosure tests (singleDegree 4 h) =
      (0, 0, 0, WebSymbols.s (fun f ↦ (h f).val),
        tests (WebSymbols.c (fun f ↦ (h f).val))) := by
  rw [projectedClosure_singleDegree tests (by omega : 1 ≤ 4) (by omega : 4 ≤ 4),
    readClosure_apply, jet_closure_blockSeries_below h (by omega : 1 < 4),
    jet_closure_blockSeries_below h (by omega : 2 < 4),
    jet_closure_blockSeries_below h (by omega : 3 < 4),
    jet_closure_blockSeries 4 h, jet_closure_blockSeries_next 4 h]

/-- Quartic insertion agrees with the literal rightmost product component. -/
theorem singleDegree_four (h : BaseDimension.FaceBlock (K := K) 4) :
    singleDegree 4 h = (0, 0, 0, h) := by
  simp [singleDegree, BaseDimension.positiveJet, faceJet_blockSeries,
    faceJet_blockSeries_of_ne]

/-- The quartic formula in literal product coordinates, for direct matrix linkage. -/
theorem projectedClosure_quartic_tuple
    (tests : StarPolynomial K →ₗ[K] (Fin 37 → K))
    (h : BaseDimension.FaceBlock (K := K) 4) :
    projectedClosure tests (0, 0, 0, h) =
      (0, 0, 0, WebSymbols.s (fun f ↦ (h f).val),
        tests (WebSymbols.c (fun f ↦ (h f).val))) := by
  rw [← singleDegree_four]
  exact projectedClosure_quartic tests h

end

end IntegrableSystems.Variational.VBKP.ConjH.ProjectedClosure
