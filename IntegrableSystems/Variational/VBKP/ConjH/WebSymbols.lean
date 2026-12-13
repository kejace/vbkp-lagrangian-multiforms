module

public import IntegrableSystems.Variational.VBKP.ConjH.MaskCharts
public import IntegrableSystems.Variational.VBKP.ConjH.HomogeneousJets
public import IntegrableSystems.Variational.VBKP.ConjH.FormalClosure

/-!
# Closure symbols and actual order-raising square lifts

The closure below is the signed sum of the committed mask-ordered chart
pullbacks. Its leading symbol `s` and first correction `c` are polynomial
maps obtained from the linear and quadratic chart blocks, using ordinary
partials. For an actual closed residual of order `d`, the two equations
are `s h = 0` and `c h = -s k`, where `h` and `k` are its actual jets.

Square restrictions are parameters: six centered four-variable substitutions
per face, one global square index and one incidence scalar per occurrence.
No incidence or closedness assertion about these parameters is assumed in the
order-raising result. A homogeneous square lift matching the leading jet
always raises the order of the actual residual. `LeadingDegreeCriterion`
states the remaining polynomial lifting obligation explicitly and implies
`FormalClosure.DegreeLifting` for this actual differential.

This module does not discharge that criterion or the finite base lift. It
does not import a square-incidence implementation or a numerical witness.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.WebSymbols

noncomputable section

open Finset

variable {K : Type*} [Field K]

abbrev FaceSeries (K : Type*) := Fin 8 → MvPowerSeries (Fin 7) K
abbrev FacePolynomials (K : Type*) [Field K] := Fin 8 → MvPolynomial (Fin 7) K
abbrev SquarePolynomials (K : Type*) [Field K] := Fin 24 → MvPolynomial (Fin 4) K

section Generic

variable {ι σ τ : Type*} [Fintype ι] [Fintype σ] [Finite τ]

/-- A finite signed sum of actual centered pullbacks, as a linear map. -/
def signedPull (ε : ι → K) (u : ι → σ → MvPowerSeries τ K)
    (hu : ∀ i j, (u i j).constantCoeff = 0) :
    (ι → MvPowerSeries σ K) →ₗ[K] MvPowerSeries τ K where
  toFun f := ∑ i, ε i • MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (hu i)) (f i)
  map_add' f g := by simp [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

/-- Linear chart evaluation, retaining the input polynomial representation. -/
def linearEval (u : σ → MvPowerSeries τ K) :
    MvPolynomial σ K →ₗ[K] MvPolynomial τ K :=
  (MvPolynomial.aeval (fun i ↦ HomogeneousJets.jet 1 (u i))).toLinearMap

/-- The ordinary first variation along the quadratic chart block. -/
def quadraticCorrection (u : σ → MvPowerSeries τ K) :
    MvPolynomial σ K →ₗ[K] MvPolynomial τ K where
  toFun p := HomogeneousJets.firstVariation
    (fun i ↦ HomogeneousJets.jet 1 (u i))
    (fun i ↦ HomogeneousJets.jet 2 (u i)) p
  map_add' p q := by
    simp [HomogeneousJets.firstVariation, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a p := by
    simp [HomogeneousJets.firstVariation, map_smul, Finset.smul_sum]

/-- The signed leading polynomial symbol of a family of substitutions. -/
def signedSymbol (ε : ι → K) (u : ι → σ → MvPowerSeries τ K) :
    (ι → MvPolynomial σ K) →ₗ[K] MvPolynomial τ K where
  toFun p := ∑ i, ε i • linearEval (u i) (p i)
  map_add' p q := by simp [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

/-- The signed first nonlinear correction of the same substitutions. -/
def signedCorrection (ε : ι → K) (u : ι → σ → MvPowerSeries τ K) :
    (ι → MvPolynomial σ K) →ₗ[K] MvPolynomial τ K where
  toFun p := ∑ i, ε i • quadraticCorrection (u i) (p i)
  map_add' p q := by simp [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

/-- Componentwise polynomial homogeneous-block extraction. -/
def jets (d : ℕ) (f : ι → MvPowerSeries σ K) : ι → MvPolynomial σ K :=
  fun i ↦ HomogeneousJets.jet d (f i)

omit [Fintype ι] in
/-- Every component of an extracted block is homogeneous. -/
theorem jets_homogeneous (d : ℕ) (f : ι → MvPowerSeries σ K) (i : ι) :
    (jets d f i).IsHomogeneous d := HomogeneousJets.jet_homogeneous d (f i)

omit [Fintype ι] [Fintype σ] in
/-- Coefficientwise order gives exactly the bound needed by substitution. -/
theorem component_order {d : ℕ} {f : ι → MvPowerSeries σ K}
    (hf : FormalClosure.OrderAtLeast d f) (i : ι) :
    (d : ℕ∞) ≤ (f i).order := (FormalClosure.orderAtLeast_iff d f).mp hf i

omit [Finite τ] in
/-- A centered signed pullback preserves the order filtration. -/
theorem signedPull_order (ε : ι → K) (u : ι → σ → MvPowerSeries τ K)
    (hu : ∀ i j, (u i j).constantCoeff = 0)
    {d : ℕ} {f : ι → MvPowerSeries σ K}
    (hf : FormalClosure.OrderAtLeast d f) :
    (d : ℕ∞) ≤ (signedPull ε u hu f).order := by
  apply MvPowerSeries.nat_le_order
  intro e he
  change MvPowerSeries.coeff e (∑ i, ε i •
    MvPowerSeries.substAlgHom
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (hu i)) (f i)) = 0
  simp only [map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro i _
  have ho := (component_order hf i).trans (HomogeneousJets.order_subst (u i) (hu i) (f i))
  have hz : MvPowerSeries.coeff e ((f i).subst (u i)) = 0 :=
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) ho)
  simp only [MvPowerSeries.substAlgHom_apply, hz, smul_zero]

/-- The leading block of the actual signed pullback is its signed symbol. -/
theorem jet_signedPull_leading (ε : ι → K) (u : ι → σ → MvPowerSeries τ K)
    (hu : ∀ i j, (u i j).constantCoeff = 0)
    {d : ℕ} {f : ι → MvPowerSeries σ K}
    (hf : FormalClosure.OrderAtLeast d f) :
    HomogeneousJets.jet d (signedPull ε u hu f) = signedSymbol ε u (jets d f) := by
  change HomogeneousJets.jet d (∑ i, ε i • _) = ∑ i, ε i • _
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [HomogeneousJets.jet_substAlgHom_leading (u i) (hu i) (f i) (component_order hf i)]
  rfl

/-- One degree later, both the correction and next input block contribute. -/
theorem jet_signedPull_next (ε : ι → K) (u : ι → σ → MvPowerSeries τ K)
    (hu : ∀ i j, (u i j).constantCoeff = 0)
    {d : ℕ} {f : ι → MvPowerSeries σ K}
    (hf : FormalClosure.OrderAtLeast d f) :
    HomogeneousJets.jet (d + 1) (signedPull ε u hu f) =
      signedCorrection ε u (jets d f) + signedSymbol ε u (jets (d + 1) f) := by
  change HomogeneousJets.jet (d + 1) (∑ i, ε i • _) =
    (∑ i, ε i • _) + ∑ i, ε i • _
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [HomogeneousJets.jet_substAlgHom_next (u i) (hu i) (f i) (component_order hf i),
    smul_add]
  rfl

omit [Fintype σ] in
/-- Linear evaluation preserves the homogeneous degree. -/
theorem linearEval_homogeneous (u : σ → MvPowerSeries τ K)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (linearEval u p).IsHomogeneous d := by
  change (MvPolynomial.aeval (fun i ↦ HomogeneousJets.jet 1 (u i)) p).IsHomogeneous d
  simpa only [one_mul] using hp.aeval (fun i ↦ HomogeneousJets.jet 1 (u i))
    (fun i ↦ HomogeneousJets.jet_homogeneous 1 (u i))

end Generic

/-- Actual closure in the increasing-mask chart and boundary orientation. -/
def closure : FaceSeries K →ₗ[K] MvPowerSeries (Fin 11) K :=
  signedPull MaskCharts.faceSign MaskCharts.pi MaskCharts.pi_constant

/-- Closure is the signed sum of the committed `piPull` algebra homomorphisms. -/
theorem closure_apply (f : FaceSeries K) :
    closure f = ∑ i, MaskCharts.faceSign (K := K) i • MaskCharts.piPull i (f i) := rfl

/-- The linear block of the seven-variable face projection. -/
def linearPart (f : Fin 8) (i : Fin 7) : MvPolynomial (Fin 11) K :=
  HomogeneousJets.jet 1 (MaskCharts.pi f i)

/-- The quadratic block, with ordinary rather than divided-power coefficients. -/
def quadraticPart (f : Fin 8) (i : Fin 7) : MvPolynomial (Fin 11) K :=
  HomogeneousJets.jet 2 (MaskCharts.pi f i)

/-- The signed closure symbol on tuples of face polynomials. -/
def s : FacePolynomials K →ₗ[K] MvPolynomial (Fin 11) K :=
  signedSymbol MaskCharts.faceSign MaskCharts.pi

/-- The first correction from the quadratic chart and ordinary partials. -/
def c : FacePolynomials K →ₗ[K] MvPolynomial (Fin 11) K :=
  signedCorrection MaskCharts.faceSign MaskCharts.pi

/-- Formula fixing the sign and linear-block convention of the symbol. -/
theorem s_apply (h : FacePolynomials K) :
    s h = ∑ f, MaskCharts.faceSign (K := K) f • MvPolynomial.aeval (linearPart f) (h f) := rfl

/-- Formula fixing the normalization and ordinary derivatives of the correction. -/
theorem c_apply (h : FacePolynomials K) :
    c h = ∑ f, MaskCharts.faceSign (K := K) f •
      ∑ i, MvPolynomial.aeval (linearPart f) (MvPolynomial.pderiv i (h f)) *
        quadraticPart f i := rfl

/-- Actual closure preserves the componentwise order lower bound. -/
theorem closure_order {d : ℕ} {f : FaceSeries K}
    (hf : FormalClosure.OrderAtLeast d f) : (d : ℕ∞) ≤ (closure f).order :=
  signedPull_order _ _ _ hf

/-- Leading closure is computed by the explicit signed symbol. -/
theorem jet_closure_leading {d : ℕ} {f : FaceSeries K}
    (hf : FormalClosure.OrderAtLeast d f) :
    HomogeneousJets.jet d (closure f) = s (jets d f) :=
  jet_signedPull_leading _ _ _ hf

/-- The next closure block is the correction plus the next signed symbol. -/
theorem jet_closure_next {d : ℕ} {f : FaceSeries K}
    (hf : FormalClosure.OrderAtLeast d f) :
    HomogeneousJets.jet (d + 1) (closure f) = c (jets d f) + s (jets (d + 1) f) :=
  jet_signedPull_next _ _ _ hf

/-- A genuinely closed residual has a leading symbol cocycle. -/
theorem closed_symbol {d : ℕ} {f : FaceSeries K}
    (hclosed : closure f = 0) (hf : FormalClosure.OrderAtLeast d f) :
    s (jets d f) = 0 := by
  rw [← jet_closure_leading hf, hclosed, map_zero]

/-- Its first correction is cancelled by its actual next homogeneous block. -/
theorem closed_correction {d : ℕ} {f : FaceSeries K}
    (hclosed : closure f = 0) (hf : FormalClosure.OrderAtLeast d f) :
    c (jets d f) = -s (jets (d + 1) f) := by
  have h := jet_closure_next hf
  rw [hclosed, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

section SquareLifts

/-- Six centered square restrictions per face, with explicit incidence data.
The index is the common global square index used in the source cochain. -/
structure SquareData (K : Type*) [Field K] where
  restriction : Fin 8 → Fin 6 → Fin 4 → MvPowerSeries (Fin 7) K
  centered : ∀ f q i, (restriction f q i).constantCoeff = 0
  index : Fin 8 → Fin 6 → Fin 24
  sign : Fin 8 → Fin 6 → K

variable (a : SquareData K)

/-- The actual square differential on formal series for the supplied data. -/
def squareDifferential : FormalClosure.SquarePotentials K →ₗ[K] FaceSeries K where
  toFun p f := signedPull (a.sign f) (a.restriction f) (a.centered f)
    (fun q ↦ p (a.index f q))
  map_add' p q := by
    funext f
    exact (signedPull (a.sign f) (a.restriction f) (a.centered f)).map_add _ _
  map_smul' k p := by
    funext f
    exact (signedPull (a.sign f) (a.restriction f) (a.centered f)).map_smul k _

/-- The leading square-to-face map, using the same signs and global indices. -/
def squareSymbol : SquarePolynomials K →ₗ[K] FacePolynomials K where
  toFun p f := signedSymbol (a.sign f) (a.restriction f) (fun q ↦ p (a.index f q))
  map_add' p q := by
    funext f
    exact (signedSymbol (a.sign f) (a.restriction f)).map_add _ _
  map_smul' k p := by
    funext f
    exact (signedSymbol (a.sign f) (a.restriction f)).map_smul k _

/-- Evaluation of the actual differential at a face. -/
theorem squareDifferential_apply (p : FormalClosure.SquarePotentials K) (f : Fin 8) :
    squareDifferential a p f = signedPull (a.sign f) (a.restriction f) (a.centered f)
      (fun q ↦ p (a.index f q)) := rfl

/-- Evaluation of the polynomial square symbol at a face. -/
theorem squareSymbol_apply (p : SquarePolynomials K) (f : Fin 8) :
    squareSymbol a p f = signedSymbol (a.sign f) (a.restriction f)
      (fun q ↦ p (a.index f q)) := rfl

/-- Include each square polynomial into its actual formal series ring. -/
def squareSeries (p : SquarePolynomials K) : FormalClosure.SquarePotentials K :=
  fun q ↦ (p q : MvPowerSeries (Fin 4) K)

/-- Homogeneous square polynomials define an actual primitive of that order. -/
theorem squareSeries_order {d : ℕ} {p : SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    FormalClosure.OrderAtLeast d (squareSeries p) := by
  rw [FormalClosure.orderAtLeast_iff]
  intro q
  exact HomogeneousJets.order_coe (hp q)

/-- Centered square restrictions preserve every order bound. -/
theorem squareDifferential_preservesOrder :
    FormalClosure.PreservesOrder (squareDifferential a) := by
  intro d p hp
  rw [FormalClosure.orderAtLeast_iff]
  intro f
  rw [squareDifferential_apply]
  exact signedPull_order (a.sign f) (a.restriction f) (a.centered f)
    (f := fun q ↦ p (a.index f q)) (d := d)
    (fun q e he ↦ hp (a.index f q) e he)

/-- Leading jets of the actual differential use precisely the square symbol. -/
theorem jet_squareDifferential {d : ℕ} {p : FormalClosure.SquarePotentials K}
    (hp : FormalClosure.OrderAtLeast d p) :
    jets d (squareDifferential a p) = squareSymbol a (jets d p) := by
  funext f
  change HomogeneousJets.jet d (squareDifferential a p f) = squareSymbol a (jets d p) f
  rw [squareDifferential_apply, squareSymbol_apply]
  exact jet_signedPull_leading (a.sign f) (a.restriction f) (a.centered f)
    (f := fun q ↦ p (a.index f q)) (d := d)
    (fun q e he ↦ hp (a.index f q) e he)

/-- Inclusion and jet extraction cancel for a homogeneous square primitive. -/
theorem jets_squareSeries {d : ℕ} {p : SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) : jets d (squareSeries p) = p := by
  funext q
  exact HomogeneousJets.jet_coe (hp q)

/-- The actual differential of a homogeneous lift has the prescribed leading block. -/
theorem jet_squareSeries_differential {d : ℕ} {p : SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    jets d (squareDifferential a (squareSeries p)) = squareSymbol a p := by
  rw [jet_squareDifferential a (squareSeries_order hp), jets_squareSeries hp]

/-- A residual of order `d` advances one degree exactly when its `d`-jet vanishes. -/
theorem order_succ_iff_jet_zero {d : ℕ} {f : FaceSeries K}
    (hf : FormalClosure.OrderAtLeast d f) :
    FormalClosure.OrderAtLeast (d + 1) f ↔ jets d f = 0 := by
  constructor
  · intro h
    funext i
    apply MvPolynomial.ext
    intro e
    by_cases he : e.degree = d
    · simp [jets, HomogeneousJets.coeff_jet, he, h i e (by omega)]
    · simp [jets, HomogeneousJets.coeff_jet, he]
  · intro hj i e he
    by_cases hed : e.degree < d
    · exact hf i e hed
    · have heq : e.degree = d := by omega
      have hc := congrArg (fun h : FacePolynomials K ↦ (h i).coeff e) hj
      simpa [jets, HomogeneousJets.coeff_jet, heq] using hc

/-- Matching the leading jet raises the actual residual's order. This statement
needs no closedness, incidence cancellation or injectivity hypothesis. -/
theorem subtract_square_lift {d : ℕ} {f : FaceSeries K}
    (hf : FormalClosure.OrderAtLeast d f) {p : SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) (hmatch : squareSymbol a p = jets d f) :
    FormalClosure.OrderAtLeast (d + 1)
      (f - squareDifferential a (squareSeries p)) := by
  have ho := hf.sub (squareDifferential_preservesOrder a d _ (squareSeries_order hp))
  apply (order_succ_iff_jet_zero ho).mpr
  have hj := jet_squareSeries_differential a hp
  funext i
  change HomogeneousJets.jet d (f i - squareDifferential a (squareSeries p) i) = 0
  rw [map_sub]
  have hi := congrFun (hj.trans hmatch) i
  exact sub_eq_zero.mpr hi.symm

/-- Explicit remaining polynomial obligation: a homogeneous symbol cocycle
whose first correction is cancelled by a next homogeneous face block has a
homogeneous square lift. This is the all-degree obstruction-vanishing input. -/
def LeadingDegreeCriterion : Prop :=
  ∀ d, 5 ≤ d → ∀ h : FacePolynomials K,
    (∀ f, (h f).IsHomogeneous d) → s h = 0 →
    (∃ k : FacePolynomials K, (∀ f, (k f).IsHomogeneous (d + 1)) ∧ c h = -s k) →
    ∃ p : SquarePolynomials K, (∀ q, (p q).IsHomogeneous d) ∧ squareSymbol a p = h

/-- The polynomial criterion supplies an actual square lift for every closed
residual, with an actual one-degree order increase. -/
theorem degreeLifting_of_leadingDegreeCriterion (hcriterion : LeadingDegreeCriterion a) :
    FormalClosure.DegreeLifting (squareDifferential a) closure := by
  intro d hd f hclosed hf
  obtain ⟨p, hp, hmatch⟩ := hcriterion d hd (jets d f) (jets_homogeneous d f)
    (closed_symbol hclosed hf)
    ⟨jets (d + 1) f, jets_homogeneous (d + 1) f, closed_correction hclosed hf⟩
  exact ⟨squareSeries p, squareSeries_order hp, subtract_square_lift a hf hp hmatch⟩

end SquareLifts

end

end IntegrableSystems.Variational.VBKP.ConjH.WebSymbols
