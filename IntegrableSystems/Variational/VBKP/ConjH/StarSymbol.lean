module

public import IntegrableSystems.Variational.VBKP.ConjH.WebSymbols
public import IntegrableSystems.Variational.VBKP.ConjH.SquarePullbacks

/-!
# The actual square symbol at the rational BKP star

The unique incidence of a face-local square slot identifies the square data
used by `WebSymbols` with the actual differential of `SquarePullbacks`.
The signs, increasing mask order, and centered substitutions are inherited
from those committed modules. In particular the symbol complex and its first
correction follow from actual formal closedness, without a lifting criterion.

The final assembly theorem has two explicit remaining inputs: the finite
base lift and the polynomial leading-degree criterion for these concrete data.
It asserts formal exactness at the rational star only.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.StarSymbol

noncomputable section

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- A geometrical square occupies the given slot in one of its two faces. -/
def Incident (f : Fin 8) (k : Fin 6) (q : Fin 24) : Prop :=
  (SquarePullbacks.firstFace q = f ∧ SquarePullbacks.firstSlot q = k) ∨
    (SquarePullbacks.secondFace q = f ∧ SquarePullbacks.secondSlot q = k)

/-- The common square index is chosen from the proved unique incidence. -/
def squareIndex (f : Fin 8) (k : Fin 6) : Fin 24 :=
  (SquarePullbacks.local_incidence_complete f k).exists.choose

/-- The chosen square really occupies this local slot. -/
theorem squareIndex_incident (f : Fin 8) (k : Fin 6) :
    Incident f k (squareIndex f k) :=
  (SquarePullbacks.local_incidence_complete f k).exists.choose_spec

/-- Any incidence determines the common square index uniquely. -/
theorem squareIndex_eq_of_incident {f : Fin 8} {k : Fin 6} {q : Fin 24}
    (hq : Incident f k q) : squareIndex f k = q :=
  (SquarePullbacks.local_incidence_complete f k).unique
    (squareIndex_incident f k) hq

/-- Equality of indices is exactly incidence, in the orientation of `D_apply`. -/
theorem squareIndex_eq_iff (f : Fin 8) (k : Fin 6) (q : Fin 24) :
    squareIndex f k = q ↔
      (f = SquarePullbacks.firstFace q ∧ k = SquarePullbacks.firstSlot q) ∨
        (f = SquarePullbacks.secondFace q ∧ k = SquarePullbacks.secondSlot q) := by
  constructor
  · intro h
    have hi := squareIndex_incident f k
    rw [h] at hi
    exact hi.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩)
      (fun h ↦ Or.inr ⟨h.1.symm, h.2.symm⟩)
  · intro h
    apply squareIndex_eq_of_incident
    exact h.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩)
      (fun h ↦ Or.inr ⟨h.1.symm, h.2.symm⟩)

/-- The common index on the first face is the original geometrical square. -/
theorem squareIndex_first (q : Fin 24) :
    squareIndex (SquarePullbacks.firstFace q) (SquarePullbacks.firstSlot q) = q :=
  squareIndex_eq_of_incident (Or.inl ⟨rfl, rfl⟩)

/-- The common index on the second face is the same geometrical square. -/
theorem squareIndex_second (q : Fin 24) :
    squareIndex (SquarePullbacks.secondFace q) (SquarePullbacks.secondSlot q) = q :=
  squareIndex_eq_of_incident (Or.inr ⟨rfl, rfl⟩)

/-- Concrete square data, using actual nonlinear centered face restrictions. -/
def starData : WebSymbols.SquareData K where
  restriction := SquarePullbacks.squareEntries
  centered := SquarePullbacks.squareEntries_constant
  index := squareIndex
  sign := fun _ ↦ SquarePullbacks.slotSign

/-- The local restriction in the symbol package is the actual square pullback. -/
theorem starData_pull (f : Fin 8) (k : Fin 6)
    (p : MvPowerSeries (Fin 4) K) :
    MvPowerSeries.substAlgHom
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ((starData (K := K)).centered f k)) p =
      SquarePullbacks.squarePull f k p := rfl

omit [CharZero K] in
private theorem incidence_sum (f : Fin 8) (q : Fin 24)
    (v : Fin 8 → Fin 6 → MvPowerSeries (Fin 7) K) :
    (∑ k : Fin 6, if squareIndex f k = q then v f k else 0) =
      (if f = SquarePullbacks.firstFace q then
        v (SquarePullbacks.firstFace q) (SquarePullbacks.firstSlot q) else 0) +
      (if f = SquarePullbacks.secondFace q then
        v (SquarePullbacks.secondFace q) (SquarePullbacks.secondSlot q) else 0) := by
  classical
  have hsplit : ∀ k : Fin 6,
      (if squareIndex f k = q then v f k else 0) =
        (if f = SquarePullbacks.firstFace q ∧ k = SquarePullbacks.firstSlot q
          then v f k else 0) +
        (if f = SquarePullbacks.secondFace q ∧ k = SquarePullbacks.secondSlot q
          then v f k else 0) := by
    intro k
    simp only [squareIndex_eq_iff]
    have hne := SquarePullbacks.incident_faces_ne q
    by_cases h₁ : f = SquarePullbacks.firstFace q ∧ k = SquarePullbacks.firstSlot q
    · have h₂ : ¬(f = SquarePullbacks.secondFace q ∧
          k = SquarePullbacks.secondSlot q) := fun h ↦ hne (h₁.1.symm.trans h.1)
      rw [ite_eq_left (Or.inl h₁), ite_eq_left h₁, ite_eq_right h₂, add_zero]
    · by_cases h₂ : f = SquarePullbacks.secondFace q ∧ k = SquarePullbacks.secondSlot q
      · rw [ite_eq_left (Or.inr h₂), ite_eq_right h₁, ite_eq_left h₂, zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨h₁, h₂⟩), ite_eq_right h₁,
          ite_eq_right h₂, add_zero]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : f = SquarePullbacks.firstFace q
    · subst f; simp
    · simp [h]
  · by_cases h : f = SquarePullbacks.secondFace q
    · subst f; simp
    · simp [h]

/-- Reindexing columns by unique incidence gives all six local terms. -/
theorem D_apply_slots (p : FormalClosure.SquarePotentials K) (f : Fin 8) :
    SquarePullbacks.D p f = ∑ k : Fin 6,
      SquarePullbacks.slotSign (K := K) k •
        SquarePullbacks.squarePull f k (p (squareIndex f k)) := by
  classical
  rw [SquarePullbacks.D_apply]
  have hi := fun q ↦ incidence_sum f q (fun g k ↦
    SquarePullbacks.slotSign (K := K) k • SquarePullbacks.squarePull g k (p q))
  simp_rw [← hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

/-- The column differential and the symbol package's actual map coincide. -/
theorem D_eq_squareDifferential :
    SquarePullbacks.D (K := K) = WebSymbols.squareDifferential starData := by
  apply LinearMap.ext
  intro p
  funext f
  rw [D_apply_slots]
  rfl

omit [CharZero K] in
/-- Both closure APIs are the identical signed sum in the same star chart. -/
theorem C_eq_closure : SquarePullbacks.C (K := K) = WebSymbols.closure := by
  apply LinearMap.ext
  intro r
  rw [SquarePullbacks.C_apply, WebSymbols.closure_apply]

/-- Actual formal boundaries are closed for the concrete symbol data. -/
theorem closure_squareDifferential (p : FormalClosure.SquarePotentials K) :
    WebSymbols.closure (WebSymbols.squareDifferential starData p) = 0 := by
  rw [← D_eq_squareDifferential, ← C_eq_closure]
  exact SquarePullbacks.C_D p

/-- The homogeneous square symbol is the actual leading jet of `D`. -/
theorem jets_D_squareSeries {d : ℕ} {p : WebSymbols.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    WebSymbols.jets d (SquarePullbacks.D (WebSymbols.squareSeries p)) =
      WebSymbols.squareSymbol starData p := by
  rw [D_eq_squareDifferential]
  exact WebSymbols.jet_squareSeries_differential starData hp

/-- An actual homogeneous square lift has the required order as a face tuple. -/
theorem D_squareSeries_order {d : ℕ} {p : WebSymbols.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    FormalClosure.OrderAtLeast d (SquarePullbacks.D (WebSymbols.squareSeries p)) :=
  SquarePullbacks.D_preservesOrder d _ (WebSymbols.squareSeries_order hp)

/-- Homogeneous square tuples have actual closed boundaries realizing their jets. -/
theorem squareSymbol_actual_boundary {d : ℕ} {p : WebSymbols.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    ∃ m : FormalClosure.SquarePotentials K,
      FormalClosure.OrderAtLeast d m ∧
      FormalClosure.OrderAtLeast d (SquarePullbacks.D m) ∧
      SquarePullbacks.C (SquarePullbacks.D m) = 0 ∧
      WebSymbols.jets d (SquarePullbacks.D m) = WebSymbols.squareSymbol starData p :=
  ⟨WebSymbols.squareSeries p, WebSymbols.squareSeries_order hp,
    D_squareSeries_order hp, SquarePullbacks.C_D _, jets_D_squareSeries hp⟩

/-- A homogeneous boundary symbol is a cocycle, directly from `C_D`. -/
theorem s_squareSymbol_of_homogeneous {d : ℕ} {p : WebSymbols.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    WebSymbols.s (WebSymbols.squareSymbol starData p) = 0 := by
  rw [← jets_D_squareSeries hp]
  apply WebSymbols.closed_symbol
  · rw [← C_eq_closure]
    exact SquarePullbacks.C_D _
  · exact D_squareSeries_order hp

/-- The entire square-symbol image lies in the signed-symbol kernel.
Monomials reduce this assertion to the homogeneous actual-boundary proof. -/
theorem s_squareSymbol (p : WebSymbols.SquarePolynomials K) :
    WebSymbols.s (WebSymbols.squareSymbol starData p) = 0 := by
  classical
  have hs (q : Fin 24) (t : MvPolynomial (Fin 4) K) :
      WebSymbols.s (WebSymbols.squareSymbol starData (Pi.single q t)) = 0 := by
    induction t using MvPolynomial.induction_on' with
    | monomial e a =>
      apply s_squareSymbol_of_homogeneous (d := e.degree)
      intro r
      by_cases h : q = r
      · subst r
        simpa using MvPolynomial.isHomogeneous_monomial (σ := Fin 4) a rfl
      · simpa [Pi.single_eq_of_ne (Ne.symm h)] using
          MvPolynomial.isHomogeneous_zero (σ := Fin 4) (R := K) e.degree
    | add t u ht hu =>
      rw [Pi.single_add, map_add, map_add, ht, hu, add_zero]
  rw [← LinearMap.sum_single_apply (v := p),
    map_sum, map_sum]
  exact Finset.sum_eq_zero fun q _ ↦ hs q (p q)

/-- The concrete square and closure symbols form a complex as linear maps. -/
theorem s_comp_squareSymbol :
    (WebSymbols.s (K := K)).comp (WebSymbols.squareSymbol starData) = 0 := by
  apply LinearMap.ext
  exact s_squareSymbol

/-- The image-to-kernel inclusion requires no base or degree lifting input. -/
theorem squareSymbol_range_le_ker :
    LinearMap.range (WebSymbols.squareSymbol (starData (K := K))) ≤
      LinearMap.ker WebSymbols.s := by
  rintro _ ⟨p, rfl⟩
  exact s_squareSymbol p

/-- The next actual boundary jet cancels the first correction of its symbol. -/
theorem c_squareSymbol_eq_next {d : ℕ} {p : WebSymbols.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    WebSymbols.c (WebSymbols.squareSymbol starData p) =
      -WebSymbols.s (WebSymbols.jets (d + 1)
        (SquarePullbacks.D (WebSymbols.squareSeries p))) := by
  rw [← jets_D_squareSeries hp]
  apply WebSymbols.closed_correction
  · rw [← C_eq_closure]
    exact SquarePullbacks.C_D _
  · exact D_squareSeries_order hp

/-- The first correction lies in the next homogeneous symbol image.
The witness is minus the actual next jet of the same formal boundary. -/
theorem c_squareSymbol_mem_next_image {d : ℕ} {p : WebSymbols.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) :
    ∃ k : WebSymbols.FacePolynomials K,
      (∀ f, (k f).IsHomogeneous (d + 1)) ∧
      WebSymbols.s k = WebSymbols.c (WebSymbols.squareSymbol starData p) := by
  refine ⟨-WebSymbols.jets (d + 1) (SquarePullbacks.D (WebSymbols.squareSeries p)),
    fun f ↦ (WebSymbols.jets_homogeneous _ _ f).neg, ?_⟩
  rw [map_neg, c_squareSymbol_eq_next hp]

/-- Homogeneous square symbols retain the input degree in every face. -/
theorem squareSymbol_homogeneous {d : ℕ} {p : WebSymbols.SquarePolynomials K}
    (hp : ∀ q, (p q).IsHomogeneous d) (f : Fin 8) :
    (WebSymbols.squareSymbol starData p f).IsHomogeneous d := by
  rw [← jets_D_squareSeries hp]
  exact WebSymbols.jets_homogeneous d _ f

/-- The symbol criterion supplies actual all-degree lifting for `D,C`. -/
theorem degreeLifting_of_symbol
    (hdegree : WebSymbols.LeadingDegreeCriterion (starData (K := K))) :
    FormalClosure.DegreeLifting (SquarePullbacks.D (K := K)) SquarePullbacks.C := by
  rw [D_eq_squareDifferential, C_eq_closure]
  exact WebSymbols.degreeLifting_of_leadingDegreeCriterion starData hdegree

/-- Formal exactness at the rational star from the finite base and the
explicit polynomial symbol criterion for the actual square restrictions. -/
theorem formalClosureExactAtStar_of_symbol
    (hbase : FormalClosure.BaseLifting (SquarePullbacks.D (K := K)) SquarePullbacks.C)
    (hdegree : WebSymbols.LeadingDegreeCriterion (starData (K := K)))
    (r : WebSymbols.FaceSeries K) (c : K)
    (hclosed : SquarePullbacks.C r = MvPowerSeries.C c) :
    ∃ (m : FormalClosure.SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = MvPowerSeries.constantCoeff (r f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, r f = MvPowerSeries.C (b f) + SquarePullbacks.D m f) :=
  SquarePullbacks.formalClosureExactAtStar_of_lifting hbase
    (degreeLifting_of_symbol hdegree) r c hclosed

/-- Zero closure gives a literal formal primitive under the same two inputs. -/
theorem formalClosureLiterallyExactAtStar_of_symbol
    (hbase : FormalClosure.BaseLifting (SquarePullbacks.D (K := K)) SquarePullbacks.C)
    (hdegree : WebSymbols.LeadingDegreeCriterion (starData (K := K)))
    (r : WebSymbols.FaceSeries K) (hclosed : SquarePullbacks.C r = 0) :
    ∃ m : FormalClosure.SquarePotentials K, SquarePullbacks.D m = r :=
  SquarePullbacks.formalClosureLiterallyExactAtStar_of_lifting hbase
    (degreeLifting_of_symbol hdegree) r hclosed

end

end IntegrableSystems.Variational.VBKP.ConjH.StarSymbol
