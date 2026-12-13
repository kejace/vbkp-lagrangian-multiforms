module

public import IntegrableSystems.Variational.VBKP.ConjH.ProjectedClosure

/-!+# Products of approximate face coordinates in semantic projected closure

The local factors may be any homogeneous linear forms in the seven increasing
mask coordinates. Their polynomial approximations live in the eleven star
coordinates and agree with the actual centered pullbacks modulo order four.
Repeated slots are allowed: all products are list products.

Multiplication raises the error order from four to `length + 3`. Thus cubic
and quartic products retain all five output rows of semantic projected
closure. No concrete chart-factor metadata or finite matrix is imported.
The chosen face block includes its boundary sign, so its signed closure is
the unsigned product of the pulled-back factors.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JProductJet

noncomputable section

variable {K : Type*} [Field K]

/-- Additive order bounds for sums, with a natural-number cutoff. -/
theorem order_add {σ : Type*} {a b : MvPowerSeries σ K} {n : ℕ}
    (ha : (n : ℕ∞) ≤ a.order) (hb : (n : ℕ∞) ≤ b.order) :
    (n : ℕ∞) ≤ (a + b).order :=
  (le_min ha hb).trans MvPowerSeries.min_order_le_add

/-- Multiplicative order bounds with ordinary integer degrees. -/
theorem order_mul {σ : Type*} {a b : MvPowerSeries σ K} {m n : ℕ}
    (ha : (m : ℕ∞) ≤ a.order) (hb : (n : ℕ∞) ≤ b.order) :
    ((m + n : ℕ) : ℕ∞) ≤ (a * b).order := by
  calc
    ((m + n : ℕ) : ℕ∞) = (m : ℕ∞) + (n : ℕ∞) := by norm_cast
    _ ≤ a.order + b.order := add_le_add ha hb
    _ ≤ (a * b).order := MvPowerSeries.le_order_mul

/-- Products of centered factors have order at least their list length. -/
theorem list_product_order {σ ι : Type*} (a : ι → MvPowerSeries σ K)
    (ha : ∀ i, (1 : ℕ∞) ≤ (a i).order) (slots : List ι) :
    (slots.length : ℕ∞) ≤ (slots.map a).prod.order := by
  induction slots with
  | nil => simp
  | cons i slots ih =>
    simpa only [List.length_cons, List.map_cons, List.prod_cons, Nat.add_comm]
      using order_mul (ha i) ih

/-- If the actual factor and its order-four error are centered, so is the
approximation. This derives its order instead of assuming it. -/
theorem approximate_factor_order {σ : Type*} {a b : MvPowerSeries σ K}
    (ha : (1 : ℕ∞) ≤ a.order) (herr : (4 : ℕ∞) ≤ (b - a).order) :
    (1 : ℕ∞) ≤ b.order := by
  have he : (1 : ℕ∞) ≤ (b - a).order := (by norm_num : (1 : ℕ∞) ≤ 4).trans herr
  simpa only [sub_add_cancel, Nat.cast_one] using order_add he ha

/-- A list of centered factors with order-four errors has product error of
order at least `length + 3`, including the empty product. -/
theorem list_product_error {σ ι : Type*} (a b : ι → MvPowerSeries σ K)
    (ha : ∀ i, (1 : ℕ∞) ≤ (a i).order)
    (herr : ∀ i, (4 : ℕ∞) ≤ (b i - a i).order) (slots : List ι) :
    ((slots.length + 3 : ℕ) : ℕ∞) ≤
      ((slots.map b).prod - (slots.map a).prod).order := by
  have hb := fun i ↦ approximate_factor_order (ha i) (herr i)
  induction slots with
  | nil => simp
  | cons i slots ih =>
    have h₁ := order_mul (herr i) (list_product_order b hb slots)
    have h₂ := order_mul (ha i) ih
    have hid : b i * (slots.map b).prod - a i * (slots.map a).prod =
        (b i - a i) * (slots.map b).prod +
          a i * ((slots.map b).prod - (slots.map a).prod) := by ring
    have h₂' : ((4 + slots.length : ℕ) : ℕ∞) ≤
        (a i * ((slots.map b).prod - (slots.map a).prod)).order := by
      simpa only [show 1 + (slots.length + 3) = 4 + slots.length by omega] using h₂
    have hsum := order_add h₁ h₂'
    rw [← hid] at hsum
    simpa only [List.length_cons, List.map_cons, List.prod_cons,
      show slots.length + 1 + 3 = 4 + slots.length by omega] using hsum

/-- An order bound on a difference identifies every smaller ordinary jet. -/
theorem jet_eq_of_order_sub {σ : Type*} [Finite σ]
    {a b : MvPowerSeries σ K} {n k : ℕ}
    (h : (n : ℕ∞) ≤ (a - b).order) (hk : k < n) :
    HomogeneousJets.jet k a = HomogeneousJets.jet k b := by
  have hz : HomogeneousJets.jet k (a - b) = 0 :=
    HomogeneousJets.jet_eq_zero_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast hk) h)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- Local polynomial product, allowing repeated coordinates and shears. -/
def localProduct (L : Fin 7 → MvPolynomial (Fin 7) K) (slots : List (Fin 7)) :
    MvPolynomial (Fin 7) K := (slots.map L).prod

/-- A product of homogeneous linear forms has its list length as degree. -/
theorem localProduct_homogeneous (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (slots : List (Fin 7)) :
    (localProduct L slots).IsHomogeneous slots.length := by
  induction slots with
  | nil => exact MvPolynomial.isHomogeneous_one _ _
  | cons i slots ih =>
    simpa only [localProduct, List.map_cons, List.prod_cons, List.length_cons,
      Nat.add_comm] using (hL i).mul ih

/-- Actual pullbacks of the arbitrary sheared local linear forms. -/
def actualFactor (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K) (i : Fin 7) :
    MvPowerSeries (Fin 11) K := MaskCharts.piPull f (L i)

/-- Centered pullback of a local linear form has order at least one. -/
theorem actualFactor_order (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (i : Fin 7) :
    (1 : ℕ∞) ≤ (actualFactor f L i).order := by
  simpa only [actualFactor, MaskCharts.piPull, MvPowerSeries.substAlgHom_apply,
    Nat.cast_one] using
    (HomogeneousJets.order_coe (hL i)).trans
    (HomogeneousJets.order_subst (MaskCharts.pi f) (MaskCharts.pi_constant f)
      (L i : MvPowerSeries (Fin 7) K))

/-- Actual pullback of a local product is the product of actual factors. -/
theorem pull_localProduct (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (slots : List (Fin 7)) :
    MaskCharts.piPull f (localProduct L slots) = (slots.map (actualFactor f L)).prod := by
  induction slots with
  | nil => simp [localProduct]
  | cons i slots ih =>
    simpa only [localProduct, List.map_cons, List.prod_cons, MvPolynomial.coe_mul,
      map_mul, actualFactor] using congrArg (actualFactor f L i * ·) ih

/-- The approximation hypothesis is solely order-four agreement of factors. -/
def Approximates (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (P : Fin 7 → MvPolynomial (Fin 11) K) : Prop :=
  ∀ i, (4 : ℕ∞) ≤ ((P i : MvPowerSeries (Fin 11) K) - actualFactor f L i).order

/-- The polynomial approximation in the ordinary eleven star variables. -/
def starProduct (P : Fin 7 → MvPolynomial (Fin 11) K) (slots : List (Fin 7)) :
    MvPolynomial (Fin 11) K := (slots.map P).prod

/-- Polynomial inclusion preserves the list product. -/
theorem coe_starProduct (P : Fin 7 → MvPolynomial (Fin 11) K)
    (slots : List (Fin 7)) :
    (starProduct P slots : MvPowerSeries (Fin 11) K) =
      (slots.map fun i ↦ (P i : MvPowerSeries (Fin 11) K)).prod := by
  induction slots with
  | nil => simp [starProduct]
  | cons i slots ih => simpa only [starProduct, List.map_cons, List.prod_cons,
      MvPolynomial.coe_mul] using congrArg ((P i : MvPowerSeries (Fin 11) K) * ·) ih

/-- The approximate polynomial product itself has the required leading order. -/
theorem starProduct_order (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) :
    (slots.length : ℕ∞) ≤ (starProduct P slots : MvPowerSeries (Fin 11) K).order := by
  rw [coe_starProduct]
  exact list_product_order _
    (fun i ↦ approximate_factor_order (actualFactor_order f L hL i) (hP i)) slots

/-- Order-four factor agreement yields order `d + 3` product agreement. -/
theorem starProduct_error (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) :
    ((slots.length + 3 : ℕ) : ℕ∞) ≤
      ((starProduct P slots : MvPowerSeries (Fin 11) K) -
        MaskCharts.piPull f (localProduct L slots)).order := by
  rw [coe_starProduct, pull_localProduct]
  exact list_product_error _ _ (actualFactor_order f L hL) hP slots

/-- All product jets below the error cutoff are polynomial components. -/
theorem product_jet (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) {k : ℕ}
    (hk : k < slots.length + 3) :
    HomogeneousJets.jet k (MaskCharts.piPull f (localProduct L slots)) =
      MvPolynomial.homogeneousComponent k (starProduct P slots) := by
  rw [← HomogeneousJets.jet_coe_eq_component]
  exact (jet_eq_of_order_sub (starProduct_error f L hL P hP slots) hk).symm

/-- A genuine homogeneous face block with its orientation sign normalized.
The supplied proof records only homogeneity of the local linear factors. -/
def productBlock (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (slots : List (Fin 7)) :
    BaseDimension.FaceBlock (K := K) slots.length :=
  Pi.single f (MaskCharts.faceSign (K := K) f •
    (⟨localProduct L slots, localProduct_homogeneous L hL slots⟩ :
      AmbientBlocks.Homogeneous (K := K) 7 slots.length))

/-- At the selected face the block is the signed local product. -/
theorem productBlock_at (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (slots : List (Fin 7)) :
    (productBlock f L hL slots f).val =
      MaskCharts.faceSign (K := K) f • localProduct L slots := by
  simp [productBlock]

/-- Every other face is zero, so the constructed block has actual face support. -/
theorem productBlock_away (f g : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (slots : List (Fin 7)) (hgf : g ≠ f) :
    productBlock f L hL slots g = 0 := by
  simp [productBlock, hgf]

/-- Inclusion of the block has precisely the same support and sign. -/
theorem blockSeries_productBlock (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (slots : List (Fin 7)) :
    ProjectedClosure.blockSeries slots.length (productBlock f L hL slots) =
      Pi.single f (MaskCharts.faceSign (K := K) f •
        (localProduct L slots : MvPowerSeries (Fin 7) K)) := by
  ext g e
  by_cases hgf : g = f
  · subst g
    simp [ProjectedClosure.blockSeries_apply, productBlock, MvPolynomial.coe_smul]
  · simp [ProjectedClosure.blockSeries_apply, productBlock, hgf]

/-- The two orientation signs cancel in the actual formal closure. -/
theorem closure_productBlock (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (slots : List (Fin 7)) :
    WebSymbols.closure
        (ProjectedClosure.blockSeries slots.length (productBlock f L hL slots)) =
      MaskCharts.piPull f (localProduct L slots) := by
  rw [WebSymbols.closure_apply, blockSeries_productBlock]
  rw [Finset.sum_eq_single f]
  · simp [map_smul, smul_smul, MaskCharts.faceSign_sq]
  · intro g _ hgf
    simp [hgf]
  · simp

/-- Every relevant closure jet of the constructed block is computed by the
approximate polynomial product. This holds in arbitrary input degree. -/
theorem closure_product_jet (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) {k : ℕ}
    (hk : k < slots.length + 3) :
    HomogeneousJets.jet k (WebSymbols.closure
        (ProjectedClosure.blockSeries slots.length (productBlock f L hL slots))) =
      MvPolynomial.homogeneousComponent k (starProduct P slots) := by
  rw [closure_productBlock]
  exact product_jet f L hL P hP slots hk

/-- The semantic output for any cubic or quartic product. Tests are arbitrary
linear maps; annihilation of the fifth symbol is not needed for this linkage. -/
theorem projectedClosure_product
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7))
    (hmin : 3 ≤ slots.length) (hmax : slots.length ≤ 4) :
    ProjectedClosure.projectedClosure tests
        (ProjectedClosure.singleDegree slots.length (productBlock f L hL slots)) =
      (0, 0, MvPolynomial.homogeneousComponent 3 (starProduct P slots),
        MvPolynomial.homogeneousComponent 4 (starProduct P slots),
        tests (MvPolynomial.homogeneousComponent 5 (starProduct P slots))) := by
  rw [ProjectedClosure.projectedClosure_singleDegree tests (by omega) hmax,
    ProjectedClosure.readClosure_apply,
    ProjectedClosure.jet_closure_blockSeries_below _ (by omega : 1 < slots.length),
    ProjectedClosure.jet_closure_blockSeries_below _ (by omega : 2 < slots.length),
    closure_product_jet f L hL P hP slots (by omega : 3 < slots.length + 3),
    closure_product_jet f L hL P hP slots (by omega : 4 < slots.length + 3),
    closure_product_jet f L hL P hP slots (by omega : 5 < slots.length + 3)]

/-- The length-three specialization, retaining the cubic chart contributions
to the tested fifth row through the polynomial product. -/
theorem projectedClosure_cubic_product
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) (hlen : slots.length = 3) :
    ProjectedClosure.projectedClosure tests
        (ProjectedClosure.singleDegree slots.length (productBlock f L hL slots)) =
      (0, 0, MvPolynomial.homogeneousComponent 3 (starProduct P slots),
        MvPolynomial.homogeneousComponent 4 (starProduct P slots),
        tests (MvPolynomial.homogeneousComponent 5 (starProduct P slots))) :=
  projectedClosure_product tests f L hL P hP slots (by omega) (by omega)

/-- The length-four specialization of the full semantic product formula. -/
theorem projectedClosure_quartic_product
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) (hlen : slots.length = 4) :
    ProjectedClosure.projectedClosure tests
        (ProjectedClosure.singleDegree slots.length (productBlock f L hL slots)) =
      (0, 0, MvPolynomial.homogeneousComponent 3 (starProduct P slots),
        MvPolynomial.homogeneousComponent 4 (starProduct P slots),
        tests (MvPolynomial.homogeneousComponent 5 (starProduct P slots))) :=
  projectedClosure_product tests f L hL P hP slots (by omega) (by omega)

/-- Explicit-degree construction: for `d = 3` or `d = 4`, the witness is an
actual homogeneous block, supported on the chosen face with normalized sign.
Its semantic projected output is computed from the approximate product. -/
theorem exists_productBlock
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) {d : ℕ}
    (hlen : slots.length = d) (hd : d = 3 ∨ d = 4) :
    ∃ h : BaseDimension.FaceBlock (K := K) d,
      (∀ g, g ≠ f → h g = 0) ∧
      (h f).val = MaskCharts.faceSign (K := K) f • localProduct L slots ∧
      ProjectedClosure.projectedClosure tests (ProjectedClosure.singleDegree d h) =
        (0, 0, MvPolynomial.homogeneousComponent 3 (starProduct P slots),
          MvPolynomial.homogeneousComponent 4 (starProduct P slots),
          tests (MvPolynomial.homogeneousComponent 5 (starProduct P slots))) := by
  subst d
  refine ⟨productBlock f L hL slots, ?_, productBlock_at f L hL slots, ?_⟩
  · exact fun g hg ↦ productBlock_away f g L hL slots hg
  · exact projectedClosure_product tests f L hL P hP slots (by omega) (by omega)

/-- The geometric quartic symbol is exactly the polynomial degree-four block. -/
theorem quartic_s (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) (hlen : slots.length = 4) :
    WebSymbols.s (fun g ↦ (productBlock f L hL slots g).val) =
      MvPolynomial.homogeneousComponent 4 (starProduct P slots) := by
  rw [← ProjectedClosure.jet_closure_blockSeries slots.length,
    closure_productBlock, hlen]
  exact product_jet f L hL P hP slots (by omega)

/-- The geometric quartic first correction is the polynomial degree-five block.
The ordinary derivative normalization is inherited from `WebSymbols.c`. -/
theorem quartic_c (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) (hlen : slots.length = 4) :
    WebSymbols.c (fun g ↦ (productBlock f L hL slots g).val) =
      MvPolynomial.homogeneousComponent 5 (starProduct P slots) := by
  rw [← ProjectedClosure.jet_closure_blockSeries_next slots.length,
    closure_productBlock, hlen]
  exact product_jet f L hL P hP slots (by omega)

/-- Applying any chosen fifth-row tests gives the geometric tested correction. -/
theorem quartic_tests_c
    (tests : ProjectedClosure.StarPolynomial K →ₗ[K] (Fin 37 → K))
    (f : Fin 8) (L : Fin 7 → MvPolynomial (Fin 7) K)
    (hL : ∀ i, (L i).IsHomogeneous 1) (P : Fin 7 → MvPolynomial (Fin 11) K)
    (hP : Approximates f L P) (slots : List (Fin 7)) (hlen : slots.length = 4) :
    tests (WebSymbols.c (fun g ↦ (productBlock f L hL slots g).val)) =
      tests (MvPolynomial.homogeneousComponent 5 (starProduct P slots)) :=
  congrArg tests (quartic_c f L hL P hP slots hlen)

end

end IntegrableSystems.Variational.VBKP.ConjH.JProductJet
