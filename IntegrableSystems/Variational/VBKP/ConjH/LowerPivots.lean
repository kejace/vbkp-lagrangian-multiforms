module

public import IntegrableSystems.Variational.VBKP.ConjH.AmbientBlocks
public import IntegrableSystems.Variational.VBKP.ConjH.WebSymbols

/-!
# Complementary pivots from the four lower faces

A missing-bit monomial uses star coordinates whose global masks all have one
common zero bit. These monomials span a coordinate subspace, of dimension 231
in degree three and 649 in degree four. The count is inclusion and exclusion
on the four sets of coordinates, rather than an enumeration of polynomial
coefficients.

Every generator has a homogeneous seven-variable input on one even face.
Its actual formal closure is exactly the generator, including its sign and
all orders of the substitution. In particular no unverified truncation of a
chart enters the construction. The whole missing-bit span therefore lies in
the range of actual closure on homogeneous lower-face inputs. Full monomial
coefficients vanish throughout this span.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.LowerPivots

open MvPolynomial Module

/-- The even face fixes its indicated global bit to zero. -/
def lowerFace (l : Fin 4) : Fin 8 := ⟨2 * l.val, by omega⟩

/-- Distinct missing directions give distinct even faces. -/
theorem lowerFace_injective : Function.Injective lowerFace := by decide

/-- The seven local variables of each lower face, as star coordinate indices. -/
def lowerSlot : Fin 4 → Fin 7 → Fin 11 :=
  ![![0, 2, 4, 6, 7, 9, 10], ![0, 1, 4, 5, 7, 8, 10],
    ![0, 1, 2, 3, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6]]

/-- Local and global mask conventions agree on every selected coordinate. -/
theorem lowerSlot_mask : ∀ (l : Fin 4) (i : Fin 7),
    MaskCharts.starMask (lowerSlot l i) = MaskCharts.faceMask (lowerFace l) i.castSucc := by
  decide

/-- Each lower face has seven distinct selected star coordinates. -/
theorem lowerSlot_injective (l : Fin 4) : Function.Injective (lowerSlot l) := by
  revert l
  decide

/-- Star coordinates whose global masks miss bit `l`. -/
def missingCoordinates (l : Fin 4) : Finset (Fin 11) :=
  Finset.univ.filter fun i ↦ (MaskCharts.starMask i).val.testBit l.val = false

/-- The selected lower-face slots are exactly the coordinates missing this bit. -/
theorem missingCoordinates_eq : ∀ l : Fin 4,
    missingCoordinates l = Finset.univ.image (lowerSlot l) := by
  decide

/-- Missing-bit degree-`d` monomials in multiset notation. -/
def missingMonomials (d : ℕ) : Finset (Sym (Fin 11) d) :=
  Finset.univ.biUnion fun l : Fin 4 ↦ (missingCoordinates l).sym d

/-- A missing-bit monomial has a single common missing direction. -/
theorem mem_missingMonomials_iff {d : ℕ} (s : Sym (Fin 11) d) :
    s ∈ missingMonomials d ↔ ∃ l : Fin 4, ∀ i ∈ s,
      (MaskCharts.starMask i).val.testBit l.val = false := by
  simp [missingMonomials, Finset.mem_sym_iff, missingCoordinates]

/-- The complement consists precisely of monomials whose masks cover all four bits. -/
theorem fullMonomial_iff {d : ℕ} (s : Sym (Fin 11) d) :
    s ∉ missingMonomials d ↔ ∀ l : Fin 4, ∃ i ∈ s,
      (MaskCharts.starMask i).val.testBit l.val = true := by
  rw [mem_missingMonomials_iff]
  simp only [not_exists, not_forall, exists_prop, Bool.not_eq_false]

/-- The monomials on a lower face are exactly the multisets of its seven slots. -/
theorem lowerMonomials_eq_sym (d : ℕ) (l : Fin 4) :
    Finset.univ.image (Sym.map (lowerSlot l)) = (missingCoordinates l).sym d := by
  let g : Fin 7 ↪ Fin 11 := ⟨lowerSlot l, lowerSlot_injective l⟩
  have h := Finset.sym_map g (Finset.univ : Finset (Fin 7)) (n := d)
  simpa only [Finset.map_eq_image, Finset.sym_univ, g,
    Function.Embedding.coeFn_mk, missingCoordinates_eq] using h.symm

/-- Every missing-bit multiset is the renaming of a local lower-face multiset. -/
theorem missingMonomial_lift {d : ℕ} (s : Sym (Fin 11) d)
    (hs : s ∈ missingMonomials d) :
    ∃ l : Fin 4, ∃ t : Sym (Fin 7) d, t.map (lowerSlot l) = s := by
  simpa only [missingMonomials, ← lowerMonomials_eq_sym, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, exists_true_left] using hs

/-- Nonempty collections of the four missing-coordinate sets. -/
def directionFamilies : Finset (Finset (Fin 4)) :=
  Finset.univ.powerset.filter Finset.Nonempty

/-- Coordinates missing every direction in a nonempty family. -/
def coordinateIntersection (t : directionFamilies) : Finset (Fin 11) :=
  t.val.inf' (Finset.mem_filter.mp t.property).2 missingCoordinates

/-- The finite range in which all intersection cardinalities lie. -/
def intersectionSize (t : directionFamilies) : Fin 12 :=
  ⟨(coordinateIntersection t).card, by
    have h := Finset.card_le_univ (coordinateIntersection t)
    simp only [Fintype.card_fin] at h
    omega⟩

/-- Inclusion-exclusion weights grouped by coordinate intersection size. -/
def intersectionWeight (k : Fin 12) : ℤ :=
  ∑ t : directionFamilies,
    if intersectionSize t = k then (-1 : ℤ) ^ (t.val.card + 1) else 0

/-- Four 7-element sets, six 4-element pair intersections, four 2-element
triple intersections and one singleton intersection. -/
theorem intersectionWeight_table : ∀ k : Fin 12,
    intersectionWeight k = ![0, -1, 4, 0, -6, 0, 0, 4, 0, 0, 0, 0] k := by
  decide +kernel

/-- Stars and bars for any set of star coordinates. -/
theorem card_coordinate_sym (s : Finset (Fin 11)) (d : ℕ) :
    (s.sym d).card = (s.card + d - 1).choose d := by
  let g : s ↪ Fin 11 := ⟨Subtype.val, Subtype.val_injective⟩
  have hg : (Finset.univ : Finset s).map g = s := by
    ext v
    simp [g]
  have h := congrArg Finset.card (Finset.sym_map g (Finset.univ : Finset s) (n := d))
  rw [hg, Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose] at h
  simpa only [Fintype.card_coe] using h

/-- Symmetric power commutes with nonempty coordinate intersection. -/
theorem sym_coordinateIntersection (d : ℕ) (t : directionFamilies) :
    (coordinateIntersection t).sym d =
      t.val.inf' (Finset.mem_filter.mp t.property).2
        (fun l ↦ (missingCoordinates l).sym d) := by
  ext m
  simp only [coordinateIntersection, Finset.mem_sym_iff, Finset.mem_inf']
  exact ⟨fun h l hl i hi ↦ h i hi l hl, fun h i hi l hl ↦ h l hl i hi⟩

/-- Regroup a family sum by its coordinate intersection size. -/
theorem sum_intersectionWeight (F : Fin 12 → ℤ) :
    ∑ k, intersectionWeight k * F k =
      ∑ t : directionFamilies, (-1 : ℤ) ^ (t.val.card + 1) * F (intersectionSize t) := by
  simp only [intersectionWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_mul, zero_mul]
  simp

/-- Inclusion and exclusion counts the actual set of missing-bit monomials. -/
theorem missingMonomials_card_weighted (d : ℕ) :
    ((missingMonomials d).card : ℤ) =
      ∑ k : Fin 12, intersectionWeight k * ((k.val + d - 1).choose d : ℤ) := by
  rw [sum_intersectionWeight]
  have h := Finset.inclusion_exclusion_card_biUnion (Finset.univ : Finset (Fin 4))
    (fun l ↦ (missingCoordinates l).sym d)
  change ((missingMonomials d).card : ℤ) =
    ∑ t : directionFamilies, (-1 : ℤ) ^ (t.val.card + 1) *
      ((coordinateIntersection t).card + d - 1).choose d
  change ((missingMonomials d).card : ℤ) = _ at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← sym_coordinateIntersection, card_coordinate_sym]

/-- The cubic complementary count. -/
theorem missingMonomials_card_three : (missingMonomials 3).card = 231 := by
  have h : ((missingMonomials 3).card : ℤ) = 231 :=
    (missingMonomials_card_weighted 3).trans (by decide +kernel)
  exact_mod_cast h

/-- The quartic complementary count. -/
theorem missingMonomials_card_four : (missingMonomials 4).card = 649 := by
  have h : ((missingMonomials 4).card : ℤ) = 649 :=
    (missingMonomials_card_weighted 4).trans (by decide +kernel)
  exact_mod_cast h

noncomputable section

variable {K : Type*} [Field K]

/-- The homogeneous missing-bit polynomial subspace in the actual star variables. -/
def missingSpan (d : ℕ) : Submodule K (MvPolynomial (Fin 11) K) :=
  Submodule.span K (Set.range fun s : {s // s ∈ missingMonomials d} ↦
    AmbientBlocks.symMonomial (K := K) s.val)

/-- Its dimension equals the number of its distinct monomial generators. -/
theorem finrank_missingSpan (d : ℕ) :
    finrank K (missingSpan (K := K) d) = (missingMonomials d).card := by
  classical
  unfold missingSpan
  simpa only [Function.comp_def, Fintype.card_coe] using finrank_span_eq_card
    ((AmbientBlocks.symMonomial_linearIndependent (K := K) 11 d).comp
      (fun s : {s // s ∈ missingMonomials d} ↦ s.val) Subtype.val_injective)

/-- The lower cubic coordinate subspace has dimension 231 over the original field. -/
theorem finrank_missingSpan_three : finrank K (missingSpan (K := K) 3) = 231 := by
  rw [finrank_missingSpan, missingMonomials_card_three]

/-- The lower quartic coordinate subspace has dimension 649 over the original field. -/
theorem finrank_missingSpan_four : finrank K (missingSpan (K := K) 4) = 649 := by
  rw [finrank_missingSpan, missingMonomials_card_four]

/-- The missing-bit span is contained in the homogeneous degree-`d` component. -/
theorem missingSpan_homogeneous (d : ℕ) {p : MvPolynomial (Fin 11) K}
    (hp : p ∈ missingSpan d) : p.IsHomogeneous d := by
  have h : missingSpan (K := K) d ≤ homogeneousSubmodule (Fin 11) K d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact AmbientBlocks.symMonomial_homogeneous s.val
  exact h hp

/-- Every full degree-`d` monomial coefficient vanishes on the missing-bit span. -/
theorem coeff_full_eq_zero {d : ℕ} (s : Sym (Fin 11) d)
    (hs : s ∉ missingMonomials d) {p : MvPolynomial (Fin 11) K}
    (hp : p ∈ missingSpan d) :
    p.coeff (AmbientBlocks.exponentEquiv 11 d s).val = 0 := by
  classical
  have hle : missingSpan (K := K) d ≤
      LinearMap.ker (lcoeff K (AmbientBlocks.exponentEquiv 11 d s).val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    change (AmbientBlocks.symMonomial (K := K) t.val).coeff _ = 0
    have hne : (AmbientBlocks.exponentEquiv 11 d t.val).val ≠
        (AmbientBlocks.exponentEquiv 11 d s).val := by
      intro h
      have hts := (AmbientBlocks.exponentEquiv 11 d).injective (Subtype.ext h)
      exact hs (hts ▸ t.property)
    simp [AmbientBlocks.symMonomial, coeff_monomial, hne]
  exact hle hp

/-- Lower chart coordinates are formal variables exactly, to every order. -/
theorem pi_lower (l : Fin 4) (i : Fin 7) :
    MaskCharts.pi (K := K) (lowerFace l) i = MvPowerSeries.X (lowerSlot l i) := by
  rw [MaskCharts.pi, ← lowerSlot_mask, MaskCharts.x_free]

/-- On lower faces, actual formal substitution of any polynomial is renaming. -/
theorem piPull_lower_polynomial (l : Fin 4) (p : MvPolynomial (Fin 7) K) :
    MaskCharts.piPull (lowerFace l) (p : MvPowerSeries (Fin 7) K) =
      (rename (lowerSlot l) p : MvPowerSeries (Fin 11) K) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MaskCharts.piPull_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, MaskCharts.piPull_X, pi_lower]

/-- Only lower faces carry inputs; each input is genuinely homogeneous. -/
abbrev LowerInputs (d : ℕ) := Fin 4 → AmbientBlocks.Homogeneous (K := K) 7 d

/-- Absorb the face sign into a homogeneous input, supported on one even face. -/
def singleFace (l : Fin 4) (p : MvPolynomial (Fin 7) K) : WebSymbols.FaceSeries K :=
  fun f ↦ if f = lowerFace l then
    MaskCharts.faceSign (K := K) (lowerFace l) • (p : MvPowerSeries (Fin 7) K) else 0

/-- The signed closure of a single lower-face polynomial is its exact renaming. -/
theorem closure_singleFace (l : Fin 4) (p : MvPolynomial (Fin 7) K) :
    WebSymbols.closure (singleFace l p) =
      (rename (lowerSlot l) p : MvPowerSeries (Fin 11) K) := by
  classical
  change (∑ f, MaskCharts.faceSign (K := K) f •
    MaskCharts.piPull f (singleFace l p f)) = _
  rw [Finset.sum_eq_single (lowerFace l)]
  · simp only [singleFace, ite_true, map_smul, smul_smul, MaskCharts.faceSign_sq,
      one_smul]
    exact piPull_lower_polynomial l p
  · intro f _ hf
    simp only [singleFace, ite_eq_right hf, map_zero, smul_zero]
  · simp

/-- There are no closure terms in any degree other than that of the input. -/
theorem jet_closure_singleFace_of_ne {d k : ℕ} (l : Fin 4)
    {p : MvPolynomial (Fin 7) K} (hp : p.IsHomogeneous d) (hkd : k ≠ d) :
    HomogeneousJets.jet k (WebSymbols.closure (singleFace l p)) = 0 := by
  rw [closure_singleFace]
  exact HomogeneousJets.jet_coe_of_ne hp.rename_isHomogeneous hkd

/-- Each missing-bit monomial is an exact actual closure, with no higher terms. -/
theorem missingMonomial_actual_lift {d : ℕ} (s : Sym (Fin 11) d)
    (hs : s ∈ missingMonomials d) :
    ∃ (l : Fin 4) (p : MvPolynomial (Fin 7) K), p.IsHomogeneous d ∧
      WebSymbols.closure (singleFace l p) =
        (AmbientBlocks.symMonomial (K := K) s : MvPowerSeries (Fin 11) K) := by
  obtain ⟨l, t, rfl⟩ := missingMonomial_lift s hs
  refine ⟨l, AmbientBlocks.symMonomial t, AmbientBlocks.symMonomial_homogeneous t, ?_⟩
  rw [closure_singleFace, AmbientBlocks.rename_symMonomial]

/-- Unsigned lower-face summation in the star polynomial ring. The signs have
already been absorbed into the corresponding actual face inputs. -/
def lowerSum (d : ℕ) : LowerInputs (K := K) d →ₗ[K] MvPolynomial (Fin 11) K where
  toFun p := ∑ l, rename (lowerSlot l) (p l).val
  map_add' p q := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, RingHom.id_apply,
      Finset.smul_sum]

/-- Every missing-bit polynomial is realized by a sum of homogeneous lower inputs. -/
theorem missingSpan_le_range_lowerSum (d : ℕ) :
    missingSpan (K := K) d ≤ LinearMap.range (lowerSum d) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  obtain ⟨l, t, ht⟩ := missingMonomial_lift s.val s.property
  let p : AmbientBlocks.Homogeneous (K := K) 7 d :=
    ⟨AmbientBlocks.symMonomial t, AmbientBlocks.symMonomial_homogeneous t⟩
  let q : LowerInputs (K := K) d := fun j ↦ if j = l then p else 0
  refine ⟨q, ?_⟩
  change (∑ j, rename (lowerSlot j) (q j).val) = AmbientBlocks.symMonomial s.val
  rw [Finset.sum_eq_single l]
  · have hq : q l = p := ite_eq_left rfl
    rw [hq]
    change rename (lowerSlot l) (AmbientBlocks.symMonomial (K := K) t) = _
    rw [AmbientBlocks.rename_symMonomial, ht]
  · intro j _ hj
    have hq : q j = 0 := ite_eq_right hj
    rw [hq, Submodule.coe_zero, map_zero]
  · simp

/-- Polynomial inclusion into formal series, as a linear map over the original field. -/
def polynomialSeries : MvPolynomial (Fin 11) K →ₗ[K] MvPowerSeries (Fin 11) K where
  toFun p := (p : MvPowerSeries (Fin 11) K)
  map_add' p q := coe_add p q
  map_smul' c p := coe_smul p c

/-- The single-face construction is linear in its polynomial input. -/
def singleFaceLinear (l : Fin 4) :
    MvPolynomial (Fin 7) K →ₗ[K] WebSymbols.FaceSeries K where
  toFun := singleFace l
  map_add' p q := by
    funext f
    by_cases h : f = lowerFace l <;> simp [singleFace, h, smul_add]
  map_smul' c p := by
    funext f
    by_cases h : f = lowerFace l <;>
      simp [singleFace, h, smul_smul, mul_comm]

/-- Embed four homogeneous inputs into actual face series, absorbing each sign.
Only even faces can be nonzero. -/
def lowerSeries (d : ℕ) : LowerInputs (K := K) d →ₗ[K] WebSymbols.FaceSeries K :=
  ∑ l : Fin 4, (singleFaceLinear l).comp
    ((Submodule.subtype (homogeneousSubmodule (Fin 7) K d)).comp (LinearMap.proj l))

/-- Explicit formula for this embedding, with genuine polynomial face inputs. -/
theorem lowerSeries_apply (d : ℕ) (p : LowerInputs (K := K) d) :
    lowerSeries d p = ∑ l : Fin 4, singleFace l (p l).val := by
  simp only [lowerSeries, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.subtype_apply]
  rfl

/-- On an even face the embedding is precisely the signed homogeneous input. -/
theorem lowerSeries_at_lowerFace (d : ℕ) (p : LowerInputs (K := K) d) (l : Fin 4) :
    lowerSeries d p (lowerFace l) =
      MaskCharts.faceSign (K := K) (lowerFace l) •
        ((p l).val : MvPowerSeries (Fin 7) K) := by
  rw [lowerSeries_apply]
  simp only [Finset.sum_apply, singleFace]
  rw [Finset.sum_eq_single l]
  · simp only [ite_true]
  · intro j _ hj
    exact ite_eq_right (fun h ↦ hj (lowerFace_injective h.symm))
  · simp

/-- Every odd face is zero in this embedding. -/
theorem lowerSeries_at_odd (d : ℕ) (p : LowerInputs (K := K) d)
    (f : Fin 8) (hf : f.val % 2 = 1) : lowerSeries d p f = 0 := by
  rw [lowerSeries_apply]
  simp only [Finset.sum_apply, singleFace]
  apply Finset.sum_eq_zero
  intro l _
  apply ite_eq_right
  intro h
  have hv := congrArg Fin.val h
  dsimp [lowerFace] at hv
  omega

/-- The entire formal closure agrees with the polynomial sum, to every order. -/
theorem closure_lowerSeries (d : ℕ) (p : LowerInputs (K := K) d) :
    WebSymbols.closure (lowerSeries d p) = polynomialSeries (lowerSum d p) := by
  rw [lowerSeries_apply, map_sum]
  simp_rw [closure_singleFace]
  exact (map_sum (coeToMvPowerSeries.ringHom :
    MvPolynomial (Fin 11) K →+* MvPowerSeries (Fin 11) K) _ _).symm

/-- Every element of the missing-bit span is the actual closure of homogeneous
lower-face inputs. This is a range inclusion of semantic formal-series maps. -/
theorem missingSpan_le_range_actualClosure (d : ℕ) :
    (missingSpan (K := K) d).map polynomialSeries ≤
      LinearMap.range (WebSymbols.closure.comp (lowerSeries d)) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq⟩ := missingSpan_le_range_lowerSum d hp
  refine ⟨q, ?_⟩
  change WebSymbols.closure (lowerSeries d q) = polynomialSeries p
  rw [closure_lowerSeries, hq]

/-- An existential version for direct use with a polynomial residual. -/
theorem missingSpan_actual_lift {d : ℕ} {p : MvPolynomial (Fin 11) K}
    (hp : p ∈ missingSpan d) :
    ∃ q : LowerInputs (K := K) d,
      WebSymbols.closure (lowerSeries d q) = (p : MvPowerSeries (Fin 11) K) := by
  obtain ⟨q, hq⟩ := missingSpan_le_range_lowerSum d hp
  refine ⟨q, ?_⟩
  rw [closure_lowerSeries, hq]
  rfl

end

end IntegrableSystems.Variational.VBKP.ConjH.LowerPivots
