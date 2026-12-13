module

public import IntegrableSystems.Variational.VBKP.ConjH.OppositeOrder
public import IntegrableSystems.Variational.VBKP.ConjH.RestrictionTerms
public import IntegrableSystems.Variational.VBKP.ConjH.NormalDivisibility
public import IntegrableSystems.Variational.VBKP.ConjH.AmbientBlocks

/-!
# Normal columns in the opposite-face cubic minor

The first 288 columns are ordinary face normals multiplied by all local
quadratic monomials. Their coefficients are integers, before any reduction.
The executable representation retains eight terms per column, including
repetitions, and uses the carry-free base-four keys of `RestrictionOrder`.

The span theorem applies to arbitrary homogeneous quadratic multipliers over
a field. In particular it applies to the signed sum supplied by cubic normal
division. Face signs are absorbed into the scalar coefficients of the span;
the columns themselves have no face sign. This is the normal block only.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.OppositeNormalEntries

open MvPolynomial RestrictionOrder

/-- Eight uncombined integer terms, in increasing local-mask order. -/
def normalTermsZ (j : Fin 288) : List (List (Fin 16) × ℤ) :=
  List.ofFn fun v : Fin 8 ↦
    (MaskCharts.faceMask (OppositeOrder.normalOrder j).1 v :: OppositeOrder.normalSlots j,
      ChartEntries.slope (OppositeOrder.normalOrder j).1 v)

/-- Executable keys and canonical residues, with repeated exponents retained. -/
def normalTerms (j : Fin 288) : List (ℕ × ℕ) :=
  (normalTermsZ j).map fun t ↦ (listKey t.1, RestrictionTerms.residue t.2)

/-- There is one term for each of the eight normal coefficients. -/
@[simp] theorem normalTermsZ_length (j : Fin 288) : (normalTermsZ j).length = 8 := by
  simp [normalTermsZ]

/-- Encoding never drops or combines a term. -/
@[simp] theorem normalTerms_length (j : Fin 288) : (normalTerms j).length = 8 := by
  simp [normalTerms]

/-- The ambient multiplier contains two variable occurrences. -/
@[simp] theorem normalSlots_length (j : Fin 288) : (OppositeOrder.normalSlots j).length = 2 := by
  simp [OppositeOrder.normalSlots]

/-- Every uncombined term is a cubic, even when its variables repeat. -/
theorem normalTermsZ_degree (j : Fin 288) (t : List (Fin 16) × ℤ)
    (ht : t ∈ normalTermsZ j) : t.1.length = 3 := by
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ht
  simp

/-- All executable coefficients are canonical residues modulo 31. -/
theorem normalTerms_weight_lt (j : Fin 288) (t : ℕ × ℕ)
    (ht : t ∈ normalTerms j) : t.2 < 31 := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
  exact RestrictionTerms.residue_lt _

/-- Every executable key fits in sixteen base-four digits. -/
theorem normalTerms_key_lt (j : Fin 288) (t : ℕ × ℕ)
    (ht : t ∈ normalTerms j) : t.1 < 2 ^ 32 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact listKey_lt _ (by rw [normalTermsZ_degree j s hs])

noncomputable section

/-- The ordinary integer normal in eight local centered variables. -/
def normalZ (f : Fin 8) : MvPolynomial (Fin 8) ℤ :=
  ∑ v, C (ChartEntries.slope f v) * X v

/-- The actual normal times the quadratic selected by the committed order,
renamed into the sixteen ambient decimal-mask coordinates. -/
def normalColumnZ (j : Fin 288) : MvPolynomial (Fin 16) ℤ :=
  rename (MaskCharts.faceMask (OppositeOrder.normalOrder j).1)
    (normalZ (OppositeOrder.normalOrder j).1 *
      monomial (OppositeOrder.normalExponent j) 1)

/-- Expansion into exactly the eight uncombined ordinary monomials. -/
theorem normalColumnZ_polynomial (j : Fin 288) :
    normalColumnZ j = RestrictionTerms.polynomial (normalTermsZ j) := by
  simp only [normalColumnZ, normalZ, Finset.sum_mul, map_sum,
    RestrictionTerms.polynomial, normalTermsZ, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [Function.comp_def]
  rw [C_mul_X_eq_monomial, monomial_mul_monomial, mul_one, rename_monomial,
    Finsupp.mapDomain_add, OppositeOrder.normalOrder_ambient_exponent,
    listExponent_cons, Finsupp.mapDomain_single]

/-- Carry-free lookup for an uncombined normal term is ordinary exponent lookup. -/
theorem normal_key_eq_iff (i : Fin 304) (t : List (Fin 16) × ℤ)
    (ht : t.1.length ≤ 3) :
    listKey t.1 = OppositeOrder.rowKey i ↔ OppositeOrder.rows i = listExponent t.1 := by
  rw [eq_comm, ← exponentKey_listExponent]
  exact OppositeOrder.rowKey_lookup_iff i _ (by simpa using ht)

/-- Coefficients of a cubic term list agree with duplicate-inclusive key sums. -/
theorem cubicTerms_weightSum (i : Fin 304) (ts : List (List (Fin 16) × ℤ))
    (ht : ∀ t ∈ ts, t.1.length ≤ 3) :
    ((RestrictionTerms.polynomial ts).coeff (OppositeOrder.rows i) : ZMod 31) =
      RestrictionTerms.weightSum
        (ts.map fun t ↦ (listKey t.1, RestrictionTerms.residue t.2))
        (OppositeOrder.rowKey i) := by
  rw [RestrictionTerms.polynomial_coeff]
  induction ts with
  | nil => simp [RestrictionTerms.weightSum]
  | cons t ts ih =>
    have he := normal_key_eq_iff i t (ht t (by simp))
    have hi := ih (fun s hs ↦ ht s (by simp [hs]))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, RestrictionTerms.weightSum,
      List.map_map, RestrictionTerms.residue_cast] at hi ⊢
    rw [← hi]
    by_cases h : OppositeOrder.rows i = listExponent t.1
    · simp [h, he.mpr h]
    · simp [h, show listKey t.1 ≠ OppositeOrder.rowKey i from fun hk ↦ h (he.mp hk)]

/-- Semantic linkage of every entry in the normal block of the saved O minor. -/
theorem normalColumnZ_coeff_eq_weightSum (i : Fin 304) (j : Fin 288) :
    ((normalColumnZ j).coeff (OppositeOrder.rows i) : ZMod 31) =
      RestrictionTerms.weightSum (normalTerms j) (OppositeOrder.rowKey i) := by
  rw [normalColumnZ_polynomial]
  exact cubicTerms_weightSum i _ (fun t ht ↦ (normalTermsZ_degree j t ht).le)

variable {K : Type*} [Field K]

/-- Cast a normal column without changing its ambient coordinates. -/
def normalColumn (j : Fin 288) : MvPolynomial (Fin 16) K :=
  MvPolynomial.map (Int.castRingHom K) (normalColumnZ j)

/-- The coefficient cast of the integer normal is the actual witness normal. -/
theorem map_normalZ (f : Fin 8) :
    MvPolynomial.map (Int.castRingHom K) (normalZ f) =
      FacePrimitiveSupport.normal (WitnessTangent.slope f) := by
  simp [normalZ, FacePrimitiveSupport.normal, WitnessTangent.slope]

/-- Casting the ordered integer column produces the ordinary normal multiple. -/
theorem normalColumn_eq (j : Fin 288) :
    normalColumn (K := K) j =
      rename (MaskCharts.faceMask (OppositeOrder.normalOrder j).1)
        (FacePrimitiveSupport.normal (WitnessTangent.slope (OppositeOrder.normalOrder j).1) *
          AmbientBlocks.symMonomial (OppositeOrder.normalOrder j).2) := by
  unfold normalColumn normalColumnZ
  rw [map_rename, map_mul, map_normalZ, map_monomial, map_one]
  rfl

/-- Coercing the homogeneous basis gives the ordinary unordered monomials. -/
theorem homogeneousBasis_val (s : Sym (Fin 8) 2) :
    ((AmbientBlocks.homogeneousBasis (K := K) 8 2) s).val =
      AmbientBlocks.symMonomial s := by
  simp only [AmbientBlocks.homogeneousBasis, Module.Basis.reindex_apply,
    Equiv.symm_symm, Module.Basis.map_apply, AmbientBlocks.symMonomial]
  change ((AddMonoidAlgebra.supportedEquivFinsupp _).symm
    (Finsupp.single _ (1 : K))).val = _
  simp [AddMonoidAlgebra.supportedEquivFinsupp, single_eq_monomial]

/-- The subspace generated by the 288 cast integer columns. -/
def normalSpan : Submodule K (MvPolynomial (Fin 16) K) :=
  Submodule.span K (Set.range (normalColumn (K := K)))

/-- Every face and every ordinary quadratic basis monomial occurs as a column. -/
theorem normal_monomial_mem_span (f : Fin 8) (s : Sym (Fin 8) 2) :
    rename (MaskCharts.faceMask f)
      (FacePrimitiveSupport.normal (WitnessTangent.slope f) * AmbientBlocks.symMonomial s) ∈
      normalSpan (K := K) := by
  have h := normalColumn_eq (K := K) (OppositeOrder.normalOrder.symm (f, s))
  rw [OppositeOrder.normalOrder.apply_symm_apply] at h
  rw [← h]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- Multiplication by the actual normal followed by ambient renaming is linear. -/
def normalMultiple (f : Fin 8) :
    AmbientBlocks.Homogeneous (K := K) 8 2 →ₗ[K] MvPolynomial (Fin 16) K where
  toFun p := rename (MaskCharts.faceMask f)
    (FacePrimitiveSupport.normal (WitnessTangent.slope f) * p.val)
  map_add' p q := by simp [mul_add]
  map_smul' a p := by simp

/-- Homogeneous basis expansion puts every quadratic normal multiple in the span. -/
theorem normal_quadratic_mem_span (f : Fin 8) (q : MvPolynomial (Fin 8) K)
    (hq : q.IsHomogeneous 2) :
    rename (MaskCharts.faceMask f)
      (FacePrimitiveSupport.normal (WitnessTangent.slope f) * q) ∈ normalSpan (K := K) := by
  classical
  let p : AmbientBlocks.Homogeneous (K := K) 8 2 := ⟨q, hq⟩
  let b := AmbientBlocks.homogeneousBasis (K := K) 8 2
  have he := congrArg (normalMultiple (K := K) f) (b.sum_repr p)
  rw [map_sum] at he
  rw [← show normalMultiple (K := K) f p =
    rename (MaskCharts.faceMask f)
      (FacePrimitiveSupport.normal (WitnessTangent.slope f) * q) from rfl, ← he]
  apply Submodule.sum_mem
  intro s _
  rw [map_smul]
  apply Submodule.smul_mem
  change rename (MaskCharts.faceMask f)
    (FacePrimitiveSupport.normal (WitnessTangent.slope f) * (b s).val) ∈ _
  rw [homogeneousBasis_val]
  exact normal_monomial_mem_span f s

/-- The signed sum on the right of cubic normal division belongs to the
span of the cast normal columns, for every homogeneous quadratic tuple. -/
theorem signedSum_normal_multiples_mem_span
    (q : Fin 8 → MvPolynomial (Fin 8) K) (hq : ∀ f, (q f).IsHomogeneous 2) :
    AmbientCancellation.signedSum
      (fun f ↦ FacePrimitiveSupport.normal (WitnessTangent.slope f) * q f) ∈
        normalSpan (K := K) := by
  apply Submodule.sum_mem
  intro f _
  exact Submodule.smul_mem _ _ (normal_quadratic_mem_span f (q f) (hq f))

variable [CharZero K]

/-- Cubic lifts restricting to an actual boundary have their signed ambient
sum in the normal-column span. Boundary membership is the only input here. -/
theorem cubic_signedSum_mem_span
    (P : BoundaryProlongation.FaceTuple K) (hP : ∀ f, (P f).IsHomogeneous 3)
    (hB : (fun f ↦ BoundaryProlongation.restriction WitnessTangent.dx P f) ∈
      WitnessBoundary.B 3) :
    AmbientCancellation.signedSum P ∈ normalSpan (K := K) := by
  obtain ⟨q, hq, he⟩ := NormalDivisibility.cubic_signedSum_eq_normal_multiples P hP hB
  rw [he]
  exact signedSum_normal_multiples_mem_span q hq

end

end IntegrableSystems.Variational.VBKP.ConjH.OppositeNormalEntries
