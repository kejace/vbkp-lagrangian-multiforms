module

public import IntegrableSystems.Variational.VBKP.ConjH.MaskCharts
public import IntegrableSystems.Variational.VBKP.ConjH.FormalClosure

/-!
# Actual signed square pullbacks at the rational BKP star

The square index is `4*p + 2*s + t`, where the fixed global axes for `p`
are `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` in that order, and their
fixed bits are `s,t`. The four vertices of each square are in increasing
mask order. Faces are `2*l+s`, with signs `-++- -++-`. Inside a face,
slot `2*j+t` fixes local bit `j` to `t`, with coefficient `(-1)^j(2*t-1)`.
All substitutions use the actual centered nonlinear charts of `MaskCharts`.

The differential and closure below are concrete linear maps. Their complex
identity, filtration preservation and constant normalization are proved here.
The final formal exactness theorem assumes precisely the base and degree
lifting obligations of `FormalClosure`; neither obligation is proved here.
The conclusion is at the specified rational star, and concerns formal series.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.SquarePullbacks

noncomputable section

open MvPowerSeries
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- First incident face: the smaller fixed global axis. -/
def firstFace : Fin 24 → Fin 8 := ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5]

/-- Second incident face: the larger fixed global axis. -/
def secondFace : Fin 24 → Fin 8 := ![2, 3, 2, 3, 4, 5, 4, 5, 6, 7, 6, 7, 4, 5, 4, 5, 6, 7, 6, 7, 6, 7, 6, 7]

/-- Local square slot in the first incident face. -/
def firstSlot : Fin 24 → Fin 6 := ![0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 4, 5]

/-- Local square slot in the second incident face. -/
def secondSlot : Fin 24 → Fin 6 := ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 4, 4, 5, 5]

/-- Increasing local masks after fixing one local bit. -/
def slotMask : Fin 6 → Fin 4 → Fin 8 :=
  ![![0, 2, 4, 6], ![1, 3, 5, 7], ![0, 1, 4, 5],
    ![2, 3, 6, 7], ![0, 1, 2, 3], ![4, 5, 6, 7]]

/-- The actual oriented cubical incidence coefficients. -/
def slotSign (k : Fin 6) : K := ![-1, 1, 1, -1, -1, 1] k

/-- Opposite incidences use exactly the same ordered four global vertices. -/
theorem square_masks_agree : ∀ (q : Fin 24) (i : Fin 4),
    MaskCharts.faceMask (firstFace q) (slotMask (firstSlot q) i) =
      MaskCharts.faceMask (secondFace q) (slotMask (secondSlot q) i) := by decide

/-- A square has two distinct incident faces. -/
theorem incident_faces_ne : ∀ q : Fin 24, firstFace q ≠ secondFace q := by decide

/-- Every face-local square slot occurs in exactly one geometrical square.
Thus the column definition of `D` contains precisely all six squares per face. -/
theorem local_incidence_complete : ∀ (f : Fin 8) (k : Fin 6),
    ∃! q : Fin 24, (firstFace q = f ∧ firstSlot q = k) ∨
      (secondFace q = f ∧ secondSlot q = k) := by
  intro f k
  unfold ExistsUnique
  revert f k
  decide

/-- Local vertex selection fixes precisely the indicated bit and side. -/
theorem slotMask_range : ∀ (k : Fin 6) (v : Fin 8),
    (∃ i, slotMask k i = v) ↔
      v.val.testBit (k.val / 2) = decide (k.val % 2 = 1) := by decide

/-- Square vertices never repeat within their increasing local order. -/
theorem slotMask_injective (k : Fin 6) : Function.Injective (slotMask k) := by
  fin_cases k <;> decide

omit [CharZero K] in
/-- The table of slot signs is the design's ordinary cubical orientation. -/
theorem slotSign_formula (k : Fin 6) :
    slotSign (K := K) k = (-1 : K) ^ (k.val / 2) *
      (if k.val % 2 = 0 then -1 else 1) := by
  fin_cases k <;> norm_num [slotSign]

omit [CharZero K] in
/-- The two products of boundary orientations cancel on every square. -/
theorem incidence_pairing (q : Fin 24) :
    MaskCharts.faceSign (K := K) (firstFace q) * slotSign (K := K) (firstSlot q) +
      MaskCharts.faceSign (K := K) (secondFace q) * slotSign (K := K) (secondSlot q) = 0 := by
  fin_cases q <;> norm_num [firstFace, secondFace, firstSlot, secondSlot,
    MaskCharts.faceSign, slotSign]

/-- The four centered square entries in a local face chart. -/
def squareEntries (f : Fin 8) (k : Fin 6) (i : Fin 4) :
    MvPowerSeries (Fin 7) K := MaskCharts.rho f (slotMask k i)

/-- Every square-entry substitution is centered. -/
theorem squareEntries_constant (f : Fin 8) (k : Fin 6) (i : Fin 4) :
    constantCoeff (squareEntries (K := K) f k i) = 0 := MaskCharts.rho_constant _ _

/-- Centeredness licenses substitution of arbitrary formal square potentials. -/
theorem squareEntries_hasSubst (f : Fin 8) (k : Fin 6) :
    HasSubst (squareEntries (K := K) f k) :=
  hasSubst_of_constantCoeff_zero (squareEntries_constant f k)

/-- Pullback of a square potential into a face, as an algebra homomorphism. -/
def squarePull (f : Fin 8) (k : Fin 6) :
    MvPowerSeries (Fin 4) K →ₐ[K] MvPowerSeries (Fin 7) K :=
  substAlgHom (squareEntries_hasSubst f k)

/-- A local square variable pulls back to its designated local deviation. -/
theorem squarePull_X (f : Fin 8) (k : Fin 6) (i : Fin 4) :
    squarePull (K := K) f k (X i) = squareEntries f k i := substAlgHom_X _ _

/-- Global pullback is independent of which incident face was used. -/
theorem squarePull_agree (q : Fin 24) (m : MvPowerSeries (Fin 4) K) :
    MaskCharts.piPull (firstFace q) (squarePull (firstFace q) (firstSlot q) m) =
      MaskCharts.piPull (secondFace q) (squarePull (secondFace q) (secondSlot q) m) := by
  simp only [MaskCharts.piPull, squarePull, substAlgHom_apply]
  rw [subst_comp_subst_apply (squareEntries_hasSubst _ _) (MaskCharts.pi_hasSubst _),
    subst_comp_subst_apply (squareEntries_hasSubst _ _) (MaskCharts.pi_hasSubst _)]
  congr 1
  funext i
  simp only [squareEntries, MaskCharts.subst_rho_pi, square_masks_agree]

/-- Actual eight-face forms and twenty-four square potentials. -/
abbrev FaceForms (K : Type*) := FormalClosure.FaceForms K

/-- The domain uses one potential per geometrical square, in the order above. -/
abbrev SquarePotentials (K : Type*) := FormalClosure.SquarePotentials K

/-- Inject a seven-variable series into one face component. -/
def inFace (f : Fin 8) : MvPowerSeries (Fin 7) K →ₗ[K] FaceForms K :=
  LinearMap.single K (fun _ : Fin 8 ↦ MvPowerSeries (Fin 7) K) f

/-- The column of the differential belonging to one square. -/
def squareColumn (q : Fin 24) :
    MvPowerSeries (Fin 4) K →ₗ[K] FaceForms K :=
  slotSign (K := K) (firstSlot q) •
      ((inFace (firstFace q)).comp (squarePull (firstFace q) (firstSlot q)).toLinearMap) +
    slotSign (K := K) (secondSlot q) •
      ((inFace (secondFace q)).comp (squarePull (secondFace q) (secondSlot q)).toLinearMap)

/-- The actual signed square differential, with common potentials on shared squares. -/
def D : SquarePotentials K →ₗ[K] FaceForms K :=
  ∑ q : Fin 24, (squareColumn q).comp (LinearMap.proj q)

/-- Signed closure pulled back to the eleven independent star coordinates. -/
def C : FaceForms K →ₗ[K] MvPowerSeries (Fin 11) K :=
  ∑ f : Fin 8, MaskCharts.faceSign (K := K) f •
    ((MaskCharts.piPull f).toLinearMap.comp (LinearMap.proj f))

omit [CharZero K] in
/-- The closure is exactly the design's signed sum of actual substitutions. -/
theorem C_apply (r : FaceForms K) :
    C r = ∑ f : Fin 8, MaskCharts.faceSign (K := K) f • MaskCharts.piPull f (r f) := by
  simp [C, LinearMap.sum_apply]

omit [CharZero K] in
/-- Closure on a single face has its specified orientation. -/
theorem C_inFace (f : Fin 8) (p : MvPowerSeries (Fin 7) K) :
    C (inFace f p) = MaskCharts.faceSign (K := K) f • MaskCharts.piPull f p := by
  classical
  rw [C_apply, Finset.sum_eq_single f]
  · simp [inFace]
  · intro g _ hg
    simp [inFace, hg]
  · simp

/-- Each geometrical square column is annihilated by the actual closure. -/
theorem C_squareColumn (q : Fin 24) (p : MvPowerSeries (Fin 4) K) :
    C (squareColumn q p) = 0 := by
  simp only [squareColumn, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add, map_smul, C_inFace]
  rw [squarePull_agree]
  rw [smul_smul, smul_smul]
  rw [mul_comm (slotSign (K := K) (firstSlot q)), mul_comm (slotSign (K := K) (secondSlot q)),
    ← add_smul, incidence_pairing, zero_smul]

/-- The concrete maps form a complex, to all formal orders. -/
theorem C_D (p : SquarePotentials K) : C (D p) = 0 := by
  simp only [D, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum, C_squareColumn, Finset.sum_const_zero]

/-- The complex identity as equality of linear maps. -/
theorem C_comp_D : (C (K := K)).comp D = 0 := by
  apply LinearMap.ext
  intro p
  exact C_D p

omit [CharZero K] in
/-- Centered substitution preserves the total-degree order of a formal series. -/
theorem order_subst_centered {r s : ℕ} (a : Fin r → MvPowerSeries (Fin s) K)
    (ha : ∀ i, constantCoeff (a i) = 0) (p : MvPowerSeries (Fin r) K) :
    p.order ≤ (substAlgHom (hasSubst_of_constantCoeff_zero ha) p).order := by
  have h : (1 : ℕ∞) ≤ ⨅ i, (a i).order :=
    le_iInf fun i ↦ one_le_order_iff_constCoeff_eq_zero.mpr (ha i)
  have hb : p.order ≤ (⨅ i, (a i).order) * p.order := by
    simpa [mul_comm] using mul_le_mul_right h p.order
  simpa only [substAlgHom_apply] using
    hb.trans (le_order_subst (hasSubst_of_constantCoeff_zero ha) p)

omit [CharZero K] in
/-- Closure preserves the same total-degree filtration as its face inputs. -/
theorem C_preservesOrder (n : ℕ) (r : FaceForms K)
    (hr : FormalClosure.OrderAtLeast n r) : (n : ℕ∞) ≤ (C r).order := by
  apply nat_le_order
  intro e he
  rw [C_apply]
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro f _
  have hb : (n : ℕ∞) ≤ (MaskCharts.piPull f (r f)).order :=
    ((FormalClosure.orderAtLeast_iff n r).mp hr f).trans
      (order_subst_centered _ (MaskCharts.pi_constant f) (r f))
  rw [map_smul, coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) hb), smul_zero]

/-- Square pullbacks preserve the coefficient filtration. -/
theorem squarePull_order (n : ℕ) (p : MvPowerSeries (Fin 4) K)
    (hp : (n : ℕ∞) ≤ p.order) (f : Fin 8) (k : Fin 6) :
    (n : ℕ∞) ≤ (squarePull f k p).order :=
  hp.trans (order_subst_centered _ (squareEntries_constant f k) p)

omit [CharZero K] in
/-- A single-face injection preserves the componentwise filtration. -/
theorem inFace_order (n : ℕ) (f : Fin 8) (p : MvPowerSeries (Fin 7) K)
    (hp : (n : ℕ∞) ≤ p.order) : FormalClosure.OrderAtLeast n (inFace f p) := by
  classical
  rw [FormalClosure.orderAtLeast_iff]
  intro g
  by_cases h : f = g
  · subst g
    simpa [inFace] using hp
  · simp [inFace, LinearMap.single_apply, h]

/-- Filtration preservation is proved for the actual differential. -/
theorem D_preservesOrder : FormalClosure.PreservesOrder (D (K := K)) := by
  intro n p hp
  have hcol : ∀ q, FormalClosure.OrderAtLeast n (squareColumn q (p q)) := by
    intro q
    change FormalClosure.OrderAtLeast n
      (slotSign (K := K) (firstSlot q) • inFace (firstFace q)
        (squarePull (firstFace q) (firstSlot q) (p q)) +
       slotSign (K := K) (secondSlot q) • inFace (secondFace q)
        (squarePull (secondFace q) (secondSlot q) (p q)))
    exact ((inFace_order n _ _ (squarePull_order n _
      ((FormalClosure.orderAtLeast_iff n p).mp hp q) _ _)).smul _).add
      ((inFace_order n _ _ (squarePull_order n _
        ((FormalClosure.orderAtLeast_iff n p).mp hp q) _ _)).smul _)
  change FormalClosure.OrderAtLeast n (∑ q : Fin 24, squareColumn q (p q))
  intro f e he
  simp only [Finset.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun q _ ↦ hcol q f e he


/-- Formula for the differential at an individual face, including its incidences. -/
theorem D_apply (p : SquarePotentials K) (f : Fin 8) :
    D p f = ∑ q : Fin 24,
      ((if f = firstFace q then slotSign (K := K) (firstSlot q) •
        squarePull (firstFace q) (firstSlot q) (p q) else 0) +
      (if f = secondFace q then slotSign (K := K) (secondSlot q) •
        squarePull (secondFace q) (secondSlot q) (p q) else 0)) := by
  classical
  simp [D, squareColumn, inFace, LinearMap.sum_apply, Pi.single_apply, smul_ite]

/-- Square pullback preserves scalar constants. -/
theorem squarePull_C (f : Fin 8) (k : Fin 6) (a : K) :
    squarePull f k (MvPowerSeries.C a) = MvPowerSeries.C a :=
  (squarePull f k).commutes a

omit [CharZero K] in
/-- Centered substitution preserves exactly the constant coefficient. -/
theorem constantCoeff_centered {r s : ℕ} (a : Fin r → MvPowerSeries (Fin s) K)
    (ha : ∀ i, constantCoeff (a i) = 0) (p : MvPowerSeries (Fin r) K) :
    constantCoeff (substAlgHom (hasSubst_of_constantCoeff_zero ha) p) =
      constantCoeff p := by
  have h := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha
    (f := p - MvPowerSeries.C (constantCoeff p)) (by simp)
  simpa [subst_sub (hasSubst_of_constantCoeff_zero ha), sub_eq_zero] using h

omit [CharZero K] in
/-- The seven-to-eleven-variable chart preserves face constants. -/
theorem piPull_constant (f : Fin 8) (p : MvPowerSeries (Fin 7) K) :
    constantCoeff (MaskCharts.piPull f p) = constantCoeff p :=
  constantCoeff_centered _ (MaskCharts.pi_constant f) p

omit [CharZero K] in
/-- The constant coefficient of closure is the signed cellular sum of constants. -/
theorem constantCoeff_C (r : FaceForms K) :
    constantCoeff (C r) = ∑ f : Fin 8,
      MaskCharts.faceSign (K := K) f * constantCoeff (r f) := by
  simp [C_apply, piPull_constant, smul_eq_mul]

omit [CharZero K] in
/-- Closure of the facewise constant part is the constant part of closure. -/
theorem C_constantPart (r : FaceForms K) :
    C (FormalClosure.constantPart r) = MvPowerSeries.C (constantCoeff (C r)) := by
  rw [constantCoeff_C, C_apply]
  simp only [FormalClosure.constantPart_apply, MaskCharts.piPull_C, map_sum, map_mul]
  congr 1
  funext f
  rw [smul_eq_C_mul]

omit [CharZero K] in
/-- A constant closure is removed by subtracting the actual face constants. -/
theorem C_normalize {r : FaceForms K} {c : K}
    (hclosed : C r = MvPowerSeries.C c) : C (FormalClosure.normalize r) = 0 := by
  change C (r - FormalClosure.constantPart r) = 0
  rw [map_sub, C_constantPart, hclosed, MvPowerSeries.constantCoeff_C, sub_self]

/-- A fixed cellular homotopy for constant cochains. Only seven square entries
are needed: square indices `0,1,2,4,5,8,9`. The first face is the root. -/
def constantPrimitive (b : Fin 8 → K) : SquarePotentials K :=
  fun q ↦ MvPowerSeries.C
    (![ -b 1 - b 2, -b 3, -b 1, 0, -b 4, -b 5, 0, 0,
      -b 6, -b 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] q)

/-- Every constant cellular cocycle is literally the differential of constants. -/
theorem D_constantPrimitive (b : Fin 8 → K)
    (hb : ∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f = 0) :
    D (constantPrimitive b) = FormalClosure.constantEmbedding b := by
  have hroot : b 0 = b 1 + b 2 - b 3 - b 4 + b 5 + b 6 - b 7 := by
    simp [MaskCharts.faceSign, Fin.sum_univ_succ] at hb
    linear_combination -hb
  funext f
  fin_cases f <;>
    simp [D_apply, constantPrimitive, firstFace, secondFace, firstSlot, secondSlot,
      slotSign, Fin.sum_univ_succ, squarePull_C, FormalClosure.constantEmbedding,
      hroot, smul_eq_C_mul, map_sub, map_neg, map_add]; ring

/-- Formal exactness at the fixed rational star, conditional only on the finite
base lift and the all-degree lifts for the concrete maps `D,C`. The constants
are precisely those of the input, and the primitive has zero constant terms. -/
theorem formalClosureExactAtStar_of_lifting
    (hbase : FormalClosure.BaseLifting (D (K := K)) C)
    (hdegree : FormalClosure.DegreeLifting (D (K := K)) C)
    (r : FaceForms K) (c : K) (hclosed : C r = MvPowerSeries.C c) :
    ∃ (m : SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = constantCoeff (r f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, r f = MvPowerSeries.C (b f) + D m f) := by
  have hconst : C r = C (FormalClosure.constantPart r) := by
    rw [C_constantPart, hclosed, MvPowerSeries.constantCoeff_C]
  obtain ⟨m, hm, hr⟩ := FormalClosure.assembleFormalPrimitive_mod_constants
    D C D_preservesOrder C_D hbase hdegree r hconst
  refine ⟨m, fun f ↦ constantCoeff (r f), hm, fun _ ↦ rfl, ?_, ?_⟩
  · have h := congrArg constantCoeff hclosed
    simpa only [constantCoeff_C, MvPowerSeries.constantCoeff_C] using h
  · intro f
    exact congrFun hr f

/-- When the closure constant is zero, no external constant cochain is needed.
The resulting primitive may have nonzero constant terms. -/
theorem formalClosureLiterallyExactAtStar_of_lifting
    (hbase : FormalClosure.BaseLifting (D (K := K)) C)
    (hdegree : FormalClosure.DegreeLifting (D (K := K)) C)
    (r : FaceForms K) (hclosed : C r = 0) :
    ∃ m : SquarePotentials K, D m = r := by
  obtain ⟨m, b, _, _, hb, hr⟩ := formalClosureExactAtStar_of_lifting
    hbase hdegree r 0 (by simpa using hclosed)
  refine ⟨constantPrimitive b + m, ?_⟩
  rw [map_add, D_constantPrimitive b hb]
  funext f
  exact (hr f).symm

/-- Pull arbitrary ambient eight-variable face densities to their actual local
seven-variable on-shell charts. -/
def ambientRestriction (L : Fin 8 → MvPowerSeries (Fin 8) K) : FaceForms K :=
  fun f ↦ MaskCharts.rhoPull f (L f)

/-- The ambient closure uses the full global face charts, without truncation. -/
theorem C_ambientRestriction (L : Fin 8 → MvPowerSeries (Fin 8) K) :
    C (ambientRestriction L) = ∑ f : Fin 8,
      MaskCharts.faceSign (K := K) f • MaskCharts.facePull f (L f) := by
  simp only [C_apply, ambientRestriction, MaskCharts.piPull_rhoPull]

/-- Ambient eight-variable version of formal exactness modulo actual constants. -/
theorem ambientFormalClosureExactAtStar_of_lifting
    (hbase : FormalClosure.BaseLifting (D (K := K)) C)
    (hdegree : FormalClosure.DegreeLifting (D (K := K)) C)
    (L : Fin 8 → MvPowerSeries (Fin 8) K) (c : K)
    (hclosed : (∑ f : Fin 8,
      MaskCharts.faceSign (K := K) f • MaskCharts.facePull f (L f)) =
        MvPowerSeries.C c) :
    ∃ (m : SquarePotentials K) (b : Fin 8 → K),
      FormalClosure.OrderAtLeast 1 m ∧
      (∀ f, b f = constantCoeff (L f)) ∧
      (∑ f : Fin 8, MaskCharts.faceSign (K := K) f * b f) = c ∧
      (∀ f, MaskCharts.rhoPull f (L f) = MvPowerSeries.C (b f) + D m f) := by
  obtain ⟨m, b, hm, hb, hc, hr⟩ := formalClosureExactAtStar_of_lifting
    hbase hdegree (ambientRestriction L) c (by rw [C_ambientRestriction]; exact hclosed)
  refine ⟨m, b, hm, ?_, hc, hr⟩
  intro f
  exact (hb f).trans (constantCoeff_centered _ (MaskCharts.rho_constant f) (L f))

/-- Zero ambient closure gives literal equality on each actual face chart. -/
theorem ambientFormalClosureLiterallyExactAtStar_of_lifting
    (hbase : FormalClosure.BaseLifting (D (K := K)) C)
    (hdegree : FormalClosure.DegreeLifting (D (K := K)) C)
    (L : Fin 8 → MvPowerSeries (Fin 8) K)
    (hclosed : (∑ f : Fin 8,
      MaskCharts.faceSign (K := K) f • MaskCharts.facePull f (L f)) = 0) :
    ∃ m : SquarePotentials K, ∀ f, MaskCharts.rhoPull f (L f) = D m f := by
  obtain ⟨m, hm⟩ := formalClosureLiterallyExactAtStar_of_lifting hbase hdegree
    (ambientRestriction L) (by rw [C_ambientRestriction]; exact hclosed)
  exact ⟨m, fun f ↦ (congrFun hm f).symm⟩

end

end IntegrableSystems.Variational.VBKP.ConjH.SquarePullbacks
