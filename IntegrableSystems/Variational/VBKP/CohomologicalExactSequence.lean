module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic

/-!
# The algebraic cohomological sequence and transverse double zeros

This file uses the degree `2 → 3 → 4` tail of a complex concentrated in degrees `0..4`.
The submodules `J3,J4` represent the termwise square subcomplex `I^{[2]}`; their
inclusions and stability under the differential are explicit assumptions. No
multiplication on the cochain modules is required. Degree four is terminal.

Closed constants are assumed exact modulo `I3`. Under this hypothesis the ordinary
on-shell class defines the normalized algebraic map and the sequence
`0 → Mult/Triv → Sol/Triv → ker connecting → 0` is short exact. Here `Sol` means
`dL ∈ J4`, so the action has already been normalized to vanish on shell.

For polynomials, restriction to `t = 0` is a polynomial identity, not merely
vanishing at field-valued points. The transverse ideal-square criterion holds
over every commutative ring and for arbitrary variable types. Identifying the
geometric corner equations with `dL ∈ (I^{[2]})⁴` additionally uses the smooth-chart
hypothesis in the paper proof (Tier 2); no analytic chart or division theorem is
asserted here.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace CohomologicalExactSequence

variable (K A2 A3 A4 : Type*) [CommRing K]
  [AddCommGroup A2] [Module K A2] [AddCommGroup A3] [Module K A3]
  [AddCommGroup A4] [Module K A4]

/-- The relevant tail of a complex with nested subcomplexes `J ≤ I ≤ A`.
Only degrees two through four affect the two cohomology groups below. -/
structure Data where
  d2 : A2 →ₗ[K] A3
  d3 : A3 →ₗ[K] A4
  square_zero : ∀ x, d3 (d2 x) = 0
  I3 : Submodule K A3
  I4 : Submodule K A4
  J3 : Submodule K A3
  J4 : Submodule K A4
  J3_le : J3 ≤ I3
  J4_le : J4 ≤ I4
  dI : ∀ x ∈ I3, d3 x ∈ I4
  dJ : ∀ x ∈ J3, d3 x ∈ J4
  constants : Submodule K A3
  constants_closed : ∀ x ∈ constants, d3 x = 0
  constants_exact : constants ≤ LinearMap.range d2 ⊔ I3

variable {K A2 A3 A4}

namespace Data

variable (D : Data K A2 A3 A4)

/-- Ambient lifts of degree-three cocycles on `A/I`. -/
def cycles : Submodule K A3 := D.I4.comap D.d3

/-- Ambient representatives of on-shell boundaries: `d(A²) + I³`. -/
def boundaries : Submodule K A3 := LinearMap.range D.d2 ⊔ D.I3

/-- Degree-three cohomology of `A/I`, expressed as a quotient of ambient lifts. -/
abbrev H3 := D.cycles ⧸ D.boundaries.comap D.cycles.subtype

/-- Ambient representatives of boundaries in degree four of `I/J`. -/
def fourthBoundaries : Submodule K A4 := D.J4 ⊔ D.I3.map D.d3

/-- Degree-four cohomology of `I/J`; all degree-four elements are cocycles. -/
abbrev H4 := D.I4 ⧸ D.fourthBoundaries.comap D.I4.subtype

/-- Every on-shell boundary is an on-shell cocycle, by `d² = 0` and stability of `I`. -/
theorem boundaries_le_cycles : D.boundaries ≤ D.cycles := by
  apply sup_le
  · rintro _ ⟨x, rfl⟩
    change D.d3 (D.d2 x) ∈ D.I4
    rw [D.square_zero]
    exact D.I4.zero_mem
  · exact D.dI

/-- The differential of a lifted on-shell cocycle, taken modulo `J⁴ + d(I³)`. -/
def connectingLift : D.cycles →ₗ[K] D.H4 :=
  (D.fourthBoundaries.comap D.I4.subtype).mkQ.comp
    ((D.d3.comp D.cycles.subtype).codRestrict D.I4 fun x ↦ x.property)

/-- The connecting lift vanishes precisely when its differential is in `J⁴ + d(I³)`. -/
theorem connectingLift_eq_zero (x : D.cycles) :
    D.connectingLift x = 0 ↔ D.d3 x ∈ D.fourthBoundaries := by
  exact Submodule.Quotient.mk_eq_zero _

/-- On-shell boundaries are killed by the connecting lift. -/
theorem boundaries_le_ker_connectingLift :
    D.boundaries.comap D.cycles.subtype ≤ LinearMap.ker D.connectingLift := by
  intro x hx
  apply (D.connectingLift_eq_zero x).2
  obtain ⟨b, ⟨m, rfl⟩, r, hr, h⟩ := Submodule.mem_sup.1 hx
  change D.d2 m + r = (x : A3) at h
  rw [← h, map_add, D.square_zero, zero_add]
  exact (show D.I3.map D.d3 ≤ D.fourthBoundaries from le_sup_right)
    (Submodule.mem_map.2 ⟨r, hr, rfl⟩)

/-- The connecting homomorphism `H³(A/I) → H⁴(I/J)`. -/
def connecting : D.H3 →ₗ[K] D.H4 :=
  (D.boundaries.comap D.cycles.subtype).liftQ D.connectingLift
    D.boundaries_le_ker_connectingLift

/-- The connecting homomorphism sends the class of a lift to the class of its differential. -/
@[simp] theorem connecting_mk (x : D.cycles) :
    D.connecting (Submodule.Quotient.mk x) = D.connectingLift x := rfl

/-- A lifted class has zero connecting class iff an `I³` correction makes its
differential lie in `J⁴`. No acyclicity assumption on `A` is used. -/
theorem connecting_mk_eq_zero_iff (x : D.cycles) :
    D.connecting (Submodule.Quotient.mk x) = 0 ↔
      ∃ r ∈ D.I3, D.d3 ((x : A3) - r) ∈ D.J4 := by
  rw [D.connecting_mk, D.connectingLift_eq_zero]
  constructor
  · intro hx
    obtain ⟨j, hj, b, ⟨r, hr, rfl⟩, h⟩ := Submodule.mem_sup.1 hx
    refine ⟨r, hr, ?_⟩
    rw [map_sub, ← h, add_sub_cancel_right]
    exact hj
  · rintro ⟨r, hr, hx⟩
    have h : D.d3 x = D.d3 ((x : A3) - r) + D.d3 r := by simp
    rw [h]
    exact Submodule.add_mem_sup hx (Submodule.mem_map.2 ⟨r, hr, rfl⟩)

/-- An arbitrary cohomology class is in the connecting kernel iff it has an ambient
lift `L`, with `dL ∈ I⁴`, and an `I³` correction `r` such that `d(L-r) ∈ J⁴`. -/
theorem mem_ker_connecting_iff (c : D.H3) :
    c ∈ LinearMap.ker D.connecting ↔
      ∃ (L : D.cycles), Submodule.Quotient.mk L = c ∧
        ∃ r ∈ D.I3, D.d3 ((L : A3) - r) ∈ D.J4 := by
  induction c using Submodule.Quotient.induction_on with
  | _ L =>
    constructor
    · intro h
      exact ⟨L, rfl, (D.connecting_mk_eq_zero_iff L).1 h⟩
    · rintro ⟨L', h, hr⟩
      change D.connecting (Submodule.Quotient.mk L) = 0
      rw [← h]
      exact (D.connecting_mk_eq_zero_iff L').2 hr

/-- Normalized solutions: the action lies in the square subcomplex in degree four. -/
def sol : Submodule K A3 := D.J4.comap D.d3

/-- Trivial forms: ambient coboundaries, closed constants, and square cochains. -/
def triv : Submodule K A3 := LinearMap.range D.d2 ⊔ D.constants ⊔ D.J3

/-- Multiplier forms are solutions agreeing modulo `I³` with a coboundary plus constants. -/
def mult : Submodule K A3 :=
  D.sol ⊓ (LinearMap.range D.d2 ⊔ D.constants ⊔ D.I3)

/-- Every normalized solution is an on-shell cocycle. -/
theorem sol_le_cycles : D.sol ≤ D.cycles := fun _ h ↦ D.J4_le h

/-- Trivial forms solve the normalized equation, using closed constants and `dJ ⊆ J`. -/
theorem triv_le_sol : D.triv ≤ D.sol := by
  apply sup_le
  · apply sup_le
    · rintro _ ⟨m, rfl⟩
      change D.d3 (D.d2 m) ∈ D.J4
      rw [D.square_zero]
      exact D.J4.zero_mem
    · intro c hc
      change D.d3 c ∈ D.J4
      rw [D.constants_closed c hc]
      exact D.J4.zero_mem
  · exact D.dJ

/-- Trivial forms lie in the multiplier space. -/
theorem triv_le_mult : D.triv ≤ D.mult :=
  le_inf D.triv_le_sol (sup_le_sup_left D.J3_le _)

/-- Multipliers are solutions, directly from their definition. -/
theorem mult_le_sol : D.mult ≤ D.sol := inf_le_left

/-- Exactness of the constants modulo `I³` identifies the multiplier denominator
with the ordinary on-shell boundary submodule. -/
theorem multiplier_denominator :
    LinearMap.range D.d2 ⊔ D.constants ⊔ D.I3 = D.boundaries := by
  apply le_antisymm
  · exact sup_le (sup_le le_sup_left D.constants_exact) le_sup_right
  · exact sup_le (le_sup_left.trans le_sup_left) le_sup_right

/-- A solution is a multiplier iff its ambient representative is an on-shell boundary. -/
theorem mem_mult_iff (L : D.sol) : (L : A3) ∈ D.mult ↔ (L : A3) ∈ D.boundaries := by
  simp only [mult, Submodule.mem_inf, L.property, true_and, D.multiplier_denominator]

/-- Restriction of a normalized solution to its on-shell cohomology class. -/
def onShell : D.sol →ₗ[K] D.H3 :=
  (D.boundaries.comap D.cycles.subtype).mkQ.comp
    (Submodule.inclusion D.sol_le_cycles)

/-- The kernel of restriction consists exactly of multiplier forms. -/
theorem onShell_eq_zero_iff (L : D.sol) :
    D.onShell L = 0 ↔ (L : A3) ∈ D.mult := by
  rw [D.mem_mult_iff]
  exact Submodule.Quotient.mk_eq_zero _

/-- Every solution maps to the kernel of the connecting homomorphism. -/
theorem connecting_onShell (L : D.sol) : D.connecting (D.onShell L) = 0 := by
  apply (D.connecting_mk_eq_zero_iff _).2
  refine ⟨0, D.I3.zero_mem, ?_⟩
  change D.d3 ((L : A3) - 0) ∈ D.J4
  rw [sub_zero]
  exact L.property

/-- The trivial submodule inside the solution module. -/
def trivInSol : Submodule K D.sol := D.triv.comap D.sol.subtype

/-- The trivial submodule inside the multiplier module. -/
def trivInMult : Submodule K D.mult := D.triv.comap D.mult.subtype

/-- Solution classes modulo trivial forms. -/
abbrev SolutionClasses := D.sol ⧸ D.trivInSol

/-- Multiplier classes modulo trivial forms. -/
abbrev MultiplierClasses := D.mult ⧸ D.trivInMult

/-- The natural map `Mult/Triv → Sol/Triv`. -/
def inclusion : D.MultiplierClasses →ₗ[K] D.SolutionClasses :=
  D.trivInMult.mapQ D.trivInSol (Submodule.inclusion D.mult_le_sol) (fun _ h ↦ h)

/-- The normalized on-shell map, with codomain restricted to the connecting kernel. -/
def projection : D.SolutionClasses →ₗ[K] LinearMap.ker D.connecting :=
  D.trivInSol.liftQ
    (D.onShell.codRestrict (LinearMap.ker D.connecting) D.connecting_onShell)
    (fun L h ↦ by
      apply Subtype.ext
      exact (D.onShell_eq_zero_iff L).2 (D.triv_le_mult h))

/-- The natural map from multiplier classes is injective: both quotients use
the same ambient trivial submodule. -/
theorem inclusion_injective : Function.Injective D.inclusion := by
  apply (LinearMap.ker_eq_bot).1
  apply le_antisymm
  · intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ L =>
      have h : (Submodule.Quotient.mk (Submodule.inclusion D.mult_le_sol L) :
          D.SolutionClasses) = 0 := hq
      have hL := (Submodule.Quotient.mk_eq_zero D.trivInSol).1 h
      exact (Submodule.Quotient.mk_eq_zero D.trivInMult).2 hL
  · exact bot_le

/-- The image of multiplier classes equals the kernel of the normalized on-shell map. -/
theorem exact_middle : LinearMap.range D.inclusion = LinearMap.ker D.projection := by
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ L =>
    constructor
    · rintro ⟨m, hm⟩
      rw [← hm]
      induction m using Submodule.Quotient.induction_on with
      | _ M =>
        apply Subtype.ext
        exact (D.onShell_eq_zero_iff _).2 M.property
    · intro h
      have hL : D.onShell L = 0 := congrArg Subtype.val h
      have hm := (D.onShell_eq_zero_iff L).1 hL
      exact ⟨Submodule.Quotient.mk ⟨(L : A3), hm⟩, rfl⟩

/-- Every connecting-kernel class has a solution representative obtained by
subtracting an `I³` cochain from an ambient lift. -/
theorem projection_surjective : Function.Surjective D.projection := by
  intro c
  obtain ⟨L, hL, r, hr, hsol⟩ := (D.mem_ker_connecting_iff c.val).1 c.property
  let s : D.sol := ⟨(L : A3) - r, hsol⟩
  refine ⟨Submodule.Quotient.mk s, Subtype.ext ?_⟩
  change D.onShell s = c.val
  rw [← hL]
  apply (Submodule.Quotient.eq _).2
  change (L : A3) - r - L ∈ D.boundaries
  simpa only [sub_sub_cancel_left] using
    D.boundaries.neg_mem ((show D.I3 ≤ D.boundaries from le_sup_right) hr)

/-- Algebraic short exact sequence. Hypotheses are precisely those of `Data`:
`d²=0`, nested stable submodules, closed constants exact modulo `I³`.
This does not assert the geometric smooth-chart identification of `Sol`. -/
theorem short_exact_sequence :
    Function.Injective D.inclusion ∧
      LinearMap.range D.inclusion = LinearMap.ker D.projection ∧
      Function.Surjective D.projection :=
  ⟨D.inclusion_injective, D.exact_middle, D.projection_surjective⟩

end Data

namespace Coordinates

open MvPolynomial

variable {K σ τ : Type*} [CommRing K]

/-- The transverse coordinate ideal `⟨t_j⟩` in variables `(u,t)`. -/
def transverseIdeal : Ideal (MvPolynomial (σ ⊕ τ) K) :=
  Ideal.span (Set.range fun j : τ ↦ (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) K))

/-- Restrict a polynomial to the coordinate subspace `t = 0`, retaining the `u` variables. -/
def restrictZero : MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial σ K :=
  aeval (Sum.elim X fun _ ↦ 0)

/-- Regard the transverse variables as polynomial variables and `u` as coefficients. -/
def splitVariables : MvPolynomial (σ ⊕ τ) K ≃ₐ[K] MvPolynomial τ (MvPolynomial σ K) :=
  (renameEquiv K (Equiv.sumComm σ τ)).trans (sumAlgEquiv K τ σ)

/-- Restriction is the constant coefficient in the transverse variables. -/
theorem constantCoeff_split (f : MvPolynomial (σ ⊕ τ) K) :
    constantCoeff (splitVariables f) = restrictZero f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [splitVariables, restrictZero]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    cases i <;> simp [splitVariables, restrictZero] at hf ⊢; rw [hf]

/-- Splitting the variables commutes with each transverse formal derivative. -/
theorem split_pderiv (j : τ) (f : MvPolynomial (σ ⊕ τ) K) :
    splitVariables (pderiv (Sum.inr j) f) = pderiv j (splitVariables f) := by
  change sumRingEquiv K τ σ (rename (Equiv.sumComm σ τ) (pderiv (Sum.inr j) f)) =
    pderiv j (sumRingEquiv K τ σ (rename (Equiv.sumComm σ τ) f))
  rw [pderiv_sumRingEquiv]
  congr 1
  exact (pderiv_rename (Equiv.sumComm σ τ).injective (Sum.inr j) f).symm

/-- Over any commutative ring, the variable ideal squared consists of polynomials
whose degree-zero and degree-one coefficients vanish. No division by integers is used. -/
theorem mem_idealOfVars_sq_iff (p : MvPolynomial τ K) :
    p ∈ idealOfVars τ K ^ 2 ↔
      constantCoeff p = 0 ∧ ∀ j, constantCoeff (pderiv j p) = 0 := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun j ↦ ?_⟩
    simpa [constantCoeff_eq, coeff_pderiv] using h (Finsupp.single j 1) (by simp)
  · rintro ⟨h0, h1⟩ m hm
    have hm01 : Finsupp.degree m = 0 ∨ Finsupp.degree m = 1 := by omega
    rcases hm01 with hm0 | hm1
    · have : m = 0 := (Finsupp.degree_eq_zero_iff m).1 hm0
      subst m
      exact h0
    · have hm' : m ∈ Set.range (fun j : τ ↦ Finsupp.single j 1) := by
        rw [Finsupp.range_single_one]
        exact hm1
      obtain ⟨j, rfl⟩ := hm'
      simpa [constantCoeff_eq, coeff_pderiv] using h1 j

/-- Under the splitting equivalence, the transverse ideal becomes the full variable ideal. -/
theorem map_transverseIdeal :
    (transverseIdeal (K := K) (σ := σ) (τ := τ)).map
      (splitVariables (K := K) (σ := σ) (τ := τ)).toRingHom =
        idealOfVars τ (MvPolynomial σ K) := by
  simp [transverseIdeal, Ideal.map_span, ← Set.range_comp, Function.comp_def,
    splitVariables, idealOfVars]

/-- Coordinate double-zero criterion: `f ∈ ⟨t_j⟩²` iff restriction to `t=0`
of both `f` and every transverse derivative is zero as a polynomial in `u`.
This is valid over any commutative ring, with no finiteness assumption on variables.
Transport to geometric corner equations requires the paper's smooth-chart hypothesis. -/
theorem mem_transverseIdeal_sq_iff (f : MvPolynomial (σ ⊕ τ) K) :
    f ∈ (transverseIdeal (K := K) (σ := σ) (τ := τ)) ^ 2 ↔
      restrictZero f = 0 ∧ ∀ j : τ, restrictZero (pderiv (Sum.inr j) f) = 0 := by
  let e := splitVariables (K := K) (σ := σ) (τ := τ)
  have hm : f ∈ (transverseIdeal (K := K) (σ := σ) (τ := τ)) ^ 2 ↔
      e f ∈ idealOfVars τ (MvPolynomial σ K) ^ 2 := by
    rw [← map_transverseIdeal (K := K) (σ := σ) (τ := τ), ← Ideal.map_pow]
    constructor
    · exact Ideal.mem_map_of_mem e.toRingHom
    · intro h
      obtain ⟨g, hg, hgf⟩ :=
        (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1 h
      exact e.injective hgf ▸ hg
  rw [hm, mem_idealOfVars_sq_iff]
  change constantCoeff (splitVariables f) = 0 ∧
    (∀ j, constantCoeff (pderiv j (splitVariables f)) = 0) ↔ _
  simp only [← split_pderiv, constantCoeff_split]

/-- Tangential formal derivatives commute with restriction to `t=0`. -/
theorem restrictZero_pderiv_inl (i : σ) (f : MvPolynomial (σ ⊕ τ) K) :
    restrictZero (pderiv (Sum.inl i) f) = pderiv i (restrictZero f) := by
  simpa only [restrictZero, Function.comp_def, map_zero] using
    aeval_sumElim_pderiv_inl f (fun _ : τ ↦ (0 : K)) i

/-- The coordinate criterion also detects vanishing of every ambient first derivative:
the tangential derivatives vanish because the restriction of `f` itself is zero.
The statement is a polynomial identity over any commutative ring. -/
theorem mem_transverseIdeal_sq_iff_all_pderiv (f : MvPolynomial (σ ⊕ τ) K) :
    f ∈ (transverseIdeal (K := K) (σ := σ) (τ := τ)) ^ 2 ↔
      restrictZero f = 0 ∧ ∀ v : σ ⊕ τ, restrictZero (pderiv v f) = 0 := by
  rw [mem_transverseIdeal_sq_iff]
  constructor
  · rintro ⟨h0, ht⟩
    refine ⟨h0, fun v ↦ ?_⟩
    cases v with
    | inl i => rw [restrictZero_pderiv_inl, h0, map_zero]
    | inr j => exact ht j
  · exact fun ⟨h0, h⟩ ↦ ⟨h0, fun j ↦ h (Sum.inr j)⟩

end Coordinates

end CohomologicalExactSequence
end IntegrableSystems.Variational.VBKP
