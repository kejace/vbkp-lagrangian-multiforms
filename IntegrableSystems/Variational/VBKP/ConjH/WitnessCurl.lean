module

public import IntegrableSystems.Variational.VBKP.ConjH.TuplePowers
public import IntegrableSystems.Variational.VBKP.ConjH.WitnessIntersection

/-!
# Curl correction and symbol prolongation at the BKP witness

All tuples have eight face entries, each a polynomial in the eleven star
coordinates in increasing decimal mask order. The partial derivatives are
the ordinary coordinate partials of `TuplePowers`, with no divided powers.

The cubic containment `B 3 ⊓ O 3 ≤ D 3` suffices to correct a decomposition
of the gradient into boundary and opposite parts to one whose opposite
part has symmetric partials. The six-direction independence, power lifts,
and all higher intersection bounds come from the committed witness modules.
Homogeneity of the original tuple is unnecessary for this correction.

For homogeneous tuples, integration of the corrected opposite part and
boundary prolongation give the degree step. Opposite integration remains
an explicit input: it must produce a primitive in the actual opposite
submodule, not merely an unrestricted polynomial primitive. This is the
membership obligation singled out by repair R1 of the design audit.
Boundary prolongation uses semantic `JetRestriction.W` injectivity.

The final results propagate a degree-four containment, or equality, for a
homogeneous family stable under ordinary partials. They do not assert the
finite cubic containment, W injectivity, a degree-four symbol certificate,
or formal power-series exactness.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Variational.VBKP.ConjH.WitnessCurl

open MvPolynomial
open WitnessBoundary (StarTuple B)
open WitnessIntersection (O D)
open TuplePowers (facePartial)

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The tuple powers used in curl correction are the actual repeated powers
in the witness boundary/opposite intersection. -/
theorem power_eq_powers (d : ℕ) (v : TuplePowers.PowerIndex) :
    TuplePowers.power (K := K) d v = WitnessIntersection.powers v.1 v.2 d := rfl

omit [CharZero K] in
/-- Both witness APIs differentiate the same eight polynomial entries. -/
theorem partial_eq_intersection (i : Fin 11) :
    facePartial (K := K) i = WitnessIntersection.facePartial i := by
  apply LinearMap.ext
  intro w
  rfl

/-- Actual boundary tuples are stable under the partials used for correction. -/
theorem partial_mem_B {d : ℕ} {w : StarTuple K} (hw : w ∈ B d) (i : Fin 11) :
    facePartial i w ∈ B (d - 1) :=
  WitnessBoundary.pderiv_mem_B hw i

omit [CharZero K] in
/-- Actual opposite tuples are stable under the same ordinary partials. -/
theorem partial_mem_O {d : ℕ} {w : StarTuple K} (hw : w ∈ O d) (i : Fin 11) :
    facePartial i w ∈ O (d - 1) :=
  WitnessIntersection.pderiv_mem_O hw i

/-- The cubic intersection input gives exactly the lower-degree span bound
required by the coordinate curl correction. -/
theorem intersection_le_powerSpan
    (hcubic : B (K := K) 3 ⊓ O 3 ≤ D 3)
    {d : ℕ} (hd : 3 ≤ d) :
    B (K := K) d ⊓ O d ≤
      Submodule.span K (Set.range (TuplePowers.power d)) := by
  rw [WitnessIntersection.B_inf_O_eq_D_of_cubic hcubic hd,
    WitnessIntersection.D_eq_span]
  exact le_of_eq rfl

omit [CharZero K] in
/-- Choose opposite parts of an ordinary gradient decomposition. No symmetry
of the chosen parts is asserted at this stage. -/
theorem exists_opposite_parts {d : ℕ} {h : StarTuple K}
    (hpartials : ∀ i : Fin 11, facePartial i h ∈ B d ⊔ O d) :
    ∃ a : Fin 11 → StarTuple K, (∀ i, a i ∈ O d) ∧
      ∀ i, facePartial i h - a i ∈ B d := by
  classical
  have hparts : ∀ i : Fin 11, ∃ a ∈ O d, facePartial i h - a ∈ B d := by
    intro i
    obtain ⟨b, hb, a, ha, he⟩ := Submodule.mem_sup.mp (hpartials i)
    refine ⟨a, ha, ?_⟩
    rw [← he, add_sub_cancel_right]
    exact hb
  choose a ha hr using hparts
  exact ⟨a, ha, hr⟩

/-- Correct the opposite part of a gradient in degree at least four.
The sole intersection assumption is the cubic containment. The resulting
opposite gradient has symmetric ordinary partials and boundary remainder.
This statement applies in particular to homogeneous degree-`d+1` tuples. -/
theorem corrected_partials
    (hcubic : B (K := K) 3 ⊓ O 3 ≤ D 3)
    {d : ℕ} (hd : 4 ≤ d) {h : StarTuple K}
    (hpartials : ∀ i : Fin 11, facePartial i h ∈ B d ⊔ O d) :
    ∃ a : Fin 11 → StarTuple K, (∀ i, a i ∈ O d) ∧
      (∀ i j, facePartial i (a j) = facePartial j (a i)) ∧
      ∀ i, facePartial i h - a i ∈ B d := by
  obtain ⟨a, ha, hr⟩ := exists_opposite_parts hpartials
  obtain ⟨a', hO, hB, hsym⟩ := TuplePowers.degree_curl_correction d hd
    (B d) (O d) (B (d - 1)) (O (d - 1))
    (fun i _ hx => partial_mem_B hx i)
    (fun i _ hx => partial_mem_O hx i)
    (fun i => facePartial i h) a (fun i j => TuplePowers.partial_comm i j h) ha hr
    (fun v => WitnessIntersection.powers_mem_B v.1 v.2 d)
    (fun v => WitnessIntersection.powers_mem_O v.1 v.2 d)
    (intersection_le_powerSpan hcubic (by omega))
  exact ⟨a', hO, hsym, hB⟩

/-- The exact opposite-integration input for a degree step. Membership of
the primitive in `O (d+1)` includes equality of opposite face slots and
dependence on the actual opposite cotangent intersection. -/
def OppositeIntegration (d : ℕ) : Prop :=
  ∀ a : Fin 11 → StarTuple K, (∀ i, a i ∈ O d) →
    (∀ i j, facePartial i (a j) = facePartial j (a i)) →
    ∃ p ∈ O (d + 1), ∀ i, facePartial i p = a i

/-- Correct and integrate the opposite part, then prolong the homogeneous
boundary remainder. The primitive and its boundary remainder are actual
members of the witness submodules. -/
theorem exists_opposite_primitive
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : B (K := K) 3 ⊓ O 3 ≤ D 3)
    {d : ℕ} (hd : 4 ≤ d) (hintegrate : OppositeIntegration (K := K) d)
    {h : StarTuple K} (hh : ∀ f, (h f).IsHomogeneous (d + 1))
    (hpartials : ∀ i : Fin 11, facePartial i h ∈ B d ⊔ O d) :
    ∃ p ∈ O (d + 1), h - p ∈ B (d + 1) := by
  obtain ⟨a, ha, hsym, hr⟩ := corrected_partials hcubic hd hpartials
  obtain ⟨p, hp, hpa⟩ := hintegrate a ha hsym
  refine ⟨p, hp, WitnessBoundary.mem_B_of_partials hW hd ?_ ?_⟩
  · intro f
    exact (hh f).sub (WitnessIntersection.homogeneous_of_mem_O hp f)
  · intro i
    change facePartial i (h - p) ∈ B d
    rw [map_sub, hpa i]
    exact hr i

/-- Design §5: homogeneous symbol prolongation at the actual witness,
conditional on W injectivity, cubic containment and opposite integration. -/
theorem symbolProlongation
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : B (K := K) 3 ⊓ O 3 ≤ D 3)
    {d : ℕ} (hd : 4 ≤ d) (hintegrate : OppositeIntegration (K := K) d)
    {h : StarTuple K} (hh : ∀ f, (h f).IsHomogeneous (d + 1))
    (hpartials : ∀ i : Fin 11, facePartial i h ∈ B d ⊔ O d) :
    h ∈ B (d + 1) ⊔ O (d + 1) := by
  obtain ⟨p, hp, hr⟩ := exists_opposite_primitive hW hcubic hd hintegrate hh hpartials
  exact Submodule.mem_sup.mpr ⟨h - p, hr, p, hp, sub_add_cancel h p⟩

/-- An explicit boundary-plus-opposite decomposition, in the same eight
global star slots as the input tuple. -/
theorem exists_boundary_add_opposite
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : B (K := K) 3 ⊓ O 3 ≤ D 3)
    {d : ℕ} (hd : 4 ≤ d) (hintegrate : OppositeIntegration (K := K) d)
    {h : StarTuple K} (hh : ∀ f, (h f).IsHomogeneous (d + 1))
    (hpartials : ∀ i : Fin 11, facePartial i h ∈ B d ⊔ O d) :
    ∃ b ∈ B (d + 1), ∃ p ∈ O (d + 1), b + p = h :=
  Submodule.mem_sup.mp (symbolProlongation hW hcubic hd hintegrate hh hpartials)

/-- Induction from degree four for any homogeneous family stable under
ordinary coordinate differentiation. Only the containment direction of the
degree-four certificate is required here. -/
theorem symbol_tail_le
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : B (K := K) 3 ⊓ O 3 ≤ D 3)
    (hintegrate : ∀ d, 4 ≤ d → OppositeIntegration (K := K) d)
    (Z : ℕ → Submodule K (StarTuple K))
    (homogeneous : ∀ d, 4 ≤ d → ∀ h ∈ Z d, ∀ f, (h f).IsHomogeneous d)
    (stable : ∀ d, 4 ≤ d → ∀ i h, h ∈ Z (d + 1) → facePartial i h ∈ Z d)
    (base : Z 4 ≤ B 4 ⊔ O 4) :
    ∀ d, 4 ≤ d → Z d ≤ B d ⊔ O d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact base
  | succ d hd ih =>
    intro h hh
    exact symbolProlongation hW hcubic hd (hintegrate d hd)
      (homogeneous (d + 1) (by omega) h hh)
      (fun i => ih (stable d hd i h hh))

/-- Equality in every degree at least four, when boundary and opposite
members already belong to the family and the fourth-degree spaces agree. -/
theorem symbol_tail_eq
    (hW : Function.Injective (JetRestriction.W (K := K)))
    (hcubic : B (K := K) 3 ⊓ O 3 ≤ D 3)
    (hintegrate : ∀ d, 4 ≤ d → OppositeIntegration (K := K) d)
    (Z : ℕ → Submodule K (StarTuple K))
    (homogeneous : ∀ d, 4 ≤ d → ∀ h ∈ Z d, ∀ f, (h f).IsHomogeneous d)
    (stable : ∀ d, 4 ≤ d → ∀ i h, h ∈ Z (d + 1) → facePartial i h ∈ Z d)
    (contained : ∀ d, 4 ≤ d → B d ⊔ O d ≤ Z d)
    (base : Z 4 = B 4 ⊔ O 4) :
    ∀ d, 4 ≤ d → Z d = B d ⊔ O d := by
  intro d hd
  exact le_antisymm
    (symbol_tail_le hW hcubic hintegrate Z homogeneous stable (le_of_eq base) d hd)
    (contained d hd)

end IntegrableSystems.Variational.VBKP.ConjH.WitnessCurl
