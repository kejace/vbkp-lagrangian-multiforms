module

public import IntegrableSystems.Variational.VBKP.SymbolBaseBridge
public import IntegrableSystems.Variational.VBKP.FormalCornerBridges

/-!
# Miwa formal rigidity from the proved quadratic symbol

The quadratic symbol certificate uses binary cube labels. The formal cell uses
local slots, with slots 3 and 4 interchanged. We identify the six face sets and
transport the coefficients and variables of polynomial one-forms together.
This discharges the quadratic-base input of the existing formal rigidity proofs.

The corner theorem still assumes face coordinates, solution charts, corner
locality, corner equations, and square-chart descent. These are explicit
geometric inputs; this module does not construct charts or prove convergence.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace FormalCell
namespace SlotTransport

open MvPolynomial Finset

variable {K : Type*} [Field K]

/-- Local slots become binary vertex labels by interchanging 3 and 4. -/
def slotEquiv : Fin 8 ≃ Fin 8 := Equiv.swap 3 4

/-- The slot permutation is its own inverse. -/
theorem slotEquiv_involutive (v : Fin 8) : slotEquiv (slotEquiv v) = v := by
  exact Equiv.swap_apply_self 3 4 v

/-- The binary face order lists the six local square supports. -/
def localFace (f : Fin 6) : Face :=
  ⟨![{0, 2, 3, 6}, {1, 4, 5, 7}, {0, 1, 3, 5},
      {2, 4, 6, 7}, {0, 1, 2, 4}, {3, 5, 6, 7}] f,
    by fin_cases f <;> decide⟩

/-- No local square is omitted or repeated by the binary face order. -/
theorem localFace_bijective : Function.Bijective localFace := by
  decide +kernel

/-- Index equivalence between binary faces and the formal cell's square subtype. -/
def faceEquiv : Fin 6 ≃ Face := Equiv.ofBijective localFace localFace_bijective

/-- Membership in each local square agrees with binary membership after relabelling. -/
theorem face_membership (f : Fin 6) (v : Fin 8) :
    v ∈ faceSet (faceEquiv f) ↔ slotEquiv v ∈ UniversalSymbol.cubeFaces f := by
  change v ∈ (localFace f).val ↔
    cubeBit (slotEquiv v).val (f.val / 2) = f.val % 2
  fin_cases f <;> fin_cases v <;> decide

/-- The face identification as an equality of preimages of sets. -/
theorem faceSet_eq_preimage (f : Fin 6) :
    faceSet (faceEquiv f) = slotEquiv ⁻¹' UniversalSymbol.cubeFaces f := by
  ext v
  exact face_membership f v

/-- Rename polynomial variables and relabel the covector coefficient index together. -/
def relabel (e : Fin 8 ≃ Fin 8) (p : Fin 8 → TriplePoly K) :
    Fin 8 → TriplePoly K :=
  fun v ↦ MvPolynomial.rename e (p (e.symm v))

/-- At the image vertex, relabelling selects the original coefficient. -/
@[simp] theorem relabel_apply (e : Fin 8 ≃ Fin 8) (p : Fin 8 → TriplePoly K)
    (v : Fin 8) : relabel e p (e v) = MvPolynomial.rename e (p v) := by
  simp [relabel]

/-- A coordinate change followed by its inverse restores the entire one-form. -/
theorem relabel_symm (e : Fin 8 ≃ Fin 8) (p : Fin 8 → TriplePoly K) :
    relabel e.symm (relabel e p) = p := by
  funext v
  simp [relabel, rename_rename]

/-- Partial derivatives commute with a bijective variable renaming. -/
theorem pderiv_relabel (e : Fin 8 ≃ Fin 8) (P : TriplePoly K) (i : Fin 8) :
    pderiv (e i) (MvPolynomial.rename e P) = MvPolynomial.rename e (pderiv i P) := by
  exact pderiv_rename e.injective i P

/-- The exterior derivative transforms by the same variable and coefficient relabelling. -/
theorem exterior_relabel (e : Fin 8 ≃ Fin 8) (p : Fin 8 → TriplePoly K)
    (i j : Fin 8) :
    octExterior (relabel e p) (e i) (e j) =
      MvPolynomial.rename e (octExterior p i j) := by
  simp only [octExterior, relabel_apply, pderiv_relabel, map_sub]

/-- Renaming is injective, so ambient closedness is reflected by relabelling. -/
theorem exterior_zero_iff (e : Fin 8 ≃ Fin 8) (p : Fin 8 → TriplePoly K) :
    (∀ i j, octExterior (relabel e p) i j = 0) ↔
      ∀ i j, octExterior p i j = 0 := by
  constructor
  · intro h i j
    apply MvPolynomial.rename_injective e e.injective
    simpa only [exterior_relabel, map_zero] using h (e i) (e j)
  · intro h i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [exterior_relabel, h, map_zero]

/-- The uniform normal coordinate is invariant under any permutation of vertices. -/
theorem rename_uniform_normal (e : Fin 8 ≃ Fin 8) :
    MvPolynomial.rename e (octNormal (1 : Fin 8 → K)) = octNormal (1 : Fin 8 → K) := by
  simp only [octNormal, Pi.one_apply, map_one, one_mul, map_sum, rename_X]
  exact e.sum_comp (fun i ↦ (X i : TriplePoly K))

/-- Algebraic closedness on the uniform-normal hyperplane survives a vertex permutation.
The witnesses for the normal wedge and normal multiple are both renamed explicitly. -/
theorem closedOn_relabel (e : Fin 8 ≃ Fin 8) {p : Fin 8 → TriplePoly K}
    (hc : UniversalSymbol.ClosedOn 1 p) : UniversalSymbol.ClosedOn 1 (relabel e p) := by
  obtain ⟨α, β, h⟩ := hc
  refine ⟨relabel e α,
    fun i j ↦ MvPolynomial.rename e (β (e.symm i) (e.symm j)), ?_⟩
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [exterior_relabel, h]
  simp only [map_add, map_sub, map_mul, rename_C, rename_uniform_normal,
    relabel_apply, Equiv.symm_apply_apply, Pi.one_apply]

/-- Independence from variables outside a face is transported by bijective renaming. -/
theorem onFace_relabel (e : Fin 8 ≃ Fin 8) (S : Set (Fin 8))
    {P : TriplePoly K} (hP : UniversalSymbol.OnFace S P) :
    UniversalSymbol.OnFace (e.symm ⁻¹' S) (MvPolynomial.rename e P) := by
  intro j hj
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [pderiv_relabel, hP j (by simpa using hj), map_zero]

/-- A sum of homogeneous local square forms becomes a sum of binary square forms.
Both face indexing and covector indexing are changed; no support summand is discarded. -/
theorem supported_to_binary {d : ℕ} {p : Fin 8 → TriplePoly K}
    (hp : UniversalSymbol.Supported faceSet d p) :
    UniversalSymbol.Supported UniversalSymbol.cubeFaces d (relabel slotEquiv p) := by
  obtain ⟨q, hq, hs⟩ := hp
  refine ⟨fun f v ↦ MvPolynomial.rename slotEquiv (q (faceEquiv f) (slotEquiv.symm v)),
    ?_, ?_⟩
  · intro v
    simp only [relabel, hq, map_sum]
    exact (faceEquiv.sum_comp
      (fun f ↦ MvPolynomial.rename slotEquiv (q f (slotEquiv.symm v)))).symm
  · intro f v
    dsimp only
    refine ⟨(hs (faceEquiv f) (slotEquiv.symm v)).1.rename_isHomogeneous, ?_, ?_⟩
    · intro hv
      rw [(hs (faceEquiv f) (slotEquiv.symm v)).2.1 (by
        intro hm
        exact hv (by simpa using (face_membership f (slotEquiv.symm v)).mp hm)), map_zero]
    · intro j hj
      obtain ⟨j, rfl⟩ := slotEquiv.surjective j
      rw [pderiv_relabel, (hs (faceEquiv f) (slotEquiv.symm v)).2.2 j (by
        intro hm
        exact hj ((face_membership f j).mp hm)), map_zero]

end SlotTransport

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field, every homogeneous quadratic one-form supported
on the six local slot squares and algebraically closed on the uniform-normal
hyperplane has zero ambient curl. This is the quadratic-base hypothesis required
by `miwa_formal_rigidity`, discharged using the binary cube symbol certificate. -/
theorem quadratic_base_unconditional (q : Fin 8 → TriplePoly K)
    (hq : UniversalSymbol.Supported faceSet 2 q) (hc : UniversalSymbol.ClosedOn 1 q) :
    ∀ i j, octExterior q i j = 0 := by
  apply (SlotTransport.exterior_zero_iff SlotTransport.slotEquiv q).mp
  exact UniversalSymbol.SymbolBaseBridge.cube_quadratic_base 1 (fun _ ↦ one_ne_zero)
    (SlotTransport.relabel SlotTransport.slotEquiv q)
    (SlotTransport.supported_to_binary hq)
    (SlotTransport.closedOn_relabel SlotTransport.slotEquiv hc)

/-- Over a characteristic-zero field, a supported formal one-form closed on a
normalized formal Miwa hypersurface with all four Hessian parameters nonzero is
the ambient gradient of a formal potential supported on the six square faces.
No polynomial-base hypothesis is needed. Normalization, support, and formal
closedness are explicit hypotheses; no analytic convergence is asserted. -/
theorem miwa_formal_rigidity_unconditional {F : Series K} {p : Fin 8 → Series K}
    (k : Fin 4 → K) (hk : ∀ i, k i ≠ 0) (hF : Normalized F (tripleMiwaH k))
    (hp : Supported p) (hc : Closed F p) :
    ∃ M : Series K, Potential M ∧ ∀ v, MvPowerSeries.pderiv v M = p v := by
  exact miwa_formal_rigidity k hk hF hp hc quadratic_base_unconditional

end FormalCell

open FormalCorner MvPowerSeries in
/-- Formal Miwa corner rigidity over a characteristic-zero field, with the
quadratic symbol base and inverse chain rule proved internally. Given normalized
Miwa data, face coordinates, solution charts, corner locality, the sixteen corner
equations, and `SquareChartDescent`, the eight densities are a single supported
formal two-cochain boundary plus face constants and multiples of face-equation
squares. Chart construction, square-chart descent, and analytic convergence are
not conclusions of this theorem. -/
theorem formalBKP_miwa_corner_no_go'' {K : Type*} [Field K] [CharZero K]
    (D : MiwaData K) (A : FaceCoordinates K) (T : StarCharts D A)
    (L : Fin 8 → FormalCell.Series K)
    (hlocal : CornerLocality D A T L) (hcorner : CornerEquations D A T L)
    (hdescent : SquareChartDescent D A T) :
    ∃ (m : TwoFace → Ambient K) (c : Fin 8 → K) (g : Fin 8 → FormalCell.Series K),
      (∀ q, StencilExactnessSeries.Supported (twoFaceVertices q) (m q)) ∧
      ∀ f, A.embed f (L f) =
        StencilExactnessSeries.boundaryTwo (K := K) m (facet f) + C (c f) +
          (A.embed f (D.equation f)) ^ 2 * A.embed f (g f) := by
  exact formalBKP_miwa_corner_no_go' D A T L hlocal hcorner hdescent
    FormalCell.quadratic_base_unconditional

end IntegrableSystems.Variational.VBKP
