module

public import IntegrableSystems.Variational.VBKP.StencilExactnessSeries
public import IntegrableSystems.Variational.VBKP.ConjH.HomogeneousJets
public import IntegrableSystems.Variational.VBKP.ConjH.SquarePullbacks
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Polynomial coefficient exactness and the decimal-mask cube

This module specializes the committed coefficient contraction to homogeneous
polynomials. The extraction of a single polynomial jet ensures that the primitive
has the same degree, including degree zero. Locality is a condition on actual
monomial supports. The second half identifies the product-cube faces with the
increasing decimal-mask conventions of the Conjecture H design.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.AmbientExact

noncomputable section

open StencilExactnessSeries
open StencilExactnessSeries.IntervalFace
open scoped BigOperators

variable {K V : Type*} [Field K]

/-- Polynomial locality records every variable in every nonzero monomial. -/
def PolynomialSupported (s : Set V) (p : MvPolynomial V K) : Prop :=
  ∀ μ, p.coeff μ ≠ 0 → (↑μ.support : Set V) ⊆ s

/-- Monomial support locality is exactly containment of the polynomial variables. -/
theorem polynomialSupported_iff_vars (s : Set V) (p : MvPolynomial V K) :
    PolynomialSupported s p ↔ (↑p.vars : Set V) ⊆ s := by
  classical
  constructor
  · intro h v hv
    obtain ⟨μ, hμ, hvμ⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
    exact h μ (MvPolynomial.mem_support_iff.mp hμ) hvμ
  · intro h μ hμ v hv
    exact h ((MvPolynomial.mem_vars_iff_mem_support v).mpr
      ⟨μ, MvPolynomial.mem_support_iff.mpr hμ, hv⟩)

/-- Renaming introduces only variables in the specified coordinate image. -/
theorem polynomialSupported_rename {W : Type*} (f : W → V)
    (p : MvPolynomial W K) : PolynomialSupported (Set.range f) (p.rename f) := by
  rw [polynomialSupported_iff_vars]
  intro v hv
  obtain ⟨w, _, hw⟩ := MvPolynomial.mem_vars_rename f p hv
  exact ⟨w, hw⟩

/-- A local homogeneous polynomial has a homogeneous lift along any injective
coordinate parametrization of its support. -/
theorem exists_homogeneous_rename {W : Type*} (f : W → V)
    (hf : Function.Injective f) {p : MvPolynomial V K} {d : ℕ}
    (hp : p.IsHomogeneous d) (hl : PolynomialSupported (Set.range f) p) :
    ∃ q : MvPolynomial W K, q.IsHomogeneous d ∧ q.rename f = p := by
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range p f hf
    ((polynomialSupported_iff_vars _ _).mp hl)
  refine ⟨q, ?_, hq⟩
  exact (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff hf).mp (hq ▸ hp)

/-- Extracting a polynomial homogeneous block preserves coefficient locality. -/
theorem polynomialSupported_jet [Finite V] (s : Set V)
    (p : MvPowerSeries V K) (hp : Supported s p) (d : ℕ) :
    PolynomialSupported s (HomogeneousJets.jet d p) := by
  intro μ hμ
  apply hp μ
  intro hz
  exact hμ (by simp [HomogeneousJets.coeff_jet, hz])

/-- The cubical differential commutes with the polynomial inclusion into series. -/
theorem differential_coe (n : ℕ) (p : Face n → MvPolynomial V K) :
    differential n (fun f ↦ (p f : MvPowerSeries V K)) =
      fun f ↦ ((differential n p f : MvPolynomial V K) : MvPowerSeries V K) :=
  differential_map MvPolynomial.coeToMvPowerSeries.ringHom.toAddMonoidHom n p

/-- Homogeneous polynomial exactness on the supported cube. This uses the
coefficient contraction, then extracts precisely degree `d`; the output consists
of polynomials, with no completion or convergence assumption. -/
theorem homogeneous_polynomial_exact [Finite V] {n p : ℕ}
    (a : Fin n → V → Bool) (M : Face n → MvPolynomial V K) (d : ℕ)
    (hp : p + 1 < n) (hM : Pure (p + 1) M)
    (hl : ∀ f, PolynomialSupported (vertices a f) (M f))
    (hh : ∀ f, (M f).IsHomogeneous d) (hd : differential n M = 0) :
    ∃ m : Face n → MvPolynomial V K,
      Pure p m ∧ (∀ f, PolynomialSupported (vertices a f) (m f)) ∧
      (∀ f, (m f).IsHomogeneous d) ∧ differential n m = M := by
  have hs : Pure (p + 1) (fun f ↦ (M f : MvPowerSeries V K)) := by
    intro f hf
    change (M f : MvPowerSeries V K) = 0
    rw [hM f hf, MvPolynomial.coe_zero]
  have hds : differential n (fun f ↦ (M f : MvPowerSeries V K)) = 0 := by
    rw [differential_coe, hd]
    rfl
  obtain ⟨m, hm, hml, hmd, _⟩ := series_exact a
    (fun f ↦ (M f : MvPowerSeries V K)) hp hs hl hds
  refine ⟨fun f ↦ HomogeneousJets.jet d (m f), ?_, ?_,
    fun f ↦ HomogeneousJets.jet_homogeneous d (m f), ?_⟩
  · intro f hf
    change HomogeneousJets.jet d (m f) = 0
    rw [hm f hf, map_zero]
  · intro f
    exact polynomialSupported_jet _ _ (hml f) d
  · have he := differential_map (R := MvPowerSeries V K) (T := MvPolynomial V K)
      (HomogeneousJets.jet d).toAddMonoidHom n m
    change differential n (fun f ↦ (HomogeneousJets.jet d).toAddMonoidHom (m f)) = M
    rw [he, hmd]
    exact funext fun f ↦ HomogeneousJets.jet_coe (hh f)

/-- Four-dimensional cubical faces in the committed product representation. -/
abbrev CubeCell := Face 4

/-- Decimal-mask bit coordinates on the sixteen ambient variables. -/
def maskBits (i : Fin 4) (v : Fin 16) : Bool := v.val.testBit i.val

/-- The top cell of the oriented four-cube. -/
def topCell : CubeCell := (free, free, free, free, ())

/-- The eight three-faces in the design's `2*l+s` order. -/
def faceCell : Fin 8 → CubeCell :=
  ![(low, free, free, free, ()), (high, free, free, free, ()),
    (free, low, free, free, ()), (free, high, free, free, ()),
    (free, free, low, free, ()), (free, free, high, free, ()),
    (free, free, free, low, ()), (free, free, free, high, ())]

/-- The twenty-four squares, ordered exactly as `SquarePullbacks`. -/
def squareCell : Fin 24 → CubeCell :=
  ![(low, low, free, free, ()),
    (low, high, free, free, ()),
    (high, low, free, free, ()),
    (high, high, free, free, ()),
    (low, free, low, free, ()),
    (low, free, high, free, ()),
    (high, free, low, free, ()),
    (high, free, high, free, ()),
    (low, free, free, low, ()),
    (low, free, free, high, ()),
    (high, free, free, low, ()),
    (high, free, free, high, ()),
    (free, low, low, free, ()),
    (free, low, high, free, ()),
    (free, high, low, free, ()),
    (free, high, high, free, ()),
    (free, low, free, low, ()),
    (free, low, free, high, ()),
    (free, high, free, low, ()),
    (free, high, free, high, ()),
    (free, free, low, low, ()),
    (free, free, low, high, ()),
    (free, free, high, low, ()),
    (free, free, high, high, ())]

/-- Put eight values on three-faces and zero on all other cells. -/
def extendFaces {A : Type*} [Zero A] (L : Fin 8 → A) : CubeCell → A
  | (low, free, free, free, ()) => L 0
  | (high, free, free, free, ()) => L 1
  | (free, low, free, free, ()) => L 2
  | (free, high, free, free, ()) => L 3
  | (free, free, low, free, ()) => L 4
  | (free, free, high, free, ()) => L 5
  | (free, free, free, low, ()) => L 6
  | (free, free, free, high, ()) => L 7
  | _ => 0

/-- Each named face has exactly three free axes. -/
theorem faceCell_dimension (f : Fin 8) : dimension (faceCell f) = 3 := by
  fin_cases f <;> rfl

/-- Each named square has exactly two free axes. -/
theorem squareCell_dimension (q : Fin 24) : dimension (squareCell q) = 2 := by
  fin_cases q <;> rfl

/-- The eight named cells exhaust the cells of dimension three. -/
theorem faceCell_complete (c : CubeCell) (hc : dimension c = 3) :
    ∃ f, faceCell f = c := by
  revert c
  decide

/-- The twenty-four named cells exhaust the cells of dimension two. -/
theorem squareCell_complete (c : CubeCell) (hc : dimension c = 2) :
    ∃ q, squareCell q = c := by
  revert c
  decide

/-- The named three-faces have no repetitions. -/
theorem faceCell_injective : Function.Injective faceCell := by decide

/-- The named squares have no repetitions. -/
theorem squareCell_injective : Function.Injective squareCell := by decide

/-- Named face evaluation recovers the original eight values. -/
theorem extendFaces_apply {A : Type*} [Zero A] (L : Fin 8 → A) (f : Fin 8) :
    extendFaces L (faceCell f) = L f := by
  fin_cases f <;> rfl

/-- The extension vanishes away from degree three. -/
theorem extendFaces_pure {A : Type*} [CommRing A] (L : Fin 8 → A) :
    Pure 3 (extendFaces L) := by
  rintro ⟨a, b, c, e, u⟩ h
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp_all [dimension, extendFaces]

/-- The global four-variable parametrization of a square, using its first face. -/
def squareMask (q : Fin 24) (i : Fin 4) : Fin 16 :=
  MaskCharts.faceMask (SquarePullbacks.firstFace q)
    (SquarePullbacks.slotMask (SquarePullbacks.firstSlot q) i)

/-- Square coordinates are distinct ambient variables. -/
theorem squareMask_injective (q : Fin 24) : Function.Injective (squareMask q) :=
  (MaskCharts.faceMask_injective _).comp (SquarePullbacks.slotMask_injective _)

/-- The product-cube face vertices agree with the committed decimal-mask table. -/
theorem faceCell_vertices (f : Fin 8) :
    vertices maskBits (faceCell f) = Set.range (MaskCharts.faceMask f) := by
  ext v
  fin_cases f <;>
    simp only [faceCell, vertices, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_univ, Set.mem_range] <;> revert v <;> decide

/-- The product-cube square vertices agree with the common square parametrization. -/
theorem squareCell_vertices (q : Fin 24) :
    vertices maskBits (squareCell q) = Set.range (squareMask q) := by
  ext v
  fin_cases q <;>
    simp only [squareCell, vertices, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_univ, Set.mem_range] <;> revert v <;> decide

/-- Put the twenty-four square values on their cells and zero elsewhere. -/
def extendSquares {A : Type*} [Zero A] (m : Fin 24 → A) : CubeCell → A
  | (low, low, free, free, ()) => m 0
  | (low, high, free, free, ()) => m 1
  | (high, low, free, free, ()) => m 2
  | (high, high, free, free, ()) => m 3
  | (low, free, low, free, ()) => m 4
  | (low, free, high, free, ()) => m 5
  | (high, free, low, free, ()) => m 6
  | (high, free, high, free, ()) => m 7
  | (low, free, free, low, ()) => m 8
  | (low, free, free, high, ()) => m 9
  | (high, free, free, low, ()) => m 10
  | (high, free, free, high, ()) => m 11
  | (free, low, low, free, ()) => m 12
  | (free, low, high, free, ()) => m 13
  | (free, high, low, free, ()) => m 14
  | (free, high, high, free, ()) => m 15
  | (free, low, free, low, ()) => m 16
  | (free, low, free, high, ()) => m 17
  | (free, high, free, low, ()) => m 18
  | (free, high, free, high, ()) => m 19
  | (free, free, low, low, ()) => m 20
  | (free, free, low, high, ()) => m 21
  | (free, free, high, low, ()) => m 22
  | (free, free, high, high, ()) => m 23
  | _ => 0

/-- Named square evaluation recovers the original twenty-four values. -/
theorem extendSquares_apply {A : Type*} [Zero A] (m : Fin 24 → A) (q : Fin 24) :
    extendSquares m (squareCell q) = m q := by
  fin_cases q <;> rfl

/-- Every pure two-cochain is recovered from its twenty-four square entries. -/
theorem eq_extendSquares {A : Type*} [CommRing A] (m : CubeCell → A)
    (hm : Pure 2 m) : m = extendSquares (fun q ↦ m (squareCell q)) := by
  funext c
  by_cases hc : dimension c = 2
  · obtain ⟨q, rfl⟩ := squareCell_complete c hc
    exact (extendSquares_apply (fun q ↦ m (squareCell q)) q).symm
  · rw [hm c hc]
    rcases c with ⟨a, b, c, e, u⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      simp_all [dimension, extendSquares]

/-- The differential on three-faces is the signed sum at the top cell. -/
theorem differential_extendFaces {A : Type*} [CommRing A] (L : Fin 8 → A) :
    differential 4 (extendFaces L) = fun c ↦ if c = topCell then
      -L 0 + L 1 + L 2 - L 3 - L 4 + L 5 + L 6 - L 7 else 0 := by
  funext ⟨a, b, c, e, u⟩
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [differential, extendFaces, topCell]; abel

/-- Ambient eight-variable polynomial cochains. -/
abbrev FacePolynomials (K : Type*) [Field K] := Fin 8 → MvPolynomial (Fin 8) K

/-- Common four-variable polynomial potentials on the twenty-four squares. -/
abbrev SquarePolynomials (K : Type*) [Field K] := Fin 24 → MvPolynomial (Fin 4) K

/-- Signed summation in the full sixteen-variable ambient ring. -/
def signedSum (L : FacePolynomials K) : MvPolynomial (Fin 16) K :=
  ∑ f : Fin 8, MaskCharts.faceSign (K := K) f •
    MvPolynomial.rename (MaskCharts.faceMask f) (L f)

/-- The actual oriented square differential, retaining eight ambient face variables. -/
def D (m : SquarePolynomials K) (f : Fin 8) : MvPolynomial (Fin 8) K :=
  ∑ q : Fin 24,
    ((if f = SquarePullbacks.firstFace q then
      SquarePullbacks.slotSign (K := K) (SquarePullbacks.firstSlot q) •
        MvPolynomial.rename (SquarePullbacks.slotMask (SquarePullbacks.firstSlot q)) (m q)
      else 0) +
     (if f = SquarePullbacks.secondFace q then
      SquarePullbacks.slotSign (K := K) (SquarePullbacks.secondSlot q) •
        MvPolynomial.rename (SquarePullbacks.slotMask (SquarePullbacks.secondSlot q)) (m q)
      else 0))

/-- Sum of globally embedded square values incident to a given face. -/
def incidenceSum (m : Fin 24 → MvPolynomial (Fin 16) K) (f : Fin 8) :
    MvPolynomial (Fin 16) K :=
  ∑ q : Fin 24,
    ((if f = SquarePullbacks.firstFace q then
      SquarePullbacks.slotSign (K := K) (SquarePullbacks.firstSlot q) • m q else 0) +
     (if f = SquarePullbacks.secondFace q then
      SquarePullbacks.slotSign (K := K) (SquarePullbacks.secondSlot q) • m q else 0))

/-- The coefficient contraction's differential has exactly the design's local signs. -/
theorem differential_extendSquares (m : Fin 24 → MvPolynomial (Fin 16) K)
    (f : Fin 8) :
    differential 4 (extendSquares m) (faceCell f) = incidenceSum m f := by
  fin_cases f <;>
    simp [differential, extendSquares, faceCell, incidenceSum,
      SquarePullbacks.firstFace, SquarePullbacks.secondFace,
      SquarePullbacks.firstSlot, SquarePullbacks.secondSlot,
      SquarePullbacks.slotSign, Fin.sum_univ_succ] <;> abel

/-- An arbitrary pure square cochain uses the same concrete incidence formula. -/
theorem differential_pureSquares (m : CubeCell → MvPolynomial (Fin 16) K)
    (hm : Pure 2 m) (f : Fin 8) :
    differential 4 m (faceCell f) = incidenceSum (fun q ↦ m (squareCell q)) f := by
  conv_lhs => rw [eq_extendSquares m hm]
  exact differential_extendSquares _ f

/-- Renaming a local square into either face gives the same global polynomial. -/
theorem rename_square_second (q : Fin 24) (p : MvPolynomial (Fin 4) K) :
    MvPolynomial.rename (MaskCharts.faceMask (SquarePullbacks.secondFace q))
      (MvPolynomial.rename (SquarePullbacks.slotMask (SquarePullbacks.secondSlot q)) p) =
        MvPolynomial.rename (squareMask q) p := by
  rw [MvPolynomial.rename_rename]
  exact congrArg (fun e ↦ MvPolynomial.rename e p)
    (funext fun i ↦ (SquarePullbacks.square_masks_agree q i).symm)

/-- Global embedding of the concrete differential is the incidence sum of
common square polynomials. No restriction to an on-shell chart occurs here. -/
theorem rename_D (m : SquarePolynomials K) (f : Fin 8) :
    MvPolynomial.rename (MaskCharts.faceMask f) (D m f) =
      incidenceSum (fun q ↦ MvPolynomial.rename (squareMask q) (m q)) f := by
  classical
  simp only [D, incidenceSum, map_sum, map_add]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : f = SquarePullbacks.firstFace q
  · subst f
    simp only [ite_true, SquarePullbacks.incident_faces_ne q,
      ite_false, map_zero, add_zero, map_smul]
    rw [MvPolynomial.rename_rename]
    rfl
  · by_cases h' : f = SquarePullbacks.secondFace q
    · subst f
      simp only [h, ite_false, ite_true, map_zero, zero_add, map_smul]
      rw [rename_square_second]
    · simp [h, h']

/-- Every actual ambient square boundary has zero signed ambient sum. -/
theorem signedSum_D (m : SquarePolynomials K) : signedSum (D m) = 0 := by
  classical
  simp only [signedSum, rename_D, incidenceSum, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro q _
  simp only [smul_add, smul_ite, smul_zero, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [smul_smul, smul_smul, ← add_smul, SquarePullbacks.incidence_pairing, zero_smul]

/-- The concrete square differential preserves homogeneous degree componentwise. -/
theorem D_homogeneous {d : ℕ} {m : SquarePolynomials K}
    (hm : ∀ q, (m q).IsHomogeneous d) (f : Fin 8) : (D m f).IsHomogeneous d := by
  classical
  unfold D
  apply MvPolynomial.IsHomogeneous.sum
  intro q _
  apply MvPolynomial.IsHomogeneous.add
  · split_ifs
    · exact (MvPolynomial.homogeneousSubmodule (Fin 8) K d).smul_mem _
        (hm q).rename_isHomogeneous
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · split_ifs
    · exact (MvPolynomial.homogeneousSubmodule (Fin 8) K d).smul_mem _
        (hm q).rename_isHomogeneous
    · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- The signed sum is the top differential of the globally renamed face tuple. -/
theorem differential_ambientFaces (L : FacePolynomials K)
    (hL : signedSum L = 0) :
    differential 4 (extendFaces (fun f ↦
      MvPolynomial.rename (MaskCharts.faceMask f) (L f))) = 0 := by
  rw [differential_extendFaces]
  have htop :
      -(MvPolynomial.rename (MaskCharts.faceMask 0) (L 0)) +
      MvPolynomial.rename (MaskCharts.faceMask 1) (L 1) +
      MvPolynomial.rename (MaskCharts.faceMask 2) (L 2) -
      MvPolynomial.rename (MaskCharts.faceMask 3) (L 3) -
      MvPolynomial.rename (MaskCharts.faceMask 4) (L 4) +
      MvPolynomial.rename (MaskCharts.faceMask 5) (L 5) +
      MvPolynomial.rename (MaskCharts.faceMask 6) (L 6) -
      MvPolynomial.rename (MaskCharts.faceMask 7) (L 7) = 0 := by
    simpa [signedSum, MaskCharts.faceSign, Fin.sum_univ_succ, sub_eq_add_neg,
      add_assoc] using hL
  funext c
  simp only [htop, ite_self, Pi.zero_apply]

/-- Ambient polynomial exactness in every homogeneous degree. The hypothesis
is the actual signed sum in sixteen independent variables, and the conclusion
uses the actual four-variable square rename in each of its two incident faces.
All eight input polynomials and all twenty-four potentials have degree `d`. -/
theorem homogeneous_ambient_exact (d : ℕ) (L : FacePolynomials K)
    (hh : ∀ f, (L f).IsHomogeneous d) (hL : signedSum L = 0) :
    ∃ m : SquarePolynomials K,
      (∀ q, (m q).IsHomogeneous d) ∧ ∀ f, D m f = L f := by
  let M : CubeCell → MvPolynomial (Fin 16) K :=
    extendFaces (fun f ↦ MvPolynomial.rename (MaskCharts.faceMask f) (L f))
  have hlocal : ∀ c, PolynomialSupported (vertices maskBits c) (M c) := by
    intro c
    by_cases hc : dimension c = 3
    · obtain ⟨f, rfl⟩ := faceCell_complete c hc
      dsimp only [M]
      rw [extendFaces_apply, faceCell_vertices]
      exact polynomialSupported_rename _ _
    · have hz : M c = 0 := extendFaces_pure _ c hc
      rw [hz]
      intro μ hμ
      exact (hμ (by simp)).elim
  have hhom : ∀ c, (M c).IsHomogeneous d := by
    intro c
    by_cases hc : dimension c = 3
    · obtain ⟨f, rfl⟩ := faceCell_complete c hc
      dsimp only [M]
      rw [extendFaces_apply]
      exact (hh f).rename_isHomogeneous
    · rw [show M c = 0 from extendFaces_pure _ c hc]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  obtain ⟨P, hPpure, hPlocal, hPhom, hPd⟩ := homogeneous_polynomial_exact maskBits M d
    (p := 2) (by decide) (extendFaces_pure _) hlocal hhom (differential_ambientFaces L hL)
  have hlift (q : Fin 24) : ∃ p : MvPolynomial (Fin 4) K,
      p.IsHomogeneous d ∧ MvPolynomial.rename (squareMask q) p = P (squareCell q) := by
    apply exists_homogeneous_rename (squareMask q) (squareMask_injective q)
      (hPhom (squareCell q))
    rw [← squareCell_vertices]
    exact hPlocal (squareCell q)
  choose m hm hrename using hlift
  refine ⟨m, hm, fun f ↦ ?_⟩
  apply MvPolynomial.rename_injective _ (MaskCharts.faceMask_injective f)
  rw [rename_D]
  simp_rw [hrename]
  rw [← differential_pureSquares P hPpure f, hPd]
  exact extendFaces_apply _ f

/-- Kernel equals square image in the exact decimal-mask representations.
This equivalence includes degree zero and requires no geometric assumptions. -/
theorem signedSum_eq_zero_iff (d : ℕ) (L : FacePolynomials K)
    (hh : ∀ f, (L f).IsHomogeneous d) :
    signedSum L = 0 ↔ ∃ m : SquarePolynomials K,
      (∀ q, (m q).IsHomogeneous d) ∧ ∀ f, D m f = L f := by
  constructor
  · exact homogeneous_ambient_exact d L hh
  · rintro ⟨m, _, hm⟩
    have he : D m = L := funext hm
    rw [← he]
    exact signedSum_D m

/-- Equality of the homogeneous ambient kernel and the signed square image,
as actual sets of eight tuples of eight-variable polynomials. -/
theorem ambientKernel_eq_squareImage (d : ℕ) :
    {L : FacePolynomials K | (∀ f, (L f).IsHomogeneous d) ∧ signedSum L = 0} =
      {L : FacePolynomials K | ∃ m : SquarePolynomials K,
        (∀ q, (m q).IsHomogeneous d) ∧ D m = L} := by
  ext L
  constructor
  · rintro ⟨hh, hL⟩
    obtain ⟨m, hm, hD⟩ := homogeneous_ambient_exact d L hh hL
    exact ⟨m, hm, funext hD⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨D_homogeneous hm, signedSum_D m⟩

end

end IntegrableSystems.Variational.VBKP.ConjH.AmbientExact
