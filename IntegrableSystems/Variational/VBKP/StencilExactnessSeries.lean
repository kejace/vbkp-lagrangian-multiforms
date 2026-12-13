module

public import IntegrableSystems.Variational.VBKP.StencilExactness
public import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Formal series on cubical stencils

Faces are products of the two endpoints and the interval. The differential is
the tensor differential of `a ↦ a₁ - a₀`; a fixed coordinate precedes the
remaining coordinates. All maps preserve individual vertex monomials.

Locality means that every variable occurring in a nonzero coefficient belongs
to the face. The coefficient complex for a nonempty monomial support contracts
at the first coordinate constant on that support. If every coordinate varies,
only the top cell can carry that coefficient. The empty support gives the
ordinary cubical complex, whose degree-zero kernel consists of constants.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.Variational.VBKP
namespace StencilExactnessSeries

open Finset

/-- The two endpoints and the free interval coordinate. -/
inductive IntervalFace
  | low | high | free
  deriving DecidableEq

open IntervalFace

@[simp] theorem low_beq_high : (low == high) = false := by decide

instance : Fintype IntervalFace := ⟨{low, high, free}, by intro s; cases s <;> simp⟩

/-- All faces of the `n`-cube, including its vertices and its top cell. -/
abbrev Face : ℕ → Type
  | 0 => Unit
  | n + 1 => IntervalFace × Face n

instance (n : ℕ) : Fintype (Face n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (IntervalFace × Face n))

instance (n : ℕ) : DecidableEq (Face n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact inferInstanceAs (DecidableEq (IntervalFace × Face n))

/-- The geometric dimension of a face. -/
def dimension : {n : ℕ} → Face n → ℕ
  | 0, _ => 0
  | _ + 1, (s, f) => dimension f + if s = free then 1 else 0

/-- A face is specified by the Boolean coordinate functions of the ambient vertices. -/
def vertices {V : Type*} : {n : ℕ} → (Fin n → V → Bool) → Face n → Set V
  | 0, _, _ => Set.univ
  | _ + 1, a, (s, f) => vertices (fun i ↦ a i.succ) f ∩
      {v | s = free ∨ a 0 v = (s == high)}

variable {R V : Type*} [CommRing R]

/-- Cochains represented on all faces, zero away from the indicated degree. -/
def Pure {n : ℕ} (p : ℕ) (c : Face n → R) : Prop :=
  ∀ f, dimension f ≠ p → c f = 0

/-- Coefficient locality for a prescribed set of vertices. -/
def Local {n : ℕ} (a : Fin n → V → Bool) (S : Set V) (c : Face n → R) : Prop :=
  ∀ f, c f ≠ 0 → S ⊆ vertices a f

/-- Signed restriction differential on the product cube. In the free coordinate
the endpoint difference precedes the negative differential in the other axes. -/
def differential : (n : ℕ) → (Face n → R) → Face n → R
  | 0, _ => 0
  | n + 1, c => fun (s, f) ↦ match s with
      | low => differential n (fun g ↦ c (low, g)) f
      | high => differential n (fun g ↦ c (high, g)) f
      | free => c (high, f) - c (low, f) - differential n (fun g ↦ c (free, g)) f

@[simp] theorem differential_zero (n : ℕ) : differential n (0 : Face n → R) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ⟨s, f⟩
    cases s with
    | low => exact congrFun ih f
    | high => exact congrFun ih f
    | free =>
      change 0 - 0 - differential n 0 f = 0
      rw [ih]
      simp

theorem differential_add (n : ℕ) (c e : Face n → R) :
    differential n (c + e) = differential n c + differential n e := by
  induction n with
  | zero => simp [differential]
  | succ n ih =>
    funext ⟨s, f⟩
    cases s <;> simp only [differential, Pi.add_apply]
    · exact congrFun (ih _ _) f
    · exact congrFun (ih _ _) f
    · rw [show (fun g ↦ c (free, g) + e (free, g)) =
          (fun g ↦ c (free, g)) + (fun g ↦ e (free, g)) from rfl, ih]
      simp only [Pi.add_apply]
      abel

theorem differential_neg (n : ℕ) (c : Face n → R) :
    differential n (-c) = -differential n c := by
  have h := differential_add n c (-c)
  rw [add_neg_cancel, differential_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem differential_sub (n : ℕ) (c e : Face n → R) :
    differential n (c - e) = differential n c - differential n e := by
  simp only [sub_eq_add_neg, differential_add, differential_neg]

/-- The signed restriction differential squares to zero in every dimension. -/
theorem differential_squared (n : ℕ) (c : Face n → R) :
    differential n (differential n c) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ⟨s, f⟩
    cases s <;> simp only [differential]
    · exact congrFun (ih _) f
    · exact congrFun (ih _) f
    · change differential n (fun g ↦ c (high, g)) f -
          differential n (fun g ↦ c (low, g)) f -
          differential n ((fun g ↦ c (high, g)) - (fun g ↦ c (low, g)) -
            differential n (fun g ↦ c (free, g))) f = 0
      rw [differential_sub, differential_sub, ih]
      simp

private theorem pure_slice {n p : ℕ} {c : Face (n + 1) → R}
    (h : Pure p c) (s : IntervalFace) :
    Pure p (fun f ↦ c (s, f)) ∨ s = free := by
  cases s with
  | low => exact Or.inl (fun f hf ↦ h (low, f) (by simpa [dimension] using hf))
  | high => exact Or.inl (fun f hf ↦ h (high, f) (by simpa [dimension] using hf))
  | free => exact Or.inr rfl

private theorem pure_free {n p : ℕ} {c : Face (n + 1) → R}
    (h : Pure (p + 1) c) : Pure p (fun f ↦ c (free, f)) := by
  intro f hf
  apply h (free, f)
  simpa [dimension] using hf

private theorem pure_zero_free {n : ℕ} {c : Face (n + 1) → R}
    (h : Pure 0 c) : (fun f ↦ c (free, f)) = 0 := by
  funext f
  exact h (free, f) (by simp [dimension])

private theorem local_slice {n : ℕ} {a : Fin (n + 1) → V → Bool} {S : Set V}
    {c : Face (n + 1) → R} (h : Local a S c) (s : IntervalFace) :
    Local (fun i ↦ a i.succ) S (fun f ↦ c (s, f)) :=
  fun f hf _ hv ↦ (h (s, f) hf hv).1

private theorem local_endpoint_zero {n : ℕ} {a : Fin (n + 1) → V → Bool}
    {S : Set V} {c : Face (n + 1) → R} (h : Local a S c)
    (s : IntervalFace) (hs : s ≠ free) (hn : ¬ ∀ v ∈ S, a 0 v = (s == high)) :
    (fun f ↦ c (s, f)) = 0 := by
  funext f
  by_contra hc
  exact hn (fun v hv ↦ ((h (s, f) hc hv).2).resolve_left hs)

/-- The differential increases the geometric degree by one. -/
theorem differential_pure {n p : ℕ} {c : Face n → R} (h : Pure p c) :
    Pure (p + 1) (differential n c) := by
  induction n generalizing p with
  | zero => simp [Pure, differential]
  | succ n ih =>
    rintro ⟨s, f⟩ hf
    cases s with
    | low =>
      exact ih ((pure_slice h low).resolve_right (by decide)) f
        (by simpa [dimension] using hf)
    | high =>
      exact ih ((pure_slice h high).resolve_right (by decide)) f
        (by simpa [dimension] using hf)
    | free =>
      simp only [differential]
      rw [h (high, f) (by simpa [dimension] using hf),
        h (low, f) (by simpa [dimension] using hf)]
      cases p with
      | zero => rw [pure_zero_free h, differential_zero]; simp
      | succ p => rw [ih (pure_free h) f (by simpa [dimension] using hf)]; simp

/-- The differential preserves the prescribed vertex support. -/
theorem differential_local {n : ℕ} {a : Fin n → V → Bool} {S : Set V}
    {c : Face n → R} (h : Local a S c) : Local a S (differential n c) := by
  induction n with
  | zero => simp [Local, differential]
  | succ n ih =>
    rintro ⟨s, f⟩ hf v hv
    cases s with
    | low =>
      refine ⟨ih (local_slice h low) f hf hv, ?_⟩
      by_contra hn
      have hz := local_endpoint_zero h low (by decide) (fun ha ↦ hn (Or.inr (ha v hv)))
      simp [differential, hz] at hf
    | high =>
      refine ⟨ih (local_slice h high) f hf hv, ?_⟩
      by_contra hn
      have hz := local_endpoint_zero h high (by decide) (fun ha ↦ hn (Or.inr (ha v hv)))
      simp [differential, hz] at hf
    | free =>
      refine ⟨?_, Or.inl rfl⟩
      by_contra hn
      have hl : c (low, f) = 0 := by
        by_contra hc; exact hn ((h (low, f) hc hv).1)
      have hh : c (high, f) = 0 := by
        by_contra hc; exact hn ((h (high, f) hc hv).1)
      have ht : differential n (fun g ↦ c (free, g)) f = 0 := by
        by_contra hc; exact hn (ih (local_slice h free) f hc hv)
      simp [differential, hl, hh, ht] at hf

/-- Degree one below `p`, including the zero group when `p = 0`. -/
def LowerPure {n : ℕ} (p : ℕ) (c : Face n → R) : Prop :=
  ∀ f, dimension f + 1 ≠ p → c f = 0

private def join {n : ℕ} (l h t : Face n → R) : Face (n + 1) → R
  | (low, f) => l f
  | (high, f) => h f
  | (free, f) => t f

private theorem local_join {n : ℕ} {a : Fin (n + 1) → V → Bool} {S : Set V}
    {l h t : Face n → R}
    (hl : Local (fun i ↦ a i.succ) S l) (hh : Local (fun i ↦ a i.succ) S h)
    (ht : Local (fun i ↦ a i.succ) S t)
    (el : l = 0 ∨ ∀ v ∈ S, a 0 v = false)
    (eh : h = 0 ∨ ∀ v ∈ S, a 0 v = true) : Local a S (join l h t) := by
  rintro ⟨s, f⟩ hf v hv
  cases s with
  | low =>
    refine ⟨hl f hf hv, Or.inr ?_⟩
    rcases el with rfl | el
    · exact (hf rfl).elim
    · exact el v hv
  | high =>
    refine ⟨hh f hf hv, Or.inr ?_⟩
    rcases eh with rfl | eh
    · exact (hf rfl).elim
    · exact eh v hv
  | free => exact ⟨ht f hf hv, Or.inl rfl⟩

private theorem local_zero {n : ℕ} (a : Fin n → V → Bool) (S : Set V) :
    Local a S (0 : Face n → R) := by simp [Local]

private theorem local_neg {n : ℕ} {a : Fin n → V → Bool} {S : Set V}
    {c : Face n → R} (h : Local a S c) : Local a S (-c) := by
  intro f hf
  exact h f (by simpa using hf)

private theorem closed_slices {n : ℕ} {c : Face (n + 1) → R}
    (h : differential (n + 1) c = 0) :
    differential n (fun f ↦ c (low, f)) = 0 ∧
    differential n (fun f ↦ c (high, f)) = 0 ∧
    (fun f ↦ c (high, f)) - (fun f ↦ c (low, f)) =
      differential n (fun f ↦ c (free, f)) := by
  refine ⟨funext (fun f ↦ congrFun h (low, f)),
    funext (fun f ↦ congrFun h (high, f)), ?_⟩
  funext f
  exact sub_eq_zero.mp (congrFun h (free, f))

/-- A nonempty vertex support has no cohomology strictly below the top degree.
The primitive is supported on the same vertices and lowers face dimension by one.
No condition on the coefficient ring beyond a commutative ring is required. -/
theorem coefficient_exact_nonempty {n p : ℕ} (a : Fin n → V → Bool)
    (S : Set V) (hS : S.Nonempty) (c : Face n → R) (hp : p < n)
    (hc : Pure p c) (hl : Local a S c) (hd : differential n c = 0) :
    ∃ m, LowerPure p m ∧ Local a S m ∧ differential n m = c := by
  classical
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    have ht := local_slice hl free
    have he := (closed_slices hd).2.2
    by_cases h0 : ∀ v ∈ S, a 0 v = false
    · have h1 : ¬ ∀ v ∈ S, a 0 v = true := by
        obtain ⟨v, hv⟩ := hS
        intro h1
        exact Bool.false_ne_true ((h0 v hv).symm.trans (h1 v hv))
      have hz := local_endpoint_zero hl high (by decide) h1
      refine ⟨join (-(fun f ↦ c (free, f))) 0 0, ?_,
        local_join (local_neg ht) (local_zero _ _) (local_zero _ _) (Or.inr h0)
          (Or.inl rfl), ?_⟩
      · rintro ⟨s, f⟩ hf
        cases s with
        | low => change -c (free, f) = 0; rw [hc (free, f) (by simpa [dimension] using hf), neg_zero]
        | high => rfl
        | free => rfl
      · funext ⟨s, f⟩
        cases s with
        | low =>
          change differential n (-(fun g ↦ c (free, g))) f = c (low, f)
          rw [differential_neg, ← he, hz]
          simp
        | high => change differential n 0 f = c (high, f); rw [differential_zero, ← hz]
        | free =>
          simp only [differential, join]
          change _ - _ - differential n 0 f = _
          rw [differential_zero]
          simp
    · by_cases h1 : ∀ v ∈ S, a 0 v = true
      · have hz := local_endpoint_zero hl low (by decide) h0
        refine ⟨join 0 (fun f ↦ c (free, f)) 0, ?_,
          local_join (local_zero _ _) ht (local_zero _ _) (Or.inl rfl) (Or.inr h1), ?_⟩
        · rintro ⟨s, f⟩ hf
          cases s with
          | low => rfl
          | high => exact hc (free, f) (by simpa [dimension] using hf)
          | free => rfl
        · funext ⟨s, f⟩
          cases s with
          | low => change differential n 0 f = c (low, f); rw [differential_zero, ← hz]
          | high => change differential n (fun g ↦ c (free, g)) f = c (high, f)
                    rw [← he, hz]; simp
          | free =>
            simp only [differential, join]
            change _ - _ - differential n 0 f = _
            rw [differential_zero]
            simp
      · have hz0 := local_endpoint_zero hl low (by decide) h0
        have hz1 := local_endpoint_zero hl high (by decide) h1
        cases p with
        | zero =>
          have hzt := pure_zero_free hc
          have hz : c = 0 := by
            funext ⟨s, f⟩
            cases s
            · exact congrFun hz0 f
            · exact congrFun hz1 f
            · exact congrFun hzt f
          exact ⟨0, by simp [LowerPure], local_zero _ _, by rw [differential_zero, hz]⟩
        | succ p =>
          obtain ⟨m, hm, hml, hmd⟩ := ih (fun i ↦ a i.succ) (fun f ↦ c (free, f))
            (by omega) (pure_free hc) ht (by rw [← he, hz0, hz1, sub_self])
          refine ⟨join 0 0 (-m), ?_, local_join (local_zero _ _) (local_zero _ _)
            (local_neg hml) (Or.inl rfl) (Or.inl rfl), ?_⟩
          · rintro ⟨s, f⟩ hf
            cases s with
            | low => rfl
            | high => rfl
            | free => change -m f = 0; rw [hm f (by simpa [dimension, Nat.add_assoc] using hf), neg_zero]
          · funext ⟨s, f⟩
            cases s with
            | low => change differential n 0 f = c (low, f); rw [differential_zero, ← hz0]
            | high => change differential n 0 f = c (high, f); rw [differential_zero, ← hz1]
            | free =>
              change 0 - 0 - differential n (-m) f = c (free, f)
              rw [differential_neg, hmd]
              simp

/-- The empty-support (ordinary cubical) coefficient complex is exact in all
positive degrees, including its top degree. -/
theorem coefficient_exact_constant {n p : ℕ} (c : Face n → R)
    (hc : Pure (p + 1) c) (hd : differential n c = 0) :
    ∃ m, LowerPure (p + 1) m ∧ differential n m = c := by
  induction n with
  | zero =>
    exact ⟨0, by simp [LowerPure], funext (fun f ↦ (hc f (by simp [dimension])).symm)⟩
  | succ n ih =>
    obtain ⟨m, hm, hmd⟩ := ih (fun f ↦ c (low, f))
      ((pure_slice hc low).resolve_right (by decide)) (closed_slices hd).1
    refine ⟨join m (m + (fun f ↦ c (free, f))) 0, ?_, ?_⟩
    · rintro ⟨s, f⟩ hf
      cases s with
      | low => exact hm f (by simpa [dimension] using hf)
      | high =>
        change m f + c (free, f) = 0
        rw [hm f (by simpa [dimension] using hf),
          hc (free, f) (by simpa [dimension] using hf), add_zero]
      | free => rfl
    · funext ⟨s, f⟩
      cases s with
      | low => exact congrFun hmd f
      | high =>
        change differential n (m + (fun g ↦ c (free, g))) f = c (high, f)
        rw [differential_add, hmd, ← (closed_slices hd).2.2]
        simp
      | free =>
        simp only [differential, join]
        change _ - _ - differential n 0 f = _
        rw [differential_zero]
        simp

/-- The ordinary cube has precisely the constant vertex assignments in its
degree-zero kernel. Values on positive-dimensional faces are zero. -/
theorem coefficient_kernel_zero {n : ℕ} (c : Face n → R) (hc : Pure 0 c)
    (hd : differential n c = 0) :
    ∃ r, ∀ f, c f = if dimension f = 0 then r else 0 := by
  classical
  induction n with
  | zero => exact ⟨c (), fun f ↦ by cases f; rfl⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih (fun f ↦ c (low, f))
      ((pure_slice hc low).resolve_right (by decide)) (closed_slices hd).1
    have he : (fun f ↦ c (high, f)) = (fun f ↦ c (low, f)) := by
      have hh := (closed_slices hd).2.2
      rw [pure_zero_free hc, differential_zero] at hh
      exact sub_eq_zero.mp hh
    refine ⟨r, ?_⟩
    rintro ⟨s, f⟩
    cases s with
    | low => simpa [dimension] using hr f
    | high => simpa [dimension, congrFun he f] using hr f
    | free => simpa [dimension] using congrFun (pure_zero_free hc) f

/-- Additive coefficient maps commute with the cubical differential. -/
theorem differential_map {T : Type*} [CommRing T] (φ : R →+ T)
    (n : ℕ) (c : Face n → R) :
    differential n (fun f ↦ φ (c f)) = fun f ↦ φ (differential n c f) := by
  induction n with
  | zero => funext f; exact (map_zero φ).symm
  | succ n ih =>
    funext ⟨s, f⟩
    cases s with
    | low => exact congrFun (ih _) f
    | high => exact congrFun (ih _) f
    | free => simp only [differential, map_sub, congrFun (ih _) f]

/-- A supported series has no nonzero coefficient involving a variable outside
the stated vertex set. This is a condition on formal coefficients, not evaluation. -/
def Supported (s : Set V) (F : MvPowerSeries V R) : Prop :=
  ∀ μ, MvPowerSeries.coeff μ F ≠ 0 → (↑μ.support : Set V) ⊆ s

/-- Every face value is a series in that face's vertex variables. -/
def SeriesLocal {n : ℕ} (a : Fin n → V → Bool)
    (M : Face n → MvPowerSeries V R) : Prop := ∀ f, Supported (vertices a f) (M f)

private theorem coeff_local {n : ℕ} {a : Fin n → V → Bool}
    {M : Face n → MvPowerSeries V R} (h : SeriesLocal a M) (μ : V →₀ ℕ) :
    Local a (↑μ.support) (fun f ↦ MvPowerSeries.coeff μ (M f)) :=
  fun f hf ↦ h f μ hf

private theorem coeff_pure {n p : ℕ} {M : Face n → MvPowerSeries V R}
    (h : Pure p M) (μ : V →₀ ℕ) : Pure p (fun f ↦ MvPowerSeries.coeff μ (M f)) := by
  intro f hf
  change MvPowerSeries.coeff μ (M f) = 0
  rw [h f hf, map_zero]

/-- Restriction pullbacks preserve face-supported formal series. -/
theorem differential_series_local {n : ℕ} {a : Fin n → V → Bool}
    {M : Face n → MvPowerSeries V R} (h : SeriesLocal a M) :
    SeriesLocal a (differential n M) := by
  intro f μ hf
  have he := differential_map (MvPowerSeries.coeff μ).toAddMonoidHom n M
  exact differential_local (coeff_local h μ) f (fun hz ↦ hf ((congrFun he f).symm.trans hz))

/-- Formal coefficientwise exactness below the top cell in positive degrees.
The primitive introduces no new monomial: a coefficient absent from every input
face is absent from every primitive face. This also supplies degree control. -/
theorem series_exact {n p : ℕ} (a : Fin n → V → Bool)
    (M : Face n → MvPowerSeries V R) (hp : p + 1 < n) (hM : Pure (p + 1) M)
    (hl : SeriesLocal a M) (hd : differential n M = 0) :
    ∃ m : Face n → MvPowerSeries V R,
      Pure p m ∧ SeriesLocal a m ∧ differential n m = M ∧
      ∀ μ, (∀ f, MvPowerSeries.coeff μ (M f) = 0) →
        ∀ f, MvPowerSeries.coeff μ (m f) = 0 := by
  classical
  have H (μ : V →₀ ℕ) : ∃ m : Face n → R,
      LowerPure (p + 1) m ∧ Local a (↑μ.support) m ∧
      differential n m = (fun f ↦ MvPowerSeries.coeff μ (M f)) ∧
      ((∀ f, MvPowerSeries.coeff μ (M f) = 0) → m = 0) := by
    have hc := coeff_pure hM μ
    have hz : differential n (fun f ↦ MvPowerSeries.coeff μ (M f)) = 0 := by
      calc
        _ = (fun f ↦ MvPowerSeries.coeff μ (differential n M f)) :=
          differential_map (MvPowerSeries.coeff μ).toAddMonoidHom n M
        _ = 0 := by rw [hd]; exact funext (fun _ ↦ map_zero _)
    by_cases he : ∀ f, MvPowerSeries.coeff μ (M f) = 0
    · exact ⟨0, by simp [LowerPure], local_zero _ _,
        by rw [differential_zero]; exact (funext he).symm, fun _ ↦ rfl⟩
    · by_cases hμ : μ = 0
      · obtain ⟨m, hm, hmd⟩ := coefficient_exact_constant _ hc hz
        exact ⟨m, hm, by subst μ; simp [Local], hmd, fun h ↦ (he h).elim⟩
      · obtain ⟨m, hm, hml, hmd⟩ := coefficient_exact_nonempty a (↑μ.support)
          (by simpa only [Finset.coe_nonempty, Finsupp.support_nonempty_iff] using hμ)
          _ hp hc (coeff_local hl μ) hz
        exact ⟨m, hm, hml, hmd, fun h ↦ (he h).elim⟩
  choose m hm hml hmd hmz using H
  let P : Face n → MvPowerSeries V R := fun f μ ↦ m μ f
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro f hf
    apply MvPowerSeries.ext
    intro μ
    exact (hm μ f (by omega)).trans (map_zero _).symm
  · intro f μ hf
    exact hml μ f hf
  · funext f
    apply MvPowerSeries.ext
    intro μ
    have he := congrFun (differential_map (MvPowerSeries.coeff μ).toAddMonoidHom n P) f
    exact he.symm.trans (congrFun (hmd μ) f)
  · intro μ h f
    exact congrFun (hmz μ h) f

/-- The degree-zero kernel of the supported-series complex is precisely the
constant series with the same scalar at every vertex; other face values vanish. -/
theorem series_kernel_zero {n : ℕ} (a : Fin n → V → Bool) (hn : 0 < n)
    (M : Face n → MvPowerSeries V R) (hM : Pure 0 M) (hl : SeriesLocal a M)
    (hd : differential n M = 0) :
    ∃ r : R, ∀ f, M f = if dimension f = 0 then MvPowerSeries.C r else 0 := by
  classical
  have closed (μ : V →₀ ℕ) :
      differential n (fun f ↦ MvPowerSeries.coeff μ (M f)) = 0 := by
    calc
      _ = (fun f ↦ MvPowerSeries.coeff μ (differential n M f)) :=
        differential_map (MvPowerSeries.coeff μ).toAddMonoidHom n M
      _ = 0 := by rw [hd]; exact funext (fun _ ↦ map_zero _)
  obtain ⟨r, hr⟩ := coefficient_kernel_zero _ (coeff_pure hM 0) (closed 0)
  refine ⟨r, fun f ↦ ?_⟩
  apply MvPowerSeries.ext
  intro μ
  by_cases hμ : μ = 0
  · subst μ
    by_cases hf : dimension f = 0 <;> simp [hf, hr f]
  · obtain ⟨m, hm, _, hmd⟩ := coefficient_exact_nonempty a (↑μ.support)
      (by simpa only [Finset.coe_nonempty, Finsupp.support_nonempty_iff] using hμ)
      _ hn (coeff_pure hM μ) (coeff_local hl μ) (closed μ)
    have hm0 : m = 0 := funext (fun f ↦ hm f (by omega))
    have hz : MvPowerSeries.coeff μ (M f) = 0 := by
      have hh := congrFun hmd f
      rw [hm0, differential_zero] at hh
      exact hh.symm
    by_cases hf : dimension f = 0 <;> simp [hf, hz, MvPowerSeries.coeff_C_of_ne_zero hμ]

/-- Cubical cochains in degrees `0,…,4`, embedded as face-supported series and
extended by zero on faces of other dimensions. -/
def cochainSpace (p : ℕ) : Submodule R (Face 4 → MvPowerSeries CubeVertex R) where
  carrier := {M | Pure p M ∧ SeriesLocal (fun i v ↦ v i) M}
  zero_mem' := ⟨by simp [Pure], by simp [SeriesLocal, Supported]⟩
  add_mem' := by
    rintro M N ⟨hM, lM⟩ ⟨hN, lN⟩
    refine ⟨fun f hf ↦ by simp [hM f hf, hN f hf], ?_⟩
    intro f μ h
    by_cases hm : MvPowerSeries.coeff μ (M f) = 0
    · apply lN f μ
      simpa [map_add, hm] using h
    · exact lM f μ hm
  smul_mem' := by
    rintro r M ⟨hM, lM⟩
    refine ⟨fun f hf ↦ by simp [hM f hf], ?_⟩
    intro f μ h
    apply lM f μ
    intro hz
    exact h (by simp [hz])

/-- The additive group of supported cubical `p`-cochains. -/
abbrev Cochain (p : ℕ) := cochainSpace (R := R) p

/-- The differential on face-supported cubical cochains. -/
def d {p : ℕ} : Cochain (R := R) p →ₗ[R] Cochain (R := R) (p + 1) where
  toFun M := ⟨differential 4 M.val, differential_pure M.property.1,
    differential_series_local M.property.2⟩
  map_add' M N := Subtype.ext (differential_add 4 M.val N.val)
  map_smul' r M := Subtype.ext (differential_map
    { toFun := fun F ↦ r • F
      map_zero' := smul_zero r
      map_add' := smul_add r } 4 M.val)

/-- The supported-series differential squares to zero, as an equality of all
face values (and hence of cochains). -/
theorem d_squared {p : ℕ} (M : Cochain (R := R) p) : (d (d M)).val = 0 :=
  differential_squared 4 M.val

/-- Kernel equals image in each degree `1,2,3`; this states the vanishing of
`H¹,H²,H³` without choosing a quotient presentation of cohomology. -/
theorem exact_degrees_one_two_three {p : ℕ} (hp : p + 1 < 4)
    (M : Cochain (R := R) (p + 1)) (hM : (d M).val = 0) :
    ∃ m : Cochain (R := R) p, d m = M := by
  obtain ⟨m, hm, hl, hd, _⟩ := series_exact (fun i v ↦ v i) M.val hp
    M.property.1 M.property.2 hM
  exact ⟨⟨m, hm, hl⟩, Subtype.ext hd⟩

/-- `H⁰` consists precisely of one scalar, represented by the same constant
series at all sixteen vertices. -/
theorem h_zero_constants (M : Cochain (R := R) 0) (hM : (d M).val = 0) :
    ∃ r : R, ∀ f, M.val f = if dimension f = 0 then MvPowerSeries.C r else 0 :=
  series_kernel_zero (fun i v ↦ v i) (by decide) M.val M.property.1 M.property.2 hM

/-- A face from its four endpoint/free coordinates. -/
def ofAxes : {n : ℕ} → (Fin n → IntervalFace) → Face n
  | 0, _ => ()
  | _ + 1, s => (s 0, ofAxes (fun i ↦ s i.succ))

/-- The unique top cell. -/
def topFace (n : ℕ) : Face n := ofAxes (fun _ ↦ free)

private theorem dimension_le {n : ℕ} (f : Face n) : dimension f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => obtain ⟨s, f⟩ := f; have := ih f; cases s <;> simp [dimension] <;> omega

private theorem dimension_top {n : ℕ} (f : Face n) : dimension f = n ↔ f = topFace n := by
  induction n with
  | zero => cases f; simp [dimension, topFace, ofAxes]
  | succ n ih =>
    obtain ⟨s, f⟩ := f
    have hf := dimension_le f
    cases s with
    | low => simp [dimension, topFace, ofAxes]; omega
    | high => simp [dimension, topFace, ofAxes]; omega
    | free =>
      change dimension f + 1 = n + 1 ↔ (free, f) = (free, topFace n)
      simpa using ih f

/-- A facet in the recursive cube, indexed by the existing `ThreeFace`. -/
def facet (f : ThreeFace) : Face 4 :=
  ofAxes (fun i ↦ if i = f.1 then if f.2 then high else low else free)

/-- A square in the recursive cube, indexed by the existing `TwoFace`. -/
def square (q : TwoFace) : Face 4 :=
  ofAxes (fun i ↦ if i = q.val.1.1 then if q.val.1.2 then high else low
    else if i = q.val.2.1 then if q.val.2.2 then high else low else free)

/-- The recursive facet has exactly the existing eight-vertex stencil. -/
theorem vertices_facet (f : ThreeFace) :
    vertices (fun i v ↦ v i) (facet f) = threeFaceVertices f := by
  obtain ⟨i, b⟩ := f
  fin_cases i <;> cases b <;> ext v <;> simp [vertices, facet, ofAxes, threeFaceVertices]

/-- The recursive square has exactly the existing four-vertex stencil. -/
theorem vertices_square (q : TwoFace) :
    vertices (fun i v ↦ v i) (square q) = twoFaceVertices q := by
  obtain ⟨⟨⟨i, b⟩, ⟨j, t⟩⟩, h⟩ := q
  fin_cases i <;> fin_cases j <;> norm_num at h
  all_goals cases b <;> cases t <;> ext v <;>
    simp [vertices, square, ofAxes, twoFaceVertices, threeFaceVertices] <;> tauto

/-- Embed an eight-facet tuple as a homogeneous degree-three cubical cochain. -/
def embedThree {A : Type*} [Zero A] (M : ThreeFace → A) : Face 4 → A
  | (low, free, free, free, ()) => M (0, false)
  | (high, free, free, free, ()) => M (0, true)
  | (free, low, free, free, ()) => M (1, false)
  | (free, high, free, free, ()) => M (1, true)
  | (free, free, low, free, ()) => M (2, false)
  | (free, free, high, free, ()) => M (2, true)
  | (free, free, free, low, ()) => M (3, false)
  | (free, free, free, high, ()) => M (3, true)
  | _ => 0

@[simp] theorem embedThree_facet {A : Type*} [Zero A] (M : ThreeFace → A) (f : ThreeFace) :
    embedThree M (facet f) = M f := by
  obtain ⟨i, b⟩ := f
  fin_cases i <;> cases b <;> rfl

private theorem embedThree_pure {A : Type*} [CommRing A] (M : ThreeFace → A) :
    Pure 3 (embedThree M) := by
  rintro ⟨s, t, u, v, ⟨⟩⟩ h
  cases s <;> cases t <;> cases u <;> cases v <;> simp_all [dimension, embedThree]

private theorem embedThree_local (M : ThreeFace → MvPowerSeries CubeVertex R)
    (hM : ∀ f, Supported (threeFaceVertices f) (M f)) :
    SeriesLocal (fun i v ↦ v i) (embedThree M) := by
  rintro ⟨s, t, u, v, ⟨⟩⟩ μ h
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp only [embedThree] at h
  all_goals first
    | exact (h (map_zero _)).elim
    | simpa [← vertices_facet, facet, ofAxes] using hM _ μ h

section ExistingOrientation

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]

/-- Antisymmetric square values, with precisely the pair order of `pairExtension`. -/
def pairValue (m : TwoFace → A) (f g : ThreeFace) : A :=
  if h : f.1 < g.1 then m ⟨(f, g), h⟩
  else if h : g.1 < f.1 then -m ⟨(g, f), h⟩ else 0

/-- The existing `d_h` orientation, for module-valued face densities. -/
def boundaryTwo (m : TwoFace → A) (f : ThreeFace) : A :=
  faceSign (K := K) f • ∑ g, pairValue m f g

/-- The existing `d_top` alternating facet sum, for module-valued densities. -/
def boundaryTop (M : ThreeFace → A) : A := ∑ f, faceSign (K := K) f • M f

/-- Linear coefficient maps commute with the oriented horizontal differential. -/
theorem map_boundaryTwo (L : A →ₗ[K] B) (m : TwoFace → A) (f : ThreeFace) :
    L (boundaryTwo (K := K) m f) = boundaryTwo (K := K) (fun q ↦ L (m q)) f := by
  simp only [boundaryTwo, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  unfold pairValue
  split_ifs <;> simp

end ExistingOrientation

variable {K : Type*} [Field K]

private theorem differential_embed_top (M : ThreeFace → MvPowerSeries CubeVertex K) :
    differential 4 (embedThree M) (topFace 4) = boundaryTop (K := K) M := by
  simp [differential, topFace, ofAxes, embedThree, boundaryTop, Fintype.sum_prod_type,
    Fin.sum_univ_succ, faceSign, pow_succ, neg_smul, one_smul]
  abel

/-- Rescale square orientations so the tensor differential agrees with `d_h`.
The factor is `-ε_f ε_g` for the increasing pair of fixed axes. -/
def orientedSquares (m : Face 4 → MvPowerSeries CubeVertex K) (q : TwoFace) :
    MvPowerSeries CubeVertex K :=
  (-faceSign (K := K) q.val.1 * faceSign q.val.2) • m (square q)

/-- Exact agreement of the recursive differential with the existing two-to-three
orientation, after the explicit square rescaling. -/
theorem boundaryTwo_orientedSquares (m : Face 4 → MvPowerSeries CubeVertex K)
    (f : ThreeFace) :
    boundaryTwo (K := K) (orientedSquares m) f = differential 4 m (facet f) := by
  obtain ⟨i, b⟩ := f
  fin_cases i <;> cases b <;>
    simp [boundaryTwo, pairValue, orientedSquares, square, facet, ofAxes, differential,
      Fintype.sum_prod_type, Fin.sum_univ_succ, faceSign, pow_succ, neg_smul, one_smul] <;> abel

/-- Constant series are supported on every vertex stencil. -/
theorem supported_C (s : Set V) (r : R) : Supported s (MvPowerSeries.C r) := by
  intro μ h
  by_cases hμ : μ = 0
  · subst μ; simp
  · exact (h (MvPowerSeries.coeff_C_of_ne_zero hμ r)).elim

/-- Subtraction preserves a prescribed series stencil. -/
theorem supported_sub {s : Set V} {F G : MvPowerSeries V R}
    (hF : Supported s F) (hG : Supported s G) : Supported s (F - G) := by
  intro μ h
  by_cases hf : MvPowerSeries.coeff μ F = 0
  · exact hG μ (fun hg ↦ h (by simp [hf, hg]))
  · exact hF μ hf

/-- Four-cube off-shell stencil exactness for formal series over any field.
If the signed facet sum is the constant series `C`, there are square-supported
series `m` and facewise scalars `b` with `M = d_h m + b` and signed sum `C`.
Here `boundaryTwo` uses exactly the existing `d_h` incidence signs. -/
theorem stencil_exactness_series (M : ThreeFace → MvPowerSeries CubeVertex K)
    (hM : ∀ f, Supported (threeFaceVertices f) (M f)) (C : K)
    (hC : boundaryTop (K := K) M = MvPowerSeries.C C) :
    ∃ (m : TwoFace → MvPowerSeries CubeVertex K) (b : ThreeFace → K),
      (∀ q, Supported (twoFaceVertices q) (m q)) ∧
      (∀ f, M f = boundaryTwo (K := K) m f + MvPowerSeries.C (b f)) ∧
      (∑ f, faceSign (K := K) f * b f) = C := by
  classical
  let b : ThreeFace → K := fun f ↦ if f = (0, true) then C else 0
  have hb : boundaryTop (K := K) (fun f ↦ MvPowerSeries.C (b f)) =
      (MvPowerSeries.C C : MvPowerSeries CubeVertex K) := by
    simp [boundaryTop, b, Fintype.sum_prod_type, Fin.sum_univ_succ, faceSign]
  let N := fun f ↦ M f - MvPowerSeries.C (b f)
  have hN : ∀ f, Supported (threeFaceVertices f) (N f) :=
    fun f ↦ supported_sub (hM f) (supported_C _ _)
  have hNt : boundaryTop (K := K) N = 0 := by
    simp only [boundaryTop, N, smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hC.trans hb.symm)
  have hd : differential 4 (embedThree N) = 0 := by
    funext f
    by_cases hf : dimension f = 4
    · rw [(dimension_top f).mp hf, differential_embed_top, hNt]; rfl
    · exact differential_pure (embedThree_pure N) f hf
  obtain ⟨m, _, hl, hm, _⟩ := series_exact (fun i v ↦ v i) (embedThree N)
    (by decide : 2 + 1 < 4) (embedThree_pure N) (embedThree_local N hN) hd
  refine ⟨orientedSquares m, b, ?_, ?_, ?_⟩
  · intro q μ h
    rw [← vertices_square]
    apply hl (square q) μ
    intro hz
    exact h (by simp [orientedSquares, hz])
  · intro f
    have he := congrFun hm (facet f)
    rw [embedThree_facet, ← boundaryTwo_orientedSquares] at he
    exact sub_eq_iff_eq_add.mp he.symm
  · simp [b, faceSign]

/-- Finite total-degree truncation preserves a series' vertex stencil. -/
theorem supported_truncTotal [Finite V] {s : Set V} {F : MvPowerSeries V R}
    (hF : Supported s F) (N : ℕ) :
    Supported s ((MvPowerSeries.truncTotal N F : MvPolynomial V R) : MvPowerSeries V R) := by
  intro μ h
  exact hF μ (fun hz ↦ h (by simp [MvPowerSeries.coeff_truncTotal_eq_ite, hz]))

/-- Bounded-degree polynomial exactness in degrees strictly between zero and
the top cell. The primitive has total degree at most the same bound `D` on
every face, and has the prescribed face-variable support. -/
theorem polynomial_exact [Finite V] {n p : ℕ} (a : Fin n → V → Bool)
    (M : Face n → MvPolynomial V R) (D : ℕ) (hp : p + 1 < n)
    (hM : Pure (p + 1) M)
    (hl : SeriesLocal a (fun f ↦ (M f : MvPowerSeries V R)))
    (hd : differential n M = 0) (hD : ∀ f, (M f).totalDegree ≤ D) :
    ∃ m : Face n → MvPolynomial V R,
      Pure p m ∧ SeriesLocal a (fun f ↦ (m f : MvPowerSeries V R)) ∧
      differential n m = M ∧ ∀ f, (m f).totalDegree ≤ D := by
  have he := differential_map MvPolynomial.coeToMvPowerSeries.ringHom.toAddMonoidHom n M
  have hc : Pure (p + 1) (fun f ↦ (M f : MvPowerSeries V R)) := by
    intro f hf
    change (M f : MvPowerSeries V R) = 0
    rw [hM f hf]; rfl
  have hz : differential n (fun f ↦ (M f : MvPowerSeries V R)) = 0 := by
    calc
      _ = (fun f ↦ ((differential (R := MvPolynomial V R) n M f : MvPolynomial V R) :
          MvPowerSeries V R)) := he
      _ = 0 := by rw [hd]; rfl
  obtain ⟨m, hm, hml, hmd, _⟩ := series_exact a _ hp hc hl hz
  let T := MvPowerSeries.truncTotal (σ := V) (R := R) (D + 1)
  refine ⟨fun f ↦ T (m f), ?_, fun f ↦ supported_truncTotal (hml f) _, ?_, ?_⟩
  · intro f hf
    change T (m f) = 0
    rw [hm f hf, map_zero]
  · funext f
    calc
      _ = T (differential n m f) := congrFun (differential_map T.toAddMonoidHom n m) f
      _ = T (M f : MvPowerSeries V R) := by rw [hmd]
      _ = M f := (MvPowerSeries.truncTotal_coe_eq_self_iff _ (by omega)).2 (by
        exact Nat.lt_succ_of_le (hD f))
  · intro f
    exact Nat.le_of_lt_succ (MvPowerSeries.totalDegree_truncTotal_lt _ (by omega))

/-- Linear maps commute with the signed eight-facet sum. -/
theorem map_boundaryTop {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (L : A →ₗ[K] B) (M : ThreeFace → A) :
    L (boundaryTop (K := K) M) = boundaryTop (K := K) (fun f ↦ L (M f)) := by
  simp [boundaryTop]

/-- The headline stencil theorem for polynomials of total degree at most `D`.
Both the square primitive and the facet densities retain that bound; only
constant facet values are separated off. No analytic hypothesis is used. -/
theorem stencil_exactness_polynomial (M : ThreeFace → MvPolynomial CubeVertex K)
    (hM : ∀ f, Supported (threeFaceVertices f) (M f : MvPowerSeries CubeVertex K))
    (D : ℕ) (hD : ∀ f, (M f).totalDegree ≤ D) (C : K)
    (hC : boundaryTop (K := K) M = MvPolynomial.C C) :
    ∃ (m : TwoFace → MvPolynomial CubeVertex K) (b : ThreeFace → K),
      (∀ q, Supported (twoFaceVertices q) (m q : MvPowerSeries CubeVertex K)) ∧
      (∀ q, (m q).totalDegree ≤ D) ∧
      (∀ f, M f = boundaryTwo (K := K) m f + MvPolynomial.C (b f)) ∧
      (∑ f, faceSign (K := K) f * b f) = C := by
  let L : MvPolynomial CubeVertex K →ₗ[K] MvPowerSeries CubeVertex K :=
    { toFun := MvPolynomial.toMvPowerSeries, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hs : boundaryTop (K := K) (fun f ↦ L (M f)) = MvPowerSeries.C C := by
    rw [← map_boundaryTop, hC]
    exact MvPolynomial.coe_C C
  obtain ⟨m, b, hl, he, hb⟩ := stencil_exactness_series _ hM C hs
  let T := MvPowerSeries.truncTotal (σ := CubeVertex) (R := K) (D + 1)
  have hTC (r : K) : T (MvPowerSeries.C r) = MvPolynomial.C r := by
    change MvPowerSeries.truncTotal (D + 1) (MvPowerSeries.C r) = _
    rw [← MvPolynomial.coe_C]
    exact (MvPowerSeries.truncTotal_coe_eq_self_iff _ (by omega)).2 (by simp)
  refine ⟨fun q ↦ T (m q), b, fun q ↦ supported_truncTotal (hl q) _, ?_, ?_, hb⟩
  · intro q
    exact Nat.le_of_lt_succ (MvPowerSeries.totalDegree_truncTotal_lt _ (by omega))
  · intro f
    have ht := congrArg T (he f)
    rw [map_add, map_boundaryTwo, hTC] at ht
    have hTM : T (L (M f)) = M f :=
      (MvPowerSeries.truncTotal_coe_eq_self_iff _ (by omega)).2 (Nat.lt_succ_of_le (hD f))
    exact hTM.symm.trans ht

private theorem differential_vertex_constant (n : ℕ) (r : R) :
    differential n (fun f ↦ if dimension f = 0 then r else 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ⟨s, f⟩
    cases s with
    | low => simpa [differential, dimension] using congrFun ih f
    | high => simpa [differential, dimension] using congrFun ih f
    | free =>
      have hz : (fun g : Face n ↦ if dimension g + 1 = 0 then r else 0) = 0 := by
        funext g; simp
      change (if dimension f = 0 then r else 0) - (if dimension f = 0 then r else 0) -
        differential n (fun g ↦ if dimension g + 1 = 0 then r else 0) f = 0
      rw [sub_self, hz, differential_zero]
      simp

/-- Both directions of `H⁰ = R`: a supported zero-cochain is closed if and only
if it is one constant series on every vertex. -/
theorem h_zero_iff_constants (M : Cochain (R := R) 0) :
    (d M).val = 0 ↔
      ∃ r : R, ∀ f, M.val f = if dimension f = 0 then MvPowerSeries.C r else 0 := by
  constructor
  · exact h_zero_constants M
  · rintro ⟨r, hr⟩
    change differential 4 M.val = 0
    rw [funext hr]
    exact differential_vertex_constant 4 (MvPowerSeries.C r)

/-- The coefficient is unique, so the zero-degree kernel has exactly one scalar
parameter, rather than a separate constant for every vertex. -/
theorem h_zero_unique_constant (M : Cochain (R := R) 0) (hM : (d M).val = 0) :
    ∃! r : R, ∀ f, M.val f = if dimension f = 0 then MvPowerSeries.C r else 0 := by
  obtain ⟨r, hr⟩ := h_zero_constants M hM
  refine ⟨r, hr, fun s hs ↦ ?_⟩
  have he := congrArg (MvPowerSeries.coeff (0 : CubeVertex →₀ ℕ))
    ((hs (ofAxes (fun _ : Fin 4 ↦ low))).symm.trans (hr (ofAxes (fun _ : Fin 4 ↦ low))))
  simpa [ofAxes, dimension] using he

/-- The maps form a complex as linear maps between the supported cochain groups. -/
theorem d_comp_d (p : ℕ) :
    (d (R := R) (p := p + 1)).comp (d (p := p)) = 0 := by
  apply LinearMap.ext
  intro M
  exact Subtype.ext (d_squared M)

/-- The polynomial zero-degree kernel also consists of one scalar at every
vertex; this follows from the injective polynomial-to-series inclusion. -/
theorem polynomial_kernel_zero {n : ℕ} (a : Fin n → V → Bool) (hn : 0 < n)
    (M : Face n → MvPolynomial V R) (hc : Pure 0 M)
    (hl : SeriesLocal a (fun f ↦ (M f : MvPowerSeries V R))) (hd : differential n M = 0) :
    ∃ r : R, ∀ f, M f = if dimension f = 0 then MvPolynomial.C r else 0 := by
  have hp : Pure 0 (fun f ↦ (M f : MvPowerSeries V R)) := by
    intro f hf; change (M f : MvPowerSeries V R) = 0; rw [hc f hf]; rfl
  have hz : differential n (fun f ↦ (M f : MvPowerSeries V R)) = 0 := by
    calc
      _ = (fun f ↦ MvPolynomial.toMvPowerSeries (differential n M f)) :=
        differential_map MvPolynomial.coeToMvPowerSeries.ringHom.toAddMonoidHom n M
      _ = 0 := by rw [hd]; rfl
  obtain ⟨r, hr⟩ := series_kernel_zero a hn _ hp hl hz
  refine ⟨r, fun f ↦ MvPolynomial.coe_injective V R ?_⟩
  by_cases hf : dimension f = 0 <;> simpa [hf] using hr f

/-- On function densities this is definitionally the previously defined `d_h`. -/
theorem boundaryTwo_eq_d_h (m : TwoFace → (CubeVertex → K) → K) :
    boundaryTwo (K := K) m = IntegrableSystems.Variational.VBKP.d_h m := rfl

/-- The top signs are definitionally those of the existing `d_top`. -/
theorem boundaryTop_eq_d_top (M : ThreeFace → (CubeVertex → K) → K) :
    boundaryTop (K := K) M = IntegrableSystems.Variational.VBKP.d_top M := rfl

end StencilExactnessSeries
end IntegrableSystems.Variational.VBKP
