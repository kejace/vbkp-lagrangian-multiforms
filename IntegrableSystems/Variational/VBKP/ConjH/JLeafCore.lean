module

public import IntegrableSystems.Variational.VBKP.ConjH.JDescriptors
public import IntegrableSystems.Variational.VBKP.ConjH.DescriptorMatrix

/-!
# Split checks for independent J certificate leaves

This shared API contains no inverse, row-tree or descriptor literals. It
separates row coverage, duplicate-inclusive hit counts, and four packed sums.
Each arithmetic declaration can therefore be checked independently in the
kernel, while interval assembly reuses those proofs without recomputation.

The descriptor family is arbitrary in these lemmas. Concrete leaves specialize
to the committed complete JDescriptors table. Cubic inputs retain only ordinary
inverse rows; quartic inputs also retain the appended modular relation digit.
The semantic integer matrix and its structural zero block are separate data.
-/

@[expose] public section

namespace IntegrableSystems.Variational.VBKP.ConjH.JFullCheck

open DescriptorMatrix

variable (ds : Descriptors)

/-- The actual column indices of a half-open interval. -/
def columns (start count : ℕ) : List ℕ :=
  (List.range count).map (start + ·)

/-- Membership uses global selected-column indices. -/
theorem mem_columns (start count j : ℕ) :
    j ∈ columns start count ↔ start ≤ j ∧ j < start + count := by
  simp only [columns, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨j - start, by omega, by omega⟩

/-- Row bounds for all hits, preserving repeated hits. -/
def rowsCheck (start count : ℕ) : Bool :=
  (columns start count).all (rowCheck ds)

/-- The 1024-hit bound is checked separately for each column. -/
def countsCheck (start count : ℕ) : Bool :=
  (columns start count).all (countCheck ds)

/-- One packed group across precisely the indicated interval. -/
def groupsCheck (start count g : ℕ) : Bool :=
  (columns start count).all (fun j ↦ groupCheck ds j g)

/-- Extract any row guard from its closed interval declaration. -/
theorem rowsCheck_get (start count j : ℕ)
    (hc : rowsCheck ds start count = true)
    (hlo : start ≤ j) (hhi : j < start + count) :
    rowCheck ds j = true :=
  List.all_eq_true.mp hc j ((mem_columns start count j).mpr ⟨hlo, hhi⟩)

/-- Extract any duplicate-inclusive count bound. -/
theorem countsCheck_get (start count j : ℕ)
    (hc : countsCheck ds start count = true)
    (hlo : start ≤ j) (hhi : j < start + count) :
    countCheck ds j = true :=
  List.all_eq_true.mp hc j ((mem_columns start count j).mpr ⟨hlo, hhi⟩)

/-- Extract a single packed group without recomputing it. -/
theorem groupsCheck_get (start count g j : ℕ)
    (hc : groupsCheck ds start count g = true)
    (hlo : start ≤ j) (hhi : j < start + count) :
    groupCheck ds j g = true :=
  List.all_eq_true.mp hc j ((mem_columns start count j).mpr ⟨hlo, hhi⟩)

/-- Split bookkeeping and four groups imply the original interval checker. -/
theorem intervalCheck_of_split (start count : ℕ)
    (hr : rowsCheck ds start count = true)
    (hn : countsCheck ds start count = true)
    (hg : ∀ g, g < 4 → groupsCheck ds start count g = true) :
    intervalCheck ds start count = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hib := List.mem_range.mp hi
  have hlo : start ≤ start + i := by omega
  have hhi : start + i < start + count := by omega
  simp only [columnCheck, Bool.and_eq_true]
  refine ⟨⟨rowsCheck_get ds start count _ hr hlo hhi,
    countsCheck_get ds start count _ hn hlo hhi⟩, ?_⟩
  exact List.all_eq_true.mpr fun g hgm ↦
    groupsCheck_get ds start count g _ (hg g (List.mem_range.mp hgm)) hlo hhi

/-- Four separate group theorems suffice; no arithmetic is repeated here. -/
theorem intervalCheck_of_six (start count : ℕ)
    (hr : rowsCheck ds start count = true)
    (hn : countsCheck ds start count = true)
    (h0 : groupsCheck ds start count 0 = true)
    (h1 : groupsCheck ds start count 1 = true)
    (h2 : groupsCheck ds start count 2 = true)
    (h3 : groupsCheck ds start count 3 = true) :
    intervalCheck ds start count = true := by
  apply intervalCheck_of_split ds start count hr hn
  intro g hg
  interval_cases g
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- A checked interval yields all of the split declarations propositionally. -/
theorem split_of_intervalCheck (start count : ℕ)
    (hc : intervalCheck ds start count = true) :
    rowsCheck ds start count = true ∧ countsCheck ds start count = true ∧
      ∀ g, g < 4 → groupsCheck ds start count g = true := by
  have hall (j : ℕ) (hj : j ∈ columns start count) :=
    intervalCheck_checks ds start count j hc
      ((mem_columns start count j).mp hj).1
      ((mem_columns start count j).mp hj).2
  refine ⟨List.all_eq_true.mpr (fun j hj ↦ (hall j hj).1),
    List.all_eq_true.mpr (fun j hj ↦ (hall j hj).2.1), ?_⟩
  intro g hg
  exact List.all_eq_true.mpr fun j hj ↦ (hall j hj).2.2 g hg

/-- Empty intervals require no arithmetic checks. -/
theorem intervalCheck_zero (start : ℕ) : intervalCheck ds start 0 = true := rfl

/-- Pointwise checked columns also supply an interval. -/
theorem intervalCheck_of_columns (start count : ℕ)
    (hc : ∀ j, start ≤ j → j < start + count → columnCheck ds j = true) :
    intervalCheck ds start count = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact hc (start + i) (by omega) (by have := List.mem_range.mp hi; omega)

/-- Restriction to a contained interval reuses the original proof. -/
theorem intervalCheck_subinterval (start count lo len : ℕ)
    (hc : intervalCheck ds start count = true)
    (hlo : start ≤ lo) (hhi : lo + len ≤ start + count) :
    intervalCheck ds lo len = true := by
  apply intervalCheck_of_columns ds lo len
  intro j hjl hjh
  obtain ⟨hr, hn, hg⟩ := intervalCheck_checks ds start count j hc (by omega) (by omega)
  simp only [columnCheck, Bool.and_eq_true]
  exact ⟨⟨hr, hn⟩, List.all_eq_true.mpr fun g hm ↦ hg g (List.mem_range.mp hm)⟩

/-- Adjacent verified intervals can be joined without reduction. -/
theorem intervalCheck_join (start a b : ℕ)
    (ha : intervalCheck ds start a = true)
    (hb : intervalCheck ds (start + a) b = true) :
    intervalCheck ds start (a + b) = true := by
  apply intervalCheck_of_columns ds start (a + b)
  intro j hlo hhi
  have hh : rowCheck ds j = true ∧ countCheck ds j = true ∧
      ∀ g, g < 4 → groupCheck ds j g = true := by
    by_cases hj : j < start + a
    · exact intervalCheck_checks ds start a j ha hlo hj
    · exact intervalCheck_checks ds (start + a) b j hb (by omega) (by omega)
  simp only [columnCheck, Bool.and_eq_true]
  exact ⟨⟨hh.1, hh.2.1⟩,
    List.all_eq_true.mpr fun g hm ↦ hh.2.2 g (List.mem_range.mp hm)⟩

/-- Retained entry residues follow directly from any checked interval. -/
theorem interval_residue (start count j r : ℕ)
    (hc : intervalCheck ds start count = true)
    (hj : j < 403) (hlo : start ≤ j) (hhi : j < start + count)
    (hr : r < 404) (hretain : 335 ≤ j → r < 403) :
    entrySum ds j r % 31 = if r = j then 1 else 0 := by
  obtain ⟨hrow, hn, hg⟩ := intervalCheck_checks ds start count j hc hlo hhi
  exact checked_entry_residue ds j r hj hr hrow hn hg hretain

/-- Ordinary inverse rows are retained for both input degrees. -/
theorem interval_ordinary_residue (start count j r : ℕ)
    (hc : intervalCheck ds start count = true)
    (hj : j < 403) (hlo : start ≤ j) (hhi : j < start + count)
    (hr : r < 403) :
    entrySum ds j r % 31 = if r = j then 1 else 0 :=
  interval_residue ds start count j r hc hj hlo hhi (by omega) (by omega)

/-- The appended relation is certified only on quartic inputs. -/
theorem interval_quartic_flag (start count j : ℕ)
    (hc : intervalCheck ds start count = true)
    (hj : j < 335) (hlo : start ≤ j) (hhi : j < start + count) :
    entrySum ds j 403 % 31 = 0 := by
  have he := interval_residue ds start count j 403 hc (by omega)
    hlo hhi (by decide) (by omega)
  simpa only [show 403 ≠ j by omega, ite_false] using he

/-- A row guard on a checked interval applies to every actual hit. -/
theorem interval_rows_lt (start count j : ℕ)
    (hc : intervalCheck ds start count = true)
    (hlo : start ≤ j) (hhi : j < start + count) :
    ∀ hit ∈ columnHits ds j, hit.1 < 403 :=
  rows_lt ds j (intervalCheck_checks ds start count j hc hlo hhi).1

/-- A checked interval supplies the real stream-length bound, without metadata. -/
theorem interval_hit_bound (start count j : ℕ)
    (hc : intervalCheck ds start count = true)
    (hlo : start ≤ j) (hhi : j < start + count) :
    (columnHits ds j).length ≤ 1024 :=
  of_decide_eq_true (intervalCheck_checks ds start count j hc hlo hhi).2.1

end IntegrableSystems.Variational.VBKP.ConjH.JFullCheck
