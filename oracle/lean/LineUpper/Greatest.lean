module

public import TailCounts.Line
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! The greatest attainable count on the line. The set of attainable counts is not empty and is
bounded by n, so neither the least nor the greatest count is a default value. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ} {S S' : Set ℝ}

/-- The greatest number of occupied bins attainable arbitrarily close to the infimum. -/
def greatestCount (f : ℝ → ℝ) (X : Fin n → ℝ) : ℕ := sSup (lineCounts f X)

theorem lineCounts_le {m : ℕ} (hm : m ∈ lineCounts f X) : m ≤ n := by
  obtain ⟨B, hB, rfl⟩ := hm 1 one_pos
  exact hB.1.occupied_le

theorem lineCounts_bddAbove (f : ℝ → ℝ) (X : Fin n → ℝ) : BddAbove (lineCounts f X) :=
  ⟨n, fun _ => lineCounts_le⟩

/-- The set of attainable counts is nonempty and lies between its attained extremes, at most n. -/
theorem lineCounts_range (f : ℝ → ℝ) (X : Fin n → ℝ) :
    leastCount f X ∈ lineCounts f X ∧ greatestCount f X ∈ lineCounts f X ∧
      leastCount f X ≤ greatestCount f X ∧ greatestCount f X ≤ n := by
  have h1 := leastCount_mem f X
  have h2 : greatestCount f X ∈ lineCounts f X :=
    Nat.sSup_mem (lineCounts_nonempty f X) (lineCounts_bddAbove f X)
  exact ⟨h1, h2, le_csSup (lineCounts_bddAbove f X) h1, lineCounts_le h2⟩

/-- The bins with an observation in S. -/
def meetBins (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) : Bins :=
  B.filter fun e => ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ S

theorem mem_meetBins {e : ℝ × ℝ} :
    e ∈ meetBins X B S ↔ e ∈ B ∧ ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ S := Finset.mem_filter

/-- Number of bins with an observation in S. -/
def meets (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) : ℕ := (meetBins X B S).card

theorem sampleMass_pos {l r : ℝ} : 0 < sampleMass X l r ↔ ∃ i, X i ∈ Ico l r := by
  rw [sampleMass_card]
  constructor
  · intro h
    by_contra! hn
    rw [Finset.filter_eq_empty_iff.mpr fun i _ hi => hn i hi] at h
    simp at h
  · rintro ⟨i, hi⟩
    have hn : 0 < n := i.pos
    have : 0 < (Finset.univ.filter fun k => X k ∈ Ico l r).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    positivity

theorem occupied_eq_meets (X : Fin n → ℝ) (B : Bins) : occupied X B = meets X B univ := by
  unfold occupied meets
  congr 1
  ext e
  rw [mem_meetBins, Finset.mem_filter, sampleMass_pos]
  simp

theorem meets_mono (h : S ⊆ S') : meets X B S ≤ meets X B S' :=
  Finset.card_le_card fun _ he => by
    obtain ⟨h0, i, h1, h2⟩ := mem_meetBins.mp he
    exact mem_meetBins.mpr ⟨h0, i, h1, h h2⟩

theorem meets_union (X : Fin n → ℝ) (B : Bins) (S S' : Set ℝ) :
    meets X B (S ∪ S') ≤ meets X B S + meets X B S' := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro e he
  obtain ⟨h0, i, h1, h2⟩ := mem_meetBins.mp he
  exact h2.elim (fun h => Finset.mem_union_left _ (mem_meetBins.mpr ⟨h0, i, h1, h⟩))
    fun h => Finset.mem_union_right _ (mem_meetBins.mpr ⟨h0, i, h1, h⟩)

/-- The observations in S. -/
def inside (X : Fin n → ℝ) (S : Set ℝ) : Finset (Fin n) := Finset.univ.filter fun i => X i ∈ S

theorem mem_inside {i : Fin n} : i ∈ inside X S ↔ X i ∈ S := by simp [inside]

/-- Number of observations in S. -/
def tally (X : Fin n → ℝ) (S : Set ℝ) : ℕ := (inside X S).card

theorem tally_Ico (X : Fin n → ℝ) (l r : ℝ) : (n:ℝ) * sampleMass X l r = tally X (Ico l r) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [tally, inside]
  · have : (n:ℝ) ≠ 0 := by positivity
    rw [sampleMass_card, mul_div_cancel₀ _ this, tally]
    congr 2
    ext i; simp [mem_inside]

theorem meets_le_tally (h : LineFit X B) (S : Set ℝ) : meets X B S ≤ tally X S := by
  rcases (meetBins X B S).eq_empty_or_nonempty with h0 | ⟨e₀, h₀⟩
  · simp [meets, h0]
  have key : ∀ e ∈ meetBins X B S, ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ S :=
    fun e he => (mem_meetBins.mp he).2
  have : Nonempty (Fin n) := ⟨(key e₀ h₀).choose⟩
  choose! k hk using key
  refine Finset.card_le_card_of_injOn k (fun e he => mem_inside.mpr (hk e he).2)
    fun e he g hg heq => ?_
  by_contra hne
  have h1 := (hk e he).1
  rw [heq] at h1
  exact disjoint_left.mp (h.disjoint (mem_meetBins.mp he).1 (mem_meetBins.mp hg).1 hne)
    h1 (hk g hg).1

/-- An interval without end points of bins in its interior meets at most one bin. -/
theorem meets_le_one (h : LineFit X B) {s t : ℝ} (hB : ∀ e ∈ B, e.1 ∉ Ioo s t ∧ e.2 ∉ Ioo s t) :
    meets X B (Ico s t) ≤ 1 := by
  refine Finset.card_le_one.mpr fun e he g hg => ?_
  have key : ∀ e ∈ meetBins X B (Ico s t), e ∈ B ∧ e.1 ≤ s ∧ t ≤ e.2 ∧ s < t := by
    intro e he
    obtain ⟨h0, i, h1, h2⟩ := mem_meetBins.mp he
    exact ⟨h0, not_lt.mp fun h3 => (hB e h0).1 ⟨h3, h1.1.trans_lt h2.2⟩,
      not_lt.mp fun h3 => (hB e h0).2 ⟨h2.1.trans_lt h1.2, h3⟩, h2.1.trans_lt h2.2⟩
  obtain ⟨a1, a2, a3, a4⟩ := key e he
  obtain ⟨b1, b2, b3, -⟩ := key g hg
  rcases h.sep e a1 g b1 with h1 | h1 | h1
  · exact h1
  · linarith
  · linarith

end OracleCount
