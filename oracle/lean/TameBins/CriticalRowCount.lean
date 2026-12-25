module

public import TameBins.CriticalInterface
import Mathlib.Tactic

/-!
# The number of bins whose last observation is in a set

`lastCount X B S k` is additive in `S` and at most the number of bins that meet `S`. For an interval
it differs by at most 2 from the number of bins inside.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Row
open OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {S T R : Set ℝ} {u v : ℝ} {k : ℕ}

/-- The bin `e` counts for `S` and the size `k`. -/
def Counts (X : Fin n → ℝ) (S : Set ℝ) (k : ℕ) (e : ℝ × ℝ) : Prop :=
  (k = 0 ∨ n * sampleMass X e.1 e.2 = k) ∧
    ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ S ∧ ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i

/-- All occupied bins for `k = 0`, and the bins with `k` observations for `k ≥ 1`. -/
def fitCount (X : Fin n → ℝ) (B : Bins) (k : ℕ) : ℕ :=
  if k = 0 then occupied X B else sizeCount X B k

open Classical in
theorem lastCount_card (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) (k : ℕ) :
    lastCount X B S k = (B.filter (Counts X S k)).card := by
  rw [lastCount, ← ncard_coe_finset]
  congr 1; ext e; simp [Counts]

theorem lastCount_mono (h : S ⊆ T) : lastCount X B S k ≤ lastCount X B T k := by
  classical
  rw [lastCount_card, lastCount_card]
  refine Finset.card_le_card (Finset.monotone_filter_right _ fun e _ he => ?_)
  obtain ⟨h1, i, h2, h3, h4⟩ := he
  exact ⟨h1, i, h2, h h3, h4⟩

theorem lastCount_union (h : Disjoint S T) :
    lastCount X B (S ∪ T) k = lastCount X B S k + lastCount X B T k := by
  classical
  rw [lastCount_card, lastCount_card, lastCount_card, ← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨h1, i, h2, h3 | h3, h4⟩
      · exact .inl ⟨h1, i, h2, h3, h4⟩
      · exact .inr ⟨h1, i, h2, h3, h4⟩
    · rintro (⟨h1, i, h2, h3, h4⟩ | ⟨h1, i, h2, h3, h4⟩)
      · exact ⟨h1, i, h2, .inl h3, h4⟩
      · exact ⟨h1, i, h2, .inr h3, h4⟩
  · refine Finset.disjoint_left.2 fun e he he' => ?_
    obtain ⟨-, i, h2, h3, h4⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨-, j, h5, h6, h7⟩ := (Finset.mem_filter.1 he').2
    have h8 : X i = X j := le_antisymm (h7 i h2) (h4 j h5)
    exact disjoint_left.1 h h3 (h8 ▸ h6)

theorem lastCount_empty : lastCount X B ∅ k = 0 := by
  classical
  rw [lastCount_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e - ⟨-, i, -, h, -⟩
  exact h

theorem lastCount_le (h : ∀ i, X i ∈ S → X i ∈ T) : lastCount X B S k ≤ meets X B T := by
  classical
  rw [lastCount_card, meets]
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨h1, -, i, h2, h3, -⟩ := Finset.mem_filter.1 he
  exact mem_meetBins.2 ⟨h1, i, h2, h i h3⟩

/-- Two sets that agree outside of `R`. -/
theorem lastCount_close (h : S ⊆ T ∪ R) (h' : T ⊆ S ∪ R) :
    |(lastCount X B S k : ℝ) - lastCount X B T k| ≤ meets X B R := by
  have key : ∀ {S T : Set ℝ}, S ⊆ T ∪ R →
      (lastCount X B S k : ℝ) ≤ lastCount X B T k + meets X B R := fun {S T} h => by
    have h1 : S ⊆ T ∪ (R \ T) := by rwa [union_sdiff_self]
    have h2 := (lastCount_mono (X := X) (B := B) (k := k) h1).trans_eq
      (lastCount_union disjoint_sdiff_right)
    have h3 := lastCount_le (X := X) (B := B) (k := k) (S := R \ T) (T := R) fun _ h => h.1
    exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
  rw [abs_le]; constructor <;> linarith [key h, key h']

theorem count_eq (X : Fin n → ℝ) (B : Bins) (k : ℕ) : fitCount X B k = lastCount X B univ k := by
  classical
  have key (e : ℝ × ℝ) (h : 0 < sampleMass X e.1 e.2) :
      ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ univ ∧ ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i := by
    obtain ⟨i₀, h0⟩ := sampleMass_pos.1 h
    obtain ⟨i, h1, h2⟩ := (Finset.univ.filter fun i => X i ∈ Ico e.1 e.2).exists_max_image X
      ⟨i₀, by simpa using h0⟩
    exact ⟨i, by simpa using h1, mem_univ _, fun j hj => h2 j (by simpa using hj)⟩
  rw [lastCount_card, fitCount]
  split_ifs with hk
  · rw [occupied]
    congr 1
    refine Finset.filter_congr fun e _ => ⟨fun h => ⟨.inl hk, key e h⟩, ?_⟩
    rintro ⟨-, i, h1, -⟩
    exact sampleMass_pos.2 ⟨i, h1⟩
  · rw [sizeCount]
    congr 1
    refine Finset.filter_congr fun e _ => ⟨fun h => ⟨.inr h, key e ?_⟩,
      fun h => h.1.resolve_left hk⟩
    have h1 : (0 : ℝ) < n * sampleMass X e.1 e.2 := by
      rw [h]; exact_mod_cast Nat.pos_of_ne_zero hk
    exact pos_of_mul_pos_right h1 (Nat.cast_nonneg n)

/-- The bins inside an interval, and the bins with their last observation there. -/
theorem lastCount_inside (hB : LineFit X B) (hX : ∀ i, X i ≠ u ∧ X i ≠ v)
    (h1 : Ioo u v ⊆ S) (h2 : S ⊆ Icc u v) :
    |(lastCount X B S k : ℝ) - fitCount X (insideBins B u v) k| ≤ 2 := by
  classical
  have h3 : lastCount X (insideBins B u v) S k = fitCount X (insideBins B u v) k := by
    rw [count_eq, lastCount_card, lastCount_card]
    congr 1
    refine Finset.filter_congr fun e he => ⟨?_, ?_⟩
    · rintro ⟨h4, i, h5, -, h6⟩; exact ⟨h4, i, h5, mem_univ _, h6⟩
    · rintro ⟨h4, i, h5, -, h6⟩
      obtain ⟨-, h7, h8⟩ := Finset.mem_filter.1 he
      exact ⟨h4, i, h5, h1 ⟨(h7.trans h5.1).lt_of_ne (hX i).1.symm, h5.2.trans_le h8⟩, h6⟩
  have h4 : fitCount X (insideBins B u v) k ≤ lastCount X B S k := by
    rw [← h3, lastCount_card, lastCount_card]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have h5 : lastCount X B S k ≤ fitCount X (insideBins B u v) k + 2 := by
    rw [← h3, lastCount_card, lastCount_card]
    refine (Finset.card_le_card (t := (insideBins B u v).filter (Counts X S k) ∪
      ((B.filter fun e => e.1 < u ∧ u < e.2) ∪ B.filter fun e => e.1 < v ∧ v < e.2))
      fun e he => ?_).trans ?_
    · obtain ⟨h6, h7⟩ := Finset.mem_filter.1 he
      obtain ⟨-, i, h8, h9, -⟩ := id h7
      obtain ⟨h10, h11⟩ := h2 h9
      simp only [Finset.mem_union, Finset.mem_filter, insideBins]
      by_cases h12 : u ≤ e.1
      · by_cases h13 : e.2 ≤ v
        · exact .inl ⟨⟨h6, h12, h13⟩, h7⟩
        · exact .inr (.inr ⟨h6, h8.1.trans_lt (h11.lt_of_ne (hX i).2), not_le.1 h13⟩)
      · exact .inr (.inl ⟨h6, not_le.1 h12, h10.trans_lt h8.2⟩)
    · refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      exact (Finset.card_union_le _ _).trans (add_le_add (Finite.straddle hB u)
        (Finite.straddle hB v))
  have h4 : (fitCount X (insideBins B u v) k : ℝ) ≤ lastCount X B S k := by exact_mod_cast h4
  have h5 : (lastCount X B S k : ℝ) ≤ fitCount X (insideBins B u v) k + 2 := by exact_mod_cast h5
  rw [abs_le]; constructor <;> linarith

end TameBins.Profile.Tails.Row
