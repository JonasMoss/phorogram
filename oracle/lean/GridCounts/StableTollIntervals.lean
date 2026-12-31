module
public import GridCounts.StableTollLight
public import GridCounts.StableVisitNearPack
public import GridCounts.StableVisitFar
import Mathlib.Tactic

/-! # Disjoint families of reference intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The sum of the separate local gains never exceeds the full gain.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y : ℕ → ℝ} {j m a b c d : ℕ} {ι : Type} {I : Finset ι} {f g : ι → ℕ}

/-- Intervals measured by their closed sets of reference knots. -/
def tollFamily (I : Finset ι) (f g : ι → ℕ) (j : ℕ) : Prop :=
  (∀ i ∈ I, f i < g i ∧ g i ≤ j) ∧
    ∀ i ∈ I, ∀ k ∈ I, i ≠ k → g i < f k ∨ g k < f i

theorem tollFamily.subset {J : Finset ι} (h : tollFamily I f g j) (hs : J ⊆ I) :
    tollFamily J f g j :=
  ⟨fun i hi => h.1 i (hs hi),fun i hi k hk => h.2 i (hs hi) k (hs hk)⟩

theorem tollFamily.disjoint (h : tollFamily I f g j) (hx : Route S l r x j) :
    ∀ i ∈ I, ∀ k ∈ I, i ≠ k → x (g i) < x (f k) ∨ x (g k) < x (f i) := by
  intro i hi k hk hn
  exact (h.2 i hi k hk hn).imp (hx.mono (h.1 i hi).2 ((h.1 k hk).1.le.trans (h.1 k hk).2) ·)
    (hx.mono (h.1 k hk).2 ((h.1 i hi).1.le.trans (h.1 i hi).2) ·)

theorem tollFamily.sum (h : tollFamily I f g j) (G : ℕ → ℝ)
    (hm : ∀ i k, i ≤ k → k ≤ j → G i ≤ G k) (h₀ : 0 ≤ G 0) :
    ∑ i ∈ I, (G (g i) - G (f i)) ≤ G j := by
  let A := fun i => Finset.Ico (f i) (g i)
  have hd : (↑I : Set ι).PairwiseDisjoint A := by
    intro i hi k hk hn
    refine disjoint_left.mpr fun n hn₁ hn₂ => ?_
    have h₁ := mem_Ico.mp hn₁
    have h₂ := mem_Ico.mp hn₂
    rcases h.2 i hi k hk hn with hl|hr <;> omega
  have hu : I.biUnion A ⊆ range j := by
    intro n hn
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hn
    exact mem_range.mpr ((mem_Ico.mp hn).2.trans_le (h.1 i hi).2)
  calc
    _ = ∑ i ∈ I.biUnion A, (G (i+1) - G i) := by
      rw [sum_biUnion hd]
      exact sum_congr rfl fun i hi => (sum_Ico_sub G (h.1 i hi).1.le).symm
    _ ≤ ∑ i ∈ range j, (G (i+1) - G i) :=
      sum_le_sum_of_subset_of_nonneg hu (fun _ hi _ =>
        sub_nonneg.mpr (hm _ _ (Nat.le_succ _) (mem_range.mp hi)))
    _ ≤ G j := by rw [sum_range_sub]; exact sub_le_self _ h₀

theorem tollFamily.local_sum (h : tollFamily I f g j) (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (W : ℝ → ℝ) (v : ℝ) :
    ∑ i ∈ I, tollLocal S W x (f i) (g i) v ≤ tollGain S l x (fee W id v) j := by
  refine (sum_le_sum fun i hi => hx.toll_local_le hs (h.1 i hi).1.le (h.1 i hi).2 W v).trans
    (h.sum _ (fun _ _ hik hk => hx.toll_gain_mono hs hik hk _) ?_)
  have h₀ := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites]) (Nat.zero_le j) (fee W id v)).2
  rw [tollPrefix_empty] at h₀
  exact sub_nonneg.mpr h₀

end OracleCount.GridCone
