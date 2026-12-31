module
public import GridCounts.StableHeightSites
import Mathlib.Tactic

/-! # Bins touching a marked site

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count closed bins so an endpoint is allowed to witness a hit on
both sides. Each site lies in at most one right-open bin and is
the right endpoint of at most one bin.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

def hitBins (N : Finset ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun n => ∃ p ∈ N, y n ≤ p ∧ p ≤ y (n+1)

theorem Route.hitBins_le {S : Set ℝ} {l r : ℝ} {y : ℕ → ℝ} {m : ℕ}
    (hy : Route S l r y m) (N : Finset ℝ) : (hitBins N y m).card ≤ 2*N.card := by
  let I := hitBins N y m
  have hm (n) (hn : n ∈ I) : n < m := mem_range.mp (mem_filter.mp hn).1
  have h (n) (hn : n ∈ I) : ∃ p ∈ N, y n ≤ p ∧ p ≤ y (n+1) := (mem_filter.mp hn).2
  choose! f hf hl hr using h
  let P (n : ℕ) := f n < y (n+1)
  rw [two_mul, ← card_filter_add_card_filter_not (s := I) P]
  apply Nat.add_le_add
  · refine card_le_card_of_injOn f (fun i hi => hf i (mem_filter.mp hi).1) ?_
    intro i hi k hk he
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    obtain ⟨hk,hrk⟩ := mem_filter.mp hk
    exact hy.refine_unique (hm i hi) (hm k hk) (hl i hi) hri
      ((hl k hk).trans_eq he.symm) (he.trans_lt hrk)
  · have hright (i) (hi : i ∈ I.filter (fun n => ¬ P n)) : y (i+1) = f i :=
      le_antisymm (le_of_not_gt (mem_filter.mp hi).2) (hr i (mem_filter.mp hi).1)
    refine card_le_card_of_injOn f (fun i hi => hf i (mem_filter.mp hi).1) ?_
    intro i hi k hk he
    exact Nat.succ.inj (hy.mono.injOn (show i+1 ≤ m from hm i (mem_filter.mp hi).1)
      (show k+1 ≤ m from hm k (mem_filter.mp hk).1)
      ((hright i hi).trans (he.trans (hright k hk).symm)))

end OracleCount.GridCone
