module
public import GridCounts.StableEnergy
import Mathlib.Tactic

/-! # Count imbalance forces distributed slope error

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each bin is incident to at most two unmatched knots. Summing the
capped charges gives a bound uniform over the number of bins,
without any assumption on the rival's geometry.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

variable {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ} {S : Set ℝ} {l r a B b : ℝ}

theorem Route.count_energy (hx : Route S l r x j) (hy : Route S l r y m)
    (hm : 0 < m) (ha : 0 < a) (hB : 0 < B) (hb : 0 ≤ b) :
    ((j:ℝ) - m - (badTriple W B a x j).card) * min b (a^2/(2*B)) ≤
      2*cappedEnergy W b x j y m := by
  let I := unmatched x j y m \ badTriple W B a x j
  let f (i : ℕ) := min b (slopeRow W x i y m)
  have hf (i : ℕ) : 0 ≤ f i := le_min hb slopeRow_nonneg
  have hi (i : ℕ) (h : i ∈ I) : i < j-1 :=
    mem_range.mp (mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  have hcard : (j:ℝ) - m - (badTriple W B a x j).card ≤ I.card := by
    have h₁ := hx.count_unmatched hy hm
    have h₂ : (unmatched x j y m).card ≤ I.card + (badTriple W B a x j).card := by
      apply le_trans _ (card_union_le I (badTriple W B a x j))
      apply Finset.card_le_card
      intro i hi
      by_cases hb' : i ∈ badTriple W B a x j
      · exact Finset.mem_union_right _ hb'
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hb'⟩)
    have h₃ := (Nat.cast_le (α := ℝ)).mpr h₂
    rw [Nat.cast_add] at h₃
    linarith only [h₁,h₃]
  have hI : I ⊆ range j := fun i h => mem_range.mpr (by have := hi i h; omega)
  have hI' : I.image Nat.succ ⊆ range j := by
    intro i h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have := hi k hk
    exact mem_range.mpr (by omega)
  refine (mul_le_mul_of_nonneg_right hcard (le_min hb (by positivity))).trans ?_
  rw [← nsmul_eq_mul,← sum_const,two_mul (cappedEnergy _ _ _ _ _ _)]
  refine le_trans (b := ∑ i ∈ I, (f i + f (i+1))) (sum_le_sum fun i h =>
    hx.unmatched_energy hy (Finset.mem_sdiff.mp h).1 ha hB hb (Finset.mem_sdiff.mp h).2) ?_
  rw [sum_add_distrib,← sum_image (f := f) Nat.succ_injective.injOn]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hI (fun i _ _ => hf i))
    (sum_le_sum_of_subset_of_nonneg hI' (fun i _ _ => hf i))

end OracleCount.GridCone
