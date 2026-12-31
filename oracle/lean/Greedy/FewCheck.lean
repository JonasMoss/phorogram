import Greedy.FewTheorem
import Greedy.PoolExample

/-!
# Few odd parts: examples and axioms

The density is 1/2 + x. One greedy tree does not reach the best constant, even if any of its cuts may
be deleted (`one_tree_example`). Neither do the starts 1, 2, 4, 8 (`doubled_starts_example`).

The axioms must be `[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory Set Filter GreedyLimits GreedyPool GreedyStuck
open OracleCount.GeneralPilot (sampleLaw oracleLoss)
noncomputable section
namespace GreedyFew

theorem one_tree_example : ∃ δ > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∃ Bad : Set (Fin n → ℝ),
    (sampleLaw (fun x => 1/2 + x) n).real Bad ≤ η ∧ ∀ X ∉ Bad, ∀ pick : GreedyStuck.Rule (List.ofFn X),
      Greedy (fun x => 1/2 + x) pick → ∀ S ⊆ treeCuts pick 1,
        oracleLoss (fun x => 1/2 + x) X + δ*(n:ℝ)^(-(2/3):ℝ) ≤ poolLoss (fun x => 1/2 + x) S := by
  obtain ⟨δ, hδ, ρ, hρ, h⟩ := few_starts one_pos one_le_two 1
  rw [line_one] at h
  refine ⟨δ, hδ, fun η hη => ?_⟩
  filter_upwards [h η hη, scale_grows.eventually_ge_atTop (1/ρ)] with n hn hT
  obtain ⟨Bad, h1, h2⟩ := hn [1] (fun j hj => by
    obtain rfl := List.mem_singleton.mp hj
    refine ⟨one_pos, ?_⟩
    rw [div_le_iff₀ hρ, mul_comm] at hT
    change ((1:ℕ):ℝ) ≤ ρ*scale n
    rw [Nat.cast_one]; exact hT) (by decide)
  refine ⟨Bad, h1, fun X hX pick hp S hS => h2 X hX (fun _ => pick) (fun _ _ => hp) S fun c hc => Or.inl ⟨1, by simp, hS hc⟩⟩

theorem doubled_starts_example : ¬ ReachesBest (fun x => 1/2 + x) (fun _ => [1, 2, 4, 8])
    (OracleCount.SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ)) := by
  have h : SmallLists fun _ => [1, 2, 4, 8] :=
    ⟨Eventually.of_forall fun n => by decide, tendsto_const_nhds.div_atTop scale_grows⟩
  have key := (reaches_best_iff one_pos one_le_two h).not.mpr fun ho => by
    obtain ⟨n, hn⟩ := (ho.eventually_gt_atTop (oddCount [1, 2, 4, 8])).exists
    exact lt_irrefl _ hn
  simpa only [GreedyMany.coefficient, line_one, mul_one] using key

#print axioms few_starts
#print axioms reaches_best_iff
#print axioms one_tree_example
#print axioms doubled_starts_example

end GreedyFew
