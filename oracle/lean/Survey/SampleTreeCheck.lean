import Survey.SampleTree

/-! `Survey.sample_tree` for a concrete class, and the axioms. Run with
`lake env lean oracle/lean/Survey/SampleTreeCheck.lean`. -/

open scoped ENNReal
noncomputable section
namespace Survey
open SampleTree

/-- The ball with p = 1 and v = 1, at the noise level 1/10. -/
example : ⨆ b ∈ dyadicBall 1 1, treeCost (1/10) b ≤ 261 * minimaxRisk (1/10) (dyadicBall 1 1) :=
  (sample_tree_ball (by norm_num) zero_le_one 1).1

/-- This ball contains the b that is 1 on [0,1] and 0 elsewhere. -/
example : (fun I => if I = [] then 1 else 0) ∈ dyadicBall 1 1 := by
  simpa using dyadicBall_nontrivial one_pos one_pos

/-- There both sides are positive and finite: the worst cost is at least 1/100, and the risk is at most 1. -/
example : ENNReal.ofReal (1/100) ≤ ⨆ b ∈ dyadicBall 1 1, treeCost (1/10) b ∧ minimaxRisk (1/10) (dyadicBall 1 1) ≤ 1 := by
  constructor
  · have hb : (fun I => if I = [] then 1 else 0) ∈ dyadicBall 1 1 := by
      simpa using dyadicBall_nontrivial one_pos one_pos
    refine le_iSup₂_of_le _ hb (le_iInf₂ fun T _ => ?_)
    rcases T.eq_empty_or_nonempty with rfl | hT
    · refine le_add_right ((ENNReal.ofReal_le_ofReal (by norm_num : (1/100:ℝ) ≤ 1)).trans ?_)
      refine le_trans ?_ (sum_le_tsum {([] : Node)})
      simp
    · refine le_add_left ?_
      rw [show ((1:ℝ)/10)^2 = 1/100 by norm_num]
      exact le_mul_of_one_le_right' (by exact_mod_cast hT.card_pos)
  · refine (iInf₂_le (fun _ => 0) measurable_const).trans (iSup₂_le fun b hb => ?_)
    have h := hb {[]} (by simp)
    have e : inside b [] = ∑' I, ENNReal.ofReal (b I ^ 2) := by simp [inside]
    have h' : inside b [] ^ ((1:ℝ)/2) ≤ 1 := by simpa using h
    have h1 : inside b [] ≤ 1 := by
      have := ENNReal.rpow_le_rpow h' (by norm_num : (0:ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, ENNReal.one_rpow, show (1:ℝ)/2 * 2 = 1 by norm_num, ENNReal.rpow_one] at this
    simpa [risk, e] using h1

/-- The swap at [0,1] exchanges the two halves, and the swap at [0,1/2] leaves the right half alone. -/
example (J : Node) : swapHalves [] (false :: J) = true :: J ∧ swapHalves [false] (true :: J) = true :: J ∧
    swapHalves [false] (false :: false :: J) = false :: true :: J := by simp [swapHalves]

#check @sample_tree
#print axioms sample_tree
#print axioms sample_tree_ball
#print axioms dyadicBall_nontrivial
end Survey
