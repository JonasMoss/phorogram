import Survey.SampleTreeDensity

/-! `Survey.sample_tree_density_lower` and `_upper` for concrete classes, and the axioms. Run with
`lake env lean oracle/lean/Survey/SampleTreeDensityCheck.lean`. -/

open scoped ENNReal
noncomputable section
namespace Survey
open SampleTree

/-- The densities f ≤ 2 with V_1(f) ≤ 1/2, from 100 observations. -/
example : ⨆ f ∈ densityBall 2 1 (1/2), flatCost 100 f ≤
    ENNReal.ofReal (110000 * 2^2) * sampleMinimax 100 (densityBall 2 1 (1/2)) :=
  (sample_tree_density_ball (by norm_num) (by norm_num) zero_le_one _).1

/-- This class contains the density that is 3/2 on [0,1/2) and 1/2 on [1/2,1). -/
example : twoStep ∈ densityBall 2 1 (1/2) := twoStep_mem (by norm_num)

/-- There the worst cost is at least 1/100, so the theorem gives a positive lower bound for the risk. -/
example : ENNReal.ofReal (1/100) ≤ ⨆ f ∈ densityBall 2 1 (1/2), flatCost 100 f := by
  refine le_iSup₂_of_le _ (twoStep_mem (by norm_num)) ?_
  rw [flatCost_eq]
  refine le_iInf₂ fun T _ => ?_
  rcases T.eq_empty_or_nonempty with rfl | hT
  · refine le_add_right ((ENNReal.ofReal_le_ofReal (by norm_num : (1/100:ℝ) ≤ (1/2)^2)).trans ?_)
    refine le_trans ?_ (le_tsum _ ([] : Node))
    simp [haar_twoStep]
  · refine le_add_left ?_
    push_cast
    exact le_mul_of_one_le_right' (by exact_mod_cast hT.card_pos)

/-- The worst cost is at most 4, so the upper bound is finite. -/
example : ⨆ f ∈ densityBall 2 1 (1/2), flatCost 100 f ≤ 4 := by
  refine iSup₂_le fun f hf => ?_
  have h := hf.1
  rw [flatCost_eq]
  refine (iInf₂_le ∅ fun I hI => by simp at hI).trans ?_
  rw [bias_empty h.bd, h.avg, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, ← ENNReal.ofReal_ofNat]
  refine ENNReal.ofReal_le_ofReal ((avg_mono (h.bd.sub (.const _)).sq (.const _) fun x => ?_).trans_eq (avg_const _))
  nlinarith [h.nonneg x, h.le x]

/-- All densities f ≤ 2 form a class with both conditions. -/
example : ClosedClass {f | DensityLE 2 f} := closed_bounded (by norm_num)

#check @sample_tree_density_upper
#check @sample_tree_density_lower
#print axioms sample_tree_density_upper
#print axioms sample_tree_density_lower
#print axioms sample_tree_density_height
#print axioms sample_tree_density_ball
#print axioms twoStep_mem
#print axioms closed_bounded
end Survey
