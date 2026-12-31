module

public import BrownianRange.Lower
public import BrownianRange.Worst
import Mathlib.Tactic

/-! # The lower bound 0.1131 < C -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open SharpRisk

private theorem cubic (k : ℝ) (hk : k ∈ Icc (0:ℝ) (1/4)) :
    k^2 ≤ (0.14015*k + 1.87003*k^2 + (-2.91396)*k^3) * (1 - 33/40*(1-2*k)) := by
  have h : 0 ≤ k * ((0.14015 + 1.87003*k - 2.91396*k^2) * (7/40 + 33/20*k) - k) := by
    refine mul_nonneg hk.1 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hk.2) (sq_nonneg (k-1/7)), hk.1, mul_nonneg hk.1 hk.1,
      mul_nonneg hk.1 (sub_nonneg.2 hk.2)]
  nlinarith

/-- **C is larger than 0.1131.** -/
theorem sharpC_gt : (0.1131:ℝ) < sharpC := by
  have hn : 3 ≤ 1000000 := by norm_num
  have hw := worst_le hn (show (0:ℝ) < 3.7564 by norm_num)
  have hG := gamma_prod
  have hG0 : 0 < Real.Gamma (7/3) * Real.Gamma (5/3) := mul_pos
    (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  generalize Real.Gamma (7/3) * Real.Gamma (5/3) = G at *
  have hw2 := hw.trans (ENNReal.ofReal_le_ofReal (show _ ≤ (0.341922:ℝ) by
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith))
  have := lower_bound (b := 0.3017) (L := 33/40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (grid_nonempty (by norm_num)) grid_mem (by norm_num) hw2 cubic (by norm_num)
  norm_num at this ⊢
  linarith

end OracleCount.BrownianRange
