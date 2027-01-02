module
public import GridCounts.CostBoth
import Mathlib.Tactic

/-! # Absorbing the count factor in the window cost error

For oracle/notes/ratio-one-general.md, §5, (5.1). The penalty
L^(-6/5) per bin converts a count difference into the difference
of the normalized counts divided by L. When the error coefficient
times L is at most one half, one count controls both errors.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem stepRate_nonneg {L β u ω : ℝ} (hL : 1 ≤ L) (hu : 0 ≤ u) (ho : 0 ≤ ω) :
    0 ≤ stepRate L β u ω := by
  have hl := zero_lt_one.trans_le hL
  unfold stepRate
  split <;> positivity

theorem stepRate_le {L β u ω : ℝ} (hL : 1 ≤ L) (hu : 0 ≤ u) :
    stepRate L β u ω ≤ stepRate L 1 u ω := by
  have hl := zero_lt_one.trans_le hL
  simp only [stepRate,one_ne_zero,ite_false]
  split
  · gcongr
    positivity
  · exact le_rfl

theorem step_absorb {L H r : ℝ} {j k : ℕ} (hL : 0 < L) (_hH : 0 ≤ H) (_hr : 0 ≤ r)
    (hsmall : H*L*r ≤ 1/2)
    (h : L^(-(6:ℝ)/5)*((k:ℝ)-j) ≤ H*stepCount L j*r + H*stepCount L k*r) :
    stepCount L k ≤ 3*stepCount L j := by
  have he : L * (L^(-(6:ℝ)/5)*((k:ℝ)-j)) = stepCount L k-stepCount L j := by
    rw [← mul_assoc,mul_comm L,← Real.rpow_add_one hL.ne',
      show -(6:ℝ)/5+1 = -(1/5) by norm_num,Real.rpow_neg hL.le]
    unfold stepCount
    ring
  have hb := mul_le_mul_of_nonneg_left h hL.le
  rw [he] at hb
  have hj := zero_le_one.trans (step_count_bound hL j).1
  have hk := zero_le_one.trans (step_count_bound hL k).1
  linarith only [hb,mul_le_mul_of_nonneg_right hsmall (add_nonneg hj hk)]

end OracleCount.GridCone
