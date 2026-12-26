module

public import PseudoRegular.RunMean
public import PseudoRegular.RunDual
import Mathlib.Tactic

/-! The price lower bound at zero and for densities with vanishing oracle constant. -/
open MeasureTheory Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

theorem runPricedLoss_zero (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :
    runPricedLoss f 0 X = n * oracleLoss f X := by
  simp only [oracleLoss,runPricedLoss,zero_mul,add_zero,Real.mul_iInf_of_nonneg n.cast_nonneg]

theorem runLower_zero {f : ℝ → ℝ} (h : H1Density f) : RunLower f 0 := by
  intro ε he
  rw [runG_free]
  filter_upwards [(oracle_tendsto h).eventually_const_lt (sub_lt_self _ he),
    eventually_gt_atTop 0] with n hlim hn
  simp only [runPricedLoss_zero,integral_const_mul]
  rw [← scale_cube n, pow_succ, mul_right_comm, mul_div_cancel_right₀ _ (scale_pos hn).ne',
    scale_sq]
  exact hlim.le

theorem runLower_flat {f : ℝ → ℝ} (h : H1Density f) (h0 : runG f 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : RunLower f t := by
  rw [runG_free] at h0
  have hz : limitingC f = 0 := by
    rw [limitingC,(mul_eq_zero.mp h0).resolve_left sharpC_pos.ne',mul_zero]
  intro ε he
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact le_trans ((sub_le_self _ he.le).trans ((runG_le h ht).trans_eq hz))
    (div_nonneg (integral_nonneg (runPricedLoss_nonneg f ht)) (scale_pos hn).le)

end OracleCount.PseudoRegular
