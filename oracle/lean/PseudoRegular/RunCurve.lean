module

public import PseudoRegular.RunEndpoints
import Information.Positive
import Budget.OrderWave
import Mathlib.Tactic

/-! The upper endpoint of the universal price and a strict saving at every positive ratio. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

/-- Any nonconstant density witnesses that the universal ceiling is sharp. -/
theorem priceU_tendsto : Tendsto priceU atTop (𝓝 regularK) := by
  refine tendsto_order.2 ⟨fun y hy => ?_,fun y hy => ?_⟩
  · suffices ∃ s, 0 ≤ s ∧ y < priceU s by
      obtain ⟨s,hs,h⟩ := this
      filter_upwards [eventually_ge_atTop s] with t ht
      exact h.trans_le (priceU_mono hs (hs.trans ht) ht)
    by_contra! hu
    let f := Budget.wave
    have h : H1Density f := Budget.wave_h1
    have hj := Information.J_pos h ⟨0,⟨le_rfl,zero_le_one⟩,by simp [f,Budget.wave,Budget.osc]⟩
    have hlim : limitingC f ≤ y * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
      refine le_of_tendsto (runG_tendsto_limitingC h) ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one (run_integrable h hs)
        ((Information.riskDensity_integrable h).const_mul y) fun x hx => ?_
      have hx' := h.nonneg x hx
      rw [mul_comm y]
      exact mul_le_mul_of_nonneg_left (hu _ (div_nonneg hs hx'))
        (Real.rpow_nonneg (mul_nonneg hx' (abs_nonneg _)) _)
    exact (mul_lt_mul_of_pos_right hy hj).not_ge hlim
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (priceU_le_regularK ht).trans_lt hy

theorem capG_saving {f : ℝ → ℝ} (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℝ, 0 < l → capG f l ≤ limitingC f - c * min l 1 := by
  obtain ⟨c,hc,hb⟩ := critical_improvement h hne
  refine ⟨c/2,half_pos hc,fun l hl => ?_⟩
  have hr := critical_floor hl
  refine le_of_tendsto (critical_mean h hl hr) ?_
  filter_upwards [hb _ (half_pos hl),eventually_gt_atTop 0,
    hr.eventually_const_lt (half_lt_self hl)] with n h1 hn h2
  refine (h1 _ ((lt_div_iff₀ (scale_pos hn)).mp h2).le).trans ?_
  have h3 : min l 1 / 2 ≤ min (l/2) 1 := le_min
    (by linarith [min_le_left l 1]) (by linarith [min_le_right l 1])
  linarith [mul_le_mul_of_nonneg_left h3 hc.le]

end OracleCount.PseudoRegular
