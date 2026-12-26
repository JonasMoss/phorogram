module

public import PseudoRegular.MenuMaximum
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

private theorem fee_log_le {t l : ℝ} (ht : 1 < t) (hl : 0 < l) :
    log (1+l) ≤ 2*log t + l/t^2 := by
  have ht0 : 0 < t := by linarith
  have hh := log_le_sub_one_of_pos (show 0 < (1+l)/t^2 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat, add_div] at hh
  linarith [div_le_one_of_le₀ (show 1 ≤ t^2 by nlinarith) (sq_nonneg t)]

/-- The run charge and a slightly enlarged deterministic fee absorb the sharp
square-root envelope while leaving a fixed fraction of both scales in reserve. -/
theorem window_fee (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ l : ℝ, 0 < l →
      √(binRate*l*log (1+l)) + c*(t+log t/t*l) ≤ t + (binRate/2+ε)*log t/t*l := by
  have hb := binRate_pos
  let c := min (ε/4) (ε/(binRate+ε))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ ε/4 := min_le_left _ _
  have hc2 : c*(binRate+ε) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc3 : 0 < 1-c := by nlinarith
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (4*√binRate/ε))] with t ht hg
  intro l hl
  have ht0 : 0 < t := by linarith
  have hp := Real.log_pos ht
  let u := (1-c)*t
  let v := (binRate/2+ε/2)*log t/t*l
  let w := √binRate*l/t
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := by unfold w; positivity
  have hmain : 2*binRate*l*log t ≤ 4*u*v := by
    have hf : 2*binRate ≤ 4*(1-c)*(binRate/2+ε/2) := by linarith
    calc
      _ ≤ 4*(1-c)*(binRate/2+ε/2)*(l*log t) := by
        rw [mul_assoc (2*binRate)]
        exact mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := by unfold u v; field_simp
  have hw2 : w^2 = binRate*l*(l/t^2) := by
    unfold w
    rw [div_pow,mul_pow,sq_sqrt hb.le]
    ring
  have hrad : √(binRate*l*log (1+l)) ≤ u+v+w := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hf := mul_le_mul_of_nonneg_left (fee_log_le ht hl) (show 0 ≤ binRate*l by positivity)
    linarith [sq_nonneg (u-v),mul_nonneg (add_pos hu hv).le hw.le]
  have hw' : w ≤ ε/4*log t/t*l := by
    have hh := (div_le_iff₀ he).mp hg
    unfold w
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) ht0.le) hl.le
  apply le_trans (add_le_add hrad le_rfl)
  unfold u v
  simp only [div_eq_mul_inv] at hw' ⊢
  linarith [mul_le_mul_of_nonneg_right hc1 (show 0 ≤ log t*t⁻¹*l by positivity)]

end OracleCount.PseudoRegular
