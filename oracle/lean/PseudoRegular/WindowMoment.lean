module

public import PseudoRegular.MenuMaximum
import Mathlib.Tactic

open Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem log_window_sq {t L : ℝ} (ht : 1 ≤ t) (hl : 0 < L) :
    (log (1+L))^2 ≤ 8*(log t)^2 + 8*(L/t^2) := by
  have ht' : 0 < t := by linarith
  have hs : √(1+L) ≤ t + √L := by
    apply sqrt_le_iff.mpr
    constructor
    · positivity
    nlinarith [sq_sqrt hl.le, mul_nonneg ht'.le (sqrt_nonneg L)]
  have hx := log_le_sub_one_of_pos (show 0 < √(1+L)/t by positivity)
  rw [log_div (by positivity) ht'.ne', log_sqrt (by positivity)] at hx
  have hu : log (1+L) ≤ 2*(log t + √L/t) := by
    have hd := div_le_div_of_nonneg_right hs ht'.le
    rw [add_div,div_self ht'.ne'] at hd
    linarith
  have hh := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ 1+L)) hu 2
  rw [show L/t^2 = (√L/t)^2 by rw [div_pow,sq_sqrt hl.le]]
  nlinarith [sq_nonneg (log t - √L/t)]

/-- A uniform envelope for the fourth moment on every length band. -/
theorem window_moment (η C : ℝ) (he : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ L : ℝ, 0 < L →
      C + η*(log (1+L))^2 ≤ 32*η*(log t)^2*(1+log t/t^2*L) := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.const_mul_atTop he).eventually (eventually_ge_atTop C)] with t ht hh hc
  intro L hl
  have h2 : 1 ≤ (log t)^2 := one_le_pow₀ hh
  have h3 : 1 ≤ (log t)^2 * log t := one_le_mul_of_one_le_of_one_le h2 hh
  have h4 : C ≤ η*(log t)^2 := hc.trans (mul_le_mul_of_nonneg_left (by nlinarith) he.le)
  have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ η*(L/t^2) by positivity)
  rw [show log t/t^2*L = log t*(L/t^2) by ring]
  linarith only [h4,h5,mul_le_mul_of_nonneg_left (log_window_sq ht hl) he.le,
    show 0 ≤ η*(log t)^2 by positivity,show 0 ≤ η*(L/t^2) by positivity]

end OracleCount.PseudoRegular
