module
public import Penalised.FastScanCellScale
import Mathlib.Tactic

/-! Scales for translating the interior of a cell while retaining
the two exterior ramps. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMargin
open Filter Topology Real ScanCellScale

def margin (L : ℝ) := trim L / L
def delta (L : ℝ) := (log L)^4 / √L
def height (A L : ℝ) := A * √L * √(duration L * log L)

variable {ι : Type*} {l : Filter ι} {L : ι → ℝ}

theorem log_pow_trim (hL : Tendsto L l atTop) (k : ℕ) :
    Tendsto (fun n => (log (L n))^k / trim (L n)) l (𝓝 0) := by
  have hr : (0:ℝ) < 1/20 := by norm_num
  have hlog : Tendsto (fun n => (log (L n))^k / (L n)^((1:ℝ)/20)) l (𝓝 0) := by
    simpa only [Function.comp_def,rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (k:ℝ) hr).tendsto_div_nhds_zero.comp hL
  have h := hlog.mul (count_small hL hr)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [trim,scale_eq hn,div_div_eq_mul_div,div_mul_div_comm,← rpow_add hn]
  norm_num

theorem margin_positive (hL : Tendsto L l atTop) :
    ∀ᶠ n in l, 0 < margin (L n) := by
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    (trim_top hL).eventually (eventually_gt_atTop 0)] with n hn ht
  exact div_pos ht hn

theorem delta_nonneg (x : ℝ) : 0 ≤ delta x := by unfold delta; positivity

private theorem delta_sq {x : ℝ} (hx : 1 < x) (hm : 0 < margin x) :
    (delta x / √(margin x * log x))^2 = (log x)^7 / trim x := by
  have h := log_pos hx
  have h₀ := zero_lt_one.trans hx
  rw [div_pow,sq_sqrt (mul_pos hm h).le,delta,div_pow,sq_sqrt h₀.le,margin]
  field_simp

theorem delta_ratio (hL : Tendsto L l atTop) :
    Tendsto (fun n => delta (L n) / √(margin (L n) * log (L n))) l (𝓝 0) := by
  have h := (log_pow_trim hL 7).sqrt
  rw [sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 1),margin_positive hL] with n hn hm
  rw [← delta_sq hn hm, sqrt_sq (div_nonneg (delta_nonneg _) (sqrt_nonneg _))]

theorem delta_ratio_log (hL : Tendsto L l atTop) :
    Tendsto (fun n => delta (L n) / √(margin (L n) * log (L n)) * log (L n)) l (𝓝 0) := by
  have h := (log_pow_trim hL 9).sqrt
  rw [sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 1),margin_positive hL] with n hn hm
  symm
  rw [← sqrt_sq (mul_nonneg (div_nonneg (delta_nonneg _) (sqrt_nonneg _)) (log_pos hn).le),
    mul_pow,delta_sq hn hm,div_mul_eq_mul_div,← pow_add]


private theorem exponent_eq {x : ℝ} (hx : 1 < x) (hm : 0 < margin x) (A : ℝ) :
    delta x / √(margin x * log x) * log x * (2*A + delta x / √(margin x * log x)) =
      (2 * |delta x| * (A * √(margin x * log x)) + (delta x)^2) / margin x := by
  have hp := mul_pos hm (log_pos hx)
  have hs := sqrt_pos.mpr hp
  rw [abs_of_nonneg (delta_nonneg _)]
  field_simp
  rw [sq_sqrt hp.le]
  ring

/-- Two translations together incur a multiplicative factor tending
to one, at either sign of the displacement. -/
theorem translation (hL : Tendsto L l atTop) (A : ℝ) :
    Tendsto (fun n => exp (-(2 * |delta (L n)| * (A * √(margin (L n) * log (L n))) +
      (delta (L n))^2) / margin (L n))) l (𝓝 1) := by
  have h := ((delta_ratio_log hL).mul ((delta_ratio hL).const_add (2*A))).neg.rexp
  rw [zero_mul,neg_zero,exp_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 1),margin_positive hL] with n hn hm
  rw [exponent_eq hn hm,neg_div]

theorem height_ratio (hL : Tendsto L l atTop) (A : ℝ) :
    Tendsto (fun n => height A (L n) / trim (L n)) l (𝓝 0) := by
  have h := (endpoint_ratio hL (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (A/4)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [height,add_zero,← mul_assoc (8:ℝ),show (8:ℝ)*2 = 4^2 by norm_num,
    sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 4),
    sqrt_mul hn.le,sqrt_mul (duration_pos hn).le]
  ring

theorem delta_gain (hL : Tendsto L l atTop) :
    Tendsto (fun n => delta (L n) * √(L n) / (log (L n))^2) l atTop := by
  refine ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_log_atTop.comp hL)).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 1)] with n hn
  have hp := log_pos hn
  have hs := sqrt_pos.mpr (zero_lt_one.trans hn)
  simp only [Function.comp_apply,delta,div_mul_cancel₀ _ hs.ne']
  field_simp

end OracleCount.Penalised.Extreme.Fast.ScanMargin
