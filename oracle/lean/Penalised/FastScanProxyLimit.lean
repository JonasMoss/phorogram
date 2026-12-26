module
public import Penalised.FastScanProxy
public import Penalised.FastScanCellScale
import Mathlib.Tactic

/-! Vanishing error in the two-anchor comparison for a cell of
duration L^(-9/10). All deterministic bounds apply simultaneously
to every pair of positions and every admissible pair of anchors. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanProxyLimit
open Filter Topology Real ScanProxy ScanCellScale

def quarter (L : ℝ) := (log L/L)^((1:ℝ)/4)

/-- Uniform upper bound for the four terms of ScanProxy.comparison. -/
def bound (L a K r : ℝ) :=
  (a*√L)^2/4 * K * duration L * (duration L + K * quarter L) +
  |a| * √L * duration L * (K * √(log L) + K * (K * √(log L))) +
  (4 * (K * √(log L)) * (K * √(duration L * log L)) / r +
    2 * (K * √(log L))^2 * duration L / r^2)

section Limits
variable {ι : Type*} {l : Filter ι} {L : ι → ℝ}

theorem cell_sq (hL : Tendsto L l atTop) :
    Tendsto (fun n => L n * duration (L n) * duration (L n)) l (𝓝 0) := by
  have hp : (0:ℝ) < 4/5 := by norm_num
  refine (((tendsto_rpow_atTop hp).comp hL).inv_tendsto_atTop).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [scale_eq hn,duration,← rpow_add hn,show (1:ℝ)/10 + -(9:ℝ)/10 = -(4/5) by norm_num,
    rpow_neg hn.le]
  rfl

theorem cell_quarter (hL : Tendsto L l atTop) :
    Tendsto (fun n => L n * duration (L n) * quarter (L n)) l (𝓝 0) := by
  have hp : (0:ℝ) < 3/20 := by norm_num
  refine ((isLittleO_log_rpow_rpow_atTop (1/4) hp).tendsto_div_nhds_zero.comp hL).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 1)] with n hn
  have h := zero_lt_one.trans hn
  rw [scale_eq h,quarter,div_rpow (log_pos hn).le h.le,div_eq_mul_inv (log (L n)^((1:ℝ)/4)),
    ← rpow_neg h.le,mul_left_comm,← rpow_add h,show (1:ℝ)/10 + -(1/4) = -(3/20) by norm_num,
    rpow_neg h.le,← div_eq_mul_inv]
  rfl

theorem cell_linear (hL : Tendsto L l atTop) :
    Tendsto (fun n => √(L n) * duration (L n) * √(log (L n))) l (𝓝 0) := by
  have hp : (0:ℝ) < 2/5 := by norm_num
  refine ((isLittleO_log_rpow_rpow_atTop (1/2) hp).tendsto_div_nhds_zero.comp hL).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [sqrt_eq_rpow,sqrt_eq_rpow,duration,← rpow_add hn,
    show (1:ℝ)/2 + -(9:ℝ)/10 = -(2/5) by norm_num,rpow_neg hn.le,inv_mul_eq_div]
  rfl

theorem cell_noise (hL : Tendsto L l atTop) :
    Tendsto (fun n => √(log (L n)) * √(duration (L n) * log (L n))) l (𝓝 0) := by
  have hp : (0:ℝ) < 9/20 := by norm_num
  refine ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp hL).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 1)] with n hn
  have h := zero_lt_one.trans hn
  rw [sqrt_mul (duration_pos h).le,mul_left_comm,← sq,sq_sqrt (log_pos hn).le,
    sqrt_eq_rpow,duration,← rpow_mul h.le,show (-(9:ℝ)/10) * (1/2) = -(9/20) by norm_num,
    rpow_neg h.le,inv_mul_eq_div]
  rfl

theorem cell_noise_sq (hL : Tendsto L l atTop) :
    Tendsto (fun n => √(log (L n))^2 * duration (L n)) l (𝓝 0) := by
  have hp : (0:ℝ) < 9/10 := by norm_num
  refine ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp hL).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 1)] with n hn
  rw [sq_sqrt (log_pos hn).le,duration,neg_div,rpow_neg (zero_lt_one.trans hn).le,
    ← div_eq_mul_inv]
  rfl

theorem bound_limit (hL : Tendsto L l atTop) (a K r : ℝ) :
    Tendsto (fun n => bound (L n) a K r) l (𝓝 0) := by
  have h₁ := ((cell_sq hL).add ((cell_quarter hL).const_mul K)).const_mul (a^2/4*K)
  have h₂ := (cell_linear hL).const_mul (|a| *(K+K*K))
  have h₃ := (cell_noise hL).const_mul (4*K^2/r)
  have h₄ := (cell_noise_sq hL).const_mul (2*K^2/r^2)
  have h := (h₁.add h₂).add (h₃.add h₄)
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [bound,mul_pow,sq_sqrt hn.le]
  ring

end Limits

/-- The common constant K bounds the geometry, slope correction and noises.
H dominates the four errors relative to their anchors in comparison. -/
structure Bounds (L K A B t v u w e f s H : ℝ) : Prop where
  near : |v-t| ≤ duration L
  imbalance : |2*t-A-B| ≤ K * quarter L
  span : |B-A| ≤ K
  anchors : |w-u| ≤ K * √(log L)
  slope : |s| ≤ K * √(log L)
  nonneg : 0 ≤ H
  height : H ≤ K * √(log L)
  oscillation : |f-e| ≤ K * √(duration L * log L)

def error (r g A B t v u w e f s H : ℝ) :=
  |g^2/4*(B-A)*(v-t)*(v+t-A-B)| +
    |g*(v-t)*(w-u-(B-A)*s)| + (4*H*|f-e|/r + 2*H^2*|v-t|/r^2)

theorem error_le {L K r A B t v u w e f s H : ℝ} (hr : 0 < r)
    (h : Bounds L K A B t v u w e f s H) (a : ℝ) :
    error r (a*√L) A B t v u w e f s H ≤ bound L a K r := by
  have hk := (abs_nonneg _).trans h.span
  have hp := (abs_nonneg _).trans h.near
  have hn := h.nonneg
  have hd : |v+t-A-B| ≤ duration L + K * quarter L := by
    rw [show v+t-A-B = (v-t)+(2*t-A-B) by ring]
    exact (abs_add_le ..).trans (add_le_add h.near h.imbalance)
  have hw : |w-u-(B-A)*s| ≤ K * √(log L) + K * (K * √(log L)) := by
    refine (abs_sub ..).trans (add_le_add h.anchors ?_)
    rw [abs_mul]
    exact mul_le_mul h.span h.slope (abs_nonneg _) hk
  unfold error bound
  refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a*√L)^2/4)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.span (by positivity)) h.near
      (abs_nonneg _) (by positivity)) hd (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h.near (by positivity)) hw (abs_nonneg _)
      (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left h.height (by norm_num)) h.oscillation
      (abs_nonneg _) (by positivity)) hr.le
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h.height 2) (by norm_num)) h.near
      (abs_nonneg _) (by positivity)) (sq_nonneg _)


variable {ι : Type*} {l : Filter ι} {L A B t v u w e f s H : ι → ℝ} {r K : ℝ}

theorem error_limit (hL : Tendsto L l atTop) (hr : 0 < r)
    (h : ∀ᶠ n in l, Bounds (L n) K (A n) (B n) (t n) (v n) (u n) (w n) (e n) (f n) (s n) (H n))
    (a : ℝ) :
    Tendsto (fun n => error r (a*√(L n)) (A n) (B n) (t n) (v n) (u n) (w n)
      (e n) (f n) (s n) (H n)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (bound_limit hL a K r)
    ?_ (h.mono fun _ hn => error_le hr hn a)
  filter_upwards [h] with n hn
  have := hn.nonneg
  unfold error
  positivity

/-- Separation from both anchors and the common height bound on the
four noise terms needed for the finite comparison. -/
structure Regular (r A B t v u w e f H : ℝ) : Prop where
  left : r ≤ t-A
  right : r ≤ B-t
  left' : r ≤ v-A
  right' : r ≤ B-v
  noiseLeft : |e-u| ≤ H
  noiseRight : |w-e| ≤ H
  noiseLeft' : |f-u| ≤ H
  noiseRight' : |w-f| ≤ H

/-- Equation (3) of the exterior comparison, for a varying pair of
anchors and the two positions within one cell. -/
theorem comparison_limit (hL : Tendsto L l atTop) (hr : 0 < r)
    (h : ∀ᶠ n in l, Bounds (L n) K (A n) (B n) (t n) (v n) (u n) (w n) (e n) (f n) (s n) (H n))
    (hreg : ∀ᶠ n in l, Regular r (A n) (B n) (t n) (v n) (u n) (w n) (e n) (f n) (H n))
    (a : ℝ) :
    Tendsto (fun n =>
      score (A n) (B n) (a*√(L n)) (u n) (w n) (v n) (f n) -
        score (A n) (B n) (a*√(L n)) (u n) (w n) (t n) (e n) +
        a*√(L n)*(B n-A n)*(f n-e n-s n*(v n-t n))) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (error_limit hL hr h a)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hreg] with n hn
  rw [Real.norm_eq_abs]
  exact comparison hr hn.left hn.right hn.left' hn.right' hn.noiseLeft hn.noiseRight
    hn.noiseLeft' hn.noiseRight' _ _

end OracleCount.Penalised.Extreme.Fast.ScanProxyLimit
