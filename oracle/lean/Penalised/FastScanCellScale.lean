module
public import Penalised.FastScanCore
import Mathlib.Tactic

/-! Cell duration and trimming scales for an application of the
trimmed scan law. The ceiling is retained in the bounds. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCellScale
open Filter Topology Real

def duration (L : ℝ) := L ^ (-(9:ℝ)/10)

def trim (L : ℝ) := L * duration L / (100 * (⌈(log L)^2⌉₊ : ℝ))

theorem duration_pos {L : ℝ} (h : 0 < L) : 0 < duration L := by
  unfold duration
  positivity

theorem scale_eq {L : ℝ} (h : 0 < L) : L * duration L = L ^ ((1:ℝ)/10) := by
  unfold duration
  rw [show (1:ℝ)/10 = 1 + -(9:ℝ)/10 by norm_num,rpow_add h,rpow_one]

variable {ι : Type*} {l : Filter ι} {L p : ι → ℝ} {s : ℝ}

theorem scale_top (hL : Tendsto L l atTop) :
    Tendsto (fun n => L n * duration (L n)) l atTop := by
  refine ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp hL).congr' ?_
  exact (hL.eventually (eventually_gt_atTop 0)).mono fun _ h => (scale_eq h).symm

theorem count_top (hL : Tendsto L l atTop) :
    Tendsto (fun n => 100 * (⌈(log (L n))^2⌉₊ : ℝ)) l atTop := by
  have hlog : Tendsto (fun n => (log (L n))^2) l atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_log_atTop.comp hL)
  exact Tendsto.const_mul_atTop (by norm_num)
    (tendsto_atTop_mono (fun _ => Nat.le_ceil _) hlog)

theorem count_small (hL : Tendsto L l atTop) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => 100 * (⌈(log (L n))^2⌉₊ : ℝ) / (L n)^r) l (𝓝 0) := by
  have hlog : Tendsto (fun n => (log (L n))^2 / (L n)^r) l (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop 2 hr).tendsto_div_nhds_zero.comp hL
  have hone : Tendsto (fun n => 1 / (L n)^r) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hr).comp hL)
  have hu := (hlog.add hone).const_mul 100
  rw [add_zero,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    positivity
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [← add_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (sq_nonneg _)).le (by positivity))
    (by norm_num)

theorem trim_top (hL : Tendsto L l atTop) :
    Tendsto (fun n => trim (L n)) l atTop := by
  have h : Tendsto (fun n => 100 * (⌈(log (L n))^2⌉₊ : ℝ) / (L n)^((1:ℝ)/10))
      l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨count_small hL (by norm_num),?_⟩
    filter_upwards [(count_top hL).eventually (eventually_gt_atTop 0),
      hL.eventually (eventually_gt_atTop 0)] with n hc hn
    exact div_pos hc (by positivity)
  refine (h.inv_tendsto_nhdsGT_zero).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [Pi.inv_apply,inv_div,trim,scale_eq hn]

theorem trim_ratio (hL : Tendsto L l atTop) :
    Tendsto (fun n => trim (L n) / (L n * duration (L n))) l (𝓝 0) := by
  refine (count_top hL).inv_tendsto_atTop.congr' ?_
  filter_upwards [(scale_top hL).eventually (eventually_gt_atTop 0)] with n hn
  rw [Pi.inv_apply,trim,div_right_comm,div_self hn.ne',one_div]


private theorem endpoint_eq {L : ℝ} (h : 0 < L) (x : ℝ) :
    100 * (⌈(log L)^2⌉₊ : ℝ) / L^((1:ℝ)/40) * √(x / L^((1:ℝ)/20)) =
      √(L * duration L) * √x / trim L := by
  have e₁ : L^((1:ℝ)/10) = (L^((1:ℝ)/20))^2 := by
    rw [← rpow_mul_natCast h.le]
    norm_num
  have e₂ : L^((1:ℝ)/20) = (L^((1:ℝ)/40))^2 := by
    rw [← rpow_mul_natCast h.le]
    norm_num
  have hp : 0 < L^((1:ℝ)/40) := by positivity
  rw [trim,scale_eq h,e₁,e₂,sqrt_div' _ (sq_nonneg _),sqrt_sq hp.le,
    sqrt_sq (sq_nonneg _),div_div_eq_mul_div]
  field_simp

theorem endpoint_ratio (hL : Tendsto L l atTop) (hp : Tendsto p l (𝓝 s)) :
    Tendsto (fun n => √(L n * duration (L n)) *
      √(8 * (2 * log (L n) + p n)) / trim (L n)) l (𝓝 0) := by
  have hr : (0:ℝ) < 1/20 := by norm_num
  have hx : Tendsto (fun n => 8 * (2 * log (L n) + p n) / (L n)^((1:ℝ)/20)) l (𝓝 0) := by
    have hlog := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp hL
    have he := (((hlog.const_mul 2).add
      (hp.div_atTop ((tendsto_rpow_atTop hr).comp hL)))).const_mul 8
    simpa only [Function.comp_def,mul_zero,add_zero,mul_div_assoc,add_div] using he
  have he := (count_small hL (by norm_num : (0:ℝ) < 1/40)).mul hx.sqrt
  rw [zero_mul] at he
  refine he.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  exact endpoint_eq hn _

end OracleCount.Penalised.Extreme.Fast.ScanCellScale
