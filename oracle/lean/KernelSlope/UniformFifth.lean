module
public import KernelSlope.UniformScale
import Mathlib.Tactic

/-! # The bandwidth n^(-1/5)

For oracle/notes/ratio-one-general.md, §1. The effective size for
estimating a slope is n b³ = n^(2/5), which dominates log n.
-/

open Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

def fifthBandwidth (n : ℕ) : ℝ := (n:ℝ)^(-(1:ℝ)/5)

theorem fifth_bandwidth :
    Tendsto fifthBandwidth atTop (𝓝[>] 0) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*fifthBandwidth n^3/log (n:ℝ)) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · unfold fifthBandwidth
      simpa only [neg_div, Function.comp_def] using
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp h
    · filter_upwards [h.eventually_gt_atTop 0] with n hn
      exact rpow_pos_of_pos hn _
  · have ht : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)^((2:ℝ)/5)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(isLittleO_log_rpow_atTop
        (by norm_num : (0:ℝ) < 2/5)).tendsto_div_nhds_zero.comp h,?_⟩
      filter_upwards [h.eventually_gt_atTop 1] with n hn
      exact div_pos (log_pos hn) (rpow_pos_of_pos (zero_lt_one.trans hn) _)
    refine (tendsto_inv_nhdsGT_zero.comp ht).congr' ?_
    filter_upwards [h.eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply,inv_div,fifthBandwidth,← rpow_mul_natCast hn.le]
    have he : (2:ℝ)/5 = 1 + (-(1:ℝ)/5)*(↑(3:ℕ) : ℝ) := by norm_num
    rw [he,rpow_add hn,rpow_one]

end OracleCount.KernelSlope
