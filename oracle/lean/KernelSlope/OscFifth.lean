module
public import KernelSlope.Oscillation
public import KernelSlope.OscRange
import Mathlib.Tactic

/-! # The window estimate for b comparable to n^(-1/5)

For oracle/notes/ratio-one-general.md, §1, (1.1). For a fixed
natural length 2R the oscillation is O(√(log n)/T) on every
fixed interior strip, simultaneously over the window positions.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open scoped NNReal
open Real

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
  {L : ℝ≥0} {b : ℕ → ℝ} {s : ℝ}

theorem FifthRange.log_small (hb : FifthRange b) :
    Tendsto (fun n : ℕ => b n * log (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,_,hw⟩ := hb
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).tendsto_div_nhds_zero.comp
    hn).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hw,hn.eventually_ge_atTop 1] with n h hp
    exact mul_nonneg ((mul_nonneg hc.le (by unfold fifthBandwidth; positivity)).trans h.1)
      (log_nonneg hp)
  filter_upwards [hw,hn.eventually_gt_atTop 1] with n h hp
  refine (mul_le_mul_of_nonneg_right h.2 (log_nonneg hp.le)).trans_eq ?_
  rw [Function.comp_apply,fifthBandwidth,neg_div,rpow_neg (by positivity)]
  ring

theorem FifthRange.oscillation (hb : FifthRange b) (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hs : 0 < s) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ {T : ℝ}, 0 < T → ∀ x ∈ Icc s (1-s), ∀ y ∈ Icc s (1-s),
          T*|x-y| ≤ 2*R → |deriv (kernelPilot (b n) X) x - deriv (kernelPilot (b n) X) y| ≤
            K * √(log (n:ℝ))/T := by
  obtain ⟨C,hC,hw⟩ := kernel_oscillation hf hp hl hb.bandwidth.1 hb.bandwidth.2 hs
  obtain ⟨D,hD,hd⟩ := hb.noise
  refine ⟨2*R*C*D,by positivity,?_⟩
  filter_upwards [hw,hd] with n hn hn'
  obtain ⟨bad,hm,hprob,he⟩ := hn
  refine ⟨bad,hm,hprob,?_⟩
  intro X hx T hT x hxs y hys hxy
  refine (he X hx hT x hxs y hys hxy).trans ?_
  rw [← add_div,← mul_div_assoc,mul_assoc (2*R*C)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by positivity)) hT.le

end OracleCount.KernelSlope
