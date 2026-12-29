module
public import GridCounts.ConeSampleExample
public import GridCounts.LocalGeometry
import Mathlib.Tactic

/-! # The path error and its failure probability on shrinking windows

For oracle/notes/ratio-one-general.md, §4, Gaussian approximation.
The failure bound includes the cost of completing the coupling and
the cost of transferring its path kernel back to the sample.
-/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def pathRate (K c : ℝ) (n : ℕ) := K * Real.exp (-c * Real.log (n:ℝ))

theorem path_scale_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => C*Real.log (n:ℝ)/cubeTime n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [cubeTime,Function.comp_def,mul_div_assoc,mul_zero] using h.const_mul C

theorem path_rate_uniform {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {K c R ε : ℝ}
    (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n in atTop, 0 < n ∧ 0 < cubeTime n ∧ ∀ {l r : ℝ},
      0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ 2*R/cubeTime n →
      (densLaw f).real (Ico l r) < 1 ∧
      pathRate K c n + (densLaw f).real (Ico l r) + (densLaw f).real (Ico l r) ≤ ε := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrate : Tendsto (pathRate K c) atTop (𝓝 0) := by
    unfold pathRate
    simpa only [Function.comp_def,mul_zero] using
      (tendsto_exp_atBot.comp (hlog.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul K
  obtain ⟨v,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf
  have hp := densLaw_le_volume (f := f) (D := |f v|) fun _ ht =>
    (hmax ht).trans (le_abs_self _)
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hm := (ht.const_div_atTop R).const_mul (2 * |f v|)
  rw [mul_zero] at hm
  have htotal := (hrate.add hm).add hm
  rw [add_zero,add_zero] at htotal
  filter_upwards [eventually_gt_atTop 0,ht.eventually_gt_atTop 0,
    hm.eventually (gt_mem_nhds zero_lt_one),htotal.eventually (gt_mem_nhds he)]
    with n hn ht' hm' h'
  refine ⟨hn,ht',?_⟩
  intro l r _ hlr _ hw
  rw [mul_div_assoc] at hw
  have hmass : (densLaw f).real (Ico l r) ≤ 2 * |f v| * (R/cubeTime n) := by
    refine local_window_mass (x := (l+r)/2) (abs_nonneg _) hp (by linarith) ?_
    intro t ht
    exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  exact ⟨hmass.trans_lt hm', (add_le_add (add_le_add le_rfl hmass) hmass).trans h'.le⟩

end OracleCount.GridCone
