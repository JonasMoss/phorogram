module
public import KernelSlope.UniformMean
import Mathlib.Tactic

/-! # Uniform mean slope up to both endpoints

For oracle/notes/ratio-one-general.md, §1. When both one-sided
derivatives vanish, the possible loss of kernel mass near each
endpoint is multiplied by a uniformly small density slope.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

theorem sineKernel_uniform {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1))
    (h0 : v 0 = 0) (h1 : v 1 = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1,
      |(∫ t in (0:ℝ)..1, sineKernel b x t * v t) - v x| ≤ ε := by
  obtain ⟨s,hs,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) (ε/4) (by positivity)
  filter_upwards [self_mem_nhdsWithin,sineKernel_interior hv (half_pos hs) he,
    sineKernel_error hv (half_pos he)] with b hb hi herr x hx
  by_cases h : x ∈ Ioo (s/2) (1-s/2)
  · exact hi x h
  have hsmall : |v x| ≤ ε/4 := by
    rcases not_and_or.mp h with hl|hr
    · have hdist : dist x 0 < s := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
        linarith
      simpa only [Real.dist_eq,h0,sub_zero] using
        (hu x hx 0 (left_mem_Icc.mpr zero_le_one) hdist).le
    · have hdist : dist x 1 < s := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith
      simpa only [Real.dist_eq,h1,sub_zero] using
        (hu x hx 1 (right_mem_Icc.mpr zero_le_one) hdist).le
  have hmass : |∫ t in (0:ℝ)..1, sineKernel b x t| ≤ 1 := by
    simpa using sineKernel_contraction (show 0 < b from hb) x
      (v := fun _ => 1) (D := 1) continuousOn_const (fun _ _ => abs_one.le)
  refine (abs_sub_le _ ((∫ t in (0:ℝ)..1, sineKernel b x t) * v x) _).trans
    ((add_le_add (herr x hx) ?_).trans_eq (add_halves ε))
  rw [← sub_one_mul,abs_mul]
  have hdiff : |(∫ t in (0:ℝ)..1, sineKernel b x t) - 1| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [abs_one (α := ℝ)])
  exact (mul_le_mul hdiff hsmall (abs_nonneg _) zero_le_two).trans_eq (by ring)

theorem uniform_mean_ends {f : ℝ → ℝ} (h : H1Density f) (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (h0 : derivWithin f (Icc 0 1) 0 = 0) (h1 : derivWithin f (Icc 0 1) 1 = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1,
      |slopeSum (meanCoef f b) x - derivWithin f (Icc 0 1) x| ≤ ε := by
  have hv := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  filter_upwards [self_mem_nhdsWithin,sineKernel_uniform hv h0 h1 he] with b hb hu x hx
  rw [mean_slope_integral h (show 0 < b from hb)]
  exact hu x hx

end OracleCount.KernelSlope
