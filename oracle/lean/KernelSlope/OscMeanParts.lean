module
public import KernelSlope.UniformMeanKernel
import Mathlib.Tactic

/-! # The second derivative of the mean reflected pilot

For oracle/notes/ratio-one-general.md, §1, (1.1). Move one
derivative from the kernel to the density slope, keeping
both endpoint terms for nonzero one-sided slopes.
-/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {b : ℝ} {f : ℝ → ℝ}

theorem mean_bend_integral (h : H1Density f) (hb : 0 < b) (x : ℝ) :
    deriv (slopeSum (meanCoef f b)) x =
      -(∫ t in (0:ℝ)..1, derivWithin f (Icc 0 1) t * deriv (refKernel b x) t) := by
  let c := fun k => weight b k * cosB k x
  have hc : Fast c := fast_weight hb (fun k => cosB_abs k x)
  have hs := (hc.shift 1).pairing sinB_abs sinB_cont h.ac.intervalIntegrable_deriv
  simp only [pow_one] at hs
  have he : (∫ t in (0:ℝ)..1, derivWithin f (Icc 0 1) t * deriv (refKernel b x) t) =
      ∫ t in (0:ℝ)..1, slopeSum c t * deriv f t := by
    rw [refKernel_cosSum hb,hc.deriv_eq,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),mul_comm]
  rw [he,((mean_fast h hb).deriv_slope x).deriv]
  unfold slopeSum cosSum
  rw [← hs.tsum_eq,← tsum_neg]
  refine tsum_congr fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp
  have hi : (∫ t in (0:ℝ)..1, sinB k t * deriv f t) = -(Real.pi * k) * coef f k :=
    (intervalIntegral.integral_congr fun t _ => mul_comm _ _).trans (slope_coef h hk)
  rw [hi]
  unfold meanCoef c
  ring

theorem mean_bend_parts (h : H1Density f) (hb : 0 < b) (x : ℝ)
    (ha : AbsolutelyContinuousOnInterval (derivWithin f (Icc 0 1)) 0 1) :
    let v := derivWithin f (Icc 0 1)
    deriv (slopeSum (meanCoef f b)) x =
      (∫ t in (0:ℝ)..1, deriv v t * refKernel b x t) +
        v 0 * refKernel b x 0 - v 1 * refKernel b x 1 := by
  have hc := fast_weight hb (fun k => cosB_abs k x)
  dsimp only
  rw [mean_bend_integral h hb,refKernel_cosSum hb,hc.deriv_eq,
    parts ha hc.deriv_cos hc.slope_cont]
  ring

end OracleCount.KernelSlope
