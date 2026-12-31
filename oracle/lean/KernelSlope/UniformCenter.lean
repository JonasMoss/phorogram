module
public import KernelSlope.UniformScore
public import KernelSlope.UniformTests
import Mathlib.Tactic

/-! # The empirical derivative as a mean of scores

For oracle/notes/ratio-one-general.md, §1. The cosine expansion
in the observation variable identifies the same score in the
empirical derivative and the population derivative.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ}

theorem slope_score_average (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    (∑ i, slopeScore b x (X i))/(n:ℝ) = deriv (kernelPilot b X) x := by
  rw [slopeScore_eq,kernelPilot_deriv hb]
  unfold cosSum slopeSum
  rw [← Summable.tsum_finsetSum (fun i _ => (scoreCoef_fast hb x).summable_term cosB_abs (X i)),
    ← tsum_div_const]
  refine tsum_congr fun k => ?_
  rw [← Finset.mul_sum,scoreCoef,pilotCoef,empCoef]
  ring

theorem slope_score_integral (h : H1Density f) (hb : 0 < b) (x : ℝ) :
    (∫ t, slopeScore b x t ∂densLaw f) = slopeSum (meanCoef f b) x := by
  have hf : IntervalIntegrable f volume 0 1 := h.ac.continuousOn.intervalIntegrable
  have hs := (scoreCoef_fast hb x).pairing cosB_abs cosB_cont hf
  rw [slopeScore_eq,law_int h]
  calc
    _ = ∫ t in (0:ℝ)..1, cosSum (scoreCoef b x) t * f t :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    _ = _ := by
      refine hs.tsum_eq.symm.trans ?_
      refine tsum_congr fun k => ?_
      have he : (∫ t in (0:ℝ)..1, cosB k t * f t) = coef f k :=
        intervalIntegral.integral_congr fun _ _ => mul_comm _ _
      rw [scoreCoef,he,meanCoef]
      ring

theorem centeredScore_eq_noise (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    centeredScore (densLaw f) (slopeScore b) X x = slopeSum (noiseCoef f b X) x := by
  rw [centeredScore,slope_score_average hb,slope_score_integral h hb,slope_split h hb]
  ring

end OracleCount.KernelSlope
