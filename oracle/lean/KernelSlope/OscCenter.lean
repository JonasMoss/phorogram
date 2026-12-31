module
public import KernelSlope.OscScore
public import KernelSlope.UniformTests
import Mathlib.Tactic

/-! # Centering the second derivative of the reflected pilot

For oracle/notes/ratio-one-general.md, §1, (1.1). Multiplication
by b puts the second derivative on the same stochastic scale
as the first derivative.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {f : ℝ → ℝ} {b : ℝ} {n : ℕ}

theorem bend_split (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    deriv (deriv (kernelPilot b X)) x =
      deriv (slopeSum (meanCoef f b)) x + deriv (slopeSum (noiseCoef f b X)) x := by
  rw [show deriv (kernelPilot b X) = slopeSum (meanCoef f b) + slopeSum (noiseCoef f b X)
    from funext (slope_split h hb X)]
  exact deriv_add ((mean_fast h hb).deriv_slope x).differentiableAt
    ((noise_fast h hb X).deriv_slope x).differentiableAt

theorem bend_score_average (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    (∑ i, bendScore b x (X i))/(n:ℝ) = deriv (deriv (kernelPilot b X)) x := by
  rw [kernelPilot_deriv hb,((pilot_fast hb X).deriv_slope x).deriv]
  unfold bendScore cosSum
  rw [← Summable.tsum_finsetSum (fun i _ => (bendScore_fast hb x).summable_term cosB_abs (X i)),
    ← tsum_div_const]
  refine tsum_congr fun k => ?_
  rw [← Finset.mul_sum]
  simp only [pilotCoef,empCoef]
  ring

theorem bend_score_integral (h : H1Density f) (hb : 0 < b) (x : ℝ) :
    (∫ t, bendScore b x t ∂densLaw f) = deriv (slopeSum (meanCoef f b)) x := by
  have hf : IntervalIntegrable f volume 0 1 := h.ac.continuousOn.intervalIntegrable
  have hs := (bendScore_fast hb x).pairing cosB_abs cosB_cont hf
  rw [law_int h,((mean_fast h hb).deriv_slope x).deriv]
  simp only [bendScore,cosSum]
  simp_rw [mul_comm (f _)]
  rw [← hs.tsum_eq]
  refine tsum_congr fun k => ?_
  have he : (∫ t in (0:ℝ)..1, cosB k t * f t) = coef f k :=
    intervalIntegral.integral_congr fun _ _ => mul_comm _ _
  rw [meanCoef,he]
  ring

theorem centered_bend (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    centeredScore (densLaw f) (fun y t => b * bendScore b y t) X x =
      b * deriv (slopeSum (noiseCoef f b X)) x := by
  rw [centeredScore,← Finset.mul_sum,mul_div_assoc,integral_const_mul,
    bend_score_average hb,bend_score_integral h hb,bend_split h hb]
  ring

end OracleCount.KernelSlope
