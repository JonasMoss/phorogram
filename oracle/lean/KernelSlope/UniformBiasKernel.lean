module
public import KernelSlope.UniformMean
public import KernelSlope.UniformMoment
import Mathlib.Tactic

/-! # Error bounds for Lipschitz test functions of the sine kernel

For oracle/notes/ratio-one-general.md, §1. The first absolute
moment of the reflected kernel controls the error after subtracting
the test function's value at the center of the kernel.
-/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {b x D : ℝ} {v : ℝ → ℝ}

theorem sineKernel_lip_error (hb : 0 < b) (hb1 : b ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hv : ContinuousOn v (Icc 0 1)) (hD : 0 ≤ D)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, |v t - v x| ≤ D * |x-t|) :
    |(∫ t in (0:ℝ)..1, sineKernel b x t * v t) -
      (∫ t in (0:ℝ)..1, sineKernel b x t) * v x| ≤ 48*D*b := by
  have hk := sineKernel_cont hb x
  have hi : IntervalIntegrable (fun t => sineKernel b x t * v t) volume 0 1 :=
    (hk.continuousOn.mul hv).intervalIntegrable_of_Icc zero_le_one
  have hj : IntervalIntegrable (fun t => |sineKernel b x t * (v t - v x)|) volume 0 1 :=
    (hk.continuousOn.mul (hv.sub continuousOn_const)).abs.intervalIntegrable_of_Icc zero_le_one
  have hc : Continuous (fun t => refKernel b x t * |x-t|) :=
    (refKernel_cont_right hb x).mul (continuous_const.sub continuous_id').abs
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub hi
    ((hk.intervalIntegrable _ _).mul_const _)]
  simp only [← mul_sub]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one hj
      ((hc.intervalIntegrable _ _).mul_const D) ?_).trans ?_)
  · intro t ht
    rw [abs_mul]
    refine (mul_le_mul (sineKernel_abs hb x t) (hl t ht) (abs_nonneg _)
      ((abs_nonneg _).trans (sineKernel_abs hb x t))).trans_eq ?_
    ring
  · erw [intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (refKernel_first_moment hb hb1 hx) hD).trans_eq
      (by ring)

theorem first_sine_lip (t x : ℝ) : |sinB 1 t - sinB 1 x| ≤ √2 * Real.pi * |x-t| := by
  simp only [sinB, Nat.cast_one, mul_one, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos,abs_sub_comm t x,mul_assoc]

theorem weight_first_rate (hb : 0 < b) (hb1 : b ≤ 1) :
    |weight b 1 - 1| ≤ (Real.pi^2/2) * b := by
  rw [abs_of_nonpos (sub_nonpos.mpr (weight_le_one _ _)),weight,Nat.cast_one,mul_one]
  have hs := mul_le_mul_of_nonneg_left (show b^2 ≤ b by nlinarith) (sq_nonneg Real.pi)
  linarith only [hs,Real.add_one_le_exp (-(Real.pi*b)^2/2)]

end OracleCount.KernelSlope
