module
public import KernelSlope.Maximal
import Mathlib.Tactic

/-! # Mass and first sine mode of the reflected smoother

For oracle/notes/ratio-one-general.md, §1. The positive reflected kernel
has unit mass. The signed kernel for the mean slope acts diagonally on
the first sine mode, which is positive throughout the open interval.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {b : ℝ} {f : ℝ → ℝ}

theorem refKernel_cosSum (hb : 0 < b) (x : ℝ) :
    refKernel b x = cosSum (fun k => weight b k * cosB k x) := by
  funext t
  simp only [refKernel_series hb,cosSum,mul_assoc]

theorem refKernel_cont_right (hb : 0 < b) (x : ℝ) : Continuous (refKernel b x) := by
  rw [refKernel_cosSum hb]
  exact (fast_weight hb (fun k => cosB_abs k x)).cos_cont

theorem refKernel_mass (hb : 0 < b) (x : ℝ) :
    (∫ t in (0:ℝ)..1, refKernel b x t) = 1 := by
  rw [refKernel_cosSum hb]
  simpa only [coef,cosB_zero,mul_one,weight_zero] using
    (fast_weight hb (fun k => cosB_abs k x)).cos_coef 0

theorem sineKernel_cont (hb : 0 < b) (x : ℝ) : Continuous (sineKernel b x) :=
  (fast_weight hb (fun k => sinB_abs k x)).cont_sum sinB_abs sinB_cont

theorem sineKernel_first (hb : 0 < b) (x : ℝ) :
    (∫ t in (0:ℝ)..1, sineKernel b x t * sinB 1 t) = weight b 1 * sinB 1 x := by
  have hc := fast_weight hb (fun k => sinB_abs k x)
  have hs := hc.pairing sinB_abs sinB_cont ((sinB_cont 1).intervalIntegrable 0 1)
  unfold sineKernel
  rw [← hs.tsum_eq,tsum_eq_single 1]
  · rw [sinB_ortho one_pos one_pos,ite_eq_left rfl,mul_one]
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl|hk'
    · simp [sinB_zero]
    · rw [sinB_ortho hk' one_pos,ite_eq_right hk,mul_zero]

theorem mean_slope_integral (h : H1Density f) (hb : 0 < b) (x : ℝ) :
    slopeSum (meanCoef f b) x =
      ∫ t in (0:ℝ)..1, sineKernel b x t * derivWithin f (Icc 0 1) t := by
  have hmean : slopeSum (meanCoef f b) x =
      ∫ t in (0:ℝ)..1, sineKernel b x t * deriv f t := by
    have hs := bias_split h hb 0 x
    simpa [highSlope,lowSlope,sinePoly] using hs
  rw [hmean,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Interior strips are necessary if the density has nonzero endpoint slope. -/
theorem kernelPilot_endpoint_slopes {n : ℕ} (hb : 0 < b) (X : Fin n → ℝ) :
    deriv (kernelPilot b X) 0 = 0 ∧ deriv (kernelPilot b X) 1 = 0 := by
  have hs (k : ℕ) : sinB k 1 = 0 := by
    rw [sinB,mul_one,mul_comm Real.pi,Real.sin_nat_mul_pi,mul_zero]
  rw [kernelPilot_deriv hb]
  constructor
  · simp [slopeSum,sinB]
  · simp [slopeSum,hs]

end OracleCount.KernelSlope
