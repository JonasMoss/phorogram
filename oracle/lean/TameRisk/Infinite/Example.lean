module

public import TameRisk.Infinite.Main

/-! # A density with an infinite integral

f x = (2/3) x^(-1/3) on (0,1] is in L², and its rate is a multiple of x^(-10/9), which is not integrable. So the
hypotheses of `lowerInfinite` can be met. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Infinite
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk

/-- The density (2/3) x^(-1/3). -/
def pole (x : ℝ) : ℝ := 2/3 * |x| ^ (-(1/3):ℝ)

theorem pole_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt pole (-(2/9) * x ^ (-(4/3):ℝ)) x := by
  have h1 := (Real.hasDerivAt_rpow_const (p := -(1/3)) (Or.inl hx.ne')).const_mul (2/3)
  rw [show (-(1/3) - 1 : ℝ) = -(4/3) by norm_num] at h1
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [pole, abs_of_pos hy]

theorem pole_meas : Measurable pole := (continuous_abs.measurable.pow_const _).const_mul _

theorem pole_dens : L2Dens pole where
  meas := pole_meas
  nonneg x := by unfold pole; positivity
  two := by
    refine (memLp_two_iff_integrable_sq pole_meas.aestronglyMeasurable).mpr ?_
    have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1:ℝ) < -(2/3))).1).const_mul (4/9)
    refine h1.congr ?_
    filter_upwards [ae_Ioo] with x hx
    rw [pole, abs_of_pos hx.1, mul_pow, ← Real.rpow_mul_natCast hx.1.le]
    norm_num
  mass := by
    have h1 : ∫ x in (0:ℝ)..1, pole x = ∫ x in (0:ℝ)..1, 2/3 * x ^ (-(1/3):ℝ) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        simp only [pole, abs_of_nonneg hx.1]
    rw [h1, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num

theorem pole_rate : ¬ Integrable (rate pole) unitVol := by
  intro h
  have h1 : Integrable (fun x : ℝ => x ^ (-(10/9):ℝ)) unitVol := by
    refine (h.const_mul ((4/27:ℝ) ^ (2/3:ℝ))⁻¹).congr ?_
    filter_upwards [ae_Ioo] with x hx
    have e : pole x * |deriv pole x| = 4/27 * x ^ (-(5/3):ℝ) := by
      rw [(pole_deriv hx.1).deriv, pole, abs_of_pos hx.1, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hx.1 _), show (-(5/3):ℝ) = -(1/3) + -(4/3) by norm_num,
        Real.rpow_add hx.1]
      norm_num
      ring
    rw [rate, e, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le,
      inv_mul_cancel_left₀ (by positivity)]
    norm_num
  have h2 : IntegrableOn (fun x : ℝ => x ^ (-(10/9):ℝ)) (Ioo 0 1) :=
    IntegrableOn.mono_set h1 Ioo_subset_Ioc_self
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h2
  norm_num at this

/-- **The best bins for (2/3) x^(-1/3) lose the rate.** -/
theorem pole_lost : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, oracleLoss pole X ∂GeneralPilot.sampleLaw pole n) atTop atTop :=
  lowerInfinite pole pole_dens (by
    filter_upwards [ae_Ioo] with x hx using (pole_deriv hx.1).differentiableAt) pole_rate

end OracleCount.TameRisk.Infinite
