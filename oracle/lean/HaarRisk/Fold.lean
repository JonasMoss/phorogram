module

public import HaarRisk.Angular

/-! Fold the four quadrants of the adaptive two-split risk into the first quadrant,
then put r = tan(t/2). The integrand is continuous even where the contrast vanishes. -/
open MeasureTheory Real Filter
noncomputable section
namespace OracleCount.HaarRisk.Adaptive

@[expose] public def angularV (t : ℝ) := (√5 * |cos t| - |sin t|)^2 / 3

private def integrand (t : ℝ) := angularV t * (1-exp (-((446631/400000)/angularV t)))

public theorem continuous_angularV : Continuous angularV := by
  unfold angularV
  fun_prop

public theorem angularV_nonneg (t : ℝ) : 0 ≤ angularV t := by
  unfold angularV
  positivity

private theorem integrand_cont : Continuous integrand := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : angularV t = 0
  · rw [ContinuousAt,show integrand t = 0 by simp [integrand,ht]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ht ▸ continuous_angularV.continuousAt (x:=t) : Tendsto angularV (nhds t) (nhds 0)) ?_ ?_
    · intro s
      refine mul_nonneg (angularV_nonneg s) (sub_nonneg.mpr (exp_le_one_iff.mpr ?_))
      exact neg_nonpos.mpr (div_nonneg (by norm_num) (angularV_nonneg s))
    · intro s
      exact mul_le_of_le_one_right (angularV_nonneg s) (sub_le_self _ (exp_pos _).le)
  · unfold integrand
    have hc := continuous_angularV
    fun_prop (disch := assumption)

private theorem first_quadrant :
    (∫ t in (0:ℝ)..π/2, integrand t) = 2 * ∫ r in (0:ℝ)..1, angular r := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1)
    (f:= fun r => 2*arctan r) (f':= fun r => 2*(1/(1+r^2)))
    (fun r _ => (hasDerivAt_arctan r).const_mul 2)
    (by fun_prop (disch := intros; positivity)) integrand_cont
  rw [arctan_zero,mul_zero,arctan_one,show 2*(π/4) = π/2 by ring] at h
  rw [← h,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le zero_le_one] at hr
  have hcos : cos (2*arctan r) = (1-r^2)/(1+r^2) := by
    rw [cos_two_mul',cos_arctan,sin_arctan,div_pow,div_pow,sq_sqrt (by positivity)]
    ring
  have hsin : sin (2*arctan r) = 2*r/(1+r^2) := by
    rw [sin_two_mul,sin_arctan,cos_arctan,← mul_div_assoc 2 r,div_mul_div_comm,
      ← sq,sq_sqrt (by positivity),mul_one]
  have he : angularV (2*arctan r) = z r ^ 2 / 3 := by
    have h0 := hr.1
    have h1 := hr.2
    unfold angularV z
    rw [hcos,hsin,abs_of_nonneg (div_nonneg (by nlinarith) (by positivity)),
      abs_of_nonneg (by positivity)]
    ring
  simp only [Function.comp_apply,integrand,angular,he]
  ring

public theorem fold_angle :
    (∫ t in Set.Ioo (-π) π, angularV t * (1-exp (-((446631/400000)/angularV t)))) =
    8 * ∫ r in (0:ℝ)..1, angular r := by
  change (∫ t in Set.Ioo (-π) π, integrand t) = _
  have he : ∀ t, integrand (-t) = integrand t := by
    intro t
    simp [integrand,angularV]
  have hs : ∀ t, integrand (π-t) = integrand t := by
    intro t
    simp [integrand,angularV,cos_pi_sub,sin_pi_sub]
  have he' := intervalIntegral.integral_comp_neg (a:=0) (b:=π) integrand
  simp_rw [he,neg_zero] at he'
  have hs' := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) integrand π
  simp_rw [hs,sub_zero,show π-π/2 = π/2 by ring] at hs'
  have hi (a b : ℝ) := integrand_cont.intervalIntegrable a b (μ:=volume)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _),← he',
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π/2)) (hi (π/2) π),← hs',
    first_quadrant]
  ring

end OracleCount.HaarRisk.Adaptive
