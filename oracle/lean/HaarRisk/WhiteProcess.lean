module
public import HaarRisk.WhiteKernel
public import HaarRisk.GaussianKernel
public import HaarRisk.GaussianClock

/-! Common Gaussian randomness for all square-integrable amplitudes. -/
open MeasureTheory ProbabilityTheory
open scoped Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def whiteLaw := gaussianLaw whiteKernel

instance whiteLaw_prob : IsProbabilityMeasure whiteLaw := gaussianLaw_prob whiteKernel_psd

def whiteProcess (v : ℝ → ℝ) (m t : ℝ) (ω : WhiteVec → ℝ) :=
  (√m)⁻¹ * ω (whiteCut v t)

def whiteClock (v : ℝ → ℝ) (m t : ℝ) :=
  (∫ x in (0:ℝ)..whiteEnd t, v x ^ 2) / m

variable {v u : ℝ → ℝ} {m : ℝ}

private theorem clock_scale (hm : 0 < m) (x : ℝ) : (√m)⁻¹ * ((√m)⁻¹ * x) = x / m := by
  rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hm.le, inv_mul_eq_div]

theorem whiteProcess_clock (hv : IntervalIntegrable v volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1) (hm : 0 < m) :
    GaussianClock whiteLaw (whiteProcess v m) (whiteClock v m) where
  gaussian := ((gaussianLaw_gaussian whiteKernel_psd).comp_right (whiteCut v)).smul
    (fun _ => (√m)⁻¹)
  measurable t := measurable_const.mul (measurable_pi_apply _)
  centered t := by
    unfold whiteProcess whiteLaw
    rw [integral_const_mul, gaussianLaw_centered whiteKernel_psd, mul_zero]
  cov s t := by
    unfold whiteProcess whiteLaw whiteClock
    rw [covariance_const_mul_left, covariance_const_mul_right,
      gaussianLaw_cov whiteKernel_psd, whiteKernel_self hv hv2, clock_scale hm]

/-- The difference is another clock on the same sample space. -/
theorem whiteProcess_diff (hv : IntervalIntegrable v volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1)
    (hu : IntervalIntegrable u volume 0 1)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1) (hm : 0 < m) :
    GaussianClock whiteLaw (fun t ω => whiteProcess v m t ω - whiteProcess u m t ω)
      (whiteClock (fun x => v x-u x) m) := by
  classical
  have h := gaussianLaw_gaussian whiteKernel_psd
  have hg : IsGaussianProcess
      (fun t (ω : WhiteVec → ℝ) => ω (whiteCut v t) - ω (whiteCut u t)) whiteLaw := by
    apply h.of_isGaussianProcess
    intro t
    exact ⟨{whiteCut v t, whiteCut u t},
      { toFun x := x ⟨whiteCut v t,by simp⟩ - x ⟨whiteCut u t,by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp⟩
  have hv' := whiteProcess_clock hv hv2 hm
  have hu' := whiteProcess_clock hu hu2 hm
  constructor
  · simp only [whiteProcess, ← mul_sub]
    exact hg.smul (fun _ => (√m)⁻¹)
  · exact fun t => (hv'.measurable t).sub (hu'.measurable t)
  · intro t
    rw [integral_sub (hv'.gaussian.hasGaussianLaw_eval t).integrable
      (hu'.gaussian.hasGaussianLaw_eval t).integrable, hv'.centered, hu'.centered, sub_zero]
  · intro s t
    have h2 (i : WhiteVec) := (h.hasGaussianLaw_eval i).memLp_two
    have := gaussianLaw_prob whiteKernel_psd
    simp only [whiteProcess, whiteLaw, whiteClock, ← mul_sub]
    erw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_sub (h2 (whiteCut v s)) (h2 (whiteCut u s))
        (h2 (whiteCut v t)) (h2 (whiteCut u t))]
    simp only [gaussianLaw_cov whiteKernel_psd, whiteKernel_diff hv hv2 hu hu2, clock_scale hm]

end OracleCount.HaarRisk
