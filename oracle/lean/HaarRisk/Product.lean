module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive

/-- The density representation also holds for the zero convention on
nonintegrable functions. -/
theorem gauss_prod_eq (F : ℝ × ℝ → ℝ) :
    (∫ p, F p ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
    (1/(2*Real.pi)) * ∫ p : ℝ × ℝ, Real.exp (-(p.1^2+p.2^2)/2) * F p := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [ENNReal.toReal_mul, toReal_gaussianPDF, gaussianPDFReal_def,
    NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv,
    Real.mul_self_sqrt (by positivity : 0 ≤ 2*Real.pi),
    show -(p.1^2)/2 + -(p.2^2)/2 = -(p.1^2+p.2^2)/2 by ring]
  ring

theorem gauss_prod (F : ℝ × ℝ → ℝ) (_hF : Continuous F) (_hb : ∀ p, |F p| ≤ 2) :
    (∫ p, F p ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
    (1/(2*Real.pi)) * ∫ p : ℝ × ℝ, Real.exp (-(p.1^2+p.2^2)/2) * F p :=
  gauss_prod_eq F

end OracleCount.HaarRisk.Adaptive
