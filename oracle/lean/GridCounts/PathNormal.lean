module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # Comparing the endpoint laws on a short interval

For oracle/notes/ratio-one-general.md, §4, the Gaussian approximation.
A bridge increment over a window of mass p has variance p(1-p).
Its density times 1-p is dominated by the Brownian increment density.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem path_normal_dom {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) :
    ENNReal.ofReal (1-p) • gaussianReal 0 (p*(1-p)).toNNReal ≤ gaussianReal 0 p.toNNReal := by
  rcases hp.eq_or_lt with rfl | h
  · simp
  have hq := sub_pos.mpr hp1
  have hq1 : 1-p ≤ 1 := sub_le_self _ hp
  rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr (mul_pos h hq)).ne',
    gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr h).ne',
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  apply withDensity_mono
  filter_upwards with x
  rw [Pi.smul_apply,smul_eq_mul,gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul hq.le]
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal,gaussianPDFReal,Real.coe_toNNReal _ hp,
    Real.coe_toNNReal _ (mul_nonneg hp hq.le),← mul_assoc]
  refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,
      le_div_iff₀ (by positivity),← mul_assoc,
      Real.sqrt_mul (by positivity : 0 ≤ 2*π*p) (1-p),mul_comm _ (√(1-p))]
    exact mul_le_mul_of_nonneg_right (show 1-p ≤ √(1-p) by
      rw [Real.le_sqrt hq.le hq.le,sq]
      exact mul_le_of_le_one_right hq.le hq1) (by positivity)
  · rw [Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by gcongr; exact mul_le_of_le_one_right hp hq1)

end OracleCount.GridCone
