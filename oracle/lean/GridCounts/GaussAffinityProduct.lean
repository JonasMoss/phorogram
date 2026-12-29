module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # Affinity of two univariate normal laws

For oracle/notes/ratio-one-general.md, §5, (5.2). Completing the square gives
the geometric mean of the two densities as a multiple of a third normal
density. Its variance is the harmonic mean of the original variances.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private lemma normal_factor {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    (√(2 * π * v))⁻¹ * (√(2 * π * w))⁻¹ =
      2 * √(v * w) / (v + w) * (√(2 * π * (2 * v * w / (v + w))))⁻¹ ^ 2 := by
  rw [inv_pow, Real.sq_sqrt (by positivity), ← mul_inv, ← Real.sqrt_mul (by positivity),
    show 2 * π * v * (2 * π * w) = (2 * π) ^ 2 * (v * w) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt (mul_pos hv hw).le]

private lemma normal_exponent (x m : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    -(x - m) ^ 2 / (2 * v) + -x ^ 2 / (2 * w) =
      2 * (-m ^ 2 / (4 * (v + w))) +
      2 * (-(x - m * w / (v + w)) ^ 2 / (2 * (2 * v * w / (v + w)))) := by
  field_simp
  ring

lemma normal_sqrt_product (m x : ℝ) {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) :
    √(gaussianPDFReal m v x) * √(gaussianPDFReal 0 w x) =
      √(2 * √((v : ℝ) * w) / (v + w : ℝ)) * exp (-m ^ 2 / (4 * (v + w : ℝ))) *
        gaussianPDFReal (m * w / (v + w : ℝ)) (2 * v * w / (v + w)) x := by
  have hv' : 0 < (v : ℝ) := hv
  have hw' : 0 < (w : ℝ) := hw
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg (by positivity)
    (gaussianPDFReal_nonneg ..))).mp
  rw [mul_pow, Real.sq_sqrt (gaussianPDFReal_nonneg ..),
    Real.sq_sqrt (gaussianPDFReal_nonneg ..), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hexp (a : ℝ) : exp (2 * a) = exp a ^ 2 := by rw [two_mul, Real.exp_add, sq]
  unfold gaussianPDFReal
  push_cast
  rw [sub_zero, mul_mul_mul_comm, mul_pow, mul_mul_mul_comm (2 * √_ / _),
    normal_factor hv' hw', ← Real.exp_add, normal_exponent x m hv' hw', Real.exp_add,
    hexp, hexp]

theorem normal_affinity (m : ℝ) {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) :
    (∫ x : ℝ, √(gaussianPDFReal m v x) * √(gaussianPDFReal 0 w x)) =
      √(2 * √((v : ℝ) * w) / (v + w : ℝ)) * exp (-m ^ 2 / (4 * (v + w : ℝ))) := by
  simp_rw [fun x => normal_sqrt_product m x hv hw]
  have h : 0 < 2 * v * w / (v + w) := by positivity
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ h.ne', mul_one]

end OracleCount.GridCone
