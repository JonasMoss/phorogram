module

public import RegularSecond.Maxima.Interface

/-! # The moment generating function of one coordinate -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Maxima

theorem mgf1_eq {u t : ℝ} (hu : 2 * u < 1) :
    ∫ g, exp (u * (g ^ 2 - 1) + t * g) ∂gaussianReal 0 1 =
      exp (-(1/2) * log (1 - 2 * u) - u + t ^ 2 / (2 * (1 - 2 * u))) := by
  have hp : 0 < 1 - 2 * u := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e (g : ℝ) : gaussianPDFReal 0 1 g • exp (u * (g ^ 2 - 1) + t * g) =
      ((√(2 * π))⁻¹ * exp (-u + t ^ 2 / (2 * (1 - 2 * u)))) *
        exp (-((1 - 2 * u) / 2) * (g - t / (1 - 2 * u)) ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, smul_eq_mul, sub_zero]
    rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    congr 2
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun g => exp (-((1 - 2 * u) / 2) * g ^ 2)),
    integral_gaussian]
  have h1 : √(π / ((1 - 2 * u) / 2)) = √(2 * π) * exp (-(1/2) * log (1 - 2 * u)) := by
    rw [show π / ((1 - 2 * u) / 2) = 2 * π * (1 - 2 * u)⁻¹ by field_simp, sqrt_mul (by positivity),
      sqrt_eq_rpow (1 - 2 * u)⁻¹, inv_rpow hp.le, rpow_def_of_pos hp, ← exp_neg]
    ring_nf
  have h2 : √(2 * π) ≠ 0 := by positivity
  rw [h1, show -(1/2) * log (1 - 2 * u) - u + t ^ 2 / (2 * (1 - 2 * u)) =
    (-u + t ^ 2 / (2 * (1 - 2 * u))) + -(1/2) * log (1 - 2 * u) by ring, exp_add _ (-(1/2) * _)]
  field_simp

/-- Second order expansion of the exponent. -/
theorem exponent1 {u t : ℝ} (hu : |u| ≤ 1/8) :
    |-(1/2) * log (1 - 2 * u) - u + t ^ 2 / (2 * (1 - 2 * u)) - (u ^ 2 + t ^ 2 / 2)| ≤
      8 * |u| * (u ^ 2 + t ^ 2 / 2) := by
  have h2 : |2 * u| ≤ 1/4 := by rw [abs_mul, abs_two]; linarith
  have h := abs_log_sub_add_sum_range_le (x := 2 * u) (by linarith) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  have h3 : |2 * u| ^ (2 + 1) / (1 - |2 * u|) ≤ 11 * |u| * u ^ 2 := by
    rw [div_le_iff₀ (by linarith), ← sq_abs u, abs_mul, abs_two]
    have h0 := abs_nonneg u
    generalize |u| = a at h0 hu
    have h1 : 0 ≤ a ^ 3 * (1/8 - a) := mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 hu)
    have h2 : 0 ≤ a ^ 3 := pow_nonneg h0 3
    ring_nf at h1 ⊢
    linarith
  have hp : 0 < 1 - 2 * u := by linarith [(abs_le.1 h2).2]
  have h4 : t ^ 2 / (2 * (1 - 2 * u)) - t ^ 2 / 2 = u * (t ^ 2 / (1 - 2 * u)) := by
    field_simp; ring
  have h5 : |u * (t ^ 2 / (1 - 2 * u))| ≤ |u| * (2 * t ^ 2) := by
    rw [abs_mul, abs_of_nonneg (a := t ^ 2 / _) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
    rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg t, (abs_le.1 h2).2]
  have h6 := h.trans h3
  rw [← h4] at h5
  norm_num at h6
  have := mul_nonneg (abs_nonneg u) (sq_nonneg t)
  have := mul_nonneg (abs_nonneg u) (sq_nonneg u)
  rw [abs_le] at *
  constructor <;> nlinarith [h5.1, h5.2, h6.1, h6.2]

theorem mgf1_bounds {u t : ℝ} (hu : |u| ≤ 1/8) :
    exp ((u ^ 2 + t ^ 2 / 2) * (1 - 8 * |u|)) ≤
        ∫ g, exp (u * (g ^ 2 - 1) + t * g) ∂gaussianReal 0 1 ∧
      ∫ g, exp (u * (g ^ 2 - 1) + t * g) ∂gaussianReal 0 1 ≤
        exp ((u ^ 2 + t ^ 2 / 2) * (1 + 8 * |u|)) := by
  rw [mgf1_eq (by linarith [(abs_le.1 hu).2]), exp_le_exp, exp_le_exp]
  have := abs_le.1 (exponent1 (t := t) hu)
  constructor <;> linarith [this.1, this.2]

end OracleCount.RegularSecond.Maxima
