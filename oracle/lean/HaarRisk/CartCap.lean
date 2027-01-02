module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Clipping the root noise to pay for arbitrary coarsenings of the blocks. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart
open Real MeasureTheory ProbabilityTheory

theorem clip_point (x : ℝ) : x^2 ≤ min 12 (x^2) +
    exp (-12) * (exp (√12*x) + exp (-√12*x)) := by
  by_cases hx : x^2 ≤ 12
  · rw [min_eq_right hx]; exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_left (le_of_not_ge hx)]
  have ha := sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  have hp : 0 ≤ √12*|x|-12 := by
    have := mul_le_mul_of_nonneg_left (show √12 ≤ |x| by
      rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (le_of_not_ge hx)) (sqrt_nonneg 12)
    nlinarith
  have he := sum_le_exp_of_nonneg hp 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hl : exp (√12*|x|-12) ≤ exp (-12) * (exp (√12*x) + exp (-√12*x)) := by
    rw [sub_eq_neg_add, exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
  have heq : (√12*|x|)^2 = 12*x^2 := by rw [mul_pow, ha, sq_abs]
  nlinarith [sq_nonneg (√12*|x|-13)]

theorem second : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

theorem clipped : 0.995 < ∫ x : ℝ, min 12 (x^2) ∂gaussianReal 0 1 := by
  have hi : Integrable (fun x : ℝ => min 12 (x^2)) (gaussianReal 0 1) :=
    (integrable_const (12:ℝ)).mono' (by fun_prop)
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
                              exact min_le_left _ _)
  have hk := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (√12)).add
    (integrable_exp_mul_gaussianReal (-√12))
  change Integrable (fun x : ℝ => exp (√12*x) + exp (-√12*x)) (gaussianReal 0 1) at hk
  have hb := integral_mono_of_nonneg (f := fun x : ℝ => x^2)
    (.of_forall fun _ => sq_nonneg _) (hi.add (hk.const_mul (exp (-12))))
    (.of_forall clip_point)
  have mg (t : ℝ) : (∫ x, exp (t*x) ∂gaussianReal 0 1) = exp (t^2/2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [Pi.add_apply, second] at hb
  rw [integral_add hi (hk.const_mul _),integral_const_mul, integral_add
    (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _),
    mg,mg,neg_sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 12), mul_add, ← exp_add,
    show (-12:ℝ)+12/2 = -6 by norm_num, exp_neg] at hb
  have he : 400 < exp 6 := by
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6) 16)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have : (exp 6)⁻¹ < (400:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num) he
  linarith

end OracleCount.Cart
