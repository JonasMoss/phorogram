module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.MeanInequalities

/-! # The Gaussian kernel with bandwidth b

The kernel, its L² norm 1/(2√π b), smoothing as an average over a standard normal variable, and
the moment bound E|Z|^{2+2a} ≤ 1 + 2a for 0 ≤ a ≤ 1. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount

variable {a b : ℝ}

/-- K_b(u) = e^{-u²/(2b²)}/(b√(2π)). -/
def gaussKernel (b u : ℝ) : ℝ := Real.exp (-(u / b) ^ 2 / 2) / (b * √(2 * Real.pi))

/-- The standard normal law. -/
abbrev stdNormal : Measure ℝ := gaussianReal 0 1

theorem gaussKernel_eq (b u : ℝ) : gaussKernel b u = gaussianPDFReal 0 1 (u / b) / b := by
  unfold gaussKernel gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_comm b, ← div_div]
  congr 1
  rw [div_eq_inv_mul]

theorem gaussKernel_continuous (b : ℝ) : Continuous (gaussKernel b) := by
  unfold gaussKernel; fun_prop

theorem gaussKernel_nonneg (hb : 0 ≤ b) (u : ℝ) : 0 ≤ gaussKernel b u := by
  unfold gaussKernel; positivity

theorem gaussKernel_le (hb : 0 ≤ b) (u : ℝ) : gaussKernel b u ≤ 1 / (b * √(2 * Real.pi)) := by
  unfold gaussKernel
  refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr ?_) (by positivity)
  have := sq_nonneg (u / b); linarith

theorem gaussKernel_sq (b u : ℝ) :
    gaussKernel b u ^ 2 = 1 / (b ^ 2 * (2 * Real.pi)) * Real.exp (-(1 / b ^ 2) * u ^ 2) := by
  unfold gaussKernel
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  rw [show ((2 : ℕ) : ℝ) * (-(u / b) ^ 2 / 2) = -(1 / b ^ 2) * u ^ 2 by push_cast; ring]
  ring

theorem gaussKernel_sq_integrable (hb : 0 < b) : Integrable fun u => gaussKernel b u ^ 2 := by
  simp_rw [gaussKernel_sq]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

theorem gaussKernel_sq_integral (hb : 0 < b) :
    ∫ u, gaussKernel b u ^ 2 = 1 / (2 * √Real.pi * b) := by
  simp_rw [gaussKernel_sq]
  rw [integral_const_mul, integral_gaussian, div_div_eq_mul_div, div_one,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hb.le]
  have h := Real.sq_sqrt Real.pi_pos.le
  have h0 : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [mul_comm, mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * b ^ 2) * h

/-- Smoothing with K_b averages f(x - bZ) over a standard normal Z. -/
theorem smooth_eq (hb : 0 < b) (f : ℝ → ℝ) (x : ℝ) :
    ∫ y, gaussKernel b (x - y) * f y = ∫ z, f (x - b * z) ∂stdNormal := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 := integral_sub_left_eq_self (fun y => gaussKernel b (x - y) * f y) volume x
  have h2 := Measure.integral_comp_mul_left
    (fun u => gaussKernel b (x - (x - u)) * f (x - u)) b
  rw [← h1]
  rw [abs_of_pos (inv_pos.mpr hb), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hb.ne'] at h2
  rw [← h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [sub_sub_cancel, smul_eq_mul, gaussKernel_eq]
  rw [mul_div_cancel_left₀ _ hb.ne']
  field_simp

theorem smooth_integrable (b : ℝ) {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) (hb : 0 < b) :
    Integrable (fun z => f (x - b * z)) stdNormal := by
  have h1 : Integrable fun z => f (x - b * z) :=
    (hf.comp_sub_left x).comp_mul_left' hb.ne'
  change Integrable _ (gaussianReal 0 1)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  refine (h1.bdd_mul (c := (√(2 * Real.pi))⁻¹)
    (measurable_gaussianPDFReal 0 1).aestronglyMeasurable (ae_of_all _ fun z => ?_)).congr
    (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have := sq_nonneg z; linarith
  · simp [toReal_gaussianPDF]

theorem normal_sq : ∫ z, z ^ 2 ∂stdNormal = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id'] at h
  simpa using h

theorem normal_four : ∫ z, z ^ 4 ∂stdNormal = 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ z : ℝ, gaussianPDFReal 0 1 z • z ^ 4 =
      (√(2 * Real.pi))⁻¹ * (|z| ^ (4 : ℝ) * Real.exp (-(1 / 2) * |z| ^ (2 : ℝ))) := by
    intro z
    have e4 : |z| ^ (4 : ℝ) = z ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (show Even 4 by decide).pow_abs z
    have e2 : |z| ^ (2 : ℝ) = z ^ 2 := by rw [Real.rpow_two, sq_abs]
    rw [e4, e2]
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [show -z ^ 2 / 2 = -(1 / 2) * z ^ 2 by ring]; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_comp_abs (f := fun z => z ^ (4 : ℝ) *
    Real.exp (-(1 / 2) * z ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by norm_num),
    show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show -((4 : ℝ) + 1) / 2 = -(1 / 2 + 2) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.rpow_two,
    Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h2 : 0 < √2 := by positivity
  have h3 : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  norm_num

/-- **Moment bound.** E|Z|^{2+2a} ≤ 1 + 2a, by convexity between the second and fourth moment. -/
theorem normal_moment (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (|z| ^ (2 + 2 * a)) ∂stdNormal ≤ ENNReal.ofReal (1 + 2 * a) := by
  have hint (k : ℕ) : Integrable (fun z : ℝ => z ^ k) stdNormal :=
    Integrable.mono' (MemLp.integrable_norm_pow'
      (memLp_id_gaussianReal' (μ := 0) (v := 1) k (by simp))) (by fun_prop)
      (ae_of_all _ fun z => (norm_pow z k).le)
  have hp (z : ℝ) : |z| ^ (2 + 2 * a) ≤ (1 - a) * z ^ 2 + a * z ^ 4 := by
    have h1 := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ha1) ha
      (sq_nonneg z) (show 0 ≤ z ^ 4 by positivity) (sub_add_cancel 1 a)
    refine le_trans (le_of_eq ?_) h1
    rw [show z ^ 4 = |z| ^ (4 : ℝ) by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact ((show Even 4 by decide).pow_abs z).symm,
      show z ^ 2 = |z| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs],
      ← Real.rpow_mul (abs_nonneg z), ← Real.rpow_mul (abs_nonneg z),
      ← Real.rpow_add_of_nonneg (abs_nonneg z) (by linarith) (by linarith)]
    congr 1; ring
  calc _ ≤ ∫⁻ z, ENNReal.ofReal ((1 - a) * z ^ 2 + a * z ^ 4) ∂stdNormal :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hp z)
    _ = ENNReal.ofReal (∫ z, ((1 - a) * z ^ 2 + a * z ^ 4) ∂stdNormal) :=
        (ofReal_integral_eq_lintegral_ofReal
          (((hint 2).const_mul _).add ((hint 4).const_mul _)) (ae_of_all _ fun z => by
            have := sub_nonneg.mpr ha1
            change 0 ≤ (1 - a) * z ^ 2 + a * z ^ 4
            positivity)).symm
    _ ≤ _ := by
        rw [integral_add ((hint 2).const_mul _) ((hint 4).const_mul _), integral_const_mul,
          integral_const_mul, normal_sq, normal_four]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Cauchy–Schwarz against the constant one. -/
theorem lintegral_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {φ : α → ℝ≥0∞}
    (hφ : AEMeasurable φ μ) : (∫⁻ x, φ x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, φ x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hφ
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul] at h
  calc _ ≤ ((∫⁻ x, φ x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ univ ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      have hs (c : ℝ≥0∞) : (c ^ (1 / 2 : ℝ)) ^ 2 = c := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
      rw [mul_pow, hs, hs, mul_comm]

theorem enorm_sq (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

end OracleCount
