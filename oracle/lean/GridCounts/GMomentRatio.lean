module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # Comparing one normal density on a bounded interval

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). In units of the
reference standard deviation, the shift and relative variance error are
at most d. On the interval of radius A, the log density ratio is at most
10 d A².
-/

open Real ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {v w μ z d A : ℝ}

private lemma ratio_factor (hv : 0 < v) (hw : 0 < w) (hd : 0 ≤ d) (h : v-w ≤ d*w) :
    (√(2*π*w))⁻¹ ≤ exp d * (√(2*π*v))⁻¹ := by
  have h₁ : √(2*π*v) ≤ (1+d)*√(2*π*w) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h,mul_nonneg (sq_nonneg d) hw.le,mul_nonneg hd hw.le]
  have h₂ : 1+d ≤ exp d := by linarith only [add_one_le_exp d]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
    div_le_iff₀ (by positivity)]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _))

private lemma ratio_exponent (hv : 0 < v) (hw : 0 < w) (hd : 0 ≤ d)
    (hd' : d ≤ 1/2) (ha : 1 ≤ A) (hz : |z| ≤ A*√w) (h : -d*w ≤ v-w)
    (hm : μ^2 ≤ d^2*w) :
    -z^2/(2*w) ≤ 9*d*A^2 + -(z-μ)^2/(2*v) := by
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have hwv : w ≤ 2*v := by linarith [mul_le_mul_of_nonneg_right hd' hw.le]
  have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,mul_pow,sq_sqrt hw.le] at hz'
  have hm' : |μ| ≤ d*√w := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rwa [sq_abs,mul_pow,sq_sqrt hw.le]
  have hzμ : -(z*μ) ≤ d*A^2*w := by
    calc
      _ ≤ |z| * |μ| := by rw [← abs_mul]; exact neg_le_abs _
      _ ≤ (A*√w)*(d*√w) := mul_le_mul hz hm' (abs_nonneg _) (by positivity)
      _ = d*A*w := by rw [mul_mul_mul_comm,← sq,sq_sqrt hw.le]; ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ ha (by decide)
  have hm'' : μ^2 ≤ d*A^2*w := by
    have hda : d ≤ A^2 := by nlinarith
    exact hm.trans (by rw [sq d]; gcongr)
  have hz'' := mul_le_mul_of_nonneg_left hz' (mul_nonneg hd hw.le)
  have hw' := mul_le_mul_of_nonneg_left hwv (show 0 ≤ d*A^2*w by positivity)
  field_simp
  linarith only [hz'',hw',mul_le_mul_of_nonneg_right h (sq_nonneg z),
    mul_le_mul_of_nonneg_right hzμ hw.le, mul_le_mul_of_nonneg_right hm'' hw.le,
    show 0 ≤ d*A^2*v*w by positivity]

theorem moment_ratio {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) (hd : 0 ≤ d)
    (hd' : d ≤ 1/2) (ha : 1 ≤ A) (hz : |z| ≤ A * √(w:ℝ))
    (hv' : |((v:ℝ)-w)/w| ≤ d) (hm : μ^2/(w:ℝ) ≤ d^2) :
    gaussianPDFReal 0 w z ≤ Real.exp (10*d*A^2) * gaussianPDFReal μ v z := by
  have h₁ : 0 < (v:ℝ) := hv
  have h₂ : 0 < (w:ℝ) := hw
  obtain ⟨hl,hu⟩ := abs_le.mp hv'
  have hnorm := ratio_factor h₁ h₂ hd ((div_le_iff₀ h₂).mp hu)
  have hexp := ratio_exponent h₁ h₂ hd hd' ha hz ((le_div_iff₀ h₂).mp hl) ((div_le_iff₀ h₂).mp hm)
  unfold gaussianPDFReal
  rw [sub_zero]
  refine (mul_le_mul hnorm (exp_le_exp.mpr hexp) (exp_pos _).le (by positivity)).trans ?_
  rw [Real.exp_add,mul_mul_mul_comm,← Real.exp_add]
  have h : d + 9*d*A^2 ≤ 10*d*A^2 := by
    linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ ha (n := 2)) hd]
  gcongr

end OracleCount.GridCone
