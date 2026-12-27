module
public import HistogramAIC.Mean
public import HistogramAIC.Peak
public import HistogramAIC.Calibration
import Mathlib.Tactic

/-! Unconditional fixed-count CIC for the linear density, two bins, least squares. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot
variable {n : ℕ}

/-- Any measurable fit with the indicated tolerance on the scaled training score. -/
abbrev Fit (n : ℕ) := {T : (Fin n → ℝ) → Cut // Fits T}

def fit (n : ℕ) : Fit n := ⟨(exists_fit n).choose,(exists_fit n).choose_spec⟩

def excess (T : Fit n) (X : Fin n → ℝ) := risk X (T.val X)
def improvement (T : Fit n) (X : Fin n → ℝ) := gain X (T.val X)
def A (T : Fit n) := ∫ X, excess T X ∂samples n
def B (T : Fit n) := ∫ X, improvement T X ∂samples n
def optimism (T : Fit n) := A T + B T

theorem excess_int (T : Fit n) : Integrable (excess T) (samples n) :=
  selected_int T.property.1 risk_meas (b := 101) fun X t =>
    (abs_of_nonneg (bounds X t).1.1).trans_le (bounds X t).1.2

theorem improvement_int (T : Fit n) : Integrable (improvement T) (samples n) :=
  selected_int T.property.1 gain_meas (b := 103) fun X t => (bounds X t).2

/-- Actual optimism, with the common reference score put back. -/
theorem optimism_eq (T : Fit n) (hn : 0 < n) :
    optimism T = ∫ X, excess T X + improvement T X - err X mid ∂samples n := by
  have hi : Integrable (fun X => err X mid) (samples n) := by
    exact (integrable_const (1:ℝ)).mono' (err_meas mid).aestronglyMeasurable
      (ae_of_all _ fun X => by simpa using err_one X mid)
  have hj : Integrable (fun X => excess T X + improvement T X) (samples n) :=
    (excess_int T).add (improvement_int T)
  rw [integral_sub hj hi,integral_add (excess_int T) (improvement_int T),err_mean hn,sub_zero]
  rfl

theorem fitted_int (T : Fit n) (q : ℝ) :
    Integrable (fun X => profit q X (T.val X)) (samples n) :=
  ((improvement_int T).sub ((excess_int T).const_mul q)).const_mul _

theorem fitted_mean (T : Fit n) (q : ℝ) :
    (∫ X, profit q X (T.val X) ∂samples n) = widthScale n ^ 2 * (B T - q * A T) := by
  change (∫ X, widthScale n ^ 2 * (improvement T X - q * excess T X) ∂samples n) = _
  rw [integral_const_mul,integral_sub (improvement_int T) ((excess_int T).const_mul q),
    integral_const_mul]
  rfl

theorem test_bound (T : Fit n) (q : ℝ) :
    value n q ≤ -(widthScale n ^ 2 * B T) + q * (widthScale n ^ 2 * A T) := by
  have h := integral_mono (fitted_int T q) (best_int n q) (fun X => profit_le q X (T.val X))
  rw [fitted_mean] at h
  unfold value
  linarith

theorem fit_bound (T : Fit n) :
    value n 0 ≤ -(widthScale n ^ 2 * B T) ∧
    -(widthScale n ^ 2 * B T) ≤ value n 0 + tol n := by
  have h := integral_mono (best_int n 0) ((fitted_int T 0).add
    (integrable_const (tol n))) T.property.2
  simp only [Pi.add_apply] at h
  rw [integral_add (fitted_int T 0) (integrable_const _),integral_const,probReal_univ,
    one_smul,fitted_mean] at h
  refine ⟨by simpa using test_bound T 0,?_⟩
  unfold value
  linarith

theorem tol_zero : Tendsto tol atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ _ scale_top).const_div_atTop 1

/-- Genuine iid sample theorem. The estimator is arbitrary within the
specified optimization accuracy, and `fit` supplies one such sequence. -/
theorem linear_cic (T : ∀ n, Fit n) :
    Tendsto (fun n => widthScale n ^ 2 * A (T n)) atTop (𝓝 (constant/3)) ∧
    Tendsto (fun n => widthScale n ^ 2 * B (T n)) atTop (𝓝 constant) ∧
    Tendsto (fun n => widthScale n ^ 2 * optimism (T n)) atTop (𝓝 (4*constant/3)) := by
  simpa only [optimism,mul_add] using
    cube_root_correction (A := fun n => widthScale n ^ 2 * A (T n))
      (B := fun n => widthScale n ^ 2 * B (T n)) value_limit tol_zero
      (fun n => fit_bound (T n)) (fun n q _ => test_bound (T n) q)

theorem unconditional :
    ∃ T : ∀ n, Fit n,
      Tendsto (fun n => widthScale n ^ 2 * A (T n)) atTop (𝓝 (constant/3)) ∧
      Tendsto (fun n => widthScale n ^ 2 * B (T n)) atTop (𝓝 constant) ∧
      Tendsto (fun n => widthScale n ^ 2 * optimism (T n)) atTop (𝓝 (4*constant/3)) :=
  ⟨fit,linear_cic fit⟩

/-- The optimism is asymptotically four times the excess risk. -/
theorem factor_four (T : ∀ n, Fit n) :
    Tendsto (fun n => optimism (T n) / A (T n)) atTop (𝓝 4) := by
  have h := linear_cic T
  have hc := constant_pos
  have ht := h.2.2.div h.1 (by positivity)
  rw [show (4*constant/3)/(constant/3) = 4 by field_simp] at ht
  apply ht.congr'
  filter_upwards [scale_top.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hn.ne')

end OracleCount.HistogramAIC.Linear
