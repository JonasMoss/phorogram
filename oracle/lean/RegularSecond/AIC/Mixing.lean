module
public import Mathlib

/-! # Empty cells in the likelihood experiment
See oracle/notes/regular-ranking.md, sections 13 and 15.1. -/
open Real Finset MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {m n : ℕ}

def mixed (n m : ℕ) (x : ℝ) := (1-1/(n:ℝ))*x + 1/((n:ℝ)*m)

def evaluated (n m : ℕ) (u : ℕ → ℝ) (j : ℕ) :=
  if ∃ i ∈ range m, u i = 0 then mixed n m (u j) else u j

/-- The log contribution of an empty cell is zero on the training sample. -/
def empirical (m : ℕ) (u v : ℕ → ℝ) :=
  ∑ j ∈ range m, u j * log (m * v j)

theorem mix_cell (hn : 1 < n) (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    -(x / (n-1:ℝ)) ≤ x * log (m * mixed n m x) - x * log (m*x) ∧
    x * log (m * mixed n m x) - x * log (m*x) ≤ 1/((n:ℝ)*m) := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < (1:ℝ)-1/n := by
    have : (1:ℝ)/n < 1 := (div_lt_one (by positivity)).mpr h
    linarith
  have hm' : 0 < (m:ℝ) := by positivity
  rcases hx.eq_or_lt with hx|hx
  · subst x
    simp only [zero_div, neg_zero, zero_mul, sub_zero, le_refl, true_and]
    positivity
  have hv : 0 < mixed n m x := by unfold mixed; positivity
  rw [← mul_sub, log_mul hm'.ne' hv.ne', log_mul hm'.ne' hx.ne', add_sub_add_left_eq_sub]
  have hlo : -(1 / (n-1:ℝ)) ≤ log (1-1/(n:ℝ)) := by
    have hl := log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [log_inv] at hl
    have he : ((1:ℝ)-1/n)⁻¹ - 1 = 1/(n-1:ℝ) := by
      have h2 : 0 < (n:ℝ)-1 := by linarith
      field_simp
      ring
    linarith
  have hle : (1-1/(n:ℝ))*x ≤ mixed n m x :=
    le_add_of_nonneg_right (by positivity)
  have hlog := log_le_log (mul_pos h1 hx) hle
  rw [log_mul h1.ne' hx.ne'] at hlog
  constructor
  · rw [show -(x / (n-1:ℝ)) = x * -(1 / (n-1:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · rw [← log_div hv.ne' hx.ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hv hx)) hx.le).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]
    unfold mixed
    nlinarith [mul_nonneg hx.le (show 0 ≤ (1:ℝ)/n by positivity)]

theorem mixing (hn : 1 < n) (hm : 0 < m) (u : ℕ → ℝ)
    (hu : ∀ j ∈ range m, 0 ≤ u j) (hs : ∑ j ∈ range m, u j = 1) :
    |empirical m u (evaluated n m u) - empirical m u u| ≤ 1/(n-1:ℝ) := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < (n:ℝ)-1 := by linarith
  unfold empirical evaluated
  by_cases he : ∃ i ∈ range m, u i = 0
  · simp only [ite_eq_left he, ← sum_sub_distrib]
    rw [abs_le]
    constructor
    · have hb := sum_le_sum (s := range m) (fun j hj => (mix_cell hn hm (hu j hj)).1)
      rwa [sum_neg_distrib, ← sum_div, hs] at hb
    · refine (sum_le_sum (s := range m) (fun j hj => (mix_cell hn hm (hu j hj)).2)).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have hm' : 0 < (m:ℝ) := by positivity
      field_simp
      linarith
  · simp only [ite_eq_right he, sub_self, abs_zero]
    positivity


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Expected test minus training contrast is added in negative log units. -/
def corrected (μ : Measure Ω) (train test : Ω → ℝ) (x : Ω) :=
  train x + ∫ y, test y - train y ∂μ

omit [IsProbabilityMeasure μ] in
theorem centered {train test : Ω → ℝ}
    (ht : Integrable train μ) (he : Integrable test μ) (x : Ω) :
    corrected μ train test x =
      (∫ y, test y ∂μ) + (train x - ∫ y, train y ∂μ) := by
  rw [corrected, integral_sub he ht]
  ring

theorem perfect_mixing {u : Ω → ℕ → ℝ} {test : Ω → ℝ}
    (hn : 1 < n) (hm : 0 < m)
    (hu : ∀ᵐ x ∂μ, (∀ j ∈ range m, 0 ≤ u x j) ∧ ∑ j ∈ range m, u x j = 1)
    (ha : Integrable (fun x => -empirical m (u x) (evaluated n m (u x))) μ)
    (hb : Integrable (fun x => -empirical m (u x) (u x)) μ)
    (he : Integrable test μ) :
    ∀ᵐ x ∂μ, |corrected μ (fun y => -empirical m (u y) (evaluated n m (u y))) test x -
      corrected μ (fun y => -empirical m (u y) (u y)) test x| ≤ 2 / (n-1:ℝ) := by
  let a := fun x => -empirical m (u x) (evaluated n m (u x))
  let b := fun x => -empirical m (u x) (u x)
  have hd : ∀ᵐ x ∂μ, ‖a x - b x‖ ≤ 1/(n-1:ℝ) := by
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs, show a x - b x = -(empirical m (u x) (evaluated n m (u x)) -
      empirical m (u x) (u x)) by unfold a b; ring, abs_neg]
    exact mixing hn hm _ hx.1 hx.2
  have hi : |(∫ y, a y ∂μ) - ∫ y, b y ∂μ| ≤ 1/(n-1:ℝ) := by
    rw [← integral_sub ha hb, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono_ae (ha.sub' hb).norm (integrable_const _) hd
  filter_upwards [hd] with x hx
  rw [Real.norm_eq_abs] at hx
  rw [centered ha he, centered hb he]
  change |(∫ y, test y ∂μ) + (a x - ∫ y, a y ∂μ) -
    ((∫ y, test y ∂μ) + (b x - ∫ y, b y ∂μ))| ≤ _
  rw [show (2:ℝ) / (n-1:ℝ) = 2 * (1 / (n-1:ℝ)) by ring, abs_le]
  constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2,
    (abs_le.mp hx).1, (abs_le.mp hx).2]

end OracleCount.RegularSecond.AIC.LogScore
