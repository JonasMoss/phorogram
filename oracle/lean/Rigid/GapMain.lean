module

public import Rigid.Main
public import Rigid.HardFinal
public import Rigid.GapMean
public import Rigid.GapExamples
import Mathlib.Tactic

/-! # The gap between the greatest and the least number of bins -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {f f' f'' h : ℝ → ℝ}

/-- **The gap is small.** Let `f > 0` be twice continuously differentiable on [0,1] with finitely many
local extrema, all of finite order, and strictly monotone between them. Then there is `ε > 0` such
that the mean of `m⁺ - m⁻` is at most `n^(1/2-ε)` for all large `n`. -/
theorem small_gap : SmallGap := small_gap_of agreement few_hard

/-- **The gap is small, with a condition on the second derivative.** It is enough that `f'' ≠ 0`
wherever `f' = 0`. -/
theorem gap_of_second_deriv (hf : Smooth2 f f' f'')
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, f' x = 0 → f'' x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (fun X : Fin n → ℝ => (mMax f X : ℝ) - mMin f X) (sampleLaw f n) ∧
      ∫ X, ((mMax f X : ℝ) - mMin f X) ∂sampleLaw f n ≤ (n : ℝ) ^ (1/2 - ε : ℝ) :=
  small_gap_of_second_deriv small_gap hf h0

/-- **The gap is small for analytic densities.** It is enough that `f` is positive and not constant on
[0,1], and equal there to a function that is analytic near [0,1]. -/
theorem gap_of_analytic (hf : IsDensity f) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x)
    (hh : AnalyticOnNhd ℝ h (Icc 0 1)) (hfh : ∀ x ∈ Icc (0 : ℝ) 1, f x = h x)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, f x ≠ f y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (fun X : Fin n → ℝ => (mMax f X : ℝ) - mMin f X) (sampleLaw f n) ∧
      ∫ X, ((mMax f X : ℝ) - mMin f X) ∂sampleLaw f n ≤ (n : ℝ) ^ (1/2 - ε : ℝ) :=
  small_gap_of_analytic small_gap hf hpos hh hfh hne

/-- An example: `12/13 (1 + (x - 1/2)²)` on [0,1], with a minimum at `1/2`. -/
def bowl : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x => 12/13 * (1 + (x - 1/2) ^ 2)

theorem bowl_density : IsDensity bowl where
  meas := (by fun_prop : Measurable fun x : ℝ => 12/13 * (1 + (x - 1/2) ^ 2)).indicator
    measurableSet_Icc
  nonneg x := indicator_nonneg (fun x _ => by positivity) x
  outside x hx := indicator_of_notMem hx _
  integrable := (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  total := by
    have e : EqOn bowl (fun x => 12/13 * (1 + (x - 1/2) ^ 2)) (uIcc 0 1) := fun x hx =>
      indicator_of_mem (by rwa [uIcc_of_le zero_le_one] at hx) _
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => 12/13 * (x + (x - 1/2) ^ 3 / 3)) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · norm_num
    · have h := ((hasDerivAt_id x).add
        ((((hasDerivAt_id x).sub_const (1/2)).pow 3).div_const 3)).const_mul (12/13)
      exact h.congr_deriv (by simp)

/-- The gap theorem applies to the example. -/
theorem bowl_gap : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    Integrable (fun X : Fin n → ℝ => (mMax bowl X : ℝ) - mMin bowl X) (sampleLaw bowl n) ∧
    ∫ X, ((mMax bowl X : ℝ) - mMin bowl X) ∂sampleLaw bowl n ≤ (n : ℝ) ^ (1/2 - ε : ℝ) := by
  have e : ∀ x ∈ Icc (0 : ℝ) 1, bowl x = 12/13 * (1 + (x - 1/2) ^ 2) := fun x hx =>
    indicator_of_mem hx _
  refine gap_of_analytic bowl_density (fun x hx => by rw [e x hx]; positivity)
    (h := fun x => 12/13 * (1 + (x - 1/2) ^ 2)) (fun x _ => by fun_prop) e
    ⟨0, by simp, 1/2, by constructor <;> norm_num, ?_⟩
  rw [e 0 (by simp), e (1/2) (by constructor <;> norm_num)]
  norm_num

end Rigid
