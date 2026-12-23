module

public import PhiFinite.WindowDefs
import Mathlib.Tactic

/-! # The mean over random windows

`winMean m θ F` is the mean of F(T), where each of m windows is in T with probability θ. Section 3
of `oracle/notes/phi-law-finite.md` compares two such means, for different m and F. -/

open MeasureTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite

theorem winMean_const (m : ℕ) (θ x : ℝ) : winMean m θ (fun _ => x) = x := by
  have h := Finset.sum_pow_mul_eq_add_pow θ (1 - θ) (Finset.range m)
  rw [Finset.card_range, add_sub_cancel, one_pow] at h
  rw [winMean, ← Finset.sum_mul, h, one_mul]

theorem winMean_sub (m : ℕ) (θ x : ℝ) (F : Finset ℕ → ℝ) :
    winMean m θ (fun T => F T - x) = winMean m θ F - x := by
  conv_rhs => rw [← winMean_const m θ x]
  simp only [winMean, mul_sub, Finset.sum_sub_distrib]

theorem winMean_abs {m : ℕ} {θ x : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {F : Finset ℕ → ℝ}
    (h : ∀ T, |F T| ≤ x) : |winMean m θ F| ≤ x := by
  have h2 : 0 ≤ 1 - θ := by linarith
  calc |winMean m θ F| ≤ winMean m θ fun _ => x := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (h T) (by positivity)
    _ = x := winMean_const m θ x

theorem winMean_near {m m' : ℕ} {θ x : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {F F' : Finset ℕ → ℝ}
    (h : ∀ T T', |F T - F' T'| ≤ x) : |winMean m θ F - winMean m' θ F'| ≤ x := by
  rw [abs_sub_comm, ← winMean_sub]
  refine winMean_abs h0 h1 fun T' => ?_
  rw [abs_sub_comm, ← winMean_sub]
  exact winMean_abs h0 h1 fun T => h T T'

theorem winMean_continuous (m : ℕ) (F : Finset ℕ → ℝ) : Continuous fun θ => winMean m θ F := by
  unfold winMean; fun_prop

/-- The mean over θ too. -/
theorem winMean_integral {m m' : ℕ} {x : ℝ} {F F' : Finset ℕ → ℝ}
    (h : ∀ T T', |F T - F' T'| ≤ x) :
    |(∫ θ in (0:ℝ)..1, winMean m θ F) - ∫ θ in (0:ℝ)..1, winMean m' θ F'| ≤ x := by
  rw [← intervalIntegral.integral_sub ((winMean_continuous m F).intervalIntegrable _ _)
    ((winMean_continuous m' F').intervalIntegrable _ _), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := x) fun θ hθ => ?_).trans ?_
  · rw [uIoc_of_le zero_le_one] at hθ
    exact winMean_near hθ.1.le hθ.2 h
  · simp

end OracleCount.PhiFinite
