import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # The price of a coefficient

The price 192 (1 + log⁺(N/θ)) grows slower than N. -/

open Real
noncomputable section
namespace NoLog

/-- The price of an interval with N observations. -/
def price (θ N : ℝ) : ℝ := 192 * (1 + log⁺ (N/θ))

variable {θ N x : ℝ}

lemma price_ge (θ N : ℝ) : 192 ≤ price θ N := by
  have := posLog_nonneg (x := N/θ); rw [price]; linarith

lemma price_mono (hθ : 0 < θ) (h0 : 0 ≤ N) (h : N ≤ x) : price θ N ≤ price θ x := by
  have : log⁺ (N/θ) ≤ log⁺ (x/θ) := posLog_le_posLog (by linarith [div_nonneg h0 hθ.le]) (by gcongr)
  rw [price, price]; linarith

lemma posLog_split (hx : 0 < x) : log⁺ (N/θ) ≤ log⁺ (x/θ) + log⁺ (N/x) := by
  rw [show N/θ = x/θ * (N/x) by field_simp]; exact posLog_mul

lemma posLog_le (h : 1 ≤ x) : log⁺ x ≤ x - 1 := by
  rw [posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact h)]
  exact log_le_sub_one_of_pos (by linarith)

/-- price(N)/N falls. -/
lemma price_ratio (h0 : 0 < N) (h : N ≤ x) : N * price θ x ≤ x * price θ N := by
  have h1 := posLog_split (θ := θ) (N := x) h0
  have h2 := posLog_le ((one_le_div h0).2 h)
  have h3 := posLog_nonneg (x := N/θ)
  have h4 : N * log⁺ (x/θ) ≤ N * (log⁺ (N/θ) + (x/N - 1)) := by gcongr; linarith
  have h5 : N * (log⁺ (N/θ) + (x/N - 1)) = N * log⁺ (N/θ) + x - N := by field_simp; ring
  have h6 := mul_le_mul_of_nonneg_right h h3
  rw [price, price]; linarith

lemma price_grow (hθ : 0 < θ) (hx : 0 < x) (h0 : 0 ≤ N) : N * price θ N ≤ N * price θ x + 192 * (N^2/x) := by
  have h1 : log⁺ (N/θ) ≤ log⁺ (x/θ) + N/x := by
    rcases le_total N x with h | h
    · have : log⁺ (N/θ) ≤ log⁺ (x/θ) := posLog_le_posLog (by linarith [div_nonneg h0 hθ.le]) (by gcongr)
      have : 0 ≤ N/x := by positivity
      linarith
    · linarith [posLog_split (θ := θ) (N := N) hx, posLog_le ((one_le_div hx).2 h)]
  have h2 : N * log⁺ (N/θ) ≤ N * (log⁺ (x/θ) + N/x) := by gcongr
  have h3 : N * (log⁺ (x/θ) + N/x) = N * log⁺ (x/θ) + N^2/x := by ring
  rw [price, price]; linarith

end NoLog
