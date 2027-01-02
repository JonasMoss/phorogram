module

public import PseudoRegular.WindowBand
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem lag_linear {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (k:ℝ)*x - k*(k+1:ℝ)*x^2/2 ≤
      ∑ d ∈ Finset.range k, x*max 0 (1-((d+1:ℕ):ℝ)*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    linarith only [ih, mul_le_mul_of_nonneg_left
      (le_max_right (0:ℝ) (1-((k:ℝ)+1)*x)) hx.le]

/-- Cross term for a triangular correction paired with one constant block. -/
theorem lag_cross {x : ℝ} (hx : 0 < x) (w : ℕ) :
    (w:ℝ)^2*x - ((w:ℝ)^3-w)*x^2/3 ≤
      ∑ k ∈ Finset.range w, (x + 2*∑ d ∈ Finset.range k, x*max 0 (1-((d+1:ℕ):ℝ)*x)) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h := lag_linear hx w
    push_cast at ih h
    linarith only [ih,h]

/-- Uniform residual bound at spacings up to four thirds of the ideal width. -/
theorem lag_residual {x w : ℝ} (hx : 0 < x) (hw : 1 ≤ w) (h : w*x ≤ 4/3) :
    w*(2*x/3+x^3/2) + 1 - 2/w*(w^2*x-(w^3-w)*x^2/3) ≤ 1/3+2/3*(w*x-1)^2 := by
  have hw' : 0 < w := by linarith
  rw [show 2/w*(w^2*x-(w^3-w)*x^2/3) = 2*w*x-2*(w^2-1)*x^2/3 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^2 by positivity)]

end OracleCount.PseudoRegular
