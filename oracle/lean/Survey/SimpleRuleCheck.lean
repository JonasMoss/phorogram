import Survey.SimpleRule

/-! The axioms of `Survey.simple_rule`, and its rate at the pole (3/5) x^(-2/5), where the exponent is 1/3. -/

open Filter
namespace Survey

example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∫ X, loss (pole (2/5)) (hist X (B n X)) ∂samples (pole (2/5)) n ≤ C * Real.log n ^ k * (n:ℝ)^(-(1/3):ℝ) := by
  obtain ⟨B, h1, -, -, -, h, -⟩ := simple_rule.{0, 0}
  obtain ⟨C, hC, k, h⟩ := h (2/5) (by norm_num) (by norm_num)
  refine ⟨B, h1, C, hC, k, ?_⟩
  convert h using 6
  norm_num

end Survey

#print axioms Survey.simple_rule
