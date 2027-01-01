import Survey.RoughClassBest

/-! # Check of `Survey/RoughClassBest.lean` -/

open MeasureTheory Filter
noncomputable section
namespace Survey

/-- p = 2/3, M = 2 and v = 1: the best bins have no logarithm. -/
example : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    (∀ n : ℕ, 1 ≤ n → ∀ f, RoughClass (2/3) 2 1 f →
      ∫ X, oracle f X ∂samples f n ≤ fixedRisk f n ∧ fixedRisk f n ≤ A * (n:ℝ)^(-(2/3:ℝ))) ∧
    ∃ f, RoughClass (2/3) 2 1 f ∧ ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(-(2/3:ℝ)) ≤ ∫ X, oracle f X ∂samples f n :=
  best_class le_rfl one_lt_two one_pos

#print axioms best_class
end Survey
