import Survey.RoughClassLower

/-! # Check of `Survey/RoughClassLower.lean` -/

open MeasureTheory
noncomputable section
namespace Survey

/-- Bounded variation, M = 2 and v = 1. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Sample n → ℝ → ℝ, Measurable (Function.uncurry h) →
    ∃ f, RoughClass 1 2 1 f ∧ ENNReal.ofReal (c * (n:ℝ)^(-(2/3:ℝ))) ≤
      ∫⁻ X, (∫⁻ x in Set.Icc (0:ℝ) 1, ENNReal.ofReal ((h X x - f x)^2)) ∂samples f n :=
  class_lower one_pos one_lt_two one_pos

#print axioms class_lower
end Survey
