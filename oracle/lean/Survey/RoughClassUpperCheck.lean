import Survey.RoughClassUpper

/-! # Check of `Survey/RoughClassUpper.lean` -/

open MeasureTheory Filter
noncomputable section
namespace Survey

/-- p = 3/4, M = 2 and v = 1. -/
example : ∃ h : ∀ n, Sample n → ℝ → ℝ, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f, RoughClass (3/4) 2 1 f →
    ∫⁻ X, (∫⁻ x in Set.Icc (0:ℝ) 1, ENNReal.ofReal ((h n X x - f x)^2)) ∂samples f n ≤
      ENNReal.ofReal (A * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨h, -, H⟩ := class_rate
  obtain ⟨_, A, -, -, H, -⟩ := H (3/4) 2 1 (by norm_num) one_lt_two one_pos
  exact ⟨h, A, H⟩

#print axioms class_rate
end Survey
