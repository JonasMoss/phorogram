import Survey.RoughClassEqual

/-! # Check of `Survey/RoughClassEqual.lean` -/

open MeasureTheory
noncomputable section
namespace Survey

/-- p = 2/3, M = 2, v = 1: the rate is n^(-2/5). -/
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (∀ m : ℕ, 1 ≤ m → ∃ f, RoughClass (2/3) 2 1 f ∧ c * (n:ℝ)^(-(2/5:ℝ)) ≤ ∫ X, squareLoss f n m X ∂samples f n) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∀ f, RoughClass (2/3) 2 1 f → ∫ X, squareLoss f n m X ∂samples f n ≤ C * (n:ℝ)^(-(2/5:ℝ)) := by
  have h := equal_class (p := 2/3) (M := 2) (v := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- p = 1: the rate is n^(-1/2). -/
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (∀ m : ℕ, 1 ≤ m → ∃ f, RoughClass 1 2 1 f ∧ c * (n:ℝ)^(-(1/2:ℝ)) ≤ ∫ X, squareLoss f n m X ∂samples f n) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∀ f, RoughClass 1 2 1 f → ∫ X, squareLoss f n m X ∂samples f n ≤ C * (n:ℝ)^(-(1/2:ℝ)) := by
  have h := equal_class (p := 1) (M := 2) (v := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

#print axioms equal_class
#print axioms equal_class_upper
end Survey
