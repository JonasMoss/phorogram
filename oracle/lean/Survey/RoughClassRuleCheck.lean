import Survey.RoughClassRule

/-! # Check of `Survey/RoughClassRule.lean` -/

open MeasureTheory Filter
noncomputable section
namespace Survey

/-- M = 2 and v = 1. The class is not empty: it contains a line. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ A : ℝ, ∀ f, RoughClass (2/3) 2 1 f → ∀ n : ℕ, 2 ≤ n →
    ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ A * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨B, h, -, _, A, -, -, H, -⟩ := border_rate one_lt_two one_pos
  exact ⟨B, h, A, H⟩

example : ∃ L, 0 < L ∧ RoughClass (2/3) 2 1 (slant L) :=
  let ⟨L, h, H, _⟩ := slant_class (p := 2/3) (by norm_num) one_lt_two one_pos
  ⟨L, h, H⟩

#print axioms border_rate
#print axioms FlatBound.rough_class
#print axioms equal_class_two
end Survey
