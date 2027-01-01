import Survey.Poles

/-! What `Survey.Poles` says for β = 1/4, and the axioms. Run with `lake env lean oracle/lean/Survey/PolesCheck.lean`. -/

open Filter Survey

example : ∃ c A : ℝ, 0 < c ∧ c < A ∧ ∀ᶠ n : ℕ in atTop,
    c * (n:ℝ)^(-(1/3):ℝ) ≤ fixedNumber (pole (1/4)) (squareLoss (pole (1/4))) n ∧
    fixedNumber (pole (1/4)) (squareLoss (pole (1/4))) n ≤ A * (n:ℝ)^(-(1/3):ℝ) := by
  have := equal_poles (β := 1/4) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

#print axioms Survey.equal_poles
