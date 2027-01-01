import Survey.PoleOrder

/-! An example and the axioms. Run with `lake env lean oracle/lean/Survey/PoleOrderCheck.lean`. -/

open Survey MeasureTheory Filter

/-- At (3/5) x^(-2/5) the order is (log n / n)^(1/3). -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧ ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    ∀ᶠ n : ℕ in atTop,
      c * (Real.log n / n)^(1/3:ℝ) ≤ ∫ X, loss (pole (2/5)) (hist X (B n X)) ∂samples (pole (2/5)) n ∧
      ∫ X, loss (pole (2/5)) (hist X (B n X)) ∂samples (pole (2/5)) n ≤ A * (Real.log n / n)^(1/3:ℝ) := by
  obtain ⟨B, h1, h2, h3⟩ := pole_order
  have := h3 (2/5) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact ⟨B, h1, h2, this⟩

#print axioms Survey.FlatRule.pole_low
#print axioms Survey.pole_order
