import Survey.GridBins

/-! The hypotheses of `Survey.GridBins` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/GridBinsCheck.lean`. -/

open MeasureTheory Set Filter Survey

example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 1 ≤ M →
    c * min (M:ℝ) (min ((n:ℝ)^(4/15:ℝ) * (M:ℝ)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ))) ≤
      ∫ X, (fewestOnGrid line M X : ℝ) ∂samples line n ∧
    ∫ X, (fewestOnGrid line M X : ℝ) ∂samples line n ≤
      C * min (M:ℝ) (min ((n:ℝ)^(4/15:ℝ) * (M:ℝ)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ))) :=
  grid_order line_density (fun x hx => by unfold line; linarith [hx.1]) line_notUniform

#print axioms grid_order
