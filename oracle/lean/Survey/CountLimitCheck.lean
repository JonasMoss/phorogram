import Survey.CountLimit

/-! The theorems of `Survey.CountLimit` for two densities, and the axioms. Run with
`lake env lean oracle/lean/Survey/CountLimitCheck.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter Survey
open scoped Topology NNReal ContDiff

/-- The standard normal density, and the Beta(2,1) density 2x on [0,1], with the same v. -/
example : ∃ v : ℝ≥0, 0 < v ∧ BothNormal univ (gaussianPDFReal 0 1) v ∧ BothNormal (Icc 0 1) (betaPDFReal 2 1) v := by
  obtain ⟨v, hv, h1, -, -, -, h5⟩ := normal_limit
  exact ⟨v, hv, h1 0 1 one_ne_zero, h5 2 1 two_pos one_pos (.inl (by norm_num))⟩

example : ∃ f, Density f ∧ ContDiffOn ℝ ∞ f (Icc 0 1) ∧ (∀ x ∈ Icc (0:ℝ) 1, |f x - 1| ≤ 1/10) ∧
    ∀ L, ¬ Tendsto (varOverN (Icc 0 1) f fun _ => fewest (Icc 0 1) f) atTop (𝓝 L) := by
  obtain ⟨f, h1, h2, h3, -, h4, -⟩ := no_variance_limit (η := 1/10) (by norm_num)
  exact ⟨f, h1, h2, h3, h4.no_limit⟩

#print axioms normal_limit
#print axioms no_variance_limit
