import Survey.SimpleRule

/-! `Survey.tame_tree` for concrete densities, and the axioms. Run with
`lake env lean oracle/lean/Survey/TameTreeCheck.lean`. -/

open Survey MeasureTheory Set Filter FirstOrder

/-- At the pole (3/5) x^(-2/5) the integral J is infinite. The tree loses at most (log n)^(5/3) times as much as the best
bins. No o-minimal structure is used. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∫ X, loss (pole (2/5)) (hist X (B n X)) ∂samples (pole (2/5)) n ≤
      C * Real.log n ^ (5/3:ℝ) * bestRisk (pole (2/5)) n := by
  obtain ⟨B, h1, -, -, h4⟩ := pruned_tree le_rfl
  exact ⟨B, h1, to_best (order_iff (OracleCount.TameRate.pow_order (by norm_num) (by norm_num))).1
    (TreeBound.of_bins (by norm_num) h4 (OracleCount.TameRisk.Shape.pow_dens (by norm_num))
      (OracleCount.TameRate.pow_bins (by norm_num) (by norm_num)))⟩

/-- The conditions of `Survey.every_density` hold for the pole (4/5) x^(-1/5) with g = f, and for (3/5) x^(-2/5) with the
bins [0,1/2) and [1/2,1). -/
example : RoughOf (2/3) (pole (1/5)) ∧ OracleCount.TameRisk.L2Dens (pole (2/5)) ∧
    IsPartition {((0:ℝ), (1:ℝ)/2), ((1:ℝ)/2, (1:ℝ))} := by
  refine ⟨pole_two_thirds (by norm_num) (by norm_num), OracleCount.TameRisk.Shape.pow_dens (by norm_num), ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> norm_num
  · intro x hx
    rcases lt_or_ge x (1/2) with h | h
    · refine ⟨(0, 1/2), ⟨by simp, hx.1, h⟩, ?_⟩
      rintro e ⟨he, h1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · rfl
      · exact absurd h1.1 (not_le.mpr h)
    · refine ⟨(1/2, 1), ⟨by simp, h, hx.2⟩, ?_⟩
      rintro e ⟨he, h1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact absurd h1.2 (not_lt.mpr h)
      · rfl

#print axioms Survey.tame_tree
#print axioms Survey.simple_rule
#print axioms Survey.every_density
