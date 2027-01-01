import Survey.SimpleRule
import TameRate.PowPlaces

/-! `Survey.tame_tree` for concrete densities, and the axioms. Run with
`lake env lean oracle/lean/Survey/TameTreeCheck.lean`. -/

open Survey MeasureTheory Set Filter FirstOrder

/-- M₁ is positive at a pole. -/
theorem M_one_pole {β : ℝ} (h0 : 0 < β) (h1 : β < 1/2) : 0 < M (pole β) 1 := by
  have := OracleCount.TameRate.M_one_pos (OracleCount.TameRisk.Infinite.cut_sDens (OracleCount.TameRisk.Shape.pow_dens h1))
    (OracleCount.TameRate.pieces_cut (OracleCount.TameRisk.Shape.pow_pieces h0))
    fun h => OracleCount.TameRate.pow_not_const h0 h1 (OracleCount.TameRate.const_cut h)
  rwa [OracleCount.TameRate.M_cut] at this

/-- At the pole (3/5) x^(-2/5) the integral J is infinite. The tree loses at most (log n)^(2/3) times as much as the best
bins. No o-minimal structure is used. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∫ X, loss (pole (2/5)) (hist X (B n X)) ∂samples (pole (2/5)) n ≤
      C * Real.log n ^ (2/3:ℝ) * bestRisk (pole (2/5)) n := by
  obtain ⟨B, h1, -, -, h4⟩ := pruned_tree le_rfl
  exact ⟨B, h1, to_best (order_iff (OracleCount.TameRate.pow_order (by norm_num) (by norm_num))).1
    (TreeBound.of_places (by norm_num) h4 (OracleCount.TameRisk.Shape.pow_dens (by norm_num))
      (OracleCount.TameRate.places_pow (by norm_num) (by norm_num)) (M_one_pole (by norm_num) (by norm_num)))⟩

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
