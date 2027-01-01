import Survey.RoughRate

/-! `Survey.rough_rate` at the pole (4/5) x^(-1/5), which has no bound, and the axioms. Run with
`lake env lean oracle/lean/Survey/RoughRateCheck.lean`. -/

open Survey MeasureTheory Set
open OracleCount.SquareRisk (Facts.pole Facts.pole_dens Facts.pole_rough Facts.pole_eq)

/-- V_(2/3)(f²) is finite. -/
example : RoughOf (2/3) (pole (1/5)) := pole_two_thirds (by norm_num) (by norm_num)

/-- So is V_(7/10)(f²), for the same density. -/
theorem fifth : RoughOf (7/10) Facts.pole :=
  .of_qdens Facts.pole_dens ⟨350, (roughLE_iff Facts.pole_dens.memLp.integrable_sq).mp Facts.pole_rough⟩

example {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : Facts.pole x = 4/5 * x^(-(1/5):ℝ) := Facts.pole_eq hx

/-- The mean loss at this pole. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∫ X, loss Facts.pole (hist X (B n X)) ∂samples Facts.pole n ≤ C * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨B, h, -, -, -, h4⟩ := rough_rate le_rfl
  exact ⟨B, h, _, h4 (7/10) (by norm_num) _ fifth⟩

/-- Each of the other conditions gives V_(2/3)(f²) finite. -/
example {f : ℝ → ℝ} (h : Rough f) : RoughOf (2/3) f := h.two_thirds

#print axioms Survey.rough_rate
#print axioms Survey.rough_classes
#print axioms Survey.ConditionA.two_thirds
#print axioms Survey.tame_two_thirds
#print axioms Survey.pole_two_thirds
#print axioms OracleCount.PrunedTree.Good.rough_tree
#print axioms OracleCount.PrunedTree.Good.power_tree
