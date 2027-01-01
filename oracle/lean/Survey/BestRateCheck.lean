import Survey.BestRate

/-! What `Survey.BestRate` says for concrete poles, and the axioms. Run with
`lake env lean oracle/lean/Survey/BestRateCheck.lean`. -/

open Filter MeasureTheory Survey

/-- For (3/5) x^(-2/5) the best bins lose an amount of order n^(-1/3). Equal bins have n^(-1/6). -/
example : SameOrder (bestRisk (pole (2/5))) (fun n => (n:ℝ)^(-(1/3):ℝ)) := by
  have := ((best_poles (β := 2/5) (by norm_num) (by norm_num)).2.2 (by norm_num)).1
  norm_num at this ⊢
  exact this

/-- At this pole no choice of bins from the sample does better. -/
example : ∃ c > 0, ∀ᶠ n in atTop, ∀ B : Sample n → Bins, (∀ X, IsPartition (B X)) →
    ENNReal.ofReal (c * (n:ℝ)^(-((1-2*(2/5))/(1-2/5)):ℝ)) ≤
      ∫⁻ X, ENNReal.ofReal (loss (pole (2/5)) (hist X (B X))) ∂samples (pole (2/5)) n :=
  every_choice ((best_poles (β := 2/5) (by norm_num) (by norm_num)).2.2 (by norm_num)).1

/-- The conditions of `best_rate`, other than tameness, hold for this pole. -/
example : (∀ x, 0 ≤ pole (2/5) x) ∧ MemLp (pole (2/5)) 2 (volume.restrict (Set.Ioc 0 1)) ∧
    ∫ x in (0:ℝ)..1, pole (2/5) x = 1 ∧ ¬ PiecewiseConstant (pole (2/5)) := by
  have h := OracleCount.TameRisk.Shape.pow_dens (a := 2/5) (by norm_num)
  exact ⟨h.nonneg, h.two, h.mass, OracleCount.TameRate.pow_not_const (by norm_num) (by norm_num)⟩

#print axioms Survey.best_rate
#print axioms Survey.best_rate_infinite
#print axioms Survey.best_poles
#print axioms Survey.every_choice
