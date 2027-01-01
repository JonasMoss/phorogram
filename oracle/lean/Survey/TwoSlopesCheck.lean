import Survey.TwoSlopes

/-! The hypotheses of `Survey.TwoSlopes` hold for b_n = 1/(n+1), and the axioms. Run with
`lake env lean oracle/lean/Survey/TwoSlopesCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

private theorem small : Tendsto (fun n : ℕ => √(n:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/√((n:ℝ)+1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  have h1 : (0:ℝ) < n+1 := by positivity
  have h2 : √(n:ℝ) ≤ √((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  rw [mul_one_div, div_le_div_iff₀ h1 (Real.sqrt_pos.mpr h1), one_mul]
  nlinarith [Real.mul_self_sqrt h1.le, Real.sqrt_nonneg ((n:ℝ)+1)]

/-- Without a random experiment: the law P sits at one point. -/
example : Tendsto (fun n => ⨅ q : {q : Estimator n Unit //
      Measurable fun p : Sample n × Unit × ℝ => q p.1 p.2.1 p.2.2},
    max (lossRatio (Measure.dirac ()) (tilted (1/((n:ℝ)+1))) q.1)
      (lossRatio (Measure.dirac ()) (tilted (-(1/((n:ℝ)+1)))) q.1)) atTop (𝓝 5) :=
  factor_five (b := fun n => 1/((n:ℝ)+1)) (fun n => by positivity) small _

example (n : ℕ) : Density (tilted (1/((n:ℝ)+1))) := by
  have h : (0:ℝ) < n+1 := by positivity
  refine tilted_density ?_
  rw [abs_of_pos (by positivity), div_lt_iff₀ h]
  linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

#print axioms factor_five
