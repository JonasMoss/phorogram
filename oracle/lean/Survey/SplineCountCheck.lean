import Survey.SplineCount

/-! The hypotheses of `Survey.spline_count` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/SplineCountCheck.lean`. -/

open MeasureTheory Set Filter Survey

example := spline_count line_density line_notUniform
  ⟨0, fun t _ => by simp [show deriv line = fun _ => 1 by funext x; unfold line; simp]⟩ one_pos

/-- The least squares spline exists for every sample in [0,1]. -/
example {n J : ℕ} (hJ : 0 < J) {X : Sample n} (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) : ∃ s, LeastSpline J X s :=
  ⟨_, (least_spline hJ hX).1⟩

#print axioms least_spline
#print axioms spline_count
