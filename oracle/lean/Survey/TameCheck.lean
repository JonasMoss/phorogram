import Survey.Tame

/-! The definition of the pole in `Survey.Tame`, and the axioms. Run with
`lake env lean oracle/lean/Survey/TameCheck.lean`. -/

example {a x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) : Survey.pole a x = (1-a) * x^(-a) := by
  simp [Survey.pole, OracleCount.TameRisk.Shape.pow, hx.1, hx.2]

#print axioms Survey.tame
#print axioms Survey.poles
