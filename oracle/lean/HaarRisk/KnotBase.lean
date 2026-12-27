module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Scalar score deficits for the Gaussian selection identity in
`oracle/notes/knot-stein.md`. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot

/-- Half of the shortfall from entering the winning pruning. -/
def gap (μ t z : ℝ) := max 0 ((t - (μ+z)^2) / 2)

end OracleCount.Knot
