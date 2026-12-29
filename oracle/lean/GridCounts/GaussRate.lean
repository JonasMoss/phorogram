module
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # Accumulated relative variance error

For oracle/notes/ratio-one-general.md §5, (5.2). The grid factor
√(G/T)/T is precisely √(G/n), so the many-observations condition
on each cell suffices to send it to zero.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- At the cube-root time scale, the grid term vanishes. -/
theorem gauss_grid_rate {G : ℕ → ℝ} (hg : SampleRegime cubeTime G) :
    Tendsto (fun n => √(G n/cubeTime n)/cubeTime n) atTop (𝓝 0) := by
  have ht := hg.many.inv_tendsto_atTop.sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hg.root] with n hn
  change √(((n:ℝ)/G n)⁻¹) = _
  rw [inv_div, ← cubeTime_cube, show cubeTime n ^ 3 = cubeTime n * cubeTime n ^ 2 by ring,
    ← div_div, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn.le]

end OracleCount.GridCone
