import SharpRisk.AnySeries
import SharpRisk.FivePilots
import SharpRisk.PooledFinite

/-! Run `lake build SharpRisk.AnySeries:olean SharpRisk.PooledFinite:olean` and then
`lake env lean oracle/lean/PooledCheck.lean` from the repository root. -/

open OracleCount.GeneralPilot OracleCount.SharpRisk

#print axioms selection_hindsight
#print axioms cv_hindsight
#print axioms cv_hindsight_min
#print axioms MenuOK.l2
#print axioms MenuOK.risk
#print axioms MenuOK.spline_risk
#print axioms MenuOK.sharp
#print axioms root_regret
#print axioms root_transfer
#print axioms grid_root_bound
#print axioms MenuOK.finite
#print axioms regular_good
#print axioms dyadic_ok
#print axioms dyadic_sharp
#print axioms spline_regular_sharp
#print axioms Series.good
#print axioms cosine_ortho
#print axioms cosine_good
#print axioms stochastic_good
#print axioms bernstein_good
#print axioms five_good
#print axioms five_ok
#print axioms five_sharp
#print axioms any_series_sharp
#print axioms OracleCount.GeneralPilot.legendre_ortho
#print axioms OracleCount.GeneralPilot.Legendre.leg_sq_le
#print axioms legendre_sharp
#print axioms six_sharp

/-- `legendre k` is √(2k+1) times the shifted Legendre polynomial of mathlib. -/
example (k : ℕ) (x : ℝ) : legendre k x =
    √(2*k+1) * Polynomial.aeval x (Polynomial.shiftedLegendre k) := by
  rw [legendre, legP, Polynomial.eval_map, Polynomial.aeval_def]; rfl
