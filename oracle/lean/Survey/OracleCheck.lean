import Survey.Oracle

/-! The hypotheses of `Survey.Oracle` hold for f = ½ + x, and the axioms. For `shares` see
`Survey/AttainmentCheck.lean`, where a rule computed from the sample satisfies them. Run with
`lake env lean oracle/lean/Survey/OracleCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

example := oracle_loss line_density
example := fixed_bins line_density
example := more_observations line_density line_notUniform

/-- Edges on a grid of n cells are fine enough. The grid may start anywhere. -/
example := any_fine_edges line_density (d := fun n : ℕ => 1/(n:ℝ)) (fun n => by positivity) (by
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn']
  norm_num)

/-- Brownian motion exists, so the first part of `constant` is about something. -/
example := constant.1 _ _ _ OracleCount.Penalised.Local.wiener_brownian

#print axioms oracle_loss
#print axioms constant
#print axioms fixed_bins
#print axioms more_observations
#print axioms any_fine_edges
#print axioms shares
