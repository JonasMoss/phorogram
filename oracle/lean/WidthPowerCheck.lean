import WidthPower

/-! Checks for the loss at critical width with a general fitting power. Run with
`lake env lean oracle/lean/WidthPowerCheck.lean`. -/
open OracleCount OracleCount.Penalised OracleCount.WidthPower Filter
open scoped Topology

/-- The linear density 1/2 + x, likelihood fits (power 0), width n^(-1/3) and price 2. -/
example : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*mise density
    (Extreme.Fast.powerEstimator 0 (fun n => (n:ℝ)^(-(1/3):ℝ)) (fun _ => 2) n))
    atTop (𝓝 (miseConstant density 1 2)) := by
  refine powerEstimator_mise_limit density_h1 le_rfl zero_le_two one_pos zero_le_two ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.rpow_add (by exact_mod_cast hn)]; norm_num

#check @power_mise_limit
#check @powerEstimator_mise_limit
#check @whp_total
#print axioms power_mise_limit
#print axioms powerEstimator_mise_limit
#print axioms whp_total
