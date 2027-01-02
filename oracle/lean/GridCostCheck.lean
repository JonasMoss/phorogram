import GridCounts.CostAgreement
import GridCounts.CostSandwich
import GridCounts.CostExample

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§5, the window cost comparison (5.1) and the price bounds (5.4). -/

open OracleCount.GridCone

#check cost_perturbation
#check BestPath.step_cost
#check stepGap
#check stepRate
#check stepBudget
#check StepWindow
#check CostWindow
#check ReflectedCost
#check reflected_window_cost
#check ScaledCost
#check reflected_cost_one
#check reflected_cost_two
#check StepWindow.sandwich
#check StepWindow.sandwich_scaled
#check quadratic_cost_one
#check quadratic_cost_two
#check cost_example_window

-- Finite chains, target changes and optimality
#print axioms cost_abel
#print axioms cost_abel_bound
#print axioms cost_quadratic_bound
#print axioms cost_perturbation
#print axioms BestPath.chord_variation
#print axioms BestPath.residual_variation
#print axioms cost_bin_change
#print axioms cost_path_change
#print axioms target_shift
#print axioms target_change
#print axioms BoundedSlope.target_center
#print axioms pathCost_center
#print axioms BestPath.cost_center
#print axioms histogram_path_price
#print axioms BestPath.cost_center_bound
#print axioms MassClose.symm
#print axioms cost_center_right
#print axioms MassClose.center
#print axioms BoundedSlope.reverse_sub
#print axioms BestPath.mass_change
#print axioms BestPath.target_change
#print axioms BestPath.step_cost
#print axioms stepError_zero_le
#print axioms step_cost_both
#print axioms step_count_bound

-- Scaling and price comparison
#print axioms BoundedSlope.step_target
#print axioms BoundedSlope.step_sub
#print axioms step_path_cost
#print axioms BestPath.step_scale
#print axioms BestPath.step_mesh
#print axioms step_physical
#print axioms step_price_cost
#print axioms step_price_variation
#print axioms step_count_mesh
#print axioms stepError_rate
#print axioms step_control
#print axioms stepRate_nonneg
#print axioms stepRate_le
#print axioms step_absorb
#print axioms step_priced_loss
#print axioms step_price_compare
#print axioms StepControl.count
#print axioms step_budget_one
#print axioms measurable_stepBudget
#print axioms step_budget_ae
#print axioms step_budget_fit
#print axioms step_budget_moment
#print axioms StepControl.window
#print axioms StepWindow.sandwich
#print axioms StepWindow.sandwich_scaled

-- The path and slope on the data
#print axioms stepData_prob
#print axioms stepData_fst
#print axioms stepData_record
#print axioms StrongWindow.data_close
#print axioms stepData_pair
#print axioms stepOmega_nonneg
#print axioms stepOmega_tendsto
#print axioms stepLine_deriv
#print axioms step_line_slopes
#print axioms step_pilot_slopes
#print axioms StrongWindow.cost_event

-- Rates, probability bounds and examples
#print axioms stepRate_one_limit
#print axioms stepRate_two_limit
#print axioms stepOmega_log
#print axioms stepRate_one_grid
#print axioms stepRate_two_grid
#print axioms step_grid_small
#print axioms step_small_price
#print axioms reflected_window_cost
#print axioms CostWindow.tight
#print axioms stepRate_mono
#print axioms ReflectedCost.scaled
#print axioms reflected_cost_one
#print axioms reflected_cost_two
#print axioms quadratic_cost_one
#print axioms quadratic_cost_two
#print axioms cost_example_window
