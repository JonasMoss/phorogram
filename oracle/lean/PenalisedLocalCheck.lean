import Penalised

/-! Inspect both the hypotheses and the transitive axiom dependencies. -/
open OracleCount.Penalised.Local

#print cost
#print H
#print J
#check @exists_wiener
#check @mean_limit
#check @mean_limit_signed
#check @H_concave
#check @J_bounds
#check @H_deriv
#check @flat_free_deriv
#check @mean_loss_limit

#print axioms Tiles.integratedLoss_eq
#print axioms Tiles.cost_score
#print axioms Tiles.affine_score
#print axioms total_tilt
#print axioms Tiles.surrogate_le_iff
#print axioms total_surrogate_hasDerivAt
#print axioms exists_min
#print axioms value_measurable
#print axioms value_join
#print axioms Tiles.coercive
#print axioms wiener_brownian
#print axioms stationary_shift
#print axioms sq_integrable
#print axioms value_int
#print axioms mean_subadditive
#print axioms mean_limit
#print axioms mean_limit_signed
#print axioms H_bounds
#print axioms H_concave
#print axioms surrogate_bounds
#print axioms J_bounds
#print axioms H_deriv
#print axioms flat_free_deriv
#print axioms secant_limit
#print axioms mean_loss_limit

open OracleCount.Penalised.Price
#print OracleCount.Penalised.Price.cost
#print Allocation
#check @exists_optimal_iff
#check @optimal_iff
#check @half
#check @below_half

#print axioms exists_optimal_iff
#print axioms optimal_iff
#print axioms half
#print axioms below_half
#print axioms optimal_scale
#print axioms ratio_high
#print axioms ratio_tie
#print axioms ratio_middle
