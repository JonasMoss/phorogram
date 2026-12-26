import Penalised

/-! H¹ transfer audit. The two routes to the sharp risk limit are conditional. -/
open OracleCount OracleCount.Penalised
open MeasureTheory Filter Topology

#print localSlope
#print profile
#print profileLoss
#print miseConstant
#print empiricalCell
#print empValue
#print empMean
#print finiteProfile
#print BlockApprox
#print ConvergesProb

#check @Local.value_joint_measurable
#check @Local.H_joint_measurable
#check @Local.lossConstant_joint_measurable
#check @Local.H_slope_bound
#check @Local.lossConstant_bounds
#check @slope_weight
#check @profile_int
#check @profileLoss_int
#check @profile_deriv
#check @finiteProfile_limit
#check @empiricalBase_int
#check @empirical_sum
#check @empValue_measurable
#check @empValue_int
#check @empValue_secant
#check @empMean_cells
#check @empMean_secant
#check @localHeight_eq
#check @local_loss
#check @truePath_sup_error
#check @derivative_average_tendsto
#check @truePath_sum_tendsto
#check @Local.Tiles.blockCost_bound
#check @Local.empiricalBlockValue_bound
#check @exists_density_kmt
#check @integral_truePath
#check @empiricalPath_bridge
#check @bridge_rate
#check @uniform_bridge
#check @Local.empiricalBlock_transfer
#check @BlockApprox.tendsto
#check @mise_of_block_approx
#check @estimator_mise_of_block_approx
#check @secant_prob
#check @l1_of_prob
#check @h1_loss_of_tilt_prob

#print axioms Local.value_joint_measurable
#print axioms Local.H_joint_measurable
#print axioms Local.lossConstant_joint_measurable
#print axioms Local.H_slope_bound
#print axioms Local.lossConstant_bounds
#print axioms slope_weight
#print axioms profile_int
#print axioms profileLoss_int
#print axioms profile_deriv
#print axioms finiteProfile_limit
#print axioms empiricalBase_int
#print axioms empirical_sum
#print axioms empValue_measurable
#print axioms empValue_int
#print axioms empValue_secant
#print axioms empMean_cells
#print axioms empMean_secant
#print axioms localHeight_eq
#print axioms local_loss
#print axioms truePath_sup_error
#print axioms derivative_average_tendsto
#print axioms truePath_sum_tendsto
#print axioms Local.Tiles.blockCost_bound
#print axioms Local.empiricalBlockValue_bound
#print axioms exists_density_kmt
#print axioms integral_truePath
#print axioms empiricalPath_bridge
#print axioms bridge_rate
#print axioms uniform_bridge
#print axioms Local.empiricalBlock_transfer
#print axioms BlockApprox.tendsto
#print axioms mise_of_block_approx
#print axioms estimator_mise_of_block_approx
#print axioms secant_prob
#print axioms l1_of_prob
#print axioms h1_loss_of_tilt_prob
