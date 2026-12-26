import Penalised

/-! Optimized Brownian costs, including centring and the secant limit. -/
open OracleCount OracleCount.Penalised OracleCount.Penalised.Local
open MeasureTheory ProbabilityTheory Filter Topology

#print blockSlope
#print sumCost
#print sumMean
#print CoversPatch
#print patchMean
#print patchLimit
#print blockCostSum
#print MSEBound
#print SumClose
#print fullGrid
#print rawSum
#print rawSecant
#print empiricalBlockSum
#print sumError

#check @meanStep_integral
#check @blockMeans_limit
#check @rawSum_sub
#check @empiricalBlockSum_bound
#check @empiricalBlockSum_sub_bound
#check @weighted_mean_bound
#check @piece_eq
#check @piece_zero
#check @piece_integral
#check @patch_sq_int
#check @sum_mse
#check @sum_concentration
#check @mean_semiconcave
#check @mean_continuous
#check @wiener_windows
#check @wiener_sum_limit
#check @coupled_patch_sum
#check @shrinking_average
#check @ae_deriv_patch
#check @integral_limit_error
#check @grid_cover
#check @Tiles.cost_eqOn
#check @value_eqOn
#check @value_independent
#check @MSEBound.int
#check @MSEBound.tail
#check @MSEBound.shift
#check @patch_sum_limit
#check @optimized_sum_limit
#check @full_sum_limit
#check @sum_moments
#check @weighted_mean_point
#check @patchMean_limit
#check @CoversPatch.disjoint
#check @meanStep_ae
#check @MSEBound.diff_div
#check @rawSecant_limit
#check @slope_sum_bound
#check @value_variance
#check @weighted_mean_point_all

#print axioms meanStep_integral
#print axioms blockMeans_limit
#print axioms rawSum_sub
#print axioms empiricalBlockSum_bound
#print axioms empiricalBlockSum_sub_bound
#print axioms weighted_mean_bound
#print axioms piece_eq
#print axioms piece_zero
#print axioms piece_integral
#print axioms patch_sq_int
#print axioms sum_mse
#print axioms sum_concentration
#print axioms mean_semiconcave
#print axioms mean_continuous
#print axioms wiener_windows
#print axioms wiener_sum_limit
#print axioms coupled_patch_sum
#print axioms shrinking_average
#print axioms ae_deriv_patch
#print axioms integral_limit_error
#print axioms grid_cover
#print axioms Tiles.cost_eqOn
#print axioms value_eqOn
#print axioms value_independent
#print axioms MSEBound.int
#print axioms MSEBound.tail
#print axioms MSEBound.shift
#print axioms patch_sum_limit
#print axioms optimized_sum_limit
#print axioms full_sum_limit
#print axioms sum_moments
#print axioms weighted_mean_point
#print axioms patchMean_limit
#print axioms CoversPatch.disjoint
#print axioms meanStep_ae
#print axioms MSEBound.diff_div
#print axioms rawSecant_limit
#print axioms slope_sum_bound
#print axioms value_variance
#print axioms weighted_mean_point_all
