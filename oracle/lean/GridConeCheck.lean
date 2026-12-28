import GridCounts.ConeGaussianModel
import GridCounts.ConeWeakTrial
import GridCounts.ConeHistogramTrial

open OracleCount.GridCone

#check badTip
#check ComparableMass
#check empirical_poisson_cone
#check empirical_fixed_cone
#check linear_cone
#check gaussian_cone
#check complete_cone
#check repeat_windows
#check buffer_split
#check Flank
#check exact_replacement

#check Spike
#check ReferenceSpike
#check SlopeOn
#check histogramFee
#check coarseTrial
#check StrictTube
#check StrictTube.sample
#check regular_coarse_probability
#check weak_moving_success
#check weak_coarse_probability
#check WindowClock
#check ShrinkingWindow
#check GuardSites
#check HistogramCoarse
#check poisson_centered_moments
#check poissonStep_facts
#check donsker_tendsto_of_variance
#check donsker_tendsto
#check clock_tendsto
#check windowProb_eq_wiener
#check poisson_donsker
#check poisson_clock_limit
#check poisson_walk_limit
#check integrated_intensity
#check shrinking_intensity
#check densLaw_clock
#check linearLaw_clock
#check unit_count_grid
#check countWalk_law
#check count_bracket
#check exists_local_interpolation
#check bracketed_limit
#check WindowClock.tick_times
#check WindowClock.poisson_limit
#check ShrinkingWindow.clock
#check ShrinkingWindow.linear_clock
#check ShrinkingWindow.poisson_limit
#check coarseTrial.congr
#check poisson_coarse_probability
#check density_coarse_probability
#check uniform_density_coarse
#check poisson_outward
#check poisson_guard_failure
#check density_guard_parameters
#check density_guard_failure
#check growing_density_coarse
#check histogram_coarse_probability
#check linear_coarse_probability
#check Trial.miss
#check Cheap.neighbours
#check Cheap.residual
#check Cheap.left_height
#check Cheap.right_height
#check BestPath.buffer_knots
#check BestPath.comparator
#check BestPath.cheap
#check Cheap.forced
#check BestPath.spike
#check ReferenceSpike.targets
#check BestPath.of_histogram
#check ReferenceSpike.common_knot
#check ReferenceSpike.common_knot_intervals
#check CentralGrid.finish
#check GuardMGF.infinite
#check GuardMGF.gaussian
#check GuardMGF.poisson
#check Trial.Tracks.bound
#check Trial.poisson_independent
#check Trial.gaussian_miss
#check Trial.fixed_miss
#check Trial.sqrt_rate

#check latticeFit
#check commonSiteOn
#check lineSite
#check optimalLine
#check window_bad_sharp
#check sharp_of_mesh
#check valley_failure
#check window_support
#check window_three_mul
#check central_positive
#check centerTube_positive
#check rightGuardAfter_tail
#check guarded_core
#check strictTube_positive
#check coreGood_mass
#check sampled_bad
#check brownian_trial
#check independent_blocks
#check distant_guards
#check ReferenceSpike.shift_knot
#check ReferenceSpike.shift_histogram
#check gaussian_block_failure
#check pack_trials
#check gaussian_translated_rate
#check gaussian_common_knot
#check lattice_prices
#check wiener_common_knot
#check lineSite_of_horizons
#check forcesSite.mem_line
#check gaussian_line_rate
#check twoSided_right
#check wiener_line_rate
#check lattice_best_path
#check optimalLine_of_finite
#check manySites_ae
#check wiener_line_exists
#check no_first_tie
#check uniqueFirst_ae
#check uniqueFirst.knots
#check wiener_line_unique
#check latticeNoise_indep
#check latticeNoise_law
#check latticeWalk_cost

#print axioms empirical_poisson_cone
#print axioms empirical_fixed_cone
#print axioms linear_cone
#print axioms gaussian_cone
#print axioms complete_cone
#print axioms repeat_windows
#print axioms edge_cell
#print axioms buffer_split
#print axioms exact_replacement
#print axioms Cheap.neighbours
#print axioms Cheap.residual
#print axioms Cheap.left_height
#print axioms Cheap.right_height
#print axioms BestPath.buffer_knots
#print axioms BestPath.comparator
#print axioms BestPath.cheap
#print axioms Cheap.forced
#print axioms BestPath.spike
#print axioms ReferenceSpike.targets
#print axioms BestPath.of_histogram
#print axioms ReferenceSpike.common_knot
#print axioms ReferenceSpike.common_knot_intervals
#print axioms CentralGrid.finish
#print axioms StrictTube.sample
#print axioms regular_coarse_probability
#print axioms weak_moving_success
#print axioms weak_coarse_probability
#print axioms poisson_centered_moments
#print axioms poissonStep_facts
#print axioms donsker_tendsto_of_variance
#print axioms donsker_tendsto
#print axioms clock_tendsto
#print axioms windowProb_eq_wiener
#print axioms poisson_donsker
#print axioms poisson_clock_limit
#print axioms poisson_walk_limit
#print axioms integrated_intensity
#print axioms shrinking_intensity
#print axioms densLaw_clock
#print axioms linearLaw_clock
#print axioms unit_count_grid
#print axioms countWalk_law
#print axioms count_bracket
#print axioms exists_local_interpolation
#print axioms bracketed_limit
#print axioms WindowClock.tick_times
#print axioms WindowClock.poisson_limit
#print axioms ShrinkingWindow.clock
#print axioms ShrinkingWindow.linear_clock
#print axioms ShrinkingWindow.poisson_limit
#print axioms coarseTrial.congr
#print axioms poisson_coarse_probability
#print axioms density_coarse_probability
#print axioms uniform_density_coarse
#print axioms poisson_outward
#print axioms poisson_guard_failure
#print axioms density_guard_parameters
#print axioms density_guard_failure
#print axioms growing_density_coarse
#print axioms histogram_coarse_probability
#print axioms linear_coarse_probability
#print axioms GuardMGF.infinite
#print axioms GuardMGF.gaussian
#print axioms GuardMGF.poisson
#print axioms Trial.Tracks.bound
#print axioms Trial.poisson_independent
#print axioms Trial.gaussian_miss
#print axioms Trial.fixed_miss
#print axioms Trial.sqrt_rate

#print axioms window_bad_sharp
#print axioms sharp_of_mesh
#print axioms valley_failure
#print axioms window_support
#print axioms window_three_mul
#print axioms central_positive
#print axioms centerTube_positive
#print axioms rightGuardAfter_tail
#print axioms guarded_core
#print axioms strictTube_positive
#print axioms coreGood_mass
#print axioms sampled_bad
#print axioms brownian_trial
#print axioms independent_blocks
#print axioms distant_guards
#print axioms ReferenceSpike.shift_knot
#print axioms ReferenceSpike.shift_histogram
#print axioms gaussian_block_failure
#print axioms pack_trials
#print axioms gaussian_translated_rate
#print axioms gaussian_common_knot
#print axioms lattice_prices
#print axioms wiener_common_knot
#print axioms lineSite_of_horizons
#print axioms forcesSite.mem_line
#print axioms gaussian_line_rate
#print axioms twoSided_right
#print axioms wiener_line_rate
#print axioms lattice_best_path
#print axioms optimalLine_of_finite
#print axioms manySites_ae
#print axioms wiener_line_exists
#print axioms no_first_tie
#print axioms uniqueFirst_ae
#print axioms uniqueFirst.knots
#print axioms wiener_line_unique
#print axioms latticeNoise_indep
#print axioms latticeNoise_law
#print axioms latticeWalk_cost
