import GridCounts.ConeGaussianModel
import GridCounts.ConeWeakTrial
import GridCounts.ConeHistogramTrial
import GridCounts.ConeSampleExample
import GridCounts.WindowComparison
import GridCounts.WindowCountTail
import GridCounts.VisitCover
import GridCounts.VisitExample
import GridCounts.FlatCover
import GridCounts.FlatExample
import GridCounts.LongSteepCover
import GridCounts.MixPilotExample
import GridCounts.OscExample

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
#check SampleBlock
#check SampleBlock.trial
#check SampleBlock.Eligible
#check PhysicalSlope
#check SampleKnot
#check SampleRegime
#check samplePrice
#check NaturalSite
#check NaturalKnot
#check SampleRate
#check selectedSite
#check Trial.independent_counts
#check Trial.common_record
#check sampleSites_finite
#check latticeGrid_mono
#check sampleSites_cover
#check sampleSites_spikeGrid
#check sampleSites_guards
#check sampleSites_dense
#check physical_grid_mono
#check SpikeGrid.empirical_central
#check SpikeGrid.empirical_mass
#check sample_cutoff
#check SampleBlock.inside
#check SampleBlock.independent
#check SampleBlock.guard_bound
#check SampleBlock.coarse_bound
#check fixed_blocks_miss
#check pack_sample_blocks
#check observedMass_sub
#check observedMass_centred
#check PhysicalSlope.normalize
#check sample_scale
#check mem_lattice_normalize
#check histogramFee_normalize
#check BestPath.normalize_histogram
#check normalize_fit_intervals
#check ReferenceSpike.physical_knot
#check SampleBlock.forces
#check fixed_sample_rate
#check sample_units
#check sample_thresholds
#check sample_prices
#check SampleRegime.natural_knot
#check physical_slope_bound
#check sample_common_rate
#check NaturalSite.congr
#check selectedSite_congr
#check NaturalKnot.selected
#check naturalKnot_meas
#check selectedSite_meas
#check linear_sample_rate
#check linear_physical_slope
#check cubeTime_cube
#check integer_sample_regime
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
#print axioms Trial.independent_counts
#print axioms Trial.common_record
#print axioms sampleSites_finite
#print axioms latticeGrid_mono
#print axioms sampleSites_cover
#print axioms sampleSites_spikeGrid
#print axioms sampleSites_guards
#print axioms sampleSites_dense
#print axioms physical_grid_mono
#print axioms SpikeGrid.empirical_central
#print axioms SpikeGrid.empirical_mass
#print axioms sample_cutoff
#print axioms SampleBlock.inside
#print axioms SampleBlock.independent
#print axioms SampleBlock.guard_bound
#print axioms SampleBlock.coarse_bound
#print axioms fixed_blocks_miss
#print axioms pack_sample_blocks
#print axioms observedMass_sub
#print axioms observedMass_centred
#print axioms PhysicalSlope.normalize
#print axioms sample_scale
#print axioms mem_lattice_normalize
#print axioms histogramFee_normalize
#print axioms BestPath.normalize_histogram
#print axioms normalize_fit_intervals
#print axioms ReferenceSpike.physical_knot
#print axioms SampleBlock.forces
#print axioms fixed_sample_rate
#print axioms sample_units
#print axioms sample_thresholds
#print axioms sample_prices
#print axioms SampleRegime.natural_knot
#print axioms physical_slope_bound
#print axioms sample_common_rate
#print axioms NaturalSite.congr
#print axioms selectedSite_congr
#print axioms NaturalKnot.selected
#print axioms naturalKnot_meas
#print axioms selectedSite_meas
#print axioms linear_sample_rate
#print axioms linear_physical_slope
#print axioms cubeTime_cube
#print axioms integer_sample_regime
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

-- oracle/notes/ratio-one-general.md, §3, Corollary 3 and Lemma 2(i).
#check optimalCounts
#check windowCharge
#check windowConstant
#check windowDepth
#check flankMiss
#check cellMiss
#check windowCell
#check windowFee
#check WindowFit
#check WindowEnvelope
#check WindowBounds
#check cellCounts
#check cellMax
#check sampleBoundary
#check windowRMS
#check windowError
#check SampleWindow
#check SampleWindow.cells
#check SampleWindow.counts
#check WindowComparison
#check LevelChain
#check chainLevel
#check chainState
#check chainProduct
#check DyadicRows
#check chainMass
#check transitionBound
#check transitionRadius
#check GridTransitions
#check slopePass
#check ChainBins
#check ChainBins.region
#check ChainBins.rate
#check ChainBins.slope
#check ChainBins.allowed
#check ChainBins.hitEvent
#check poissonChainStep
#check chainEvent
#check ChainBins.starts
#check ChainBins.realized
#check chordSlope
#check binMean
#check BoundedSlope
#check naturalChord
#check ChainBins.Records
#check ChainBins.runEvent
#check GridBinLabel
#check SampleChainGrid
#check SampleChainGrid.bins
#check SampleChainGrid.RunCutoff
#check BestPath.window_sandwich
#check SampleRate.window
#check SampleRate.windows
#check BestPath.adjacent_natural
#check ChainBins.iid_chains
#check sample_run_tail

#print axioms BestPath.splice_path
#print axioms measurable_grid_event
#print axioms BestPath.replace_between
#print axioms BestPath.knots_subset
#print axioms optimalCounts_bdd
#print axioms optimalCounts_attained
#print axioms BestPath.splice_count
#print axioms BestPath.window_sandwich
#print axioms windowConstant_nonneg
#print axioms cell_moment
#print axioms distance_sum
#print axioms window_moment
#print axioms ncard_le_windowCharge
#print axioms BestPath.window_charge
#print axioms windowDepth_sub_card
#print axioms windowDepth_card
#print axioms flanks_moment
#print axioms flankMiss_meas
#print axioms SampleRate.window_moment
#print axioms NaturalSite.enlarge
#print axioms windowCell_cover
#print axioms cellMiss_bracket
#print axioms WindowFit.mem
#print axioms WindowEnvelope.bounds
#print axioms cellMax_nonneg
#print axioms cellMax_envelope
#print axioms cellMax_meas
#print axioms cellMax_memLp
#print axioms sampleBoundary_nonneg
#print axioms cell_rms_le
#print axioms SampleRate.window
#print axioms window_disjoint_Ioc
#print axioms window_card
#print axioms BestPath.closed_windows
#print axioms BestPath.windows_cover
#print axioms BestPath.window_sum
#print axioms windowError_moment
#print axioms windowError_scaled
#print axioms SampleRate.windows
#print axioms chainProduct_sum
#print axioms chainProduct_nonneg
#print axioms DyadicRows.weighted_chains
#print axioms DyadicRows.chain_bound
#print axioms DyadicRows.chain_exp
#print axioms weighted_transition_sum
#print axioms weighted_transition_row
#print axioms weighted_level_row
#print axioms weighted_level_cutoff
#print axioms weighted_level_eventually
#print axioms mem_transition_interval
#print axioms weighted_natural_eventually
#print axioms chain_exp_eventually
#print axioms poisson_transition_bound
#print axioms weighted_poisson_eventually
#print axioms weighted_sample_eventually
#print axioms ChainBins.group_hits
#print axioms poissonChainStep_nonneg
#print axioms measurableSet_chainEvent
#print axioms chainState_disjoint
#print axioms poisson_chain_product
#print axioms poisson_chain_mass
#print axioms ChainBins.transitions
#print axioms ChainBins.poisson_chains
#print axioms ChainBins.first_labels
#print axioms poisson_chain_start
#print axioms countField_iid_transfer
#print axioms chainEvent_countField
#print axioms chainEvent_iid_transfer
#print axioms ChainBins.realized_countField
#print axioms ChainBins.realized_poisson
#print axioms ChainBins.iid_chains
#print axioms histogramFee_merge
#print axioms BestPath.no_merge
#print axioms BoundedSlope.mean_contrast
#print axioms adjacent_height_bound
#print axioms BestPath.adjacent_chord
#print axioms naturalChord_eq
#print axioms BestPath.adjacent_natural
#print axioms ChainBins.allowed_of_fit
#print axioms ChainBins.runEvent_meas
#print axioms ChainBins.runEvent_of_fit
#print axioms SampleChainGrid.rate_lower
#print axioms SampleChainGrid.starts_le
#print axioms SampleChainGrid.region_subset
#print axioms SampleChainGrid.natural_length
#print axioms SampleChainGrid.exists_label
#print axioms SampleChainGrid.records
#print axioms SampleChainGrid.detect
#print axioms sample_run_tail

#check knotVisits
#check sample_count_tail
#print axioms BestPath.run_levels
#print axioms BestPath.run_of_count
#print axioms sample_count_tail

#check descendants
#check VisitTube
#check VisitContact
#check BlockVisits
#check VisitSpan
#check visitFactor
#check visitClock
#check visitNoise
#check visitTransport
#check VisitData
#check VisitFit
#check clockKnots
#check visitCounts
#check visitMax
#check visit_block
#check visit_physical
#check sample_count_second
#check sample_window_rms
#check sample_windows

#print axioms descendants_card
#print axioms mem_descendants
#print axioms descendant_lt
#print axioms cellOf_eq
#print axioms ancestor_mem
#print axioms visit_stop
#print axioms visit_weight_sum
#print axioms visit_fourth
#print axioms visit_quiet
#print axioms visit_tubes
#print axioms region_integral_transfer
#print axioms region_log_envelope
#print axioms rare_leaves_local_moments
#print axioms rare_leaves_local
#print axioms nodes_cellOf_local
#print axioms rare_cells_local
#print axioms local_visits_of_quiet
#print axioms visit_block
#print axioms visit_roots_card
#print axioms visit_two_roots_mem
#print axioms visit_two_roots
#print axioms visit_subblocks
#print axioms visit_choose_depth
#print axioms visitFactor_ge
#print axioms visit_absorb
#print axioms visit_polyline
#print axioms visit_curve
#print axioms visit_density_curve
#print axioms visitClock_sub
#print axioms visitClock_lower
#print axioms visitClock_upper
#print axioms visitClock_strict
#print axioms visitNoise_centred
#print axioms visitNoise_count
#print axioms visitClock_lawTime
#print axioms visitClock_law
#print axioms visitTransport_law
#print axioms visitTransport_counts
#print axioms visit_energy_merge
#print axioms BestPath.visit_energy_path
#print axioms BestPath.visit_energy_price
#print axioms BestPath.visit_subsidy
#print axioms BestPath.visit_energy
#print axioms BestPath.visit_curve
#print axioms visitContact_of_count
#print axioms BestPath.visit_contact
#print axioms visitTransport_ae
#print axioms visit_oscillation
#print axioms visit_oscillation_tree
#print axioms visit_oscillation_pair
#print axioms visit_osc_product
#print axioms VisitData.max_ge
#print axioms VisitData.size_nonneg
#print axioms VisitData.fit_block
#print axioms clockKnots_mem
#print axioms clockKnots_in_clock
#print axioms clockKnots_support
#print axioms clockKnots_span
#print axioms knotVisits_le_clock
#print axioms knotVisits_le_two_roots
#print axioms visit_root
#print axioms visit_root_pair
#print axioms knotVisits_le_pair
#print axioms visit_scales
#print axioms SampleRegime.visit_thresholds
#print axioms visit_physical
#print axioms visit_scale_sum
#print axioms visit_last_scale
#print axioms visit_rate
#print axioms visit_budget
#print axioms visitMax_nonneg
#print axioms VisitFit.le_visitMax
#print axioms visitMax_le
#print axioms visitMax_meas
#print axioms visit_count_remainder
#print axioms visit_count_moment
#print axioms sample_max_moment
#print axioms sample_count_second
#print axioms cellMax_le_visitMax_or_one
#print axioms windowRMS_le_visitMax
#print axioms visit_slope_bound
#print axioms SampleRegime.visit_mass
#print axioms sample_window_rms
#print axioms sample_windows

#check sample_count_interval
#check sample_gap_count
#check sample_windows_cover
#check visitGrid
#check linear_count_interval

#print axioms windowCell_grid
#print axioms BoundedSlope.restrict
#print axioms visit_tiling
#print axioms sample_count_interval
#print axioms visit_density_slope
#print axioms sample_gap_count
#print axioms sample_windows_cover
#print axioms integer_sample_small
#print axioms linear_count_interval

#check ChainBins.flatScale
#check flatLength
#check flat_count_block
#check sample_flat_count
#check sample_flat_fixed
#check sample_flat_gaps
#check sample_windows_flat
#check uniform_flat_count

#print axioms countField_iid_uniform
#print axioms ChainBins.poisson_chains_uniform
#print axioms ChainBins.iid_chains_uniform
#print axioms ChainBins.runEvent_flat
#print axioms visit_physical_uniform
#print axioms visit_budget_uniform
#print axioms flat_budget
#print axioms flat_growth
#print axioms flat_units
#print axioms flat_width
#print axioms flat_run_bound
#print axioms flat_count_block
#print axioms sample_flat_count
#print axioms SampleRegime.flat_length
#print axioms sample_flat_fixed
#print axioms uniform_flat_count
#print axioms visit_mean
#print axioms visit_gap_union
#print axioms sample_flat_gaps
#print axioms sample_windows_flat

#check SteepOn
#check LongAccuracy
#check LongTests
#check SteepCore
#check LongPilot
#check NoLongBins
#check SteepOn.mean_gap
#check SteepOn.three_cuts
#check long_bin_bound
#check sample_long_noise
#check sample_long_bins

#print axioms binMean_sub
#print axioms SteepOn.mean_gap
#print axioms long_mean_error
#print axioms SteepOn.three_cuts
#print axioms long_split_bound
#print axioms BestPath.long_split
#print axioms long_grid_right
#print axioms long_grid_middle
#print axioms long_grid_cuts
#print axioms long_grid_overlap
#print axioms BestPath.long_tests
#print axioms LongTests.inside
#print axioms LongTests.crossing
#print axioms LongPilot.oracle
#print axioms long_bin_bound
#print axioms SampleRegime.long_width
#print axioms long_noise_grid
#print axioms long_grid_union
#print axioms long_noise_union
#print axioms long_grid_probability
#print axioms long_noise_parameters
#print axioms sample_long_noise
#print axioms LongPilot.relax
#print axioms sample_long_bins

#check pathBins
#check SampleWindow.Guarded
#check GuardedCover
#check GuardedCover.cost
#check GuardedCover.bracket
#check sample_grid_occupied
#check BestPath.pathBins_partition
#check BestPath.long_occupied
#check NoLongBins.window_fit
#check sample_guarded_windows
#check linear_long_bins

#print axioms SampleRegime.long_many
#print axioms sample_grid_occupied
#print axioms long_miss_meas
#print axioms long_miss_ae
#print axioms long_sampleMass
#print axioms BestPath.long_occupied
#print axioms BestPath.pathBins_partition
#print axioms LongPilot.slope
#print axioms LongPilot.physical
#print axioms NoLongBins.window_fit
#print axioms BoundedSlope.weaken
#print axioms LongPilot.global_slope
#print axioms GuardedCover.density_flat
#print axioms GuardedCover.pilot_flat
#print axioms guarded_comparison
#print axioms sample_guarded_windows
#print axioms linear_long_bins

#check SteepTiling
#check sample_steep_tiles
#check sample_steep_cover
#check linear_guarded_cover

#print axioms long_grid_tiles
#print axioms long_guard_scales
#print axioms guarded_sites
#print axioms sample_steep_tiles
#print axioms sample_steep_cover
#print axioms linear_guarded_cover

#check CoverBlock
#check CoverBlock.append
#check CoverBlock.ends
#check CoverBlock.finish
#check GuardedCover.Tiled
#check mixed_subdivision
#check sample_mixed_cover
#check GuardedCover.Comparison
#check sample_mixed_windows

#print axioms mixed_subdivision
#print axioms SampleRegime.time_top
#print axioms SampleRegime.margin
#print axioms CoverBlock.append_order
#print axioms CoverBlock.append
#print axioms CoverBlock.ends_short
#print axioms CoverBlock.ends_cover
#print axioms CoverBlock.of_flat
#print axioms CoverBlock.of_steep
#print axioms CoverBlock.chain
#print axioms CoverBlock.finish
#print axioms CoverBlock.charge
#print axioms CoverBlock.tiled
#print axioms mixed_cover
#print axioms sample_mixed_cover
#print axioms GuardedCover.cost_le
#print axioms sample_guarded_rate
#print axioms sample_mixed_windows

#check gridFit_iff_path
#check PilotSlopes
#check GuardedCover.PilotComparison
#check sample_pilot_windows

#print axioms partition_lattice_path
#print axioms lattice_path_partition
#print axioms path_histLoss
#print axioms gridFit_iff_path
#print axioms GuardedCover.Comparison.grid
#print axioms PilotSlopes.long
#print axioms GuardedCover.Comparison.pilot
#print axioms sample_pilot_windows

#check quadraticDensity
#check quadratic_cover
#check quadratic_windows
#check tiltedQuadratic
#check tilted_slopes
#check tilted_windows

#print axioms integer_grid_fit
#print axioms quadratic_smooth
#print axioms quadratic_positive
#print axioms quadratic_dens
#print axioms quadratic_probability
#print axioms quadratic_deriv
#print axioms quadratic_flat
#print axioms quadratic_steep
#print axioms quadratic_cover
#print axioms quadratic_windows
#print axioms tilted_slopes
#print axioms tilted_windows

#check reflected_pilot_slopes
#check reflected_pilot_windows
#check quadratic_reflected_slopes
#check quadratic_reflected_not_global
#check quadratic_reflected_windows

#print axioms reflected_pilot_slopes
#print axioms reflected_pilot_windows
#print axioms quadratic_reflected_slopes
#print axioms quadratic_reflected_not_global
#print axioms quadratic_reflected_windows

#check quadratic_slope_lipschitz
#check quadratic_reflected_scaled

#print axioms quadratic_slope_lipschitz
#print axioms quadratic_reflected_scaled

#check floorPowerGrid
#check floorPowerGrid_le
#check floorPowerGrid_le_visit
#check power_sample_regime
#check power_sample_small
#check quadratic_oscillation
#check quadratic_rates_one
#check quadratic_rates_two
#check quadratic_power_windows

#print axioms floorPowerGrid_le
#print axioms floorPowerGrid_le_visit
#print axioms power_sample_regime
#print axioms power_sample_small
#print axioms quadratic_oscillation
#print axioms quadratic_power_windows
#print axioms quadratic_rates_one
#print axioms quadratic_rates_two
