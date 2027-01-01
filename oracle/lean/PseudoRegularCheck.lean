import PseudoRegular
import H1Counts.Public

open OracleCount OracleCount.PseudoRegular

#print axioms runs_pos
#print axioms runs_eq_one_iff
#print axioms runs_join
#print axioms runs_cut_le_of_subset
#print axioms blockRuns_le
#print axioms runs_split_le
#print axioms runs_warp_le
#print axioms weak_duality
#print axioms rational_approx
#print axioms runLoss_eq_rational
#print axioms priced_lt
#print axioms measurable_runPricedLoss
#print axioms measurable_runLoss
#print axioms measurable_pilot_runs
#print axioms exists_fit

-- The price counts empty bins too. No sample data enter these tests.
example : runs {(0,1/2),(1/2,1)} = 1 := by
  norm_num [runs, runStarts, Finset.filter_insert, Finset.filter_singleton, prev]

example : runs {(0,1/4),(1/4,1/2),(1/2,1)} = 2 := by
  norm_num [runs, runStarts, Finset.filter_insert, Finset.filter_singleton, prev]

example : runs {(0,1/4),(1/4,3/4),(3/4,1)} = 3 := by
  norm_num [runs, runStarts, Finset.filter_insert, Finset.filter_singleton, prev]

#print axioms regional_gap
#print axioms charge_eq_iff
#print axioms regional_glb
#print axioms subdivide_free
#print axioms runs_subdivide_le
#print axioms maximal_regions
#print axioms run_budget_iff
#print axioms fixedC_glb
#print axioms cell_lower
#print axioms limitingC_le
#print axioms regionSum_limit
#print axioms fixed_constants
#print axioms fixedC_flat
#print axioms two_improve
#print axioms fixedC_dichotomy

#print axioms normalized_limit
#print axioms biasError_limit
#print axioms biasError_uniform
#print axioms bias_expansion
#print axioms bias_refine
#print axioms fixedC_le_rateCost
#print axioms surrogate_lower
#print axioms rounded_surrogate
#print axioms recover_all
#print axioms expected_eq
#print axioms correction_bound
#print axioms deterministic_uniform
#print axioms deterministic_limit
#print axioms deterministic_diverging
#print axioms oracle_upper
#print axioms noise_pool
#print axioms fixed_region_noise
#print axioms fixed_region_risk
#print axioms equal_region_risk
#print axioms equal_region_limit
#print axioms pooled_mass
#print axioms clipped_lower
#print axioms test_lower
#print axioms test_upper
#print axioms subcritical_of_sampling
#print axioms oracle_of_sampling
#print axioms sampling_ae
#print axioms subcritical_of_tails
#print axioms encode_step
#print axioms encode_order
#print axioms encode_knot
#print axioms net_count
#print axioms net_cover
#print axioms netSize_bound
#print axioms net_entropy
#print axioms packed_union
#print axioms condition_outer
#print axioms failure_union
#print axioms scale_summable
#print axioms summableTests_of_codeTails
#print axioms poisson_square_tail
#print axioms squareCount_mean
#print axioms squareCount_tail
#print axioms sampleGap_centered
#print axioms poisson_centered_four
#print axioms clipped_exp
#print axioms LightSquare.mgf
#print axioms square_sum_tail
#print axioms square_sum_exp
#print axioms squareCount_light
#print axioms disjoint_square_exp
#print axioms fixed_family_exp
#print axioms fixed_family_iid
#print axioms count_split
#print axioms mass_split
#print axioms residual_split
#print axioms prefix_grid
#print axioms grid_mono
#print axioms grid_zero
#print axioms grid_end
#print axioms prefix_detect
#print axioms prefix_real
#print axioms meshEnd_mem
#print axioms residual_le_swing
#print axioms swing_meas
#print axioms swing_indep
#print axioms swing_tail
#print axioms nonneg_sum_exp
#print axioms window_sum_exp
#print axioms centered_change
#print axioms bin_change
#print axioms rounded_nonneg
#print axioms rounded_disjoint
#print axioms failure_slots
#print axioms placement_geometry
#print axioms calibrate
#print axioms centeredBin_draw
#print axioms transfer_sum
#print axioms densityBound_exists
#print axioms DensityBound.short
#print axioms endpoint_prob
#print axioms control_placement
#print axioms codeTails
#print axioms summableTests
#print axioms subcritical_oracle
#print axioms subcritical_iid
#print axioms subcritical_limit
#print axioms fixed_cap_oracle
#print axioms growing_cap_oracle
#print axioms runs_merge_le
#print axioms mergeGain_eq
#print axioms merge_loss_identity
#print axioms realize_savings
#print axioms runLoss_pair_bound
#print axioms expected_pair_bound
#print axioms tracking_l1_of_ae
#print axioms BinPair.proper
#print axioms pair_signal
#print axioms pair_signal_sum
#print axioms thin_pairs
#print axioms good_regions
#print axioms candidate_pairs
#print axioms pair_probability
#print axioms critical_saving
#print axioms critical_improvement
#print axioms critical_limsup
#print axioms mean_tracking_iff
#print axioms l1_tracking_iff
#print axioms ae_tracking_iff
#print axioms oracle_gap_iff

#print axioms mem_strides
#print axioms strides_nonempty
#print axioms runEdge_le
#print axioms runEdge_eq
#print axioms runRisk_def
#print axioms runRisk_nil
#print axioms optU_measurable
#print axioms optU_integrable
#print axioms runRisk_nonneg
#print axioms priceU_bdd
#print axioms priceU_mul_le
#print axioms gridCost_append
#print axioms gridRuns_repeat
#print axioms gridRuns_append_le
#print axioms gridCost_repeat
#print axioms opt_run_extension
#print axioms opt_run_le
#print axioms opt_run_eq
#print axioms runRisk_add
#print axioms runRisk_mul
#print axioms runRisk_refine
#print axioms runRisk_one
#print axioms runRisk_le
#print axioms runRisk_widen
#print axioms runRisk_scale
#print axioms runRisk_regular
#print axioms priceU_le_regularK
#print axioms runEdge_single
#print axioms runRisk_le_priceRisk
#print axioms opt_edge_free
#print axioms runRisk_free
#print axioms priceU_zero
#print axioms priceU_le_priceP
#print axioms runRisk_le_add
#print axioms runRisk_mono
#print axioms runRisk_concave
#print axioms priceU_exists
#print axioms priceU_mono
#print axioms priceU_concave
#print axioms priceU_near_zero
#print axioms priceU_cont
#print axioms priceU_measurable
#print axioms sharpC_le_priceU
#print axioms priceU_nonneg
#print axioms runRisk_near
#print axioms runRisk_ge
#print axioms runRisk_boundary
#print axioms runRisk_upper
#print axioms runRisk_tendsto
#print axioms grid_embed
#print axioms grid_recover
#print axioms pathGrid_eq
#print axioms pathGrid_law
#print axioms gridLaw_brownian
#print axioms pathObjective_nonneg
#print axioms pathValue_nonneg
#print axioms pathValue_le
#print axioms pathValue_le_grid
#print axioms pathGrid_nonneg
#print axioms pathGrid_le_one
#print axioms path_rational_approx
#print axioms pathGrid_tendsto
#print axioms pathGrid_one
#print axioms pathValue_integrable
#print axioms runRisk_factorial_tendsto
#print axioms pathMean_le_runRisk
#print axioms pathMean_ge
#print axioms pathMean_tendsto
#print axioms priceU_eq_path
#print axioms brownian_run_limit
#print axioms pathMean_scale
#print axioms pathMean_add

#print axioms policy_few_runs
#print axioms critical_sure_upper

#print axioms blockU_limit_at
#print axioms blockU_limit
#print axioms unit_const
#print axioms averageU_limit

#print axioms local_good

#print axioms block_telescope
#print axioms runNode_last
#print axioms runNode_mono
#print axioms run_block_opt
#print axioms runNode_error
#print axioms move_bin_charge
#print axioms blockU_move
#print axioms blockU_subdivisions

#print axioms blockSumU_tendsto

#print axioms CriticalRatio.pos

#print axioms runEdge_lift
#print axioms edge_nonneg
#print axioms blockU_nonneg
#print axioms measurable_blockU
#print axioms blockU_le
#print axioms integrable_blockU
#print axioms integral_blockU_le

#print axioms batchU_draw
#print axioms batchU_measurable
#print axioms batchU_near
#print axioms blocks_le_twice
#print axioms grid_sure

#print axioms grid_concentrate
#print axioms blockU_near
#print axioms runPriced_sure_upper
#print axioms runPricedLoss_meas
#print axioms runPricedLoss_int
#print axioms runPricedLoss_bdd
#print axioms runPriced_l1

#print axioms priceU_tendsto
#print axioms capG_saving

#print axioms runD_nonneg
#print axioms runD_le
#print axioms runD_aemeas
#print axioms run_major
#print axioms runD_integrable
#print axioms run_unit_integral
#print axioms runRisk_measurable
#print axioms riskU_aemeas
#print axioms riskU_le
#print axioms mesh_geU
#print axioms mesh_limitU
#print axioms runG_ext

#print axioms runG_deriv
#print axioms runG_slope

#print axioms runG_unit
#print axioms runD_mono
#print axioms runD_concave
#print axioms runD_cont
#print axioms runG_nonneg
#print axioms runG_mono
#print axioms runG_concave
#print axioms runG_cont
#print axioms runG_free
#print axioms run_integrable
#print axioms runG_le
#print axioms runG_max
#print axioms capG_bdd
#print axioms capG_ge
#print axioms capG_eq
#print axioms capG_ge_zero
#print axioms capG_anti
#print axioms capG_convex
#print axioms capG_cont
#print axioms runG_gain
#print axioms capG_gain_ge
#print axioms capG_gain_le
#print axioms runTop_le
#print axioms runG_le_top
#print axioms capG_le_top
#print axioms runG_tendsto_atTop
#print axioms capG_tendsto_zero
#print axioms capG_tendsto_atTop

#print axioms runTop_eq
#print axioms capG_tendsto_limitingC
#print axioms runG_tendsto_limitingC

#print axioms right_endU
#print axioms left_endU
#print axioms no_knotsU

#print axioms short_loss
#print axioms chainLoss_sqErr
#print axioms greedy_chain

#print axioms run_interior
#print axioms select_pool
#print axioms retain_count

#print axioms compare_meanU
#print axioms runPriced_lower_factor
#print axioms runPriced_lower

#print axioms runPriced_upper
#print axioms runPriced_upper_sample
#print axioms runPriced_mean

#print axioms osc_small

#print axioms run_errors

#print axioms grid_policy

#print axioms poolIndex_zero
#print axioms poolIndex_last
#print axioms poolKnot_ends
#print axioms poolIndex_strict
#print axioms poolKnot_error
#print axioms poolKnot_width
#print axioms pool_loss
#print axioms poolKnot_self
#print axioms pool_charges
#print axioms blockU_pool

#print axioms critical_floor
#print axioms critical_floor_pos
#print axioms capG_strict

#print axioms runOpt_lip

#print axioms run_step

#print axioms compare_sumU

#print axioms bin_cap_limit
#print axioms runLoss_le_bins
#print axioms Supercritical.pos
#print axioms supercritical_sure
#print axioms run_sure_deviation
#print axioms run_sure_l1
#print axioms supercritical_l1
#print axioms run_mean_of_l1
#print axioms supercritical_mean
#print axioms supercritical_ae

#print axioms gridSum_sure

#print axioms runPriced_bdd
#print axioms runPricedLoss_le
#print axioms runPricedLoss_nonneg
#print axioms runPricedLoss_near
#print axioms runPricedLoss_ext
#print axioms runPriced_measurable
#print axioms stretch_patch
#print axioms opt_patchU
#print axioms blocks_patchU
#print axioms runPriced_le_blocks
#print axioms integrable_runPriced

#print axioms compareU

#print axioms runPricedLoss_zero
#print axioms runLower_zero
#print axioms runLower_flat

#print axioms runLower
#print axioms priced_sample_mean
#print axioms priced_sample_l1
#print axioms critical_excess
#print axioms critical_mean_upper
#print axioms critical_dual_lower
#print axioms critical_l1_of_price
#print axioms critical_l1
#print axioms critical_mean

#print axioms exists_fits
#print axioms run_best_eq
#print axioms Near.excess
#print axioms runLoss_meas
#print axioms Fits.uniform
#print axioms UniformFit.selected
#print axioms selected_oracle_int
#print axioms Fits.selected_rule
#print axioms UniformFit.selected_risk
#print axioms Tracks.converges
#print axioms UniformFit.transfer
#print axioms UniformFit.subcritical
#print axioms UniformFit.fixed
#print axioms UniformFit.growing
#print axioms UniformFit.critical
#print axioms UniformFit.supercritical
#print axioms data_driven_runs
#print axioms attain_curve

#print axioms extraD
#print axioms extraD_nonneg
#print axioms extra_lintegral
#print axioms extra_le
#print axioms extra_ge
#print axioms cap_gain_le
#print axioms cap_gain_ge
#print axioms cap_order_of
#print axioms cap_slow_of
#print axioms priceU_order_upper
#print axioms cap_order_upper
#print axioms SixComparison
#print axioms priceU_order_of_six

#print axioms startDens
#print axioms startSlope
#print axioms runD_hasDeriv
#print axioms start_deriv
#print axioms startDens_part
#print axioms runG_hasDeriv
#print axioms startDens_total
#print axioms startDens_unique

#print axioms weightQ_pos
#print axioms capG_above_free
#print axioms positive_max_of_six

#print axioms starts_total_l1
#print axioms gap_small
#print axioms starts_mass

#print axioms startsIn
#print axioms localG
#print axioms LocalLower
#print axioms starts_place_l1
#print axioms starts_place_prob

#print axioms PacketBounds
#print axioms packet_stretch
#print axioms packet_opt
#print axioms PacketEstimate
#print axioms six_of_packets

#print axioms merge_grid
#print axioms RareGroup
#print axioms packet_of_count
#print axioms RareCount
#print axioms six_of_rare_count

#print axioms rare_ball
#print axioms rare_max
#print axioms CloseSix
#print axioms box_cover
#print axioms rare_residual
#print axioms rare_round
#print axioms rare_size
#print axioms rare_scales
#print axioms Charge
#print axioms Charge.sum
#print axioms Charge.step
#print axioms Charge.atPoint
#print axioms Charge.weaken
#print axioms charge_scale
#print axioms rare_count
#print axioms six_comparison
#print axioms priceU_order
#print axioms cap_order
#print axioms cap_slow
#print axioms positive_max
#print axioms capG_strictAnti
#print axioms starts_exhaust

#print axioms compare_sum_local
#print axioms mixed_errors

#print axioms localPrice
#print axioms localPrice_mem
#print axioms local_average

#print axioms mixed_sure

#print axioms start_integral
#print axioms local_patch
#print axioms local_parameters

#print axioms local_lower

#print axioms starts_uniform
#print axioms Placed
#print axioms placement_of_prob
#print axioms placement_of_mean
#print axioms attain_placement

#print axioms LogGap
#print axioms binRate
#print axioms binRate_pos
#print axioms LargePrice
#print axioms LogGap.dilate
#print axioms LogGap.secants
#print axioms Supports
#print axioms supports_of_deriv
#print axioms Supports.compare
#print axioms LogGap.slopes

#print axioms runWeight
#print axioms smallWeight
#print axioms smallB
#print axioms runWeight_int
#print axioms smallWeight_int
#print axioms smallB_pos
#print axioms log_point
#print axioms weight_log_gap
#print axioms OracleCount.PseudoRegular.log_envelope
#print axioms runG_log_gap

#print axioms priceU_strict
#print axioms runG_strict

#print axioms startDens_ae
#print axioms startDens_int
#print axioms start_support
#print axioms start_envelope
#print axioms start_scaled_l1

#print axioms Maximizes
#print axioms exists_maximizes
#print axioms Maximizes.diverges
#print axioms saving_per_run
#print axioms Maximizes.balance
#print axioms Maximizes.logs
#print axioms Maximizes.price_term
#print axioms Maximizes.price_limit
#print axioms Maximizes.gap_ratio
#print axioms small_saving
#print axioms Maximizes.placement

#print axioms boundary_area
#print axioms cellPrefix
#print axioms countOverlap
#print axioms countOverlap_eq
#print axioms countOverlap_limit

#print axioms CountSearch
#print axioms MovingRuns
#print axioms MovingRuns.upper
#print axioms searchLength
#print axioms searchLength_top
#print axioms searchLength_gain
#print axioms CountSearch.lower
#print axioms largePrice_of_search

#print axioms WindowExcess
#print axioms WindowExcess.moving

#print axioms countGain
#print axioms count_cost
#print axioms count_penalty
#print axioms menu_penalty
#print axioms MenuMaximum
#print axioms MenuMaximum.search
#print axioms largePrice_of_windows

#print axioms small_starts

#print axioms normal_miss_bound
#print axioms menuSize
#print axioms menuSize_pos
#print axioms normal_menu

#print axioms count_separation
#print axioms MenuComparison
#print axioms menuSize_sq
#print axioms menu_grid
#print axioms MenuComparison.maximum
#print axioms largePrice_of_comparison

#print axioms menu_cross_error
#print axioms menu_gain_bound
#print axioms MenuDerivative
#print axioms menu_interpolate
#print axioms menu_smoothing
#print axioms MenuIBP
#print axioms MenuIBP.comparison

#print axioms menuSoft
#print axioms menuWeight
#print axioms menuWeight_pos
#print axioms menuWeight_le_one
#print axioms menuWeight_sum
#print axioms le_menuSoft
#print axioms menuSoft_le
#print axioms hasDerivAt_menuSoft
#print axioms hasDerivAt_menuWeight

#print axioms menu_stein

#print axioms grid_inter_card
#print axioms countOverlap_grid

#print axioms menu_separation
#print axioms menu_separation_integral

#print axioms menuSoft_integrable
#print axioms menuAngle
#print axioms menuMean
#print axioms menuAverage
#print axioms menuMean_deriv

#print axioms countGain_integrable
#print axioms menu_coordinate_integrable
#print axioms menu_count_endpoint
#print axioms menu_normal_endpoint

#print axioms gridGains
#print axioms normalGains
#print axioms angleWeights
#print axioms menuTrace
#print axioms MenuNormalIBP
#print axioms MenuCountIBP
#print axioms menuIBP_of_coordinates

#print axioms gridMat

#print axioms gridLin
#print axioms gridProd
#print axioms gridMean
#print axioms gridR
#print axioms gridB
#print axioms grid_coord_lp
#print axioms gridLin_lp

#print axioms menu_stein_fst
#print axioms menu_stein_snd

#print axioms menu_normal_ibp

#print axioms gridMat_symm
#print axioms gridMat_idem
#print axioms gridMat_diag
#print axioms gridMat_gain

#print axioms grid_pair_trace

#print axioms grid_prod_dot
#print axioms grid_sq_dot
#print axioms grid_prod_contract

#print axioms gridLin_deriv
#print axioms gridGain_deriv
#print axioms angleWeights_deriv

#print axioms gridB_le_gridR
#print axioms grid_cross_error

#print axioms grid_first_sum
#print axioms grid_second_sum

#print axioms MenuBounded
#print axioms MenuBounded.mul
#print axioms MenuBounded.lp
#print axioms MenuBounded.int
#print axioms MenuZero
#print axioms menuZero_sum

#print axioms angle_bounded
#print axioms gridMean_lp
#print axioms gridR_int
#print axioms gridB_int
#print axioms gridA_int
#print axioms gridT_int

#print axioms grid_divergence

#print axioms grid_first_zero

#print axioms grid_second_zero

#print axioms grid_energy
#print axioms grid_moment_integrals

#print axioms menu_count_ibp
#print axioms menu_ibp
#print axioms menu_comparison
#print axioms menu_maximum
#print axioms count_search
#print axioms price_saving_lower
#print axioms largePrice_of_window_excess
#print axioms menuMaxE
#print axioms menu_max_bound

#print axioms menu_update_law

#print axioms window_pay
#print axioms ScanRun
#print axioms ScanRun.len
#print axioms ScanRun.bounds
#print axioms ScanRun.gain
#print axioms WindowScan

#print axioms window_fee

#print axioms window_moment

#print axioms window_drop

#print axioms window_union

#print axioms WindowScan.excess
#print axioms WindowScan.largePrice

#print axioms lag_cross
#print axioms lag_residual

#print axioms lagEnergy
#print axioms lagBin
#print axioms lag_prefix
#print axioms lag_energy_sub

#print axioms tent
#print axioms tent_sq_row
#print axioms tent_row

#print axioms blockEnergy
#print axioms block_energy_sharp
#print axioms block_energy_rough
#print axioms scanWidth
#print axioms ScanRun.energy
#print axioms ScanRun.ratio
#print axioms ScanRun.energy_rough
#print axioms ScanRun.energy_sharp

#print axioms lagNoise
#print axioms lagNoise_int
#print axioms lagNoise_mean
#print axioms lagNoise_block

#print axioms lagForm
#print axioms windowB
#print axioms lagForm_int
#print axioms lagForm_mean
#print axioms windowB_int
#print axioms windowB_mean
#print axioms window_block

#print axioms windowB_update
#print axioms lagForm_update_mean
#print axioms window_cancel

#print axioms window_walk

#print axioms lagForm_four

#print axioms window_maximal

#print axioms ScanRun.noise
#print axioms ScanRun.gap
#print axioms ScanRun.gap_eq
#print axioms ScanRun.gain_eq

#print axioms ScanRun.centered_le
#print axioms window_lift
#print axioms window_short

#print axioms LongScan
#print axioms LongScan.scan
#print axioms LongScan.largePrice

#print axioms ScanMoment
#print axioms ScanProbability
#print axioms longScan_of_probability

#print axioms NearScan
#print axioms scanProbability_of_near
#print axioms largePrice_of_scan
#print axioms ScanRun.ratio_mul
#print axioms ScanRun.gap_lower
#print axioms ScanRun.near_width
#print axioms near_energy

#print axioms quad_diag_mgf

#print axioms quad_gaussian_min
#print axioms quad_gaussian

#print axioms lagMatrix
#print axioms lagMatrix_symm
#print axioms ScanRun.rows
#print axioms ScanRun.mat

#print axioms lagMatrix_energy
#print axioms lagMatrix_value

#print axioms quad_rotation

#print axioms ScanRun.row_bound

#print axioms ScanRun.noise_continuous
#print axioms ScanRun.noise_tail
#print axioms ScanRun.distance
#print axioms ScanRun.noise_diff_tail

#print axioms ScanRun.mat_energy
#print axioms ScanRun.mat_value

#print axioms quad_spectrum

#print axioms quad_chernoff
#print axioms quadValue
#print axioms quadValue_continuous

#print axioms ScanRun.cycle
#print axioms ScanRun.cycle_bounds
#print axioms phase_align

#print axioms ScanRun.phase
#print axioms ScanRun.freq
#print axioms ScanRun.leftLen
#print axioms ScanRun.nearBand
#print axioms ScanRun.freq_ratio
#print axioms phase_encode
#print axioms phase_boxes

#print axioms phase_budget
#print axioms phase_freq_bound

#print axioms phase_chain

#print axioms phase_chain_event

#print axioms phase_chain_sum

#print axioms phase_count

#print axioms phase_distance

#print axioms ScanRun.ends
#print axioms ScanRun.inside

#print axioms phase_fine

#print axioms phase_finite
#print axioms phase_pairs

#print axioms ScanRun.fine_tail

#print axioms ScanRun.badRow
#print axioms phase_local

#print axioms ScanRun.distance_triangle
#print axioms ScanRun.distance_symm
#print axioms ScanRun.noise_limit

#print axioms phaseNetSize
#print axioms phase_net

#print axioms lag_bin_energy
#print axioms lag_bin_diff

#print axioms phase_select

#print axioms near_scan

#print axioms phase_slack

#print axioms ScanRun.onRow
#print axioms ScanRun.sum_onRow
#print axioms ScanRun.distance_eq

#print axioms phase_threshold

#print axioms phase_union

#print axioms rough_band

#print axioms rough_budget

#print axioms rough_witness

#print axioms scan_moment

#print axioms roughLevel
#print axioms rough_slack

#print axioms fine_boxes

#print axioms long_scan
#print axioms window_excess
#print axioms large_price
#print axioms priceU_log_limit
#print axioms small_budget_saving
#print axioms Maximizes.small_budget_price
#print axioms Maximizes.small_budget_placement
#print axioms small_budget_starts

#print axioms RunLaw
#print axioms RunLaw.pos

#print axioms extraD_scaled
#print axioms RunLaw.gain
#print axioms run_gain_bound
#print axioms run_gain_near
#print axioms RunLaw.fifth

#print axioms Maximizes.vanishes
#print axioms Maximizes.scaled_of_gain
#print axioms Maximizes.large_budget_scale
#print axioms Maximizes.large_budget_price

#print axioms RunLaw.zero
#print axioms rightU
#print axioms rightU_above
#print axioms rightU_eq
#print axioms RunLaw.slope
#print axioms rightU_law
#print axioms rightStart
#print axioms startDens_right
#print axioms rightStart_scaled
#print axioms rightU_bound
#print axioms rightStart_meas
#print axioms RunLaw.pointwise
#print axioms RunLaw.start

#print axioms Maximizes.large_placement
#print axioms large_starts

#print axioms rightU_lower
#print axioms Maximizes.scale_slow
#print axioms Maximizes.large_budget_slow

#print axioms runG_le_priceG
#print axioms capG_le_budgetG
#print axioms five_price_lower
#print axioms five_gain_lower
#print axioms five_cap_lower
#print axioms excess_ratio_bounds

#print axioms NoFour
#print axioms KnotsIn
#print axioms pairedEnds
#print axioms singleBins
#print axioms mem_pairedEnds
#print axioms mem_singleBins
#print axioms runs_add_pairedEnds
#print axioms NoFour.pairs
#print axioms NoFour.runs_eq
#print axioms NoFour.forced
#print axioms paired_saving
#print axioms patternCost
#print axioms patternCost_le
#print axioms NoFour.forced_cost
#print axioms paired_saving_cost
#print axioms NoFour.pattern_bounds
#print axioms pattern_insert
#print axioms pattern_single
#print axioms pattern_cube_cost
#print axioms pattern_triples

#print axioms priceGap
#print axioms ContactTransfer
#print axioms ContactTransfer.eliminate
#print axioms ContactTransfer.limit

#print axioms RunLaw.excess_ratio
#print axioms ThinningComparison
#print axioms ThinningComparison.price
#print axioms ThinningComparison.large_budget

#print axioms TilingEstimate
#print axioms TilingEstimate.rate
#print axioms thinning_separation

#print axioms Maximizes.escape
#print axioms Maximizes.small_values
#print axioms Maximizes.pointwise_escape
#print axioms Maximizes.escape_distance

#print axioms volume_cover_overlap
#print axioms critical_overlap_null
#print axioms critical_volume_null
#print axioms critical_volume_scaled

#print axioms measurable_overlap
#print axioms lintegral_overlap
#print axioms positive_overlap
#print axioms positive_overlap_shift
#print axioms positive_overlap_prod
#print axioms gap_density
#print axioms gap_equivalent

#print axioms miss_image
#print axioms fourBox
#print axioms twoBox
#print axioms rational_window
#print axioms no_initial_triple
#print axioms noFour_of_boxes

#print axioms CriticalBox
#print axioms CriticalBox.avoids
#print axioms critical_patterns

#print axioms disjoint_trials
#print axioms disjoint_tuples
#print axioms many_disjoint_tuples

#print axioms trial_probability
#print axioms disjoint_probability

#print axioms TimeGrid
#print axioms WindowVec
#print axioms TimeGrid.field
#print axioms TimeGrid.continuous_field
#print axioms TimeGrid.image_graph
#print axioms TimeGrid.mass
#print axioms TimeGrid.mass_meas
#print axioms TimeGrid.mass_half
#print axioms TimeGrid.scaled_mean
#print axioms TimeGrid.finite_mass

#print axioms TimeGrid.commonRange
#print axioms TimeGrid.common_meas
#print axioms TimeGrid.common_pos
#print axioms TimeGrid.shift_image
#print axioms TimeGrid.null_mass

#print axioms brownianWindow
#print axioms brownianWindow_ae
#print axioms dense_window_embedding
#print axioms brownianWindow_meas
#print axioms windowMk
#print axioms windowMk_meas
#print axioms windowMk_ae

#print axioms independent_window_eval
#print axioms brownianWindow_indep
#print axioms windowMk_indep

#print axioms window_measure_ext
#print axioms window_eval_law
#print axioms window_unit_law
#print axioms segment_law
#print axioms brownianWindow_unit
#print axioms brownianWindow_law
#print axioms windowMk_law

#print axioms window_rotation
#print axioms window_exp
#print axioms window_memLp
#print axioms windowMk_memLp
#print axioms windowVec_memLp
#print axioms windowVec_moment

#print axioms gap_start_ac
#print axioms gap_start_gaussian

#print axioms windowVec
#print axioms windowVec_meas
#print axioms windowVec_ae

#print axioms indep_of_sum
#print axioms window_endpoint

#print axioms window_gap_indep
#print axioms window_gap_law

#print axioms window_start_ac_comp
#print axioms window_start_ac

#print axioms middleGap
#print axioms middleGap_meas
#print axioms middleGap_ae
#print axioms window_corners

#print axioms window_quarter_law

#print axioms gridQuarter
#print axioms gridQuarter_cover
#print axioms twoGrid
#print axioms twoGrid_q
#print axioms gridTimePair
#print axioms fourGrid
#print axioms fourGrid_q

#print axioms TimeGrid.brownian_mass
#print axioms TimeGrid.brownian_avoids

#print axioms brownian_two_box
#print axioms brownian_four_box
#print axioms brownian_noFour

#print axioms future_pair

#print axioms reverse_preBrownian
#print axioms reverseWindow
#print axioms reverseWindow_meas
#print axioms reversePair
#print axioms reversePair_meas
#print axioms reversePair_ae
#print axioms reverseWindow_law
#print axioms reversePair_ac

#print axioms firstAt
#print axioms firstAt_least
#print axioms firstAt_mem
#print axioms firstAt_meas
#print axioms futurePairEvent
#print axioms futurePairEvent_meas

#print axioms first_zero_exclusion

#print axioms zeroTimes
#print axioms firstSafe
#print axioms firstSafe_meas
#print axioms addHeight
#print axioms addHeight_meas
#print axioms firstSafe_reverse

#print axioms last_zero_exclusion

#print axioms brownian_patterns

#print axioms preLaw
#print axioms coordinate_pre
#print axioms pre_increment_tail
#print axioms pre_increments

#print axioms DyadicPath.grid
#print axioms DyadicPath.idx
#print axioms DyadicPath.step
#print axioms DyadicPath.path
#print axioms DyadicPath.grid_dist
#print axioms DyadicPath.idx_error
#print axioms DyadicPath.idx_lt
#print axioms DyadicPath.idx_succ
#print axioms DyadicPath.Good
#print axioms DyadicPath.Good.next
#print axioms DyadicPath.path_error
#print axioms DyadicPath.Good.near
#print axioms DyadicPath.path_continuous
#print axioms DyadicPath.modify
#print axioms canonical_brownian

#print axioms unitBridge
#print axioms unitBridge_meas
#print axioms unitBridge_smul
#print axioms bridgeWindow
#print axioms bridgeWindow_meas
#print axioms bridgeWindow_law
#print axioms bridgeWindow_ae
#print axioms bridgeWindow_interpolation
#print axioms bridgeWindow_indep

#print axioms bridgeWindow_exterior
#print axioms bridgeWindow_product
#print axioms bridgeWindow_joint

#print axioms ChainRow
#print axioms chainRow
#print axioms chainAnchor
#print axioms chainA
#print axioms chainB
#print axioms chainA_injective
#print axioms chainB_injective
#print axioms chain_product
#print axioms chainRow_card
#print axioms chain_product_all
#print axioms chain_split
#print axioms chain_split_zero

#print axioms chainWeight
#print axioms chainWeight_nonneg
#print axioms chain_conflict_bound
#print axioms chain_weight_bound

#print axioms chainLattice
#print axioms chainLattice_card
#print axioms doubledRow
#print axioms doubledRow_injective
#print axioms doubledRow_mem
#print axioms doubledRow_sub
#print axioms doubledRow_zero
#print axioms chainRow_le_doubled
#print axioms chainLattice_diff

#print axioms ChainPaths
#print axioms midpointTimes
#print axioms centralTimes
#print axioms central_closed
#print axioms permittedShift
#print axioms chainRobust
#print axioms chainRobust_closed
#print axioms chainRobust_mono
#print axioms chainRobust_exact
#print axioms chainRobust_prob

#print axioms trial_events

#print axioms ChainChild
#print axioms ChainChild.lift_times
#print axioms ChainChild.residual
#print axioms ChainChild.residual_permitted
#print axioms chainRobust_step

#print axioms shiftNet
#print axioms shiftNet_card
#print axioms shiftNet_bound
#print axioms shiftNet_cover
#print axioms shiftNet_scale

#print axioms chainTrials
#print axioms chainTrials_card
#print axioms chainTrialFactor
#print axioms chainMomentConstant
#print axioms chainMomentConstant_pos
#print axioms chain_first_moment
#print axioms chain_second_moment
#print axioms chain_conflict_moment
#print axioms chain_disjoint

#print axioms childLen
#print axioms childCenter
#print axioms childLeft
#print axioms childRight
#print axioms childHit
#print axioms childLen_pos
#print axioms childLen_small
#print axioms childCenter_bounds
#print axioms childLeft_val
#print axioms childRight_val
#print axioms child_bounds
#print axioms child_gap
#print axioms child_separated
#print axioms childHit_meas
#print axioms child_sqrt
#print axioms childHit_lower
#print axioms childHit_joint

#print axioms tupleHit
#print axioms tupleHit_meas
#print axioms tupleHit_lower
#print axioms tupleHit_joint
#print axioms bridge_disjoint

#print axioms bridge_fin_disjoint

#print axioms bridgeNoise
#print axioms bridgeNoise_gaussian
#print axioms bridgeNoise_mean
#print axioms bridgeNoise_cov
#print axioms bridgeCoeff
#print axioms bridgeInnovation
#print axioms bridgeInnovation_gaussian
#print axioms bridgeInnovation_orthogonal
#print axioms bridgeNoise_law
#print axioms bridgeInnovation_law
#print axioms bridgeInnovation_pair

#print axioms bridgeFloor
#print axioms bridgeFloor_pos
#print axioms bridgeBand
#print axioms bridgeBand_meas
#print axioms bridgeBand_upper
#print axioms bridgeBand_lower

#print axioms bridgeLevel
#print axioms bridgeHit
#print axioms bridgeLevel_meas
#print axioms bridgeHit_meas
#print axioms bridgePair
#print axioms bridgePair_meas
#print axioms windowMk_noise_ae
#print axioms bridgePair_law
#print axioms bridgeHit_upper_rect
#print axioms bridgeHit_lower_rect
#print axioms bridgeRect_prob
#print axioms bridgePoint_upper
#print axioms bridgeHit_upper
#print axioms bridgeHit_lower

#print axioms pinnedPaths
#print axioms bridgePaths
#print axioms bridgePaths_apply
#print axioms pinnedPaths_continuous
#print axioms bridgePaths_meas

#print axioms chainRobust_base

#print axioms RobustBound
#print axioms pinnedBound

#print axioms RobustBound.pinned
#print axioms robust_induction

#print axioms trial_array
#print axioms trial_subarray
#print axioms trial_selection
#print axioms trial_failure
#print axioms trial_amplify
#print axioms exterior_lower
#print axioms trial_amplify_prod

#print axioms subBridge
#print axioms subBridge_meas
#print axioms subBridge_apply
#print axioms subBridge_interpolation
#print axioms endpointData
#print axioms endpointData_meas
#print axioms subBridge_ae
#print axioms subBridge_joint
#print axioms subBridge_rows

#print axioms subBridge_resample

#print axioms ChildIndex
#print axioms leftTime
#print axioms rightTime
#print axioms childIndex_bounds
#print axioms rightTime_eq
#print axioms child_disjoint
#print axioms childTime
#print axioms tileCenter
#print axioms latticeChild

#print axioms ChainTrial.Frame
#print axioms ChainTrial.Noise
#print axioms ChainTrial.frame
#print axioms ChainTrial.noise
#print axioms ChainTrial.shifted
#print axioms ChainTrial.childPaths
#print axioms ChainTrial.childPaths_cont
#print axioms ChainTrial.reconstruct
#print axioms ChainTrial.success
#print axioms ChainTrial.success_meas
#print axioms ChainTrial.success_lift
#print axioms ChainTrial.active_prob

#print axioms bridge_robust

#print axioms smallShift
#print axioms insetTimes
#print axioms robustHit
#print axioms globalChain
#print axioms insetTimes_closed
#print axioms robustHit_closed
#print axioms robustHit_anti
#print axioms globalChain_meas
#print axioms globalChain_hit
#print axioms globalChain_of_local

#print axioms skeletonScale
#print axioms skeletonScale_pos
#print axioms skIncr
#print axioms skeleton_cov_le
#print axioms skIncr_isGaussian
#print axioms skIncr_variance

#print axioms skIncr_tail
#print axioms skeleton_bad
#print axioms skeleton_levels

#print axioms skeletonSite
#print axioms skeleton_rounding
#print axioms skeleton_floor
#print axioms skeletonScale_bounds

#print axioms skeletonNeighbour
#print axioms skeletonNeighbour_le
#print axioms skeletonNeighbour_mem
#print axioms skeleton_uniform

#print axioms skeletonWidth
#print axioms skeletonWidth_pos
#print axioms skeletonWidth_small
#print axioms skeletonShift
#print axioms skeletonPoint
#print axioms skeletonPoint_succ
#print axioms skeletonPoint_nested
#print axioms skeleton_separated
#print axioms skeleton_margin
#print axioms GoodSkeleton
#print axioms recurrent_skeleton

#print axioms skeletonCells
#print axioms skeletonTest
#print axioms rational_midpoints
#print axioms skeleton_chain_centers
#print axioms chain_skeleton

#print axioms exterior_success

#print axioms bridgeHit_interior
#print axioms interior_rows

#print axioms cropRows
#print axioms cropRows_meas
#print axioms cropEnds
#print axioms cropEnds_meas
#print axioms crop_joint
#print axioms crop_rows_joint
#print axioms crop_rows_eq
#print axioms pinnedBound.crop
#print axioms pinnedBound.crop_left

#print axioms skeletonCrop
#print axioms skeletonCells.inside
#print axioms skeletonCells.interior
#print axioms skeletonCells.separated
#print axioms skeletonCells.crop_val
#print axioms skeletonCells.crop_bounds
#print axioms skeletonCells.crop_inside
#print axioms skeletonCells.lift

#print axioms skeletonTimes
#print axioms skeletonTimes_countable
#print axioms skeletonTimes_mono
#print axioms skeletonTimes_dense
#print axioms skeletonValues
#print axioms skeletonValues_meas
#print axioms skeletonFilter
#print axioms skeletonFilter_eval
#print axioms skeletonFilter_limit
#print axioms skeletonFilter_generated
#print axioms skeletonFilter_converges

#print axioms skeletonCells.endpoints
#print axioms skeletonCells.exterior
#print axioms skeletonCells.measurable_eval
#print axioms skeletonCells.test_meas

#print axioms conditional_test
#print axioms skeletonFilter_hit

#print axioms chain_skeleton_path
#print axioms robust_of_skeleton

#print axioms separated_rat
#print axioms chainPersistence
#print axioms robust_approx

#print axioms skeletonCells.node
#print axioms skeletonCells.indep
#print axioms skeletonCells.interpolate
#print axioms skeleton_chance
#print axioms brownian_persistence

#print axioms brownian_small_ball
#print axioms windowMk_unitLaw
#print axioms bridge_small_ball
#print axioms bridge_positive

#print axioms brownian_final_ne
#print axioms brownian_crossing

#print axioms brownian_initial_sign
#print axioms brownian_interval_sign

#print axioms ThinCover
#print axioms thinCubes
#print axioms thinCount
#print axioms thinRaw
#print axioms thinCost
#print axioms ThinCover.empty
#print axioms ThinCover.one
#print axioms thinCover_nonempty
#print axioms thinCubes_nonneg
#print axioms thinRaw_le
#print axioms le_thinRaw
#print axioms thinRaw_nonneg
#print axioms thinCost_nonneg

#print axioms ThinStride
#print axioms ThinTrace
#print axioms ThinStride.le
#print axioms ThinTrace.le
#print axioms ThinStride.single
#print axioms ThinStride.extend

#print axioms ThinLeading
#print axioms ThinLeading.trace
#print axioms thin_erase_first
#print axioms thin_first_count
#print axioms thin_decompose
#print axioms ThinCover.part

#print axioms ThinBoundary
#print axioms ThinCover.split
#print axioms thinCubes_insert_le
#print axioms thinCubes_split
#print axioms ThinCover.insert_boundary

#print axioms thinCount_union
#print axioms thinCount_insert
#print axioms thinCubes_union
#print axioms ThinCover.outer_disjoint
#print axioms ThinCover.outer_count

#print axioms ThinCover.outer_left
#print axioms ThinCover.outer_right
#print axioms ThinCover.cubes_subset
#print axioms ThinCover.outer_cubes
#print axioms thinRaw_cut_lower

#print axioms thinGlue
#print axioms mem_thinGlue
#print axioms ThinCover.glue
#print axioms thinCount_glue
#print axioms ThinCover.cubes_glue
#print axioms thinRaw_cut_upper

#print axioms thinRaw_zero_cut
#print axioms thinCost_cut
#print axioms thinRaw_subsingleton
#print axioms thinCost_subsingleton
#print axioms thinCost_cut'

#print axioms ThinStride.grid
#print axioms thin_regular
#print axioms ThinStride.recover
#print axioms ThinTrace.recover
#print axioms thinCover_of_part
#print axioms thinRaw_of_trace

#print axioms pathZeros
#print axioms pathZeros_isCompact
#print axioms pathZeros_subset
#print axioms pathZerosK
#print axioms pathZerosOnK
set_option format.width 240
#print axioms measurable_compacts_of_closed_hits
#print axioms pathZerosOnK_closed_hits
#print axioms pathZerosOnK_meas
#print axioms pathZerosOnK_unit
#print axioms pathZerosK_meas
#print axioms pathZeros_closed_hits
#print axioms pathZeros_open_subsets
#print axioms pathZeros_eventually_hit
#print axioms pathZerosK_continuousAt
#print axioms brownian_pathZerosK_continuousAt

#print axioms thinStride_closed
#print axioms thinTrace_closed

#print axioms eventually_nonempty_compacts
#print axioms continuous_sInf_compacts
#print axioms continuous_sSup_compacts
#print axioms thinRaw_trace_lt
#print axioms thinRaw_trace_limit
#print axioms thinRaw_trace_eq
#print axioms thinRaw_sublevel_closed
#print axioms thinRaw_lowerSemicontinuous
#print axioms thinRaw_zero_eq_iInf
#print axioms thinRaw_meas
#print axioms thinCost_meas

#print axioms thinAffine
#print axioms thinAffine_injective
#print axioms ThinCover.affine
#print axioms thinCubes_affine
#print axioms thinAffine_image_inv
#print axioms thinCount_affine_le
#print axioms thinCount_affine
#print axioms thinRaw_scale
#print axioms thinCost_scale
#print axioms thinRaw_translate
#print axioms thinCost_translate

#print axioms thinVisit
#print axioms thinVisit_nonneg
#print axioms thinVisit_le_one
#print axioms thinCost_cut_visit
#print axioms thin_compact_restrict
#print axioms thinCost_chain
#print axioms thinTile
#print axioms thinCost_tile
#print axioms thinCost_tile_abs
#print axioms thinCost_le_visit
#print axioms thinTile_compact
#print axioms thinCost_tile_visit

#print axioms brownian_small_on_interval
#print axioms guard_hit

#print axioms fiveCenter
#print axioms FivePattern
#print axioms fiveEvent
#print axioms fiveEvent_meas
#print axioms fiveEvent_pattern

#print axioms fiveEvent_chance
#print axioms fiveBand
#print axioms fiveTest
#print axioms fiveTest_meas
#print axioms fiveTest_finite
#print axioms fiveTest_pos

#print axioms brownianBlock
#print axioms brownianBlock_meas
#print axioms brownianBlock_law
#print axioms brownianBlock_ae
#print axioms fiveMarks
#print axioms mem_fiveMarks
#print axioms fiveMarks_sum
#print axioms fiveMarks_integrable
#print axioms fiveMarks_integral
#print axioms fiveMarks_pattern

#print axioms coe_pathZerosK
#print axioms coe_pathZerosOnK

#print axioms ThinNear
#print axioms thinNear_exists
#print axioms thinCount_split_le
#print axioms ThinNear.no_skip
#print axioms fiveCenter_mem
#print axioms fiveCenter_sep
#print axioms FivePattern.exclusion
#print axioms FivePattern.cross

#print axioms stripCost
#print axioms PairStrip
#print axioms stripCost_tail
#print axioms PairStrip.cons
#print axioms PairStrip.mono
#print axioms ThinStride.pair
#print axioms PairStrip.trace
#print axioms ThinTrace.join

#print axioms FivePattern.singleton
#print axioms five_block_inj
#print axioms five_singletons
#print axioms five_forced_cost

#print axioms thin_cube_move
#print axioms thin_move_knot
#print axioms ThinTrace.move
#print axioms thinRaw_bin_trace_lt
#print axioms thinRaw_bin_move

#print axioms ThinStride.one_or_two
#print axioms StripRemainder
#print axioms ThinTrace.strip

#print axioms outerBins
#print axioms insertFour
#print axioms insertFour_card
#print axioms insertFour_cubes
#print axioms insertFour_subset
#print axioms ThinCover.left_boundary
#print axioms ThinCover.right_boundary
#print axioms ThinCover.splice_four
#print axioms ThinCover.outer_four

#print axioms thin_move_of_edist
#print axioms thinRaw_bin_continuousAt
#print axioms thinRaw_zero_continuous
#print axioms thinCost_bin_continuousAt
#print axioms thinRaw_zero_mode
#print axioms thinCost_lowerSemicontinuous

#print axioms brownian_first_shift

#print axioms stripTimes
#print axioms PairStrip.injective
#print axioms SafeEnds
#print axioms PairStrip.interior
#print axioms PairStrip.time_hit
#print axioms PairStrip.time_range
#print axioms stripCost_continuous
#print axioms PairStrip.persist

#print axioms FivePair
#print axioms KeepsOn
#print axioms KeepsOn.trans
#print axioms FivePair.keep
#print axioms fiveCenter_true
#print axioms FivePattern.replace

#print axioms five_replacements
#print axioms five_pairs_count
#print axioms five_saving_cost

#print axioms brownian_repeat_near
#print axioms brownian_repeat

#print axioms levelSet
#print axioms thinRate
#print axioms levelBlock
#print axioms levelBlock_zero
#print axioms levelSet_restrict
#print axioms levelK
#print axioms levelK_meas
#print axioms levelK_subset
#print axioms levelBlock_image
#print axioms levelBlock_compact
#print axioms levelSet_compact
#print axioms thinVisit_meas
#print axioms thinVisit_levelBlock_ae
#print axioms levelCost
#print axioms levelCost_meas
#print axioms thinCost_levelBlock_ae

#print axioms StableZeros
#print axioms TendsSmall
#print axioms TendsSmall.uniform
#print axioms StableZeros.lim
#print axioms StableZeros.span
#print axioms StableZeros.point
#print axioms PairStrip.move
#print axioms join_cube_close
#print axioms ThinTrace.move_runs

#print axioms blockCap
#print axioms blockCap_meas
#print axioms blockCap_nonneg
#print axioms thinVisit_le_blockCap
#print axioms blockCap_slice
#print axioms blockCap_integrable
#print axioms visitBound
#print axioms visitBound_nonneg
#print axioms blockCap_integral
#print axioms thinVisit_levelBlock_integrable
#print axioms thinVisit_levelBlock_integral

#print axioms levelSet_noFour

#print axioms thinCost_levelBlock_integrable
#print axioms thinCost_levelSet_integrable
#print axioms thinCost_levelBlock_integral
#print axioms thinCost_levelSet_integral
#print axioms thinCost_levelBlock_shift
#print axioms thinRate_nonneg
#print axioms thinCost_levelBlock_bound

#print axioms five_pointwise
#print axioms fiveMass
#print axioms fiveMass_pos
#print axioms five_integrated
#print axioms five_separation

#print axioms brownian_stable
#print axioms StableZeros.run_limit
#print axioms StableZeros.cost_limit

#print axioms levelSet_tile
#print axioms thinCost_levelSet_tile
#print axioms thinRate_multiple

#print axioms bin_telescope
#print axioms binClip
#print axioms binWeight
#print axioms binClip_mono
#print axioms binWeight_nonneg
#print axioms binWeight_le
#print axioms binWeight_pos
#print axioms binClip_eq
#print axioms binWeight_sum
#print axioms binWeight_sum_range
#print axioms binWeight_sum_wide
#print axioms binWeight_wide_ge_one
#print axioms binSlope
#print axioms mergeCurve
#print axioms mergeCurve_continuous
#print axioms mergeCurve_sub
#print axioms mergeCurve_knot
#print axioms mergeCurve_left
#print axioms mergeCurve_right
#print axioms mergeCurve_linear
#print axioms mergeEnergy
#print axioms mergeEnergy_nonneg
#print axioms mergeEnergy_add
#print axioms mergeEnergy_total
#print axioms mergeCurve_energy

#print axioms thinRate_eq
#print axioms thinRate_tendsto_congr

#print axioms levelSet_union
#print axioms thinCost_levelSet_tail
#print axioms thinRate_tail

#print axioms thinGamma
#print axioms thinGamma_eq_limit
#print axioms thinGamma_of_tiling
#print axioms thinGamma_bounds_of_tiling

#print axioms thinRate_tiling_bound
#print axioms thinRate_tiling

#print axioms thinRate_tendsto
#print axioms thinGamma_error
#print axioms thinGamma_margins
#print axioms thinGamma_strict
#print axioms thinGamma_ratio
#print axioms thinRate_separation

#print axioms MergeStable
#print axioms binCenter
#print axioms MergeStable.adjacent
#print axioms MergeStable.center_le
#print axioms MergeStable.center
#print axioms mergeWeight
#print axioms mergeLip
#print axioms mergeLip_nonneg
#print axioms MergeStable.slope_le
#print axioms MergeStable.lip
#print axioms MergeStable.lipschitzOn
#print axioms mergeLip_sum

#print axioms blockTimes
#print axioms blockValues
#print axioms blockValues_meas
#print axioms block_approx

#print axioms mergePairBins
#print axioms mergePairBins_part
#print axioms pathPay
#print axioms pathBest
#print axioms pathNoise
#print axioms pathPay_eq
#print axioms pathPay_zero
#print axioms pathPay_nonneg
#print axioms pathBest_le
#print axioms pathPart_nonempty
#print axioms pathBest_approx
#print axioms mergeStable_exists
#print axioms mergeStable_approx

#print axioms unitBrownianLaw
#print axioms unitBrownianLaw_eq
#print axioms unitBrownianLaw_mk
#print axioms thinLocal
#print axioms thinMean
#print axioms thinLocal_meas
#print axioms thinMean_meas
#print axioms thinLocal_nonneg
#print axioms thinMean_nonneg
#print axioms thinLocal_le
#print axioms thinLocal_integrable
#print axioms windowMk_scaled
#print axioms levelK_scale
#print axioms levelCost_scale
#print axioms levelCost_integral_scale
#print axioms thinMean_integral

#print axioms analytic_nullMeasurable

#print axioms pathContact
#print axioms pathContact_compact
#print axioms pathContact_left
#print axioms pathContact_right
#print axioms pathContact_cover
#print axioms pathContact_part
#print axioms mergeEnergy_part
#print axioms pathContact_noise
#print axioms pathBest_le_thinRaw
#print axioms pathSandwich_upper
#print axioms pathSandwich_lower
#print axioms pathSandwich_pair
#print axioms pathBest_nonneg
#print axioms mergeEnergy_le_pay
#print axioms mergeLip_sum_le_pay

#print axioms analytic_iSup_aemeasurable
#print axioms analytic_iInf_aemeasurable
#print axioms smallShift_closed
#print axioms smallShift_zero
#print axioms smallShift_iSup_aemeasurable
#print axioms smallShift_iInf_aemeasurable
#print axioms normShift_iInf_aemeasurable

#print axioms unitBrownian_max

#print axioms fixedBlock_meas
#print axioms fixedBlock_law
#print axioms fixedBlock_ae
#print axioms fixedBlock_image
#print axioms fixedBlock_compact
#print axioms fixedBlock_cost

#print axioms walkSample
#print axioms walkSample_law
#print axioms walkSample_path
#print axioms blockTimes_index
#print axioms blockIndex
#print axioms sampledValues
#print axioms sampledValues_meas
#print axioms sampledValues_dep
#print axioms normWindow
#print axioms normWindow_meas
#print axioms normWindow_law
#print axioms sampledValues_ae
#print axioms sampledValues_law

#print axioms partOn_scale
#print axioms pathUnit
#print axioms pathUnit_run
#print axioms pathRescale
#print axioms pathCost_rescale
#print axioms pathPay_rescale
#print axioms pathBest_unit
#print axioms gridLaw_rescale
#print axioms pathRescale_continuous

#print axioms thinAdmit
#print axioms thinEnv
#print axioms thinEnvMean
#print axioms thinEnvCap
#print axioms thinAdmit_closed
#print axioms thinAdmit_zero
#print axioms thinAdmit.norm_le
#print axioms thinEnv_aemeasurable
#print axioms thinEnv_shift_aemeasurable
#print axioms thinEnv_le
#print axioms le_thinEnv
#print axioms thinEnv_nonneg
#print axioms thinEnv_le_cap
#print axioms thinLocal_vanish
#print axioms thinEnv_vanish
#print axioms thinEnv_shift_integrable

#print axioms fixedBlock_cost_integrable
#print axioms fixedBlock_mean
#print axioms fixedSet_mean
#print axioms fixedBlock_visit
#print axioms fixedBlock_visit_integrable
#print axioms unitBrownian_visit
#print axioms fixedBlock_visit_upper
#print axioms fixedVisit_sum

#print axioms fixedSet_compact
#print axioms fixedSet_integrable
#print axioms fixedSet_tile
#print axioms thinMean_le
#print axioms thinMean_integrable
#print axioms thinMean_tile

#print axioms BlockScore
#print axioms scoreIndex
#print axioms scoreLevel
#print axioms scoreLevel_close
#print axioms BlockScore.int
#print axioms BlockScore.mean
#print axioms scoreBand
#print axioms scoreBand_mem
#print axioms scoreGrid
#print axioms scoreGrid_meas
#print axioms scoreErr
#print axioms scoreErr_all
#print axioms ScoreFit
#print axioms BlockScore.fit

#print axioms binGrid
#print axioms pathUnit_bin_nonneg
#print axioms pathUnit_bin_le_grid
#print axioms binGrid_le_one
#print axioms binGrid_one
#print axioms binGrid_tendsto
#print axioms binGrid_cost
#print axioms binGrid_opt
#print axioms binGrid_law
#print axioms pathUnit_bin_integrable
#print axioms binRisk_factorial_tendsto

#print axioms StableZeros.thinLocal_lower
#print axioms StableZeros.thinLocal_bin_upper
#print axioms StableZeros.thinLocal_run_upper
#print axioms StableZeros.thinLocal_upper
#print axioms thinAdmit.add_const
#print axioms thinEnv_balance
#print axioms StableZeros.thinEnv_limit

#print axioms thinRate_upper
#print axioms hat_sum_normal
#print axioms thinMean_smooth
#print axioms thinMean_uniform

#print axioms pathBest_nonpos_horizon
#print axioms pathBest_integrable
#print axioms pathBest_aestronglyMeasurable
#print axioms pathBest_integral_ge
#print axioms pathBest_tendsto

#print axioms OracleCount.PseudoRegular.gridScore
#print axioms OracleCount.PseudoRegular.gridCap
#print axioms gridCap_le
#print axioms ScoreFit.bounded
#print axioms ScoreFit.grid_meas
#print axioms ScoreFit.mean_grid
#print axioms ScoreFit.mean_err
#print axioms ScoreFit.local_mean
#print axioms ScoreFit.local_grid

#print axioms thinEnvMean_limit
#print axioms thinMean_limit
#print axioms thinEnvMean_compact

#print axioms thinGamma_nonneg
#print axioms thinGamma_upper
#print axioms thinMean_gamma_bound
#print axioms thinMean_gamma_tail
#print axioms log_sqrt_decay
#print axioms thinMean_rect
#print axioms thinMean_near

#print axioms thinEnvCap_pos
#print axioms thinEnvMean_nonneg
#print axioms thinEnvMean_tail
#print axioms thinEnvMean_tail_small
#print axioms thinEnv_estimate

#print axioms mergeEnergy_grid
#print axioms mergeCurve_ene
#print axioms mergeCurve_curve
#print axioms moveBad
#print axioms mem_moveBad
#print axioms moveBad_energy
#print axioms moveBad_card

#print axioms envScore
#print axioms visitScore
#print axioms envScore_blockScore
#print axioms visitScore_blockScore
#print axioms thinEnv_upper_admit
#print axioms thinEnv_lower_admit
#print axioms visitScore_bound

#print axioms pathBest_le_bins
#print axioms pathGridSquares
#print axioms pathBest_grid_bound
#print axioms pathGridSquares_law
#print axioms pathGridSquares_memLp
#print axioms pathGridSquares_moment
#print axioms pathBest_memLp
#print axioms pathBest_sq_moment
#print axioms pathBest_high_prob
#print axioms pathBest_high_prob_tendsto
#print axioms pathBest_sq_moment_uniform

#print axioms PathSure
#print axioms PathSure.mono
#print axioms PathSure.and
#print axioms pathSure_walk
#print axioms PathSure.of_average
#print axioms pathSure_windows

#print axioms thin_charge_scale
#print axioms thinCost_tile_scale
#print axioms thinCost_tile_cap
#print axioms thinCost_tile_sum
#print axioms pathContact_tile_sum
#print axioms normWindow_eval_ae

#print axioms startOffset
#print axioms startTime
#print axioms scoreMean
#print axioms ScoreControl

#print axioms contactShift
#print axioms contactTile_eq
#print axioms contactShift_mem
#print axioms contactShift_norm
#print axioms contactShift_small

#print axioms PathSure.integral_limit_le

#print axioms lipBad
#print axioms mem_lipBad
#print axioms unit_starts_card
#print axioms lipBad_card

#print axioms GridControl
#print axioms GridLocal
#print axioms gridLocal_sum
#print axioms sure_grid
#print axioms grid_uniform

#print axioms contactTile_visit
#print axioms contactTile_score
#print axioms contactTile_bound

#print axioms pathPrice
#print axioms pathBest_zero_le
#print axioms pathBest_choose
#print axioms pathRate
#print axioms pathRate_integrable
#print axioms pathRate_tendsto
#print axioms pathRate_moment
#print axioms pathSure_price_cost
#print axioms pathPrice_compare

#print axioms ScoreControl.mean
#print axioms ScoreControl.visits

#print axioms contactError

#print axioms PriceStep
#print axioms priceStep_limit

#print axioms contactBad
#print axioms contactBad_card
#print axioms contactTile_aggregate

#print axioms NormalizedStep
#print axioms NormalizedStep.priceStep

#print axioms ScoreFit.center
#print axioms ScoreFit.total
#print axioms ScoreFit.control
#print axioms UniformScore
#print axioms ScoreFit.uniform
#print axioms score_uniform

#print axioms contact_cut_control
#print axioms contactError_bound
#print axioms contact_transfer

#print axioms contact_parameters

#print axioms pathPrice_zero
#print axioms thinEnv_zero

#print axioms thinGamma_pos
#print axioms normalized_step

#print axioms contactTransfer_of_limit

#print axioms thinGaps
#print axioms gapCube
#print axioms gapCube_pos
#print axioms thinGaps_sep
#print axioms gapCube_sum_le
#print axioms gapCube_sum_le_thinCubes
#print axioms gapCubes_lower
#print axioms thinGaps_countable

#print axioms thinRaw_zero_eq_gapCubes
#print axioms thinCost_eq_gapCubes

#print axioms cP
#print axioms cU
#print axioms cP_law
#print axioms price_step
#print axioms runLaw_of_priceLaw
#print axioms cU_eq
#print axioms cU_law
#print axioms exists_runLaw
#print axioms cU_ratio
#print axioms price_excess_ratio
#print axioms cU_strict
#print axioms stageH
#print axioms brownian_ratio
#print axioms thinMean_integral_tendsto
#print axioms thinningComparison
#print axioms thinRate_gapCubes
#print axioms cU_sixth
#print axioms stageH_large_budget

-- Check the exported theorem with both price laws expanded and no hypotheses.
open Filter Set Budget SharpRisk
open scoped Topology

example : ∃ p u : ℝ,
    Tendsto (fun s : ℝ => s ^ (-(5/6) : ℝ) * (priceP s - sharpC)) (𝓝[>] 0) (𝓝 p) ∧
    Tendsto (fun s : ℝ => s ^ (-(5/6) : ℝ) * (priceU s - sharpC)) (𝓝[>] 0) (𝓝 u) ∧
    0 < p ∧ p/2 < u ∧ u < p ∧ u/p = thinGamma true / thinGamma false ∧
    ∀ r, Tendsto (thinRate (fun t x => DyadicPath.path x t) preLaw r) atTop
      (𝓝 (thinGamma r)) :=
  ⟨cP, cU, stageH⟩

-- One theorem for budgets, and its cases.
#print axioms Budget.three_prices
#print axioms Budget.budget_of_prices
#print axioms Budget.bestPrice_of_smooth
#print axioms Budget.corner
#print axioms count_budget
#print axioms bins_case
#print axioms runs_case

open MeasureTheory in
/-- At most n^(1/3) runs for the density 1/2 + x. -/
example (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ => GeneralPilot.sampleLaw density n
    {X : Fin n → ℝ | ε ≤ |(n:ℝ)^(2/3:ℝ) * runLoss density X ⌊1 * scale n⌋₊ -
      capG density 1|}) atTop (𝓝 0) :=
  runs_case density_h1 one_pos (critical_floor one_pos) ε hε

#print axioms exchange_small
#print axioms exchange_large

/-- Both parts of the exchange rate hold for the density 1/2 + x. -/
example : Filter.Tendsto (fun l => (Information.baseline density -
      Information.D density (smallNats l)) /
      (Information.baseline density - capG density l))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Budget.budgetQ density ≠ ⊤ :=
  ⟨(exchange_small density_h1 ⟨0, by simp, by norm_num [density]⟩).1,
    Budget.budgetQ_of_pos density_h1 one_half_pos fun x hx => by
      unfold density; linarith [hx.1]⟩
