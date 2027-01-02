import GridCounts.TieExample

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§5, Step 3a, from the two neighbouring bins to the uniform mean bound. -/

open OracleCount.GridCone

#check SiteTie
#check StepWindow.tie_count
#check tie_long_window
#check through_min
#check WindowGrid.tie_probability
#check WindowGaussian.ideal_near_mean
#check tie_transfer
#check countGap
#check windowGap
#check UniformGap
#check fixed_gap
#check reflected_gap
#check fifth_gap
#check oracle_gap
#check shared_gap
#check quadratic_window_gap

-- Visit bounds on fixed intervals
#print axioms visit_oscillation_interval
#print axioms visit_batchZ_shift
#print axioms visit_prefix_eq
#print axioms visit_scaled_chord
#print axioms visit_pair_moment

-- Finite routes and the zero-price comparison
#print axioms BestPath.route
#print axioms Route.mono
#print axioms Route.site
#print axioms Route.interior
#print axioms edgeFamily_finite
#print axioms Route.sum_edges
#print axioms mem_routeCosts
#print axioms routeCosts_finite
#print axioms Route.minimum
#print axioms site_tie_of_gap
#print axioms tieFee_cost
#print axioms BestPath.tie_min
#print axioms StepWindow.zero_gaps
#print axioms StepWindow.tie_count
#print axioms tie_count
#print axioms optimalBins_iff
#print axioms Route.length_le_card
#print axioms optimalBins_finite
#print axioms optimalBins_nonempty
#print axioms le_countGap
#print axioms countGap_attained
#print axioms countGap_nonneg
#print axioms countGap_le_card
#print axioms mem_optimalBins
#print axioms measurableSet_optimalBins
#print axioms measurable_countGap
#print axioms measurable_countGap_histogram
#print axioms measurable_leftCDF_at
#print axioms measurable_kernelPilot
#print axioms measurable_window_countGap
#print axioms measurable_routeMinimum
#print axioms measurableSet_siteTie
#print axioms tieSites_card
#print axioms measurable_tieSites_card
#print axioms integrable_tieSites_card
#print axioms integral_tieSites_card

-- Long bins in both fits
#print axioms BestPath.longBins_le_visits
#print axioms BestPath.longBins_empty
#print axioms VisitData.tie_curve
#print axioms tie_visit_root
#print axioms tie_long
#print axioms StepWindow.tie_excess
#print axioms tie_long_window

-- The two envelopes and their near-tie length
#print axioms Route.join_short
#print axioms Route.split_short
#print axioms segment_min
#print axioms Route.cost_eq
#print axioms SiteTie.sites
#print axioms AwayEq.avoid
#print axioms through_min
#print axioms tie_winners
#print axioms quadratic_tie_volume
#print axioms quadratic_tie_length
#print axioms quadratic_tie_cover
#print axioms tie_envelope
#print axioms tie_slice
#print axioms tie_height_volume

-- Gaussian probabilities and the sum over grid sites
#print axioms normalDensity_opposite
#print axioms normalProduct_opposite
#print axioms normalProduct_direction
#print axioms normalProduct_fiber
#print axioms measurable_gridMass
#print axioms WindowGrid.physical_surj
#print axioms WindowGrid.sites_card
#print axioms WindowGrid.gridMass_shift
#print axioms WindowGrid.gridMass_ae
#print axioms tie_card_interval
#print axioms tie_card_left
#print axioms tie_card_right
#print axioms tie_card_window
#print axioms measurable_tieFee
#print axioms WindowGrid.variance_lower
#print axioms WindowGrid.tie_probability
#print axioms tieSites_congr
#print axioms measurable_nearCount
#print axioms integrable_nearCount
#print axioms WindowGaussian.near_mean
#print axioms WindowGaussian.ideal_near_mean
#print axioms tieMeanBound_scaled
#print axioms tieMeanBound_tendsto

-- The coupling, the pilots and the exceptional events
#print axioms tie_coupling
#print axioms tie_agreement
#print axioms tie_grid_limit
#print axioms tie_regime
#print axioms tie_grid_small
#print axioms tie_tolerance
#print axioms tie_pilot_fixed
#print axioms tie_pilot_reflected
#print axioms tie_fifth_rates
#print axioms tie_pilot_fifth
#print axioms tie_small_price
#print axioms tie_control
#print axioms tie_clip_integrable
#print axioms tie_clip_transfer
#print axioms tie_clip_mean
#print axioms stepData_sample
#print axioms tie_transfer
#print axioms tie_limit

-- Uniform convergence and the quadratic density
#print axioms WindowGrid.endpoints
#print axioms tie_window
#print axioms fixed_gap
#print axioms reflected_gap
#print axioms fifth_gap
#print axioms oracle_gap
#print axioms shared_gap
#print axioms quadratic_gap
#print axioms quadratic_window_gap
