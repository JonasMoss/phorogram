import GridCounts

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§§1, 3 and 5. Theorem 2 for the reflected pilot assumes (J). -/

open OracleCount.GridCone

#print NoJump
#print latticePsi
#check priceKnots_optimal
#check price_unit
#check line_mean
#check price_scale
#check price_windows
#check price_spread
#check reflected_ratio_two
#check quadratic_ratio_three_fifths

-- Generalizations of the zero-price comparisons
#print axioms CountWindow.count_at_price
#print axioms ratio_cover_when
#print axioms CountClose.ratioOne_of_upper

-- Stationary intensity
#print axioms BestPath.price_shift
#print axioms measurable_priceTrace
#print axioms priceTrace_law
#print axioms measurableSet_centreHit
#print axioms measurableSet_stableHit
#print axioms priceTrace_centreHit
#print axioms stableHit_iff
#print axioms measurableSet_priceKnot
#print axioms priceKnot_prob
#print axioms priceKnots_optimal
#print axioms lineBins_attained
#print axioms measurable_lineBins
#print axioms integrable_lineBins
#print axioms lineTotal_eq
#print axioms lineTotal_mean

-- Uniform Gaussian unit counts
#print axioms lineSteps_law
#print axioms lineGrid_eq
#print axioms lineGrid_law
#print axioms unit_site_idx
#print axioms unitMax_nonneg
#print axioms unitMax_bound
#print axioms unitMax_le
#print axioms BestPath.le_unitMax
#print axioms measurable_unitMax
#print axioms unitMax_integrable
#print axioms MassClose.unit_restrict
#print axioms StepControl.unit_budget
#print axioms BestPath.unit_physical
#print axioms unit_drift_second
#print axioms unit_lattice_second
#print axioms UnitMoment.mono
#print axioms unit_limit
#print axioms price_unit

-- The boundary and the mean
#print axioms lineFlank_meas
#print axioms lineFlank_rate
#print axioms lineMiss_bracket
#print axioms BestPath.unit_subset
#print axioms line_charge
#print axioms line_boundary
#print axioms latticePsi_mem
#print axioms line_expectation
#print axioms line_mean
#print axioms priceMesh_pos
#print axioms priceMesh_cube
#print axioms priceTilt_scale
#print axioms leastBins_dilation
#print axioms gaussBins_line
#print axioms price_grid_law
#print axioms price_scale

-- Signed prices and flagged windows
#print axioms CountWindow.price_attained
#print axioms CountWindow.sample_bins
#print axioms CountWindow.price_sandwich_of_step
#print axioms CountWindow.price_sandwich
#print axioms price_weighted_lln
#print axioms price_weighted_flags
#print axioms CountExperiment.price_failure
#print axioms price_weighted_good
#print axioms CountExperiment.price_mean_bounds
#print axioms CountExperiment.price_accurate_of_bounds
#print axioms price_windows

-- The global argument
#print axioms GuardedCover.price_bracket
#print axioms GuardedCover.price_bound
#print axioms price_spread_sum
#print axioms price_cover
#print axioms price_count_close
#print axioms price_sample_regime
#print axioms ratio_of_spread
#print axioms lineBins_mean_antitone
#print axioms price_gap_finite
#print axioms price_spread
#print axioms reflected_ratio_two
#print axioms quadratic_ratio_two
#print axioms quadratic_ratio_three_fifths
