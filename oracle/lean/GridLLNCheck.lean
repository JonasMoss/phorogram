import GridCounts

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§5, Step 4. Both pilot rules use the same family of conditional paths. -/

open OracleCount.GridCone

#check CountWindow
#check CountWindow.count
#check CountExperiment
#check CountExperiment.fluctuation_eq
#check CountExperiment.finite_bound
#check WindowLLN
#check window_lln
#check WindowRisk
#check WindowLLN.limsup
#check lln_bad_fits
#check lln_reflected_flags
#check CountExperiment.bad_gaussian
#check GuardedCover.Tiled.count_windows
#check quadratic_lln_block

-- Reused moment and grid estimates
#print axioms linear_bias
#print axioms mean_bounded
#print axioms mean_tail
#print axioms log_grid_limit
#print axioms log_grid_regime
#print axioms log_grid_small
#print axioms drift_second_of_rates

-- The statistic and slope hypotheses
#print axioms LLNGrid.regime
#print axioms LLNGrid.omega_limit
#print axioms LLNGrid.small_price
#print axioms lln_grid_of_tie
#print axioms CountWindow.count_nonneg
#print axioms CountWindow.count_le
#print axioms CountWindow.near
#print axioms CountWindow.measurable_count
#print axioms CountWindow.integral_count_pow
#print axioms lln_fixed_slopes
#print axioms lln_reflected_slopes
#print axioms lln_moment

-- The joint law and the distant pairs
#print axioms jointStepKernel_markov
#print axioms jointStepData_prob
#print axioms jointStepData_sample
#print axioms jointStepData_window
#print axioms jointStepData_pair
#print axioms measurable_centered
#print axioms integrable_score_slice
#print axioms abs_centered_le
#print axioms integrable_centered
#print axioms integral_centered
#print axioms integral_centered_snd
#print axioms idealGap.centered_pair
#print axioms count_experiments
#print axioms CountExperiment.sample
#print axioms CountExperiment.window
#print axioms CountExperiment.far

-- Clipping, packing and the probability bound
#print axioms centered_clip_bounds
#print axioms lln_near_card
#print axioms lln_near_share
#print axioms lln_average_sq
#print axioms lln_average
#print axioms lln_average_packed
#print axioms lln_average_l1
#print axioms lln_average_transfer
#print axioms CountExperiment.clip_bounds
#print axioms CountExperiment.finite_bound
#print axioms lln_parameters
#print axioms lln_limit
#print axioms window_lln
#print axioms CountExperiment.fluctuation_eq
#print axioms WindowLLN.limsup

-- Exceptional windows
#print axioms lln_share
#print axioms lln_price_flags
#print axioms lln_reflected_flags
#print axioms lln_bad_windows
#print axioms lln_bad_budget
#print axioms lln_bad_fits
#print axioms CountExperiment.bad_gaussian
#print axioms CountExperiment.bad_gaussian_share

-- Adjacent windows on the global lattice
#print axioms lln_geometry_limit
#print axioms lln_geometry
#print axioms SampleWindow.count_window
#print axioms GuardedCover.Tiled.count_windows
#print axioms lln_power_grid
#print axioms quadratic_window_lln
#print axioms quadratic_lln_block
