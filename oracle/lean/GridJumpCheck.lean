import GridCounts

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§§1 and 8. All implications and estimates here are unconditional.
Whether the equivalent criteria for (J) hold remains open. -/

open OracleCount.GridCone

#print NoJump
#check noJump_iff_limsup
#check noJump_iff_equicontinuousAt
#check jump_modulus
#check jump_relative
#print WindowNoJump
#check noJump_iff_window
#print nearGap
#print NearNoJump
#check noJump_iff_near
#check jump_lln
#print StableWindow
#check noJump_iff_stableWindow
#check NoJump.near_uniform

-- Moment and regularity of the intensity
#print axioms jump_second_cells
#print axioms jump_second
#print axioms latticePsi_bounded
#print axioms lineBins_jointly_constant
#print axioms lineBins_mean_joint
#print axioms lineBins_locally_constant
#print axioms lineBins_mean_continuous
#print axioms lineBins_mean_uniform
#print axioms latticePsi_regular
#print axioms latticePsi_fixed_limit
#print axioms latticePsi_gap_bounds
#print axioms noJump_iff_limsup
#print axioms latticePsi_joint
#print axioms noJump_iff_equicontinuousAt

-- Small relative prices
#print axioms line_tie_volume
#print axioms jump_site_index
#print axioms jump_readGrid
#print axioms jump_shift
#print axioms measurable_jumpTies
#print axioms integrable_jumpTies
#print axioms jumpTies_nonneg
#print axioms jump_tie_site
#print axioms jump_tie_mean
#print axioms jump_tie_scale
#print axioms Route.longBins_width
#print axioms jump_path
#print axioms jump_units
#print axioms jump_truncate
#print axioms jump_finite
#print axioms jump_estimate
#print axioms jump_rate_cube
#print axioms jump_modulus
#print axioms jump_relative

-- Fixed windows and near minimizers
#print axioms lineBinsGap_nonneg
#print axioms measurable_lineBinsGap
#print axioms integrable_lineBinsGap
#print axioms lineBinsGap_mean
#print axioms lineBinsGap_markov
#print axioms lineBinsGap_control
#print axioms jump_window_length
#print axioms NoJump.window
#print axioms noJump_of_window
#print axioms WindowNoJump.noJump
#print axioms noJump_iff_window
#print axioms nearGap_of_lineBinsGap
#print axioms lineBinsGap_of_nearGap
#print axioms measurableSet_lineNearCount
#print axioms measurableSet_nearGap
#print axioms linePrice_window
#print axioms WindowNoJump.near
#print axioms lineBinsGap_tail
#print axioms noJump_of_near
#print axioms NearNoJump.window
#print axioms noJump_iff_near

-- Concentration on long windows
#print axioms lineSteps_indep
#print axioms jumpBlock_law
#print axioms jumpBlock_indep
#print axioms integrable_jumpHalf
#print axioms jump_half_boundary
#print axioms jump_discrepancy_law
#print axioms jumpHalf_split
#print axioms jump_split
#print axioms jump_sum_bound
#print axioms jumpBlock_integrable
#print axioms jump_sum
#print axioms jump_deviation
#print axioms jump_deviation_gap
#print axioms jump_lln
#print axioms jump_lln_gap

-- Positive probability of stability
#print axioms NoJump.near_uniform
#print axioms NoJump.stableWindow
#print axioms jump_witness
#print axioms StableWindow.noJump
#print axioms noJump_iff_stableWindow
