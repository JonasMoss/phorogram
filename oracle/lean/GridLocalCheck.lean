import GridCounts.LocalSingleFixed
import GridCounts.LocalExample
import GridCounts.LocalReflected
import GridCounts.LocalDisintegration

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md, §4. -/

open OracleCount.GridCone

#check local_tv
#check local_pair_tv
#check fixed_local_windows
#check SeparatedWindows
#check LocalCutoff
#check cutSlopes
#check idealGap
#check gaussian_local_bound
#check gaussian_local_windows
#check quadratic_local_windows
#check reflected_cutoff_error
#check idealGap.paths
#check gaussian_window_coupling
#check local_path_transfer
#check singleGap.disintegrate

-- Window records and Poisson comparison
#print axioms OracleCount.atom_peak
#print axioms local_atom
#print axioms local_atom_all
#print axioms measurable_localRecord
#print axioms localRecord_total
#print axioms localRecord_outside
#print axioms localRecord_pair_law
#print axioms localRecord_pair_factor
#print axioms localRecord_factor
#print axioms local_stratum_le
#print axioms local_domination
#print axioms local_tv
#print axioms measurable_windowPair
#print axioms poissonPair_prob
#print axioms local_pair_tv
#print axioms local_fixed_slopes

-- Outside observations and conditional comparison
#print axioms measurable_splice
#print axioms outside_ne_zero
#print axioms outside_probability
#print axioms outside_ae
#print axioms splice_one_preserving
#print axioms splice_preserving
#print axioms localRecord_splice
#print axioms splice_record
#print axioms jointGap.marginal
#print axioms local_prod_right
#print axioms local_prod_left
#print axioms local_ideal
#print axioms local_proxy
#print axioms idealGap.map
#print axioms local_test_integrable
#print axioms integral_refresh
#print axioms integral_refresh_one
#print axioms local_weight_l1
#print axioms local_weight_error
#print axioms local_weight_compare
#print axioms measurable_scoreSum
#print axioms scoreSum_update
#print axioms slide_sum_one
#print axioms local_telescope_one
#print axioms local_telescope
#print axioms shared_count
#print axioms scoreSum_refresh
#print axioms splice_refresh
#print axioms shared_shift
#print axioms slide_sum
#print axioms conditional_shift
#print axioms score_proxy

-- Second moments and the finite bound
#print axioms inside_score_variance
#print axioms inside_slope_variance
#print axioms local_copy_sq
#print axioms inside_slope_copy_sq
#print axioms fill_increment_variance
#print axioms local_center_abs
#print axioms fill_change_sum
#print axioms fill_change_bound
#print axioms localGaussianScore_eq
#print axioms measurable_localGaussianScore
#print axioms localGaussianScore_le
#print axioms gaussian_inside_copy_sq
#print axioms localGaussianScore_sq_le
#print axioms localGaussianScore_moment
#print axioms outside_le_volume
#print axioms localGaussianScore_outside_moment
#print axioms gaussian_fill_change_bound
#print axioms countIn_iid
#print axioms shiftCost_bound
#print axioms local_scores
#print axioms localError_mono
#print axioms localError_tendsto

-- Gaussian smoothing and uniform limits
#print axioms gaussian_curve_deriv
#print axioms gaussian_curve_bounds
#print axioms gaussian_curve_segment
#print axioms outside_extract
#print axioms outside_score_interval
#print axioms has_slide_segment
#print axioms gaussian_score_slides
#print axioms densLaw_le_volume
#print axioms local_window_mass
#print axioms local_geometry
#print axioms smooth_local_cutoff
#print axioms gaussian_local_bound
#print axioms fixed_local_windows
#print axioms local_bandwidth
#print axioms gaussian_local_windows
#print axioms quadratic_local_windows

-- Reflected images and cutoff error
#print axioms imageSlope_score
#print axioms imageSlope_deriv
#print axioms imageSlope_local_bound
#print axioms imageSlope_summable
#print axioms reflected_images_deriv
#print axioms imageSlope_tail
#print axioms imageSlope_tail_pair
#print axioms local_image_tail
#print axioms local_tail_limit
#print axioms reflected_cutoff_bound
#print axioms reflected_cutoff_error

-- Path kernels and agreement
#print axioms local_common_mass
#print axioms local_coupling
#print axioms local_kernel_gap
#print axioms local_parallel
#print axioms local_path_gap
#print axioms idealGap.paths
#print axioms idealGap.single
#print axioms measurable_cutSlope
#print axioms gaussian_single_window
#print axioms fixed_single_bound
#print axioms fixed_single_window
#print axioms singleGap.coupling
#print axioms gaussian_window_coupling
#print axioms local_path_transfer
#print axioms singleGap.disintegrate
