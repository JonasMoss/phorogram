import GridCounts.GaussPlain
import GridCounts.GMomentExample

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§5, Step 2. Includes the two second moment bounds and (5.3). -/

open OracleCount.GridCone

#check normalProduct_tv
#check gauss_cell_bound
#check WindowGrid
#check WindowGaussian.grid_law
#check driftPath
#check latticeLaw
#check gaussError
#check WindowGaussian.grid_tv
#check WindowGaussian.scaled_grid_tv
#check reflected_plain_tv
#check GridComparison
#check ReflectedGridTV
#check reflected_grid_tv
#check quadratic_gauss_grid
#check quadratic_grid_tv_both
#check gaussBins
#check binMoment
#check MeanBracket
#check mean_bracket
#check ReflectedGridTV.means
#check moment_bridge
#check moment_fee
#check drift_second
#check lattice_second
#check WindowMeans
#check uniform_window_means
#check ReflectedMeans
#check reflected_means
#check quadratic_means_both

-- Independent normal laws and total variation
#print axioms normal_sqrt_product
#print axioms normal_affinity
#print axioms normal_affinity_bound
#print axioms instIsProbabilityMeasureForallFinRealNormalProduct
#print axioms normalDensity_nonneg
#print axioms measurable_normalDensity
#print axioms normalDensity_integrable
#print axioms normalProduct_eq_withDensity
#print axioms normalProduct_apply
#print axioms normalProduct_affinity
#print axioms density_tv
#print axioms affinity_prod_bound
#print axioms normalProduct_tv
#print axioms normalProduct_map_scale
#print axioms normalProduct_scale

-- Grid increments, drift and path values
#print axioms gauss_cell_pointwise
#print axioms gauss_cell_bound
#print axioms measurable_gridIncrements
#print axioms WindowGaussian.grid_law
#print axioms WindowGrid.increasing
#print axioms WindowGrid.size
#print axioms measurable_gridPath
#print axioms measurable_driftPath
#print axioms gridPath_smul
#print axioms WindowGaussian.driftPath_ae
#print axioms gauss_increment_tv
#print axioms latticeLaw_probability
#print axioms WindowGaussian.grid_tv
#print axioms latticeLaw_scale
#print axioms WindowGaussian.scaled_grid_tv

-- Limit on interior windows and quadratic examples
#print axioms gauss_grid_rate
#print axioms step_support
#print axioms gauss_cut_slope
#print axioms gauss_zero_limit
#print axioms gauss_tolerance
#print axioms uniform_grid_tv
#print axioms reflected_grid_tv
#print axioms reflected_plain_tv
#print axioms quadratic_gauss_grid
#print axioms quadratic_grid_tv
#print axioms quadratic_grid_tv_both

-- Optimal counts, rescaling and moments
#print axioms fee_scale_slope
#print axioms pathCost_scale_slope
#print axioms bestPath_scale_slope
#print axioms fee_path_price
#print axioms BestPath.count_antitone
#print axioms slope_ratio_lt_two
#print axioms BestPath.scale_count_pos
#print axioms BestPath.scale_count_neg
#print axioms leastBins_attained
#print axioms measurable_leastBins
#print axioms readGrid_knot
#print axioms readGrid_smul
#print axioms measurable_grid_fee
#print axioms grid_sites
#print axioms optimalCounts_scale
#print axioms gaussBins_nonneg
#print axioms measurable_gaussBins
#print axioms gaussBins_integrable
#print axioms gaussBins_antitone
#print axioms gaussBins_scale
#print axioms gauss_mean
#print axioms binMoment_antitone
#print axioms binMoment_scale
#print axioms binMoment_tv
#print axioms mean_bracket
#print axioms WindowGrid.read
#print axioms GridComparison.means
#print axioms ReflectedGridTV.means

-- Bridge correction and Gaussian count in physical units
#print axioms WindowGrid.coord
#print axioms WindowGrid.width
#print axioms WindowGrid.surj
#print axioms WindowGrid.length_bound
#print axioms WindowGrid.bin_bound
#print axioms measurableSet_normalBox
#print axioms normal_abs_tail
#print axioms normalBox_tail
#print axioms moment_tail
#print axioms moment_clock
#print axioms moment_clock_scaled
#print axioms moment_bridge_mass
#print axioms moment_bridge
#print axioms BestPath.fee_of_linear
#print axioms WindowGrid.centred
#print axioms BestPath.leastBins_le
#print axioms moment_fee
#print axioms WindowGaussian.drift_law
#print axioms WindowGrid.cells_le
#print axioms moment_transfer
#print axioms moment_mesh
#print axioms drift_second

-- Comparison on a box and centered lattice moment
#print axioms moment_ratio
#print axioms normalProduct_setIntegral
#print axioms moment_compare_set
#print axioms moment_compare
#print axioms moment_cells
#print axioms moment_box_rate
#print axioms lattice_second

-- Uniform mean comparisons
#print axioms tv_to_means
#print axioms uniform_window_means
#print axioms reflected_means
#print axioms quadratic_means
#print axioms quadratic_means_both
