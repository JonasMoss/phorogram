import GridCounts.PathIncrements
import GridCounts.PathDomination
import GridCounts.PathPair
import GridCounts.PathExample

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§4, Gaussian approximation and (4.1), and §5, transfer of moments. -/

open OracleCount.GridCone

#check windowPath
#check WindowError
#check WindowGaussian
#check WindowGaussian.increment_law
#check WindowGaussian.increments
#check StrongWindow
#check poisson_path_bound
#check poisson_path_uniform
#check WindowAgreement
#check PilotWindow
#check pilot_path_uniform
#check idealGap.path_pair
#check quadratic_path_window
#check StrongWindow.sample_moment

-- Restrict the empirical coupling with the strict-left convention.
#print axioms measurableSet_pathMiss
#print axioms path_mass
#print axioms path_count
#print axioms windowPath_eq
#print axioms measurable_pathScale
#print axioms bridgeVector_ae
#print axioms bridge_scale_eq
#print axioms bridge_window_eq
#print axioms bridge_window_miss
#print axioms path_empirical_joint

-- Compare and complete the two marginals.
#print axioms path_normal_dom
#print axioms windowIncrement_memLp
#print axioms pathEndpoint_gaussian
#print axioms windowIncrement_cov
#print axioms pathEndpoint_law
#print axioms pathResidual_meas
#print axioms pathResidual_orthogonal
#print axioms pathResidual_indep
#print axioms path_bridge_domination
#print axioms path_poisson_dom
#print axioms path_completion
#print axioms path_clock_zero
#print axioms path_bridge_scaled
#print axioms path_comparison

-- Recover a continuous path and identify its law.
#print axioms path_gaussian_meas
#print axioms path_gaussian
#print axioms PathGaussian.increment_law
#print axioms PathGaussian.increments
#print axioms path_dense
#print axioms path_lift
#print axioms path_dense_bound
#print axioms path_continuous
#print axioms path_recover
#print axioms path_window_comparison
#print axioms WindowGaussian.starts_zero
#print axioms WindowGaussian.increment_law
#print axioms WindowGaussian.increments

-- Rates, agreement and transfer.
#print axioms path_scale_tendsto
#print axioms path_rate_uniform
#print axioms poisson_path_bound
#print axioms poisson_path_uniform
#print axioms pilot_path_uniform
#print axioms StrongWindow.record_law
#print axioms idealGap.path_pair
#print axioms quadratic_path_window
#print axioms StrongWindow.sample_path_dom
#print axioms StrongWindow.sample_moment
