import GridCounts

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§1 and §5, Theorem 1 for the reflected pilot on polynomial grids. -/

open OracleCount.GridCone

#check WindowAccurate
#check CountWindow.count_attained
#check ratio_windows
#check GuardedCover.ratio_bound
#check CountClose
#check reflected_count_close
#check oracle_count_lower
#check RatioOne
#check reflected_ratio_one
#check reflected_ratio_measurable
#check SampleRegime.gridFit_pair_exists
#check quadratic_ratio_one
#check quadratic_ratio_five_twelfths

-- The physical Gaussian minimizer
#print axioms CentredOn.fee_eq_histogram
#print axioms BestPath.histogram_of_centred
#print axioms BestPath.step_unscale
#print axioms latticeSites_eq_of_mem
#print axioms CountWindow.count_attained
#print axioms CountWindow.gap

-- The common reference and all tied window fits
#print axioms ratio_outer
#print axioms ratio_markov
#print axioms ratio_weighted_lln
#print axioms CountExperiment.mean_error
#print axioms CountExperiment.gap_tail
#print axioms CountExperiment.accurate_of_bounds
#print axioms CountExperiment.accurate
#print axioms ratio_windows

-- From the tiled cover to the ratio and example
#print axioms GuardedCover.ratio_bound
#print axioms ratio_cover
#print axioms SampleRegime.gridFit_pair_exists
#print axioms measurableSet_ratio_bad
#print axioms oracle_count_lower
#print axioms CountClose.ratioOne
#print axioms reflected_count_close
#print axioms ratio_sample_regime
#print axioms reflected_ratio_one
#print axioms reflected_ratio_measurable
#print axioms quadratic_ratio_one
#print axioms quadratic_ratio_five_twelfths
