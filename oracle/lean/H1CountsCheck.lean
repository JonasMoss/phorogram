import H1Counts

/-! Axiom audit for the counts of H¹ densities. -/

-- Definitions and agreement
#print axioms OracleCount.h1_iff
#print axioms OracleCount.h1_of_contDiff
#print axioms OracleCount.loCount_least
#print axioms OracleCount.hiCount_greatest
#print axioms OracleCount.H1Density.prob
#print axioms OracleCount.H1Density.counts_measurable
#print axioms OracleCount.H1Density.counts_integrable
#print axioms OracleCount.density_h1
#print axioms OracleCount.linear_law
#print axioms OracleCount.linear_counts
-- Upper bound
#print axioms OracleCount.Dens.majorant
#print axioms OracleCount.h1_upper
-- Lower bound
#print axioms OracleCount.few_crossings
#print axioms OracleCount.block_off
#print axioms OracleCount.Dens.exists_calm
#print axioms OracleCount.Dens.lower
#print axioms OracleCount.h1_lower_probability
#print axioms OracleCount.h1_lower_expectation
#print axioms OracleCount.h1_lower_of_slope
-- Main theorem
#print axioms OracleCount.h1_count_order

#check @OracleCount.h1_count_order
#print OracleCount.H1Density
