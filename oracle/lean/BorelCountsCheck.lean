import BorelCounts

/-! Axiom audit for the Borel law. -/

#print axioms OracleCount.hasSum_borelMass
#print axioms OracleCount.renewal_identity
#print axioms OracleCount.renewal_unique
#print axioms OracleCount.borel_mean_infinite
#print axioms OracleCount.return_prob
#print axioms OracleCount.first_return_prob
#print axioms OracleCount.return_list_prob
#print axioms OracleCount.first_return_pi
#print axioms OracleCount.dev_prob
#print axioms OracleCount.setGaps_insert
#print axioms OracleCount.setGaps_erase
#print axioms OracleCount.setGaps_dist
#print axioms OracleCount.fitLoss_split
#print axioms OracleCount.MarkedMin.no_contact
#print axioms OracleCount.MarkedMin.no_contact_neg
#print axioms OracleCount.MarkedMin.contact_rank
#print axioms OracleCount.MarkedMin.contact_rank_linear
#print axioms OracleCount.NearFit.contact_gap
#print axioms OracleCount.exists_markedMin
#print axioms OracleCount.near_sizes
#print axioms OracleCount.MarkedMin.approx
#print axioms OracleCount.oracleCounts_eq
#print axioms OracleCount.mem_limitCounts_iff
#print axioms OracleCount.near_time_majorant
#print axioms OracleCount.FitData.block_compare
#print axioms OracleCount.rank_deviation
#print axioms OracleCount.MarkedMin.fitData
#print axioms OracleCount.badSample_prob
#print axioms OracleCount.MarkedMin.size_deviation
#print axioms OracleCount.marked_lower
#print axioms OracleCount.borel_law
#print axioms OracleCount.borel_law_near
#print axioms OracleCount.borel_law_variation
#check @OracleCount.borel_law
#check @OracleCount.borel_law_near
#check @OracleCount.borel_law_variation
#check @OracleCount.hasSum_borelMass
#check @OracleCount.first_return_prob
#check @OracleCount.near_time_majorant
#check @OracleCount.near_sizes
