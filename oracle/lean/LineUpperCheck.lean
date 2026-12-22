module

import LineUpper

/-! Axiom audit for the counts on the line. -/

-- Definitions
#print axioms OracleCount.lineCounts_range
#print axioms OracleCount.upperMean_le
#print axioms OracleCount.lintegral_le_upperMean
#print axioms OracleCount.measure_ge_le
-- A. Local upper bound
#print axioms OracleCount.interval_upper
#print axioms OracleCount.local_upper
#print axioms OracleCount.local_upper_starts
-- B. o(n)
#print axioms OracleCount.LineH1.sublinear
-- C. Heavy tails
#print axioms OracleCount.TailGen.upper
#print axioms OracleCount.power_upper
#print axioms OracleCount.log_upper
#print axioms OracleCount.ladder_upper
#print axioms OracleCount.power_order
#print axioms OracleCount.log_order
#print axioms OracleCount.ladder_order
-- D. Order n^{2/3}
#print axioms OracleCount.MomentTail.upper
#print axioms OracleCount.LineH1.lower
#print axioms OracleCount.LineH1.lower_mean
#print axioms OracleCount.LineH1.order
#print axioms OracleCount.LineH1.order_bounded
#print axioms OracleCount.normal_order
#print axioms OracleCount.cauchy_order
#print axioms OracleCount.power_order_light
