import LinearZero

/-! For the density `2x` the best histogram is almost surely unique. The statement is in
`LinearZero/Interface.lean`. -/

open LinearZero

#check (ramp_unique : RampUnique)
#print axioms ramp_unique

/-! Finite samples, including exceptional ties. The last group uses the
explicit local model assumptions in `Cone.Graph.Layout`. -/

#print axioms FreeCuts.closed_reachWith
#print axioms FreeCuts.IsOptimal.small_price
#print axioms Scan.exclude
#print axioms Scan.coverage
#print axioms Scan.records_card
#print axioms Scan.optimal_iff
#print axioms Scan.sharp_iff
#print axioms RationalTie.tie
#print axioms Cone.Model.dual_iff
#print axioms Cone.Model.paid_iff
#print axioms Cone.Graph.flow_iff
#print axioms Cone.Graph.assemble
#print axioms Cone.Graph.layout_one_iff
#print axioms Cone.Graph.two_iff
#print axioms Cone.Graph.min_le_iff
#print axioms Cone.Graph.le_max_iff
#print axioms Cone.Graph.outer_iff
