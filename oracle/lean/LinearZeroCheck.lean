import LinearZero

/-! For the density `2x` the best histogram is almost surely unique. The statement is in
`LinearZero/Interface.lean`. -/

open LinearZero

#check (ramp_unique : RampUnique)
#print axioms ramp_unique

/-! Finite samples, including exceptional ties. The graph lemmas here use the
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

/-! The network and the rational generator, with the layout constructed
from the sample itself. -/

#print axioms Scan.floor_div_sqrt
#print axioms Scan.passes_finite
#print axioms Scan.Q.records_real
#print axioms Scan.Q.edges_real
#print axioms Scan.Q.toEdge_bijective
#print axioms Scan.Q.generated
#print axioms Cone.Graph.Run.valid_iff_mid
#print axioms Cone.Graph.Run.pack_exact
#print axioms Cone.Graph.Run.unpack_exact
#print axioms Cone.Graph.Table.edge_bound
#print axioms Cone.Graph.Table.edge_rational
#print axioms Cone.Graph.Table.reduction
#print axioms Cone.Graph.Table.closed_tests
#print axioms Cone.Graph.Table.value_le_iff
#print axioms Cone.Graph.Table.value_gt_iff
#print axioms Cone.Graph.Table.certified_iff

/-! Approximation and the block scan. -/

#print axioms Approx.certified
#print axioms Approx.rational_witness
#print axioms Approx.Run.budget
#print axioms Approx.Data.certified
#print axioms Approx.Data.free
#print axioms Batch.block

/-! Probability, transport and adaptive tests. The general reductions
take a separation hypothesis, discharged below for the ramp. -/

#print axioms GapMove.transport
#print axioms GapMove.lipschitz
#print axioms GapMove.quadratic
#print axioms GapMove.curvature
#print axioms GapIntegral.product_probability
#print axioms GapIntegral.ramp_test_probability
#print axioms GapIntegral.rejection_probability
#print axioms GapIntegral.ae_eventually_pass
#print axioms GapIntegral.expected_additional_cost
#print axioms GapIntegral.Candidate.splice
#print axioms GapIntegral.candidate_of_fixed
#print axioms GapIntegral.marked_common
#print axioms GapIntegral.negative_level
#print axioms GapIntegral.large_slope
#print axioms GapIntegral.pass_edges
#print axioms GapIntegral.separated_probability
#print axioms GapIntegral.robust_count
#print axioms GapIntegral.gap_probability
#print axioms GapIntegral.exact_of_pass

/-! Force separation, the near-tie bound and the resulting exact counts. -/

#print axioms GapIntegral.attain_composition
#print axioms GapIntegral.Minimum.occupied
#print axioms GapIntegral.rank_levels_close_local
#print axioms GapIntegral.gain_split
#print axioms GapIntegral.of_aligned
#print axioms GapIntegral.local_force_separation
#print axioms GapIntegral.force_separation
#print axioms GapIntegral.nearTie_probability
#print axioms GapIntegral.nearTie_polynomial
#print axioms GapIntegral.certified_probe
#print axioms GapIntegral.ae_eventually_exact

/-! At the rational tie, the two optimal placements already have different
forces before any exchange. Both coordinates can detect the tie. -/

open FreeCuts RationalTie GapIntegral in
example :
    slope sample 0 one = -7/16 ∧ slope sample 1 one = 0 ∧
    slope sample 0 two = 0 ∧ slope sample 1 two = -39/25 := by
  have h₁ := jump (n := 2) (by decide) (u := []) one_partition
  have h₂ := jump (n := 2) (by decide) (u := [(0,0)]) two_partition
  norm_num [GapIntegral.slope, GapMove.work, sample, one, two, h₁, h₂, level, height]
