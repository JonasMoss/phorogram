import GridCounts

/-! Statements and axiom checks for oracle/notes/ratio-one-general.md,
§8. Partial results towards the zero-price stability criterion. -/

open OracleCount.GridCone

#check splitEvent_sum
#check stable_cover
#print crossBins
#print refinedSites
#check stable_geometry
#print disputedTurn
#check turnEvent_small
#print localDisputed
#check stable_local

-- Selection at one site
#print axioms splitShell_congr
#print axioms splitUsed_congr
#print axioms split_fee_identity
#print axioms BestPath.split_exterior
#print axioms splitShell_fiber
#print axioms measurableSet_splitUsed
#print axioms measurableSet_splitShell
#print axioms splitShell_of_optimal

-- Gaussian comparison
#print axioms stable_weighted_shell
#print axioms stable_fiber_integral
#print axioms stable_fiber_compare
#print axioms stableShift_measurable
#print axioms stable_density
#print axioms stable_gaussian_tail
#print axioms stable_two_tail
#print axioms stable_gaussian_cutoff
#print axioms stable_gaussian_exp
#print axioms stable_gaussian

-- Uniform shell bound
#print axioms stableGrid_card
#print axioms stable_mean
#print axioms stable_charge
#print axioms stable_cutoff
#print axioms stable_scale_tail
#print axioms stable_scale
#print axioms stable_large_scale
#print axioms stable_read
#print axioms splitShell_prob
#print axioms measurableSet_splitEvent
#print axioms splitEvent_sum
#print axioms activeSites_tail
#print axioms splitEvent_cover
#print axioms stable_cover

-- Crossing and nested edges
#print axioms edgeExcess_nonneg
#print axioms Route.edgeExcess_sum
#print axioms Route.edgeExcess_bound
#print axioms splitGain_symm
#print axioms crossGain_symm
#print axioms fee_splitGain
#print axioms fee_crossGain
#print axioms splitGain_deficit
#print axioms crossGain_high
#print axioms crossGain_far
#print axioms Route.edgeExcess_zero
#print axioms edgeTurn_chord
#print axioms edgeTurn_cross
#print axioms edgeExcess_split
#print axioms edgeExcess_swap
#print axioms edgeExcess_cross
#print axioms nestedCross.excess
#print axioms cross_band_left
#print axioms cross_band_right
#print axioms mem_crossBins
#print axioms crossesEdge.charge
#print axioms crossBins_bound

-- Refinements
#print axioms splitPotential_edge
#print axioms splitPotential_ends
#print axioms splitSurplus_path
#print axioms mem_refinedSites
#print axioms Route.refineInterval_eq
#print axioms Route.refine_unique
#print axioms Route.refine_disjoint
#print axioms refine_excess
#print axioms BestPath.splitSurplus_nonneg
#print axioms refineCharge_segment
#print axioms refineCharge_total
#print axioms refinedSites_card
#print axioms stable_geometry

-- Packing and disputed turns
#print axioms stableShift_add
#print axioms stable_pack_disjoint
#print axioms stable_pack_mass
#print axioms stable_pack
#print axioms disputedTurn_congr
#print axioms measurableSet_disputedTurn
#print axioms turn_fee_drop
#print axioms Route.turn_cost_same
#print axioms Route.turn_cost_drop
#print axioms turnNear.le
#print axioms disputedTurn_shift
#print axioms disputedTurn_prob
#print axioms measurableSet_turnEvent
#print axioms turnEvent_sum
#print axioms turnEvent_small

-- Splicing between common knots
#print axioms edgeExcess_segment
#print axioms Route.optimum_segment
#print axioms Route.optimum_cost
#print axioms splice_excess
#print axioms splice_turnNear
#print axioms splice_disputed_opt
#print axioms splice_disputed_alt
#print axioms mem_localDisputed
#print axioms localSpan_card
#print axioms localSpan_bound
#print axioms localDisputed_charge
#print axioms localDisputed_covered
#print axioms localDisputed_opt
#print axioms localDisputed_alt
#print axioms stable_turn_cover
#print axioms stable_local
