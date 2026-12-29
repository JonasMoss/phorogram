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
#check stable_width
#check stable_near_budget
#check mark_rare
#check stable_triples
#print shortControl
#check stable_short
#print farGap
#print StableFar
#check noJump_iff_stableFar
#check stable_micro
#check jump_micro
#check jump_micro_limit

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

-- Width distribution
#print axioms stable_width_depth
#print axioms stable_width_cells
#print axioms Route.stable_width_bound
#print axioms Route.stable_bridge_energy
#print axioms Route.stable_contact_energy
#print axioms Route.stable_width_contact
#print axioms stable_width_coupling
#print axioms widthPeak_nonneg
#print axioms widthPeak_le
#print axioms le_widthPeak
#print axioms turnNear.le_widthPeak
#print axioms widthPeak_measurable
#print axioms widthPeak_congr
#print axioms widthPeak_law
#print axioms stable_width_root
#print axioms stable_width_integral
#print axioms stable_width_peak
#print axioms stable_width

-- Summing over marked paths
#print axioms measurable_slopeTrace
#print axioms slopeTrace_indep
#print axioms slopeTrace_law
#print axioms slopeTrace_edge
#print axioms stable_slope_interval
#print axioms stable_slope_conditional
#print axioms measurableSet_slope_window
#print axioms stable_slope
#print axioms markWidth_pos
#print axioms markMass_pos
#print axioms markBound_pos
#print axioms BestPath.mark_split
#print axioms markBound_turn
#print axioms markBound_step
#print axioms markBound_prod
#print axioms markBoost_pos
#print axioms markBoost_sum
#print axioms mark_union
#print axioms markBudget_ge
#print axioms mark_pow
#print axioms mark_cost
#print axioms mark_event
#print axioms mark_rare

-- Log-width budgets
#print axioms markBudget_dyadic
#print axioms stable_budget_of_width
#print axioms stable_budget
#print axioms signed_cost
#print axioms stable_negative_count
#print axioms stable_signed
#print axioms stable_budget_tail
#print axioms stable_signed_budget_of_budget
#print axioms stable_signed_budget
#print axioms stable_near_count
#print axioms stable_near_budget_of_budget
#print axioms stable_near_budget

-- Pruning near optimizers
#print axioms Route.subcount
#print axioms turnNear.prune
#print axioms prune_triple
#print axioms mark_long
#print axioms mark_chord
#print axioms nearKnots_bound
#print axioms badTriple_bound
#print axioms badTriple_mark
#print axioms turnNear.triples
#print axioms stable_triples

-- Short and long stretches
#print axioms route_count_detour
#print axioms turnNear.mono
#print axioms Route.turnNear_of_best
#print axioms shortControl.near
#print axioms shortControl.far
#print axioms measurableSet_best_near_pair
#print axioms measurableSet_farGap
#print axioms stable_short
#print axioms StableFar.stableWindow
#print axioms stable_block_window
#print axioms NoJump.stableFar
#print axioms noJump_iff_stableFar

-- A single-bin tolerance and the price scale
#print axioms turnNear.micro_missed
#print axioms turnNear.micro_count
#print axioms stable_micro
#print axioms jump_micro
#print axioms jump_micro_limit
