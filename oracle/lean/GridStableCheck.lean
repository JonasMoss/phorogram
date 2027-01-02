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
#print commonTurns
#check stable_anchor
#print commonWideTurns
#check stable_wide
#check stable_wide_window
#print missedTurn
#check stable_variation
#check Route.missedTurn_secants
#check stable_subset_variation
#check stable_delete
#print insertedKnots
#check stable_insert
#check stable_nested
#check turnNear.prune_zero
#check stable_slopes
#print cappedEnergy
#check stable_energy
#print energyFits
#check stable_energy_reduction
#print StableEnergy
#check StableEnergy.stableWindow
#check StableEnergy.noJump
#print heightOff
#check stable_height
#print sideContact
#check side_bridge
#check side_rare
#check stable_side
#check stable_separation
#print openCross
#print crossingBins
#check stable_crossings
#check stable_cross_both
#print aboveBin
#print orderedKnots
#print orderControl
#check stable_ordered
#print StableOrdered
#check noJump_iff_stableOrdered
#print stripHole
#print stripRun
#print stripStarts
#check stable_strip
#print stripNearSite
#print eraseFail
#check stable_erase
#print eraseCover
#check stable_erase_cover
#print stripKnown
#check stripKnown.moment
#print crowdedBins
#check stable_many
#print BlockSpec
#print BlockSpec.level
#check BlockSpec.shift_prob
#check BlockSpec.mass_recurrence
#check stable_levels
#print boundedStarts
#check stable_bounded
#check Route.bounded_of_endpoints
#check Route.bounded_of_slope
#print boundedControl
#check stable_bounded_both
#print escapeKnots
#print escapeControl
#check stable_escape
#print escapeGap
#print StableEscape
#check noJump_iff_stableEscape
#print closeReturn
#check splice_returns
#print wideOutside
#check stable_wide_outside
#print wideAt
#print returnControl
#check stable_returns
#print returnPair
#print returnOpt
#print returnAlt
#check stable_return_count
#check stable_return_rate
#print rimBins
#print rimKnots
#check stable_rim
#print occupiedCells
#check stable_cell_select
#check cellVisits_moment
#check stable_cell_slope
#print shortRuns
#check stable_long
#print longSpan
#print longExceptions
#check stable_long_return
#check slide_cost_of_error
#print SlideSite
#print slideReady
#check slide_bridge_sum
#check slideTrim_law
#check slideView_move
#print slideHit
#print slideConflict
#check SlidePlan.flag_bound
#check stable_slide_limit
#print slideEligible
#print slideClear
#print slideRival
#print slideKnots
#check stable_slide_knots
#print slideOpt
#print slideAlt
#check stable_slide_return_rate
#check stable_long_slide
#print slidePredict
#check slidePredict_eq
#check returnPair.slope_le
#print isolatedAlt
#print gentleAlt
#check gentleAlt.predict
#check stable_gentle_alt
#check stable_long_isolated
#print FreeSlide
#check slide_cost_of_error_gap
#check stable_slide_return_many
#check stable_isolated_many
#check returnPair.width_le
#print wideStarts
#check stable_wide_starts
#print nearbyAlt
#check stable_long_nearby
#check Route.width_rise
#print riseAt
#print riseControl
#print riseFailures
#check stable_long_rise
#check Route.width_rise_over_tiny
#print PairSlide
#check turnNear.pair_upper
#check PairSlide.exclude
#print pairConflict
#check pairConflict.of_routes
#check SlidePlan.pair_flag
#check stable_pair_shift_many
#check stable_pair_limit
#check pairRoom
#check Route.pair_rise
#print groupAlt
#print groupTest
#check group_count
#check stable_group_many
#print groupControl
#print groupFailures
#check stable_group_match
#print rimAll
#check stable_rim_rate
#check turnNear.prune_tiny
#print highMatch
#print highControl
#check stable_high_match
#check stable_fine_prune
#print ramp
#print rampHeight
#print rampLoss
#check rampLoss_mean
#print rampCells
#check stable_ramp
#print rampFit
#print rampFailures
#check stable_ramp_return
#check rampFit.slope
#print rampRise
#print rampRiseBad
#check stable_ramp_prune
#check stable_ramp_whole
#check stable_ramp_global
#check stable_sparse_budget
#check stable_sparse_pool
#print sparseSel
#check stable_sparse_cluster
#check stable_sparse_enlarge
#check stable_sparse_rate
#print sparseRise
#print sparseRiseBad
#check stable_sparse_prune
#print sparseReturns
#check stable_sparse_separation
#check stable_band_both
#check stable_band_order
#print StableBand
#check noJump_iff_stableBand
#print bridgeField
#print BridgeOpt
#print bridgeClip
#print bridgeRate
#check stable_bridge_clip
#check stable_bridge_uniform
#check stable_bridge_profile
#print bridgeSurplus
#check stable_bridge_order
#print bridgeMatch
#print StableBridge
#check noJump_iff_stableBridge
#print pinsWide
#print widePins
#check stable_pin_sites
#check stable_pin
#print pinValue
#print pinCost
#check stable_pin_price
#check stable_pin_gap
#print pinSuccess
#print StablePins
#check noJump_iff_stablePins
#print pinNext
#print pinToll
#print pinCharge
#check Route.pin_cost_sum
#print pinTail
#check stable_pin_tail
#print pinTailSuccess
#print StablePinTail
#check noJump_iff_stablePinTail
#check sum_toll_cover
#print tollPrefix
#print tollChoices
#print tollFloor
#check Route.toll_drop_sum
#check sum_toll_extend
#print tollSpans
#print tollSpan
#check Route.toll_span_sum
#print tollTail
#check Route.tollTail_error
#check stable_toll_tail
#print tollTailSuccess
#print StableTollTail
#check noJump_iff_stableTollTail
#print tollReturn
#check Route.tollFloor_gt_iff
#check Route.tollFloor_avoid
#check Route.tollSpan_gt_iff
#check Route.tollSpan_avoid
#print returningFamily
#check stable_toll_family
#check stable_toll_rule
#check stable_toll_window
#check stable_toll_sparse
#check stable_toll_atoms
#check stable_toll_rate
#check stable_toll_light
#check stable_toll_short
#check Route.toll_barrier_avoid
#check stable_toll_barriers
#check stable_toll_barrier_rate
#check stable_toll_clip
#check stable_toll_split
#check stable_toll_interior_rate
#check stable_toll_follow_rate
#check Route.toll_follow_step
#check stable_toll_total
#check stable_toll_patch_rate
#check tollPatch.pair
#check stable_toll_starts_rate
#check stable_reveal_plan
#check stable_reveal_rule
#check tollPeakPlan
#check stable_toll_peak_rate
#check tollSurges.bound
#check Route.toll_cross
#check tollRun.span
#check tollRun.pin
#check tollRun.cross
#check stable_toll_run_rate
#check toll_mid_energy
#check toll_mid_cross
#check tollRun.height
#check tollRun.knot_gap
#check tollRun.orientation
#check stable_thick_span
#check stable_thick_near
#check stable_thick
#check stable_toll_bend
#check stable_toll_peak_height
#check stable_toll_narrow
#check stable_toll_run_short
#check stable_toll_middle_rate
#check tollReach.height
#check tollReach.order
#check stable_toll_maximal
#check tollBack.reach_left
#check stable_toll_back_rate
#check Route.toll_local_near
#check stable_toll_sweep
#check Route.toll_overlap_close
#check stable_toll_overlap
#check stable_regional_near
#check stable_regional
#check tollTotal.sliding
#check tollTotal.cuts
#check stable_toll_cuts
#check tollBand.eq
#check Route.toll_band_bound
#check stable_toll_band
#check StableTollBand
#check noJump_iff_stableTollBand
#check Route.toll_core_eq
#check Route.toll_core_loss
#check stable_toll_core_margin
#check noJump_iff_stableTollCore
#check toll_pick_many
#check stable_toll_sweep_many
#check stable_toll_overlap_many
#check stable_toll_cuts_many
#check tollMany.mixture
#check stable_toll_weighted
#check stable_toll_ratio
#check NoJump.toll_gain_success
#check Route.toll_pair_mean_scale
#check noJump_iff_stableTollMean
#check Route.tollSpan_strip
#print scaleLoss
#print priceGain
#check priceGain_bounds
#check stable_scale_pick
#print pairNear
#check stable_scale_pair
#check stable_toll_gain
#check stable_scale_profile
#print longBridgeMass
#check stable_long_bridge_mass
#check stable_long_bridge_signed
#print priceIsolated
#check stable_price_isolated
#check stable_signed_isolated
#print deepVisitOpt
#check stable_visit_window
#check stable_visit_signed
#print farVisitKnots
#check stable_visit_far
#print visitFee
#print visitPair
#check visitPair_attained
#check stable_visit_pair
#check stable_visit_profile
#print signedHit
#check stable_signed_hit_budget
#check signed_cell_bound
#check stable_signed_visit_mesh
#check stable_visit_far_at
#check stable_visit_mass_bound
#check stable_visit_mass_pair
#check stable_visit_clip
#print visitDomination
#check stable_visit_domination
#print visitExceptions
#check stable_visit_comparable
#print visitBalance
#print visitRemainder
#check stable_visit_balance
#print visitShare
#print visitSpread
#check visitSpread_eq
#check visitSpread_sum
#check stable_visit_blocks_many
#print visitCoherent
#check visitCoherent_children
#check stable_visit_coherent
#print visitOrdered
#check stable_visit_ordered_error
#check stable_visit_ordered
#print visitReadout
#check stable_visit_jump
#check stable_visit_heavy
#print visitTube
#check Route.visit_mem_tube
#print visitSpan
#print visitApart
#print visitSeparate
#check Route.visit_apart
#check stable_visit_apart
#check stable_visit_close
#print visitNearby
#check stable_visit_tubes
#check visit_density_ratio
#check visit_move_density
#print visitMoveBound
#check stable_visit_density
#check stable_visit_fault_rare
#check stable_visit_candidates
#check visitReady.exchange
#check visit_exchange_probability
#check visit_exchange_selection
#check visitReady.anchor_fits
#check visit_exchange_bias
#check visit_exchange_menu
#check stable_visit_anchor_lists
#check visit_list_bias
#check visit_score_tail
#check visit_list_score
#check visit_score_rate
#check BestPath.visit_record_strip
#check BestPath.visit_record_min
#check visit_list_counts
#check stable_visit_section_budget
#check visitSectionBudget.record
#check visitSectionBudget.sum
#check visitRimTest
#check visit_list_rim
#check visit_cube_tail
#check visit_list_partner
#check visit_cube_inequality
#check visit_cube_adaptive
#check visit_list_marked
#check stable_visit_partners
#check VisitScheme.partners.data
#check visitSectionBudget.cross_samples
#check VisitScheme.partners.cross
#check visit_turn_loss
#check visitCut.fee_bound
#check visitSectionBudget.cuts
#check VisitScheme.partners.cuts
#check visitMeet.gap
#check visitMeet.fee_bound
#check visitMet
#check visitMeetBound
#check stable_visit_meet_bound
#check VisitScheme.partners.meet
#check visitTrim
#check visit_trim
#check visitMeetBound.trim
#check VisitScheme.partners.ends
#check VisitWitness
#check VisitWitness.one_direction
#check stable_visit_ends
#check stable_visit_flexible
#check VisitWitness.component_gap
#check stable_visit_components
#check VisitLayout.of_guards
#check VisitLayout.fits
#check VisitLayout.of_guards_clear
#check VisitLayout.select
#check VisitLayout.witness
#check stable_visit_core
#check visit_core_witness
#check stable_visit_capture
#check visitCapture.realize
#check stable_visit_realized
#check visit_enum
#check visit_spaced
#check visitCapture.traces
#check visitMatch.witness
#check measurableSet_visitSource
#check visit_lift_law_ae
#check stable_visit_flexible_law
#check stable_visit_compared
#check stable_visit_regular
#check stable_visit_surplus
#check stable_visit_rate_remainder
#check VisitWitness.agree_exists
#check VisitSections.piece_card
#check VisitSections.piece_marks
#check VisitWitness.large_pieces
#check stable_visit_rate_large
#check stable_visit_pair_far
#check stable_visit_pair_opt
#check VisitWitness.one_pair
#check stable_visit_rate_both
#check visitLongEnd
#check visitLongEnds
#check stable_visit_rate_ends
#check visit_return_route
#check visit_splice_many
#check VisitWitness.return_splice
#check VisitWitness.returns_le
#check stable_visit_rate_sparse
#check visitLongEnds.high
#check stable_visit_rate_high
#check visitLongEnds.subdivide
#check visit_bounded_cuts
#check stable_visit_rate_bounded
#check visit_high_interval
#check visit_high_sign
#check visit_high_tubes
#check visit_high_retain
#check visit_high_apart
#check visitHighEnds.disjoint
#check stable_visit_rate_disjoint
#check visit_exterior_count
#check visit_exterior_product
#check VisitExteriorMenu.bound
#check stable_visit_exterior
#check visitExteriorFlags_sample
#check VisitLayout.displacement_site
#check stable_visit_opposite
#check visitOppositeMarks.card
#check visit_opposite_transfer
#check visitMatch.witness_exact
#check VisitWitness.extra_transfer
#check stable_visit_extra_surplus
#check stable_visit_rate_extra
#check VisitWitness.bounded_ends_after
#check Route.tube_knot_sharp
#check VisitWitness.recorded_rival
#check VisitWitness.extra_copies
#check BestPath.visit_chord_section
#check stable_visit_rate_extra_sparse
#check VisitWitness.chord_ends
#check stable_visit_rate_chord
#check BestPath.visit_chord_compare
#check BestPath.visit_chord_positive
#check BestPath.visit_chord_order
#check stable_visit_mandatory
#check Route.visit_switch
#check stable_visit_signed_turns
#check Route.visit_reset_select
#check visitTurnCover.reset_price
#check visitTurnCover.reset
#check stable_visit_reset
#check BestPath.visit_copy_zero
#check VisitSections.copies.zeroBest

-- Selection at one site
#print axioms Route.best_height_shift
#print axioms splitShell_congr
#print axioms splitUsed_congr
#print axioms split_fee_identity
#print axioms BestPath.split_exterior
#print axioms Route.skips_site
#print axioms BestPath.transfer_skip
#print axioms splitShell_fiber
#print axioms measurable_optimal_edges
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
#print axioms nested_eq
#print axioms nestedCross.excess_bias
#print axioms nestedCross.excess
#print axioms nestedCross.excess_length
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
#print axioms turnNear_shift
#print axioms disputedTurn_congr
#print axioms measurableSet_near_pred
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
#print axioms measurableSet_centered_slope_window
#print axioms measurableSet_slope_window
#print axioms stable_slope_centered
#print axioms stable_slope
#print axioms markWidth_pos
#print axioms markMass_pos
#print axioms markBound_pos
#print axioms BestPath.mark_split
#print axioms markBound_turn_centered
#print axioms markBound_turn
#print axioms markBound_step
#print axioms markBound_prod
#print axioms markBoost_pos
#print axioms markBoost_sum
#print axioms mark_union
#print axioms markBudget_ge
#print axioms mark_pow
#print axioms mark_mass_bound
#print axioms mark_cost_centered
#print axioms mark_cost
#print axioms mark_centered_event
#print axioms mark_event
#print axioms mark_centered_rare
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
#print axioms Route.best_on_sites
#print axioms turnNear.prune_zero
#print axioms turnNear.prune
#print axioms prune_triple
#print axioms turnNear.test_count_le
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

-- Forced knots at large turns
#print axioms anchor_edge_difference
#print axioms Route.anchor_cost_difference
#print axioms Route.anchor_cost_drop
#print axioms Route.anchor_long_of_drop
#print axioms anchor_shift_local
#print axioms anchor_shift
#print axioms anchorUsed_congr
#print axioms anchorWide.dispute
#print axioms anchorWide_iff
#print axioms anchorWide_congr
#print axioms anchorDispute_congr
#print axioms measurableSet_anchorUsed
#print axioms measurableSet_anchorWide
#print axioms measurableSet_anchorDispute
#print axioms anchor_wide_compare
#print axioms anchor_compare
#print axioms anchorUsed_sum
#print axioms anchorFactor_pos
#print axioms anchor_scale
#print axioms anchor_cutoff
#print axioms anchor_tail
#print axioms anchor_cover
#print axioms anchor_event_le
#print axioms stable_anchor

-- Incident widths and total variation
#print axioms wide_cover
#print axioms wide_cutoff
#print axioms wide_tail
#print axioms stable_wide
#print axioms stable_wide_window
#print axioms stable_variation_width
#print axioms BestPath.turn_le_avg
#print axioms BestPath.missedTurn_le
#print axioms Route.edgeSlope_secant
#print axioms Route.missedTurn_secants
#print axioms stable_width_tail
#print axioms stable_subset_variation
#print axioms stable_variation

-- Deletion thresholds and arbitrary refinements
#print axioms deleteExceptions_cover
#print axioms deleteExceptions_le
#print axioms stable_delete
#print axioms turnNear.steep
#print axioms splitSurplus_abs
#print axioms splitSurplus_abs_path
#print axioms thin_div
#print axioms thin_surplus
#print axioms thin_surplus_abs
#print axioms inBin_refine
#print axioms thinKnots_interval
#print axioms thinKnots_sum
#print axioms thinKnots_partial
#print axioms thin_segment
#print axioms Route.missing_bracket
#print axioms Route.count_missing
#print axioms Route.count_nested
#print axioms delete_cover
#print axioms delete_count
#print axioms Route.inserted_nested
#print axioms Route.count_inserted
#print axioms insertedKnots_le
#print axioms insert_scale
#print axioms stable_insert
#print axioms stable_nested

-- Overlapping slopes
#print axioms Route.overlap_common
#print axioms Route.missedTurn_overlap
#print axioms run_edge
#print axioms run_slope_energy
#print axioms run_slope_sharp
#print axioms run_slope
#print axioms Route.run_slope
#print axioms turnNear.chord_cost
#print axioms Route.coarse_cover
#print axioms Route.coarse_interior
#print axioms Route.coarse_surplus
#print axioms Route.run_surplus_slope
#print axioms Route.run_turn
#print axioms turnNear.run_width
#print axioms turnNear.pruned_slope
#print axioms commonTurns.slopes
#print axioms stable_slopes

-- Capped slope errors
#print axioms Route.count_unmatched
#print axioms Route.unmatched_cover
#print axioms chord_energy
#print axioms slopeRow_nonneg
#print axioms slopeRow_overlap
#print axioms Route.unmatched_energy
#print axioms Route.count_energy
#print axioms capped_scale
#print axioms stable_energy
#print axioms BestPath.own_sites
#print axioms energyFits.no_gap
#print axioms stable_energy_reduction
#print axioms StableEnergy.stableWindow
#print axioms StableEnergy.noJump

-- Vertical discrepancies
#print axioms Route.height_pack
#print axioms Route.height_charge
#print axioms height_gain
#print axioms Route.unmatched_height
#print axioms turnNear.height_inside
#print axioms turnNear.count_height
#print axioms stable_height
#print axioms Route.height_ends
#print axioms Route.height_miss
#print axioms Route.lowSites_mem
#print axioms Route.heightOff_sub

-- Bridge estimates and near contacts
#print axioms sideDeviation_law
#print axioms sideDeviation_indep
#print axioms side_bridge_law
#print axioms side_bridge
#print axioms side_inv
#print axioms side_harmonic
#print axioms side_sum
#print axioms measurableSet_sideContact
#print axioms side_contact_bound
#print axioms measurableSet_sidePrefix
#print axioms sideContact_trace
#print axioms sidePrefix_trace
#print axioms sideContact_rule
#print axioms side_step_bound
#print axioms side_product
#print axioms side_cost
#print axioms side_event
#print axioms sideRule_rare
#print axioms side_rare
#print axioms sideBins_le
#print axioms stable_side
#print axioms sideBins_mono
#print axioms stable_separation

-- All crossing bins
#print axioms Route.hitBins_le
#print axioms interleave_close
#print axioms nested_close
#print axioms openCross.charge
#print axioms Route.lowSites_le
#print axioms crossSites_le
#print axioms Route.crossing_cover
#print axioms turnNear.crossing_count
#print axioms stable_crossings
#print axioms openCross.symm
#print axioms crossingEnds_le
#print axioms openCross.inner
#print axioms turnNear.crossing_reverse
#print axioms stable_cross_both

-- Vertically ordered stretches
#print axioms Route.lastMissed_le
#print axioms Route.aboveBin
#print axioms Route.orderBad_le
#print axioms Route.order_step
#print axioms Route.orderedKnots_mem
#print axioms Route.orderedKnots_count
#print axioms orderedKnots_mono
#print axioms Route.orderedKnots_loss
#print axioms stable_ordered
#print axioms orderControl.gap
#print axioms orderControl.near
#print axioms orderControl.ordered
#print axioms StableOrdered.stableWindow
#print axioms NoJump.stableOrdered
#print axioms noJump_iff_stableOrdered

-- Empty strips and one-site shifts
#print axioms stripRun.restrict
#print axioms stripHole.skip
#print axioms stripStarts_le
#print axioms turnNear.strip_count
#print axioms stable_strip
#print axioms stable_pack_sum
#print axioms stripNearSite.shift
#print axioms stripNearSite.disjoint
#print axioms stripNearSite_congr
#print axioms eraseFail_congr
#print axioms measurableSet_stripNearSite
#print axioms measurableSet_eraseFail
#print axioms eraseFail_sum
#print axioms measurableSet_eraseEvent
#print axioms stable_erase
#print axioms measurableSet_hardSite
#print axioms hardSite_le
#print axioms stable_erase_tail
#print axioms stripNearSite_of_optimal
#print axioms erase_keep
#print axioms stable_erase_cover

-- Contact counts on adaptive paths
#print axioms stripKnown.measurableSet
#print axioms stripKnown.hit
#print axioms stripKnown.bound
#print axioms strip_weights
#print axioms stripWeight_sum
#print axioms stripKnown.moment
#print axioms stripGrid_mem
#print axioms measurableSet_stripMany
#print axioms stripMany_trace
#print axioms stripMany_rule
#print axioms stripMany_cutoff
#print axioms crowdedBins_le
#print axioms stable_many

-- Blocks and their contact counts
#print axioms Route.blockShort_le
#print axioms block_stride_le
#print axioms block_overlap_le
#print axioms BlockSpec.points_mem
#print axioms BlockSpec.clear.hole
#print axioms BlockSpec.level_le
#print axioms BlockSpec.level_zero_le
#print axioms BlockSpec.wide_le
#print axioms BlockSpec.bounded_le
#print axioms BestPath.knot_distance
#print axioms BestPath.chord_distance
#print axioms Route.bounded_of_endpoints
#print axioms Route.bounded_of_slope

-- Changing the height of a contact
#print axioms uniqueFirst.route_eq
#print axioms measurableSet_optimal_route
#print axioms BlockSpec.sites_congr
#print axioms BlockSpec.witness_congr
#print axioms BlockSpec.witness_measurable
#print axioms BlockSpec.measurableSet_event
#print axioms BlockSpec.shift_points
#print axioms BlockSpec.witness.near
#print axioms BlockSpec.witness.step
#print axioms BlockSpec.contact_ae
#print axioms BlockSpec.shift_prob

-- Contact recurrence and its uniform limit
#print axioms block_scale
#print axioms BlockSpec.sites_subset_active
#print axioms BlockSpec.active_eq
#print axioms BlockSpec.mass_zero
#print axioms BlockSpec.mass_integral
#print axioms BlockSpec.mass_wide_le
#print axioms BlockSpec.levels_tail
#print axioms BlockSpec.mass_step
#print axioms BlockSpec.mass_recurrence
#print axioms stable_levels
#print axioms stable_bounded

-- Runs on the rival path
#print axioms Route.reverse_pack
#print axioms Route.nearKnot_le
#print axioms many_thin_le
#print axioms boundedStarts.antitone
#print axioms Route.reverse_bounded
#print axioms Route.reverse_bounded_le
#print axioms stable_bounded_both

-- Repeated excursions
#print axioms escapeKnots_count
#print axioms stable_escape
#print axioms escapeControl.near
#print axioms escapeControl.escape
#print axioms StableEscape.stableWindow
#print axioms NoJump.stableEscape
#print axioms noJump_iff_stableEscape

-- Splicing at returns and compulsory turns
#print axioms closeReturn.cost
#print axioms closeReturn.excess
#print axioms splice_connect
#print axioms splice_returns
#print axioms stable_wide_rate
#print axioms stable_wide_outside
#print axioms wideOutside.returns
#print axioms stable_returns_rate
#print axioms stable_returns
#print axioms returnControl.count
#print axioms stable_return_rate
#print axioms stable_return_count

-- Contacts at bin endpoints
#print axioms rim_sum
#print axioms measurableSet_rimContact
#print axioms rim_contact_bound
#print axioms Route.rimKnots_le
#print axioms rimContact_trace
#print axioms rimContact_rule
#print axioms rimBins_count
#print axioms stable_rim

-- Adaptive time cells
#print axioms Route.occupied_le
#print axioms Route.occupied_level
#print axioms Route.occupied_root
#print axioms stable_cell_mean
#print axioms stable_cells
#print axioms slopeTrace_pair
#print axioms cell_trace_indep
#print axioms cell_tree_sum
#print axioms cellSmall.joint
#print axioms cellSmall.select
#print axioms stable_cell_select
#print axioms Route.slope_secant_le_length
#print axioms Route.knot_lipschitz
#print axioms stable_cell_slope

-- Oscillations and visits
#print axioms cellOsc_measurable
#print axioms cellOsc_trace
#print axioms cellOsc_bound
#print axioms cellNoise_trace
#print axioms cellNoise_small
#print axioms cellPair_measurable
#print axioms cellPair_trace
#print axioms cellPair_bound
#print axioms cellChain_trace
#print axioms cellChain_small
#print axioms Route.cell_cross
#print axioms cellKnown.measurableSet
#print axioms cellKnown.hit
#print axioms cellKnown.bound
#print axioms cellVisits_moment
#print axioms cellDense_trace
#print axioms measurableSet_cellDense
#print axioms cellDense_small

-- Short runs and long bins
#print axioms cell_floor
#print axioms Route.pack_cells
#print axioms cellDense_count
#print axioms Route.cell_spread
#print axioms stable_cell_bad
#print axioms Route.cell_thin
#print axioms Route.shortRuns_le
#print axioms cell_scale
#print axioms cell_size
#print axioms stable_long
#print axioms longExceptions_card
#print axioms longSpan_bound
#print axioms longSpan_cost
#print axioms stable_long_return

-- The cost of an endpoint slide
#print axioms fee_slide
#print axioms slide_cost_of_error_gap
#print axioms slide_cost_of_error
#print axioms slide_cost
#print axioms segmentValue_triangle
#print axioms slideValue_move_gap
#print axioms slideValue_move
#print axioms SlideSite.exclude
#print axioms slide_segment_subset
#print axioms Route.slide_segment_part
#print axioms turnNear.slide_floor
#print axioms turnNear.freeSlide
#print axioms turnNear.slideSite
#print axioms measurable_slide_value
#print axioms measurableSet_slideFloor
#print axioms measurableSet_slideEvent
#print axioms slideFloor.trace
#print axioms FreeSlide.trace
#print axioms SlideSite.trace
#print axioms SlideSite.observed
#print axioms pairFloor.trace
#print axioms PairSlide.trace

-- Slope comparison and overlap
#print axioms slide_swap
#print axioms SlideSite.slope_le
#print axioms measurableSet_slideBand
#print axioms slideBand_cover
#print axioms slideBand.cone
#print axioms slideDir_spread
#print axioms slideDir_span
#print axioms slideLand_meas
#print axioms slideLand_gain
#print axioms slideLand_mass
#print axioms measurableSet_slideReady
#print axioms SlideSite.ready
#print axioms slide_labels

-- Transport on a single Gaussian bridge
#print axioms measurable_outsideTrace
#print axioms outsideTrace_of_le
#print axioms outsideTrace_of_ge
#print axioms outsideTrace_indep
#print axioms slide_bridge_integrable
#print axioms slide_bridge_mass
#print axioms slide_variance
#print axioms slideLaw_move
#print axioms slide_pdf
#print axioms slide_density
#print axioms slide_mass
#print axioms slide_card
#print axioms measurable_slidePoint
#print axioms slide_translate
#print axioms slide_translate_prod
#print axioms slide_section
#print axioms measurableSet_slideSample
#print axioms slide_bridge_sum

-- Moving a whole Brownian segment
#print axioms measurable_slideTrim
#print axioms measurable_slidePiece
#print axioms slideTrim_law
#print axioms measurable_slideView
#print axioms measurable_slideRestore
#print axioms slideView_mass
#print axioms slideView_move
#print axioms slidePiece_height
#print axioms measurableSet_slideCopy
#print axioms slideCopy_mass
#print axioms slideCopy_disjoint
#print axioms slideCopy_hit
#print axioms SlidePlan.mass
#print axioms measurableSet_slideFlag
#print axioms SlidePlan.flag_bound
#print axioms pairConflict.of_routes
#print axioms SlidePlan.pair_flag
#print axioms slideConflict.pair
#print axioms SlidePlan.flag

-- Counting forced visits
#print axioms slideGain_hit
#print axioms slideHit_card
#print axioms measurableSet_slideHit
#print axioms stable_slide_hit
#print axioms stable_slide_tail
#print axioms slide_exp
#print axioms stable_slide_noise
#print axioms slide_drift_pair
#print axioms slide_drift
#print axioms slideOffsets_card
#print axioms slideOffsets_mem
#print axioms mem_slideSites
#print axioms slide_grid_pair
#print axioms slide_grid
#print axioms measurableSet_slideGridFlag
#print axioms slideGridFlag_bound
#print axioms slideGridFlag_of_conflict
#print axioms stable_slide
#print axioms slide_scale_general
#print axioms slide_scale
#print axioms slide_rate
#print axioms stable_slide_limit

-- Overlapping slide intervals
#print axioms slide_osc_cover
#print axioms slide_cover_card
#print axioms stable_slide_shift_noise
#print axioms slideHit_shift_card
#print axioms stable_slide_shift_hit_max
#print axioms stable_slide_shift_hit
#print axioms stable_slide_shift_tail_real_max
#print axioms stable_slide_shift_tail_real
#print axioms stable_slide_shift_tail
#print axioms slideEligible.position
#print axioms slideIndex_occupied
#print axioms slideRival.conflict
#print axioms slideKnots_assign_many
#print axioms slideKnots_assign
#print axioms stable_pair_shift_many_max
#print axioms stable_pair_shift_many
#print axioms stable_slide_shift_many
#print axioms stable_slide_shift
#print axioms stable_slide_knots_many
#print axioms stable_slide_knots

-- Long edges between returns
#print axioms slide_charge
#print axioms slide_return_count_many
#print axioms slide_return_count
#print axioms slide_return_budget
#print axioms stable_slide_return_many
#print axioms stable_slide_return_rate
#print axioms slide_span
#print axioms longExceptions_union
#print axioms stable_long_slide

-- Predicting the crossing slope from outside the interval
#print axioms measurable_slidePredict
#print axioms slidePredict_eq
#print axioms returnPair.slope_le
#print axioms stable_slide_return_family
#print axioms isolatedAlt.missed
#print axioms isolatedAlt.cover
#print axioms isolatedAlt.bracket
#print axioms mem_slideLabels
#print axioms slideDir_small
#print axioms slideIndex_interval
#print axioms isolatedAlt.predict
#print axioms gentleAlt.predict
#print axioms slide_predict_scale
#print axioms stable_isolated_many
#print axioms stable_gentle_many
#print axioms stable_gentle_alt
#print axioms longExceptions_mono
#print axioms stable_long_isolated_uniform
#print axioms stable_long_isolated

-- Growing families and long spans
#print axioms SlideSite.freeSlide
#print axioms FreeSlide.slideSite
#print axioms FreeSlide.exclude
#print axioms measurableSet_freeSlideEvent
#print axioms returnPair.width_le
#print axioms Route.wideStarts_le
#print axioms stable_wide_starts
#print axioms slideRange_pos
#print axioms longSpan_le_slideSpan
#print axioms slideLabels_card
#print axioms slideRange_span
#print axioms slideTime_le
#print axioms slideTime_ends
#print axioms slideTime_cost
#print axioms nearbyAlt.cover
#print axioms stable_long_nearby

-- Width increases in long runs
#print axioms Route.width_rise
#print axioms riseRange_pos
#print axioms riseLength_pos
#print axioms riseRange_span
#print axioms riseLength_le_longSpan
#print axioms riseLength_gap
#print axioms riseControl_of_good
#print axioms riseFailures_count
#print axioms riseTime
#print axioms riseTime_ends
#print axioms riseCharge
#print axioms stable_long_rise

-- Sliding a group of knots
#print axioms Route.width_rise_over_tiny
#print axioms turnNear.pair_upper
#print axioms pairValue_diag
#print axioms FreeSlide.pair
#print axioms PairSlide.exclude
#print axioms turnNear.pair_floor
#print axioms measurableSet_pairFloor
#print axioms measurableSet_pairSlideEvent
#print axioms measurableSet_pairGridFlag
#print axioms pairGridFlag_bound
#print axioms pairGridFlag_of_conflict
#print axioms stable_pair_limit
#print axioms fine_length
#print axioms pairRoom
#print axioms Route.pair_rise

-- Groups between returns
#print axioms group_position
#print axioms group_conflict
#print axioms group_witness
#print axioms group_count
#print axioms group_slides
#print axioms group_test_of_slides
#print axioms stable_group_test
#print axioms groupAlt.predict
#print axioms group_many_of_slides
#print axioms stable_group_many
#print axioms stable_initial_width
#print axioms Route.rise_fits
#print axioms groupFailures_count
#print axioms group_match_of_slides
#print axioms stable_group_match

-- Counting all visits close to either endpoint
#print axioms measurableSet_rimPrefix
#print axioms rimPrefix_trace
#print axioms rim_step_bound
#print axioms rim_product
#print axioms rimPath_sum
#print axioms rimPath_cost
#print axioms rimPath_event
#print axioms rimPath_rare
#print axioms stripKnown.rim_moment
#print axioms measurableSet_rimMany
#print axioms rimMany_trace
#print axioms rimMany_rule
#print axioms stable_rim_first
#print axioms Route.rimPool_card
#print axioms stable_rim_budget

-- Vertical shifts in a larger strip
#print axioms rimSource_congr
#print axioms rimTarget_congr
#print axioms measurableSet_rimSource
#print axioms measurableSet_rimTarget
#print axioms rimSource.near
#print axioms rimSource.shift
#print axioms rimSource_prob
#print axioms rimTarget_charge
#print axioms rimSource_sum
#print axioms rimSource_of_optimal
#print axioms Route.rimAll_le
#print axioms stable_rim_shifts
#print axioms rimFactor_pos
#print axioms rim_scale
#print axioms Route.rimKnots_le_all
#print axioms stable_rim_rate

-- Fine time matches between returns
#print axioms BestPath.zero_on_knots
#print axioms BestPath.no_adjacent_tiny
#print axioms turnNear.prune_tiny
#print axioms fine_scale
#print axioms stable_fine_shift_many
#print axioms fine_slides
#print axioms highMatch_of_near
#print axioms highFailures_count
#print axioms fine_margin
#print axioms fine_interval
#print axioms stable_high_match
#print axioms fine_allowance
#print axioms stable_fine_prune

-- Cost response to a Gaussian ramp
#print axioms ramp_step
#print axioms ramp_left
#print axioms ramp_right
#print axioms ramp_step_le
#print axioms Route.ramp_sum
#print axioms Route.rampQuad_bounds
#print axioms Route.rampLin_bound
#print axioms Route.rampTilt_cost
#print axioms normalProduct_map_add
#print axioms normalDensity_shift_set
#print axioms normalDensity_shift_l1
#print axioms normalProduct_shift_integral
#print axioms rampSteps_cost
#print axioms gridPath_rampSteps
#print axioms rampSteps_integral
#print axioms rampTilt_integral
#print axioms measurable_rampValue
#print axioms rampValue_congr
#print axioms turnNear.rampValue_le
#print axioms Route.rampLoss_floor
#print axioms turnNear.rampLin_compare
#print axioms rampValue_upper
#print axioms rampValue_reverse
#print axioms rampValue_bound
#print axioms rampLoss_mean
#print axioms Route.rampHeight_diff
#print axioms Route.rampHeight_bin
#print axioms Route.rampHeight_knot
#print axioms Route.rampHeight_chord

-- Height oscillation on arbitrary cells
#print axioms ramp_grid
#print axioms ramp_grid_quad
#print axioms Route.rampQuad_sum
#print axioms ramp_grid_in
#print axioms Route.rampBad_le
#print axioms stable_ramp_mean
#print axioms ramp_chain
#print axioms Route.rampHeight_chain
#print axioms rampCells_cover
#print axioms rampCells_card
#print axioms ramp_series
#print axioms ramp_subgrid
#print axioms ramp_subgrid_cost
#print axioms ramp_subgrid_mean
#print axioms stable_ramp

-- Simultaneous matching between returns
#print axioms Route.rampStarts_three_le
#print axioms Route.rampStarts_le
#print axioms turnNear.ramp_adjacent
#print axioms turnNear.ramp_exclude
#print axioms turnNear.ramp_match
#print axioms ramp_run_scale
#print axioms ramp_run_budget
#print axioms stable_ramp_starts
#print axioms Route.rampHeight_piece
#print axioms rampFit_of_piece
#print axioms rampFit_at
#print axioms returnPair.rampFit
#print axioms Route.rampFailures_le
#print axioms ramp_match_scale
#print axioms ramp_match_budget
#print axioms stable_ramp_return
#print axioms Route.ramp_overlap
#print axioms rampFit.slope
#print axioms rampRiseBad_le
#print axioms stable_ramp_prune

-- Whole windows without returns
#print axioms turnNear.rampWhole
#print axioms stable_ramp_whole
#print axioms ramp_global_scale
#print axioms stable_ramp_global

-- Sparse subsequences, exact sharing and separation on the rival
#print axioms mark_mass_bound_at
#print axioms rampSpan_bound
#print axioms rimSource_sum_selected
#print axioms rimSource_of_selected
#print axioms rimMany_chunk_rule
#print axioms rimPath_event_at
#print axioms sparsePath_rare
#print axioms rimPath_cost_at
#print axioms stable_sparse_budget
#print axioms stable_sparse_cluster
#print axioms Route.sparse_sites
#print axioms Route.sparse_edges
#print axioms rimPool_mono_edges
#print axioms stable_sparse_enlarge
#print axioms Route.sparse_loss
#print axioms stable_sparse_pack
#print axioms stable_sparse_pool
#print axioms stable_sparse_prune
#print axioms stable_sparse_rate
#print axioms Route.sparseReturns_count
#print axioms sparseRiseBad_le
#print axioms sparse_rise_room
#print axioms sparse_rise_budget
#print axioms sparse_cost_step
#print axioms sparse_batch_scale
#print axioms Route.sparse_select
#print axioms stable_sparse_separation
#print axioms sparse_spacing
#print axioms Route.sparse_index
#print axioms Route.sparse_turn
#print axioms Route.sparse_subturn

-- Prescribed height on both paths and the ordered count test
#print axioms turnNear.bandWide_le
#print axioms Route.bandEdges_le
#print axioms Route.band_transfer
#print axioms Route.band_count
#print axioms stable_band_runs
#print axioms stable_band_both
#print axioms Route.band_order_le
#print axioms stable_band_order
#print axioms StableBand.stableWindow
#print axioms NoJump.stableBand
#print axioms noJump_iff_stableBand

-- Independent pinned windows, uniform price concentration and ordered starts
#print axioms Route.bridgeClip_error
#print axioms stable_bridge_clip
#print axioms StableBridge.noJump
#print axioms NoJump.stableBridge
#print axioms noJump_iff_stableBridge
#print axioms bridgeRate_mul
#print axioms stable_bridge_lln
#print axioms bridge_levels
#print axioms bridgeMatch.rate
#print axioms bridgeMatch_of_rate
#print axioms BridgeOpt.near
#print axioms bridgeCube
#print axioms stable_bridge_opt_clip
#print axioms stable_bridge_order
#print axioms stable_bridge_pair
#print axioms bridgeField_ends
#print axioms pathCost_bridgeField
#print axioms bestPath_bridgeField
#print axioms bridgeOpt_attained
#print axioms BridgeOpt.bracket
#print axioms stable_bridge_profile
#print axioms stable_bridge_uniform

-- Stability through prescribed sites and the cost of a split
#print axioms stable_pin
#print axioms Route.pin_min
#print axioms Route.pin_bounds
#print axioms Route.pin_cost_nonneg
#print axioms Route.pin_cost_upper
#print axioms Route.pin_cost_line
#print axioms StablePins.stableWindow
#print axioms NoJump.pin_control
#print axioms NoJump.stablePins
#print axioms noJump_iff_stablePins
#print axioms pin_gap_cost
#print axioms stable_pin_gap
#print axioms Route.pin_ordered
#print axioms stable_pin_loss
#print axioms pinNext_mem
#print axioms pinNext_le
#print axioms pinNext_last
#print axioms pinNext_insert
#print axioms pinToll_nonneg
#print axioms pinsWide.mono
#print axioms Route.pin_pack
#print axioms Route.pin_pair
#print axioms stable_pin_price
#print axioms pinsWide_iff
#print axioms Route.pin_sites
#print axioms widePins_card
#print axioms stable_pin_sites
#print axioms Route.join_pins
#print axioms Route.split_pins
#print axioms viaSites_min
#print axioms Route.pin_value_sum
#print axioms Route.pin_cost_sum
#print axioms Route.pin_tail_bounds
#print axioms stable_pin_tail
#print axioms StablePinTail.stablePins
#print axioms NoJump.stablePinTail
#print axioms noJump_iff_stablePinTail
#print axioms sum_toll_cover
#print axioms tollPrefix_empty
#print axioms Route.tollPrefix_min
#print axioms Route.tollPrefix_extend
#print axioms Route.tollPrefix_compare
#print axioms tollFloor_le
#print axioms tollFloor_le_return
#print axioms tollFloor_witness
#print axioms Route.tollSaving_at
#print axioms Route.tollSaving_mono
#print axioms Route.tollSaving_free
#print axioms Route.tollFloor_nonneg
#print axioms Route.toll_drop_sum
#print axioms widePins_via
#print axioms Route.tollPrefix_end
#print axioms tollTail_le
#print axioms Route.tollTail_error
#print axioms stable_toll_tail
#print axioms StableTollTail.stablePinTail
#print axioms StablePinTail.stableTollTail
#print axioms noJump_iff_stableTollTail
#print axioms Route.pinToll_min
#print axioms Route.tollFloor_min
#print axioms Route.tollFloor_gt_iff
#print axioms Route.widePins_outside
#print axioms Route.tollFloor_avoid
#print axioms Route.tollFloor_long
#print axioms Route.toll_family
#print axioms stable_toll_family
#print axioms sum_toll_right
#print axioms sum_toll_extend
#print axioms tollSpan_le
#print axioms tollSpan_le_return
#print axioms tollSpan_witness
#print axioms tollSpan_le_floor
#print axioms Route.tollSpan_nonneg
#print axioms Route.toll_span_sum
#print axioms Route.tollSpan_gt_iff
#print axioms Route.tollSpan_avoid
#print axioms longBridge_band_lower
#print axioms longBridge_band_upper
#print axioms longBridge_cell_bound
#print axioms longBridgeCross.hit
#print axioms longBridge_weight_sum
#print axioms longBridge_chord_visit
#print axioms measurableSet_longBridgeFirst
#print axioms longBridgeFirst_union
#print axioms longBridgeFirst_mass
#print axioms longBridgeFirst_sum
#print axioms longBridgeMass_id
#print axioms Route.longBridgeMass_diff
#print axioms stable_long_bridge_signed
#print axioms measurableSet_longBridgeStrip
#print axioms longBridge_slice_lower
#print axioms longBridge_slice_upper
#print axioms longBridge_union
#print axioms longBridge_visit
#print axioms stable_long_bridge_mass
#print axioms priceIsolated.subset
#print axioms stable_price_isolated
#print axioms priceUnmatched.cover
#print axioms measurable_secant_code
#print axioms exterior_secant_predict
#print axioms price_attack_scale
#print axioms stable_signed_isolated
#print axioms priceCell_inside
#print axioms turnNear.secant_predict
#print axioms priceUnmatched.inside
#print axioms priceUnmatched.inj
#print axioms stable_price_unmatched_window
#print axioms scale_count_anti
#print axioms scaleLoss_bounds
#print axioms priceGain_support
#print axioms priceGain_zero
#print axioms priceGain_bounds
#print axioms pairNear.support
#print axioms pairNear.value
#print axioms pairNear.scale
#print axioms scale_pick
#print axioms scaleLoss_integral
#print axioms stable_scale_pick
#print axioms scaleLoss_gain
#print axioms stable_scale_profile
#print axioms Route.pinValue_anti
#print axioms Route.toll_gain_bounds
#print axioms stable_toll_gain
#print axioms scaleLoss_pair
#print axioms stable_scale_pair
#print axioms Route.pinToll_exchange
#print axioms tollSplit_fee
#print axioms Route.tollSpan_insert
#print axioms Route.tollSpan_swap
#print axioms tollSplit_gap_of_error
#print axioms tollSplit_gap
#print axioms Route.tollSplit_delete
#print axioms Route.tollSpan_distance
#print axioms Route.tollSpan_strip
#print axioms stable_visit_budget_rate
#print axioms stable_visit_budget
#print axioms Route.visit_contact
#print axioms visit_cover
#print axioms visit_drift
#print axioms visit_precision
#print axioms stable_visit_far
#print axioms visitFee_cost
#print axioms visitCover.outside
#print axioms visitFee_restore
#print axioms visitFee_restore_neg
#print axioms visitCellNoise.cover
#print axioms stable_visit_noise_rate
#print axioms stable_visit_noise
#print axioms Route.farVisit_cell
#print axioms Route.visit_pack
#print axioms stable_visit_pair
#print axioms visitPair_attained
#print axioms stable_visit_profile
#print axioms stable_visit_range_rate
#print axioms stable_visit_range
#print axioms visit_scale
#print axioms visit_scale_rate
#print axioms visit_scale_mesh_rate
#print axioms visit_scale_mesh
#print axioms stable_visit_window
#print axioms stable_visit_signed

#print axioms longBridge_drift
#print axioms Route.longBridgeMass_compl
#print axioms signed_cell_bound
#print axioms Route.best_height_shift_signed
#print axioms signedCross.hit
#print axioms signed_chord_visit
#print axioms Route.signed_contact
#print axioms measurableSet_signed_best
#print axioms measurableSet_signedHit
#print axioms signedHit_near
#print axioms signedHit_card
#print axioms stable_signed_hit_budget
#print axioms stable_signed_visit_budget
#print axioms stable_signed_visit_mesh
#print axioms visitBalance_error
#print axioms visitDomination.remainder
#print axioms stable_visit_balance
#print axioms visitBlocks_le
#print axioms stable_visit_blocks
#print axioms Route.visit_charge
#print axioms stable_visit_clip
#print axioms stable_visit_comparable
#print axioms visit_cover_by
#print axioms stable_visit_domination
#print axioms stable_visit_far_at
#print axioms visitLoad_sum
#print axioms visitLoad_total
#print axioms visitDomination.blocks
#print axioms measurableSet_visitMassSet
#print axioms volume_visitMassSet_ne_top
#print axioms Route.visitMassSet_real
#print axioms Route.visitMassSet_expand
#print axioms Route.visitMass_diff
#print axioms stable_visit_mass_bound
#print axioms Route.visit_mass_cover
#print axioms stable_visit_mass_pair
#print axioms visit_mass_scale_root
#print axioms visit_mass_scale
#print axioms visitDomination.multiplicity
#print axioms visit_boundary_sum
#print axioms visit_offset
#print axioms visit_offset_pair
#print axioms visitBlock_eq
#print axioms Route.farVisitAt_cell
#print axioms Route.visit_pack_of_cells
#print axioms Route.visit_pack_at
#print axioms stable_signed_visit_range
#print axioms Route.visit_ratio
#print axioms Route.visit_reverse_ratio
#print axioms Route.sparseVisit_card
#print axioms stable_visit_sparse
#print axioms visit_surplus
#print axioms visit_surplus_lower
#print axioms visit_tail

#print axioms visitDomination.remainder_at
#print axioms stable_visit_blocks_many
#print axioms visitScatter_sum_le
#print axioms visitCoherentSum_error
#print axioms visitCoherent_children
#print axioms stable_visit_coherent
#print axioms stable_visit_jump
#print axioms Route.visit_load_pack
#print axioms visit_clean_cover
#print axioms visitBoundary_mono
#print axioms visit_nested_offset
#print axioms visitOrderedSum_error
#print axioms visitLoss_card
#print axioms stable_visit_ordered_error
#print axioms Route.visit_ordered_error
#print axioms stable_visit_ordered
#print axioms visitLoad_refine
#print axioms visitWeight_mul_share
#print axioms visitPower_nonneg
#print axioms visitSpread_nonneg
#print axioms visitPower_le
#print axioms visitSpread_eq
#print axioms visit_clean_or_eq
#print axioms visitDomination.stage
#print axioms visitStage_succ
#print axioms visitStage_dvd
#print axioms visitStage_pos
#print axioms visitSpread_sum
#print axioms visitSpread_small

#print axioms chord_between
#print axioms Route.chord_energy
#print axioms Route.aboveBin_gap
#print axioms Route.visit_mem_tube
#print axioms Route.visit_apart
#print axioms Route.visit_apart_error
#print axioms visit_tube_price
#print axioms stable_visit_apart
#print axioms stable_visit_heavy
#print axioms Route.visit_inside
#print axioms Route.visit_inside_block
#print axioms Route.visit_span
#print axioms BestPath.visit_direct
#print axioms Route.tube_knot
#print axioms Route.tube_chord

#print axioms stable_visit_close
#print axioms visit_density_ratio
#print axioms visit_density_shift
#print axioms visitTouched_card
#print axioms visit_move_density
#print axioms visit_strip_scale
#print axioms Route.visit_tube_close
#print axioms visitNearby.density
#print axioms stable_visit_density
#print axioms stable_visit_tubes

#print axioms stable_visit_candidates
#print axioms visit_controlled
#print axioms visitControlled.steps
#print axioms visitCenter.hit
#print axioms visitReady.gap
#print axioms visitReady.exchange
#print axioms visit_clean_error
#print axioms visitLift_heights
#print axioms visitLift_preserving
#print axioms visitLift_involutive
#print axioms measurableSet_visitEnd
#print axioms visitEnd_trace
#print axioms visitTailRule.side
#print axioms SideRule.either
#print axioms visitEnd_bound
#print axioms visitExchange_preserving
#print axioms visitExchange_involutive
#print axioms stable_visit_fault_rare
#print axioms visitFault_rule
#print axioms visitUnmarked_cover
#print axioms visitUnmarked_loss
#print axioms visitHeights_preserving
#print axioms visitHeights_bijective
#print axioms visitHeights_move
#print axioms Route.visit_pool_mem
#print axioms visitUnmarked.smooth
#print axioms visitUnmarked.pool_card
#print axioms visitHeights_steps
#print axioms visitReady.move
#print axioms measurableSet_visitRough
#print axioms visitRough_trace
#print axioms visitTailRule.rough
#print axioms visitSmooth_knot
#print axioms visitSmooth_contact
#print axioms visitSwap_abs
#print axioms visitSwap_involutive
#print axioms visitSwap_preserving
#print axioms visit_fiber_preserving
#print axioms visit_transfer
#print axioms visit_sum_multiplicity
#print axioms visit_transfer_multiplicity
#print axioms VisitScheme.preserving
#print axioms VisitScheme.involutive
#print axioms VisitScheme.density
#print axioms visit_exchange_probability
#print axioms visit_exchange_selection

#print axioms decodeWidth_step
#print axioms encodeWidth
#print axioms decodeWidth_prod
#print axioms visitAnchorChord_center
#print axioms visitAnchor_aligned
#print axioms visitReady.anchor_fits
#print axioms VisitScheme.fits.score_swap
#print axioms visit_exchange_bias
#print axioms visitMask_mem
#print axioms VisitScheme.exterior_swap
#print axioms VisitScheme.fits.record_swap
#print axioms VisitScheme.fits.restrict
#print axioms VisitScheme.fits.gap
#print axioms VisitScheme.restrict_heights
#print axioms VisitScheme.fixed_centers
#print axioms visit_exchange_menu
#print axioms VisitScheme.measurableSet_image
#print axioms visit_exchange_odds
#print axioms visitPayload_swap
#print axioms visitPayload_recover
#print axioms stable_visit_skeleton_budget
#print axioms visit_skeleton_cost
#print axioms visitSkeletonTest.transfer
#print axioms visitAnchorList_fixed
#print axioms visitAnchorList_sample
#print axioms visitSkeletonTest.listed
#print axioms BestPath.visit_skeleton_signed
#print axioms measurableSet_visitSkeletonTest
#print axioms visit_skeleton_sum
#print axioms visit_skeleton_tail
#print axioms BestPath.visit_skeleton_turn
#print axioms stable_visit_skeletons
#print axioms stable_visit_anchor_lists

#print axioms visitAligned.many
#print axioms visit_many_exchange
#print axioms visit_many_move

#print axioms visit_list_bias

#print axioms visit_flip_moment
#print axioms visit_flip_tail
#print axioms visit_image_sum
#print axioms visit_menu_sum
#print axioms visit_list_transfer
#print axioms visit_list_counts
#print axioms visit_list_rim
#print axioms visit_list_score
#print axioms visit_score_rate
#print axioms visit_menu_bound
#print axioms Route.visit_pin_self
#print axioms Route.visit_pin_mono
#print axioms Route.visit_pin_change
#print axioms Route.visit_pin_min
#print axioms Route.visit_pin_zero
#print axioms Route.visit_pin_extend
#print axioms visit_record_cost
#print axioms BestPath.visit_record_section
#print axioms visitRecordSites_finite
#print axioms BestPath.visit_record_bins
#print axioms BestPath.visit_record_min
#print axioms visitRecordHeight_at
#print axioms visitRecordSites_sub
#print axioms BestPath.visit_record
#print axioms visitSection.bounds
#print axioms visit_count_score
#print axioms VisitScheme.record_left
#print axioms VisitScheme.record_right
#print axioms BestPath.visit_record_strip
#print axioms visit_rim_finite
#print axioms visit_rim_le
#print axioms visit_rim_abs
#print axioms visit_rim_cap
#print axioms VisitRimControl.nonempty
#print axioms VisitRimControl.score
#print axioms visit_rim_gap_bound
#print axioms visitRimTest.gap
#print axioms visit_score_tail
#print axioms Route.visit_section_budget
#print axioms stable_visit_section_budget
#print axioms visitSectionBudget.compare
#print axioms visitSectionBudget.record
#print axioms visitSectionBudget.sum
#print axioms visitSectionBudget.rim

#print axioms visit_cube_adaptive
#print axioms visit_bit_coupling
#print axioms visit_bit_loss
#print axioms visit_slice_sum
#print axioms visit_slice_card
#print axioms visit_slice_avg
#print axioms visitAvg_sq
#print axioms visitSectionBudget.cross
#print axioms visit_connect
#print axioms visit_path_ends
#print axioms visit_path_slice
#print axioms visit_cross_join
#print axioms visitSectionBudget.cross_samples
#print axioms visitCompl_injective
#print axioms visit_cube_distance
#print axioms visit_slack_equiv
#print axioms visit_cube_inequality
#print axioms visit_cube_moment
#print axioms visit_cube_option
#print axioms visit_cube_tail
#print axioms visitCut.overlap
#print axioms visit_absorb_half
#print axioms visitSectionBudget.cuts
#print axioms visitInterleave.fee_bound
#print axioms visitCut.fee_bound
#print axioms visit_bit_prob
#print axioms visit_slack_split
#print axioms visit_slack_charge
#print axioms visit_marked_bound
#print axioms visit_list_marked
#print axioms visit_partner_bound
#print axioms visit_list_partner
#print axioms visit_log_split
#print axioms VisitScheme.unpaired_measurable
#print axioms visit_mark_squares
#print axioms visit_miss_weight
#print axioms VisitScheme.unpaired_masks
#print axioms VisitScheme.swap_masks
#print axioms VisitScheme.fits.changes
#print axioms visit_fee_symm
#print axioms visit_nested_fee
#print axioms visitSingleton_disjoint
#print axioms VisitScheme.flipAt_height
#print axioms VisitScheme.flipAt_all
#print axioms VisitScheme.swap_flipAt
#print axioms VisitScheme.flipAt_distance
#print axioms VisitScheme.flipAt_weight
#print axioms VisitScheme.flipAt_measurable
#print axioms VisitScheme.noPartner_measurable
#print axioms VisitScheme.noPartner_masks
#print axioms VisitScheme.partners.cross
#print axioms VisitScheme.partners.cuts
#print axioms VisitScheme.partners.symm
#print axioms VisitScheme.partners.data
#print axioms VisitScheme.has_partner
#print axioms stable_visit_partners
#print axioms VisitScheme.partners.sites
#print axioms BestPath.visit_split
#print axioms visit_turn_loss

#print axioms visitMeet.overlap
#print axioms visitMeet.gap
#print axioms visit_interleave_small
#print axioms visitSectionBudget.meet_bound
#print axioms visitSectionBudget.meet
#print axioms visitMeet.fee_bound
#print axioms stable_visit_meet_bound
#print axioms VisitScheme.partners.meet
#print axioms visit_rim_bin
#print axioms visit_turn_small

#print axioms stable_visit_ends
#print axioms VisitScheme.partners.linked
#print axioms visit_lost_sites
#print axioms visit_lost_sum
#print axioms visitTrim.gap
#print axioms visitLinked.middle
#print axioms VisitWitness.trims
#print axioms VisitWitness.ends
#print axioms VisitWitness.one_direction
#print axioms VisitScheme.partners.ends
#print axioms visit_trim
#print axioms visitTrim.cap
#print axioms visit_trim_sum
#print axioms visitMeetBound.trim
#print axioms VisitWitness.covered

#print axioms BestPath.visit_anchor_hit
#print axioms visitAnchorChord_linear
#print axioms visitAnchorChord_eq
#print axioms visit_color_average
#print axioms visit_color_remove
#print axioms visit_color_cost
#print axioms visit_color_count
#print axioms VisitScheme.partners.of_active
#print axioms VisitScheme.partners.of_restrict
#print axioms visitGuard_card
#print axioms visitColored_measurable
#print axioms visitColored_unpaired
#print axioms VisitWitness.large_remainder
#print axioms VisitWitness.component_direction
#print axioms VisitWitness.remainder_exists
#print axioms VisitWitness.component_gap
#print axioms stable_visit_components
#print axioms stable_visit_flexible
#print axioms VisitLayout.center_fixed
#print axioms VisitLayout.center_group
#print axioms VisitLayout.affine
#print axioms VisitLayout.of_guards_pair
#print axioms VisitLayout.of_guards_group
#print axioms VisitLayout.aligned
#print axioms VisitLayout.fits
#print axioms VisitLayout.of_guards_clear
#print axioms VisitLayout.clear.group
#print axioms VisitLayout.inner_hit
#print axioms visitTime_injective
#print axioms Route.visit_marks
#print axioms VisitLayout.select
#print axioms Route.visit_inner_interval
#print axioms visitInner_disjoint
#print axioms VisitLayout.witness
#print axioms visitProtect_card
#print axioms visitProtect_iff
#print axioms visitAnchorList_sub
#print axioms visitAnchorList_protect
#print axioms visitRegion.between
#print axioms VisitSections.piece_loss
#print axioms VisitSections.piece_count
#print axioms visitPiece.interval
#print axioms VisitSections.piece_disjoint
#print axioms VisitSections.piece_bounds
#print axioms VisitWitness.piece_linked
#print axioms visitTrim.vertices
#print axioms visitResidual.single
#print axioms visitResidual.both
#print axioms visitVertexGap_eq
#print axioms visit_residual_exists
#print axioms visitMeetBound.residual

#print axioms stable_visit_capture
#print axioms visitStarts.bounds
#print axioms Route.visit_core_span
#print axioms Route.visit_core_anchors
#print axioms visitCoreBlocks_comm
#print axioms stable_visit_core
#print axioms VisitLayout.extreme.inner
#print axioms VisitLayout.extreme.spans
#print axioms visit_core_layout
#print axioms visitExtremes_card
#print axioms visitDomination.core_loss
#print axioms Route.visit_outer_margin
#print axioms Route.visit_core_near
#print axioms visit_core_ready
#print axioms stable_visit_core_sparse
#print axioms visitCore_sum
#print axioms visitCore_loss
#print axioms stable_visit_core_loss
#print axioms visit_core_witness
#print axioms Route.visit_near_pack
#print axioms visitCapture.realize
#print axioms stable_visit_realized

#print axioms visitSource.certify
#print axioms visitCertified.compare
#print axioms stable_visit_compared
#print axioms measurableSet_visitCandidate
#print axioms measurableSet_visitControlled
#print axioms visit_guards_witness
#print axioms visit_enum
#print axioms visit_flag_set
#print axioms visit_flag_layout
#print axioms visit_flag_protected
#print axioms visitFlagPair.nonempty
#print axioms Route.visit_flag_pair
#print axioms stable_visit_flexible_law
#print axioms stable_visit_length_union
#print axioms visit_lift_law
#print axioms visit_lift_law_ae
#print axioms stable_visit_listed
#print axioms visitListed.mono
#print axioms visit_density_rate
#print axioms visitCapture.traces
#print axioms visitMatch.layout
#print axioms visitMatch.witness
#print axioms measurableSet_visitBridgeOpt
#print axioms visitBridgeOpt_decode
#print axioms stable_visit_rate_remainder
#print axioms visit_rate_sign
#print axioms visit_rate_count
#print axioms stable_visit_regular
#print axioms measurableSet_visitReady
#print axioms measurableSet_visitCapture
#print axioms measurableSet_visitSource
#print axioms visitRegular.source
#print axioms visit_spaced
#print axioms stable_visit_surplus
#print axioms visitTrace.listed
#print axioms Route.visit_trace
#print axioms visit_trace_budget
#print axioms visit_flag_budget
#print axioms measurableSet_visitApart
#print axioms measurableSet_visitNearby

#print axioms visitCompared.large_pieces
#print axioms visit_large_budget
#print axioms VisitWitness.remainder_support
#print axioms VisitWitness.large_pieces
#print axioms visit_large_relative
#print axioms visit_large_terms
#print axioms VisitSections.piece_card
#print axioms VisitSections.piece_marks
#print axioms visitResidual.bounds
#print axioms visitResidual.abs_le
#print axioms stable_visit_rate_large
#print axioms VisitWitness.agree_exists

#print axioms VisitWitness.paired_both
#print axioms visitCompared.both_pieces
#print axioms VisitWitness.both_pieces
#print axioms visit_credit_rate
#print axioms visit_one_budget
#print axioms visit_one_precision
#print axioms VisitWitness.one_pair
#print axioms VisitSections.one_side
#print axioms visit_pair_cover
#print axioms stable_visit_pair_far
#print axioms stable_visit_pair_mesh
#print axioms stable_visit_pair_opt
#print axioms stable_visit_pair_range
#print axioms VisitScheme.fits.gap_le
#print axioms VisitLayout.partner_ramp_left
#print axioms VisitLayout.partner_ramp_right
#print axioms VisitScheme.partners.shift_height
#print axioms VisitScheme.partners.shift
#print axioms VisitLayout.inner_lt
#print axioms VisitLayout.piece_capture
#print axioms VisitLayout.ramp_center
#print axioms VisitLayout.ramp_hit
#print axioms stable_visit_rate_both

#print axioms VisitSections.end_bound
#print axioms visitResidual.end_choice
#print axioms visit_end_pack
#print axioms VisitWitness.end_pair
#print axioms visit_end_ratio
#print axioms VisitWitness.long_of_both
#print axioms visitBothComparison.long_ends
#print axioms VisitSections.long_ends
#print axioms stable_visit_rate_ends

#print axioms visit_high_budget
#print axioms VisitWitness.high_ends
#print axioms visitSparseComparison.high_ends
#print axioms visit_inner_high
#print axioms visitLongEnds.high
#print axioms visit_high_filter
#print axioms visit_inner_total
#print axioms visit_one_budget_small
#print axioms stable_visit_rate_both_precision
#print axioms stable_visit_rate_both_small
#print axioms stable_visit_rate_high
#print axioms stable_visit_rate_precision
#print axioms stable_visit_rate_sparse
#print axioms VisitWitness.return_block
#print axioms visit_return_budget
#print axioms visit_returns_rim
#print axioms stable_visit_return_rim
#print axioms visit_return_route
#print axioms VisitSections.piece_charge
#print axioms VisitSections.return_short
#print axioms VisitSections.return_times
#print axioms Route.visit_return_sites
#print axioms stable_visit_return_sites
#print axioms VisitWitness.return_splice
#print axioms stable_visit_return_test
#print axioms VisitWitness.returns_le
#print axioms VisitSections.piece_between
#print axioms VisitSections.piece_le
#print axioms visitSpans.extremes
#print axioms VisitWitness.sparse_ends
#print axioms visitBothComparison.sparse_ends
#print axioms visit_splice_many

#print axioms visit_bounded_budget
#print axioms VisitWitness.width_tests
#print axioms visitSparseComparison.bounded_ends
#print axioms visit_bounded_cuts
#print axioms VisitWitness.bounded_ends
#print axioms VisitWitness.disjoint_ends
#print axioms visitBoundedComparison.disjoint
#print axioms VisitSections.pieceWidths.span
#print axioms visitHighEnds.disjoint
#print axioms visit_edge_affine
#print axioms visit_high_apart
#print axioms visit_high_interval
#print axioms visit_high_retain
#print axioms visit_high_sign
#print axioms visit_high_tubes
#print axioms visit_inner_rival
#print axioms VisitSections.long_of_contains
#print axioms VisitSections.periodic_cuts
#print axioms stable_visit_rate_bounded
#print axioms stable_visit_rate_disjoint
#print axioms visit_refine_end
#print axioms VisitSections.refine_mass_sdiff
#print axioms VisitSections.refine_mass
#print axioms visit_return_cuts
#print axioms VisitSections.subcount
#print axioms VisitSections.select_refined
#print axioms visitLongEnds.subdivide
#print axioms VisitSections.width_cuts
#print axioms stable_visit_width_law

#print axioms visitExteriorCodes_shift
#print axioms visitExteriorCodes_congr
#print axioms measurableSet_visitExteriorCodes
#print axioms measurableSet_visitExteriorCodes_card
#print axioms visitExteriorCodes_sample
#print axioms visitExteriorFlags_shift
#print axioms visitExteriorFlags_congr
#print axioms measurableSet_visitExteriorFlags
#print axioms measurableSet_visitExteriorFlags_card
#print axioms visitExteriorFlags_card
#print axioms visitExteriorFlags_sample
#print axioms measurableSet_visitExteriorPoints
#print axioms visit_exterior_count
#print axioms measurable_visitOrigin
#print axioms visitExteriorDomain_anti
#print axioms visitExteriorDomain.trace
#print axioms visitExteriorDomain.knot
#print axioms visitExteriorDomain.other
#print axioms measurableSet_visitTurns
#print axioms visitTurns.origin
#print axioms visitTurns.congr
#print axioms VisitExteriorMenu.bound
#print axioms measurableSet_visitExteriorMany
#print axioms visitExteriorMany.congr
#print axioms visit_exterior_product
#print axioms stable_visit_exterior
#print axioms visit_exterior_rare
#print axioms visit_opposite_bound
#print axioms stable_visit_opposite
#print axioms visitOppositeMarks.card
#print axioms visitOppositeMarks.mem
#print axioms measurableSet_visitOppositeMarks
#print axioms VisitLayout.displacement_site
#print axioms VisitLayout.displacement_congr
#print axioms visit_opposite_menu
#print axioms visitOppositeTest.congr
#print axioms stable_visit_opposite_event
#print axioms VisitScheme.partners.left_cases
#print axioms visit_opposite_transfer

#print axioms visit_bounded_cuts_after
#print axioms VisitWitness.bounded_ends_after
#print axioms visitExtraSparseComparison.chord_ends
#print axioms VisitWitness.chord_ends
#print axioms BestPath.visit_chord_section
#print axioms visit_copy_chord
#print axioms visit_copy_origin
#print axioms visit_copy_center
#print axioms visit_guards_witness_exact
#print axioms VisitWitness.disjoint_at
#print axioms visitExtraSource.certify
#print axioms visitExtraCertified.compare
#print axioms stable_visit_extra_compared
#print axioms VisitWitness.extra_copies
#print axioms VisitWitness.extra_cuts
#print axioms measurableSet_visitExtraSource
#print axioms visitSource.extra
#print axioms visitExtraCompared.sparse
#print axioms stable_visit_extra_surplus
#print axioms VisitWitness.extra_transfer
#print axioms VisitSections.marked.mono
#print axioms VisitWitness.completeAt.enlarge
#print axioms VisitWitness.completeAt.centerRight
#print axioms VisitLayout.witness_exact
#print axioms visitMatch.witness_exact
#print axioms VisitSections.copies.chordBest
#print axioms visitDisjointEnds.height
#print axioms VisitLayout.ramp_center_sharp
#print axioms stable_visit_rate_chord
#print axioms stable_visit_rate_extra
#print axioms stable_visit_rate_extra_sparse
#print axioms VisitWitness.recorded_rival
#print axioms Route.tube_knot_sharp
#print axioms Route.tube_chord_sharp

#print axioms BestPath.visit_chord_compare
#print axioms BestPath.visit_chord_positive
#print axioms BestPath.visit_chord_order

#print axioms visitAvoid.iff_costs
#print axioms visitAvoid.congr
#print axioms visitAvoid.used
#print axioms measurableSet_visitAvoid
#print axioms stable_visit_mandatory
#print axioms stable_visit_reset
#print axioms visitInside.sum
#print axioms Route.visit_inside_card
#print axioms visitTurnCover.reset_charge
#print axioms Route.visit_reset_clean
#print axioms visitResetClean.shift
#print axioms visitTurnCover.nested
#print axioms BestPath.visit_copy_zero
#print axioms VisitSections.copies.zeroBest
#print axioms Route.visit_replace
#print axioms Route.visit_reset_pins
#print axioms visitTurnCover.reset_price
#print axioms visit_interval_cuts
#print axioms Route.visit_reset_select
#print axioms visitTurnCover.reset
#print axioms stable_visit_signed_turns
#print axioms visitSwitch.congr
#print axioms measurableSet_visitSwitch
#print axioms Route.visit_switch
#print axioms visit_switch_prob

#print axioms Route.toll_append
#print axioms Route.toll_gain_mono
#print axioms Route.toll_avoid_later
#print axioms Route.toll_support_cost
#print axioms stable_toll_atoms
#print axioms tollTailChoice.congr
#print axioms tollTailChoice.eq
#print axioms measurableSet_tollTailChoice
#print axioms Route.toll_tail_choice
#print axioms Route.toll_prefix_switch
#print axioms Route.toll_force
#print axioms stable_toll_force
#print axioms Route.toll_gain_bound
#print axioms Route.toll_horizon
#print axioms Route.toll_interval
#print axioms toll_long_pack
#print axioms stable_toll_rate
#print axioms Route.toll_rule
#print axioms stable_toll_rule
#print axioms BestPath.toll_radius
#print axioms Route.toll_change
#print axioms toll_slide_sum
#print axioms Route.toll_large
#print axioms stable_toll_sparse
#print axioms turnNear.toll_best
#print axioms tollSuccessor.eq
#print axioms tollSuccessor.congr
#print axioms measurableSet_tollSuccessor
#print axioms Route.toll_window_pin
#print axioms Route.toll_support
#print axioms tollSwitch.congr
#print axioms measurableSet_tollSwitch
#print axioms tollSwitch.shift
#print axioms toll_switch_prob
#print axioms Route.toll_window
#print axioms stable_toll_window

#print axioms Route.toll_local_mono
#print axioms Route.toll_barrier_le
#print axioms Route.toll_barrier_avoid
#print axioms Route.toll_gain_pair
#print axioms stable_toll_barrier_rate
#print axioms tollShort.barrier_tail
#print axioms stable_toll_barriers
#print axioms tollBlock.start
#print axioms tollBlock.family
#print axioms tollShort.three
#print axioms tollShort.first
#print axioms Route.toll_local_le
#print axioms visitTurnCover.toll_local
#print axioms tollFamily.cost
#print axioms tollFamily.subset
#print axioms tollFamily.disjoint
#print axioms tollFamily.sum
#print axioms tollFamily.local_sum
#print axioms Route.toll_light_near
#print axioms stable_toll_light
#print axioms visitTurnCover.toll_light
#print axioms visitTurnCover.toll_missing
#print axioms visitTurnCover.toll_count
#print axioms Route.toll_obstacles
#print axioms tollFamily.project
#print axioms tollFamily.pack
#print axioms tollLight.short
#print axioms stable_toll_short

#print axioms toll_cells
#print axioms stable_toll_cells
#print axioms stable_toll_clip
#print axioms pinNext_sum
#print axioms pinNext_inside
#print axioms Route.toll_meter_at
#print axioms Route.toll_meter_start
#print axioms Route.toll_meter_end
#print axioms Route.toll_meter_mono
#print axioms Route.toll_meter_gap
#print axioms visitTurnCover.common_gap
#print axioms visitTurnCover.common_sum
#print axioms Route.toll_curve
#print axioms stable_toll_cut
#print axioms tollShort.single
#print axioms Route.toll_interior
#print axioms Route.toll_interior_pair
#print axioms stable_toll_interior_rate
#print axioms stable_toll_cover
#print axioms stable_toll_middle
#print axioms Route.toll_segment_support
#print axioms Route.toll_segment_gap
#print axioms stable_toll_split
#print axioms Route.toll_meter_double
#print axioms Route.toll_through
#print axioms visitTurnCover.clip

#print axioms toll_follow_loss
#print axioms Route.toll_follow_tail
#print axioms stable_toll_follow_rate
#print axioms Route.toll_follow_steps
#print axioms Route.toll_barrier_span
#print axioms Route.toll_follow_step

#print axioms revealHit.card
#print axioms stable_reveal_hit_budget
#print axioms stable_reveal_budget
#print axioms measurableSet_revealHit
#print axioms revealChoice.count
#print axioms reveal_cell_bound
#print axioms Route.reveal_cover
#print axioms reveal_ready
#print axioms Route.reveal_deep
#print axioms Route.reveal_near
#print axioms stable_reveal_near
#print axioms revealValue.congr
#print axioms measurable_revealValue
#print axioms measurableSet_revealPivot
#print axioms revealPivot.trace
#print axioms revealPivot.hit
#print axioms revealPivot.count
#print axioms RevealPlan.selected.eq
#print axioms RevealPlan.measurable_selected
#print axioms stable_reveal_range
#print axioms Route.reveal_regular
#print axioms stable_reveal_plan
#print axioms stable_reveal_rule
#print axioms reveal_scale
#print axioms measurableSet_revealChoice
#print axioms reveal_slot_bound
#print axioms Route.reveal_drop
#print axioms Route.reveal_restrict
#print axioms Route.reveal_pivot
#print axioms RevealPlan.selected_of_best
#print axioms Route.reveal_choice
#print axioms Route.reveal_cell
#print axioms stable_reveal_tail
#print axioms tollFamily.cost_sum
#print axioms tollRise.sum
#print axioms Route.toll_heavy
#print axioms Route.toll_near_peaks
#print axioms tollTotal.single
#print axioms Route.toll_patch_filter
#print axioms tollPatch.gain
#print axioms tollPatch.pair
#print axioms tollPatch.avoid
#print axioms stable_toll_patch_rate
#print axioms Route.toll_patches
#print axioms tollPeak.exists
#print axioms tollPeak.eq
#print axioms tollPeak.later
#print axioms tollPeak.restrict
#print axioms tollPeak.family
#print axioms tollPatch.strong
#print axioms tollPeakTest.restrict
#print axioms stable_toll_peak_rate
#print axioms Route.measurable_toll_gain
#print axioms Route.measurableSet_tollPeakTest
#print axioms tollPeakTest.congr
#print axioms tollPatches.strong
#print axioms tollWaste.cover
#print axioms tollTotal.waste
#print axioms tollStarts.mem
#print axioms tollPatches.starts
#print axioms tollFamily.pack_sum
#print axioms tollHeavy.radius
#print axioms tollRadius.select
#print axioms stable_toll_starts_rate
#print axioms Route.toll_total
#print axioms stable_toll_total

#print axioms Route.reveal_bracket
#print axioms Route.pinToll_edge
#print axioms Route.pinToll_cross
#print axioms Route.pinToll_later
#print axioms Route.toll_cross
#print axioms toll_mid_energy
#print axioms toll_mid_cross
#print axioms toll_mid_split
#print axioms toll_mid_bound
#print axioms tollNearPeaks.runs
#print axioms tollRun.low
#print axioms tollRun.span
#print axioms tollRun.pin
#print axioms tollRun.cross
#print axioms tollRun.height
#print axioms stable_toll_run_rate
#print axioms tollSurges.bound

#print axioms Route.thick_edge
#print axioms stable_thick_near
#print axioms stable_thick
#print axioms stable_thick_visits
#print axioms stable_thick_block
#print axioms Route.thickBins_le
#print axioms Route.thickBins_contact
#print axioms measurableSet_thickFail
#print axioms thickFail_congr
#print axioms thickFail_law
#print axioms thick_depth
#print axioms stable_thick_local
#print axioms Route.thick_span
#print axioms stable_thick_span
#print axioms Route.toll_gain_nonneg
#print axioms tollArea_eq
#print axioms tollArea_eq_ae
#print axioms tollArea_nonneg
#print axioms measurable_tollArea
#print axioms Route.toll_bend
#print axioms Route.toll_bend_near
#print axioms Route.toll_bend_nonneg
#print axioms stable_toll_bend
#print axioms tollPeak.bend
#print axioms tollPeak.bend_sum
#print axioms Route.toll_bend_sum
#print axioms stable_toll_middle_rate
#print axioms Route.toll_narrow
#print axioms stable_toll_narrow
#print axioms continuous_rampHeight
#print axioms tollRun.ne
#print axioms tollRun.order
#print axioms tollRun.orientation
#print axioms tollRun.no_meet
#print axioms tollRun.edge_ne
#print axioms tollRun.knot_gap
#print axioms tollRun.knot_ne
#print axioms visitMeet.of_chord_eq
#print axioms visitMeet.fee_nonpos
#print axioms Route.rampHeight_prefix
#print axioms stable_toll_peak_height
#print axioms toll_pick
#print axioms tollRun.short
#print axioms stable_toll_run_short
#print axioms tollStatistic.diff
#print axioms tollStatistic.mono
#print axioms tollStatistic.bound
#print axioms tollStatistic.peak
#print axioms tollStatistic.lengths

#print axioms tollBack.reach_left
#print axioms tollBack.room
#print axioms tollMiddle.backs
#print axioms stable_toll_back_rate
#print axioms tollFamily.cover
#print axioms tollTotal.maximal
#print axioms tollMaximal.outside
#print axioms stable_toll_maximal
#print axioms tollReach.ne
#print axioms tollReach.order
#print axioms tollReach.no_meet
#print axioms tollReach.edge_ne
#print axioms tollReach.knot_gap
#print axioms tollReach.knot_ne
#print axioms tollReach.sub
#print axioms tollReach.pin
#print axioms tollReach.cross
#print axioms tollRun.reach
#print axioms tollReach.start
#print axioms tollRun.earlier
#print axioms tollReach.height

#print axioms Route.toll_edges
#print axioms Route.toll_edge_starts
#print axioms Route.toll_edge_mem
#print axioms Route.toll_local_bend
#print axioms Route.toll_local_bend_nonneg
#print axioms Route.toll_local_near
#print axioms Route.toll_overlap_pin
#print axioms Route.toll_overlap_cross
#print axioms Route.toll_overlap_insert
#print axioms Route.toll_overlap_close
#print axioms Route.toll_overlap_off
#print axioms Route.toll_overlap_count
#print axioms stable_toll_overlap
#print axioms toll_overlap_scale
#print axioms toll_overlap_budget
#print axioms Route.toll_sweep
#print axioms tollSweepBend.eq
#print axioms Route.toll_sweep_nonneg
#print axioms Route.toll_sweep_bend
#print axioms Route.measurable_tollSweep
#print axioms tollSweep.congr
#print axioms tollSweepValue_eq
#print axioms tollSweepValue_nonneg
#print axioms measurable_tollSweepValue
#print axioms stable_toll_sweep
#print axioms tollSweepStat.diff
#print axioms tollSweepStat.mono
#print axioms tollSweepStat.bound

#print axioms stable_regional_near
#print axioms stable_regional
#print axioms regional_tubes
#print axioms regional_block
#print axioms regional_sum
#print axioms regionalBudget.le
#print axioms Route.regional_cost
#print axioms stable_regional_cost
#print axioms regional_factors
#print axioms regional_leaves
#print axioms regional_light
#print axioms regional_depth
#print axioms stable_regional_light
#print axioms regional_fourth
#print axioms regional_tube
#print axioms regional_log
#print axioms Route.regional_mass
#print axioms stable_regional_span
#print axioms regional_cell
#print axioms regional_rare
#print axioms regional_cells
#print axioms regional_quiet
#print axioms regionalBudget.mean
#print axioms regional_root
#print axioms regional_bills
#print axioms regional_slide
#print axioms regional_sparse
#print axioms Route.regional_truncated
#print axioms stable_regional_truncated
#print axioms regional_tail
#print axioms regionalRatio_pos
#print axioms regional_tree
#print axioms regionalLoss_pos
#print axioms regional_nodes
#print axioms regional_card
#print axioms Route.toll_advance_sum
#print axioms Route.toll_pin_sum
#print axioms Route.toll_pin_le_advance
#print axioms Route.toll_pin_good
#print axioms toll_cut_budget
#print axioms toll_cut_length
#print axioms stable_toll_cuts
#print axioms Route.toll_full
#print axioms tollTotal.fixed_cut
#print axioms tollTotal.cuts
#print axioms tollFamily.phase
#print axioms tollTotal.sliding

#print axioms tollAverage.step
#print axioms tollBand.eq
#print axioms tollWindows.linear
#print axioms tollAverage.linear
#print axioms toll_band_budget
#print axioms Route.toll_band_bound
#print axioms Route.toll_band_loss
#print axioms StableTollBand.stablePins
#print axioms noJump_iff_stableTollBand
#print axioms NoJump.stableTollBand
#print axioms tollBandSuccess.pins
#print axioms stable_toll_band
#print axioms tollShort.windows
#print axioms tollShort.average
#print axioms Route.toll_pair_band
#print axioms Route.toll_pin_gain
#print axioms tollPad.mono
#print axioms tollWindows.shift
#print axioms tollWindows.zero
#print axioms tollSplits.eq
#print axioms Route.toll_diag
#print axioms Route.toll_data_nonneg
#print axioms Route.toll_data_split
#print axioms Route.toll_splits_nonneg
#print axioms Route.toll_gain_zero
#print axioms tollPeak.before
#print axioms Route.toll_peak_local
#print axioms tollTrim.windows
#print axioms tollTrim.average
#print axioms Route.toll_average_le
#print axioms Route.toll_average_nonneg
#print axioms Route.toll_trim

#print axioms Route.toll_core_eq
#print axioms tollCore.eq
#print axioms tollCore.compare
#print axioms tollCoreBand.compare
#print axioms tollCoreBand.mono
#print axioms Route.toll_capped
#print axioms Route.toll_core_loss
#print axioms StableTollCore.stableTollBand
#print axioms noJump_iff_stableTollCore
#print axioms Route.toll_core_margin
#print axioms stable_toll_core_margin
#print axioms Route.toll_pair_core
#print axioms Route.toll_pair_core_mono
#print axioms StableTollBand.stableTollCore

#print axioms stable_toll_cuts_many
#print axioms tollMany.total
#print axioms tollMany.price
#print axioms tollMany.mixture
#print axioms stable_toll_overlap_many
#print axioms tollMany.mono
#print axioms tollMany.exists_lt
#print axioms toll_pick_many
#print axioms tollWeight.nonneg
#print axioms tollWeight.sum
#print axioms tollCoreBand.weighted
#print axioms stable_toll_ratio
#print axioms stable_toll_sweep_many
#print axioms Route.toll_core_bound
#print axioms Route.toll_weighted
#print axioms stable_toll_weighted

#print axioms NoJump.toll_gain_success
#print axioms Route.toll_data_scale
#print axioms Route.toll_average_scale
#print axioms Route.toll_pair_mean_scale
#print axioms tollGainSuccess.mean
#print axioms NoJump.stableTollMean
#print axioms Route.toll_pair_band_mean
#print axioms StableTollMean.stableTollBand
#print axioms noJump_iff_stableTollMean
