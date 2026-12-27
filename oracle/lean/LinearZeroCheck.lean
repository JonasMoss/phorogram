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

/-! Binary inputs, adaptive stopping and loss query charges. -/

#print axioms Adaptive.bits_le
#print axioms Adaptive.next_digit
#print axioms Adaptive.sample_error
#print axioms Adaptive.query_grid
#print axioms Adaptive.denom_le
#print axioms Adaptive.reject
#print axioms Adaptive.exact_result
#print axioms Adaptive.reached_probability
#print axioms Adaptive.ae_first_exact
#print axioms Adaptive.readCost_eq
#print axioms Adaptive.expected_input_bits
#print axioms Adaptive.expected_queries
#print axioms Adaptive.cutoff
#print axioms Adaptive.query
#print axioms Adaptive.centre_query
#print axioms Adaptive.Query.num_den
#print axioms Adaptive.expected_price

/-! Executable scan, width reconstruction and integer comparisons. -/

#print axioms Scan.Q.Bits.scan_bits_shared
#print axioms Scan.Q.Bits.shared_eq_records
#print axioms Scan.Q.Bits.shared_points
#print axioms Scan.Q.Bits.passes_single
#print axioms Scan.Q.Bits.ordered_records_real
#print axioms Scan.Q.Bits.ordered_tests
#print axioms Scan.Q.Bits.ordered_bits
#print axioms Approx.Bits.anchored
#print axioms Approx.Bits.certified_ticks
#print axioms Approx.Bits.rational_bits
#print axioms Approx.Bits.rational_calls
#print axioms LossBits.eval_bits
#print axioms LossBits.cross_bits
#print axioms LossBits.eval_le_iff
#print axioms LossBits.rational_loss
#print axioms LossBits.dyadic_bits
#print axioms LossBits.checkInt_eq
#print axioms LossBits.exists_sized_solver
#print axioms LossBits.testAt_bits
#print axioms Adaptive.edge_count
#print axioms Adaptive.runJobs
#print axioms Adaptive.Job.bounded
#print axioms Adaptive.work_bound
#print axioms Adaptive.expected_accounted
#print axioms Adaptive.expected_bits

/-! Path selection for proposed runs. Accuracy requires coverage. -/

#print axioms GridPath.visits_le
#print axioms GridPath.shortest
#print axioms GridPath.row_bits
#print axioms GridPath.good
#print axioms GridPath.sound
#print axioms GridPath.sized
#print axioms GridPath.path_word
#print axioms GridPath.price_bound
#print axioms GridPath.expected_path

/-! Three starting cases and the conditional cost transfer. -/

#print axioms GridPath.edgeList_mem
#print axioms GridPath.sparse
#print axioms GridPath.free_bits
#print axioms GridPath.charge_bound
#print axioms GridPath.expected_oracle

/-! Coverage and expected charges for the concrete generator. -/

#print axioms GridPath.project_spec
#print axioms GridPath.anchored_cut
#print axioms GridPath.free_cut
#print axioms GridPath.filter_walk
#print axioms GridPath.ordered_cuts
#print axioms GridPath.free_start_match
#print axioms GridPath.inner_match
#print axioms GridPath.run_bracket
#print axioms GridPath.suffix_exact
#print axioms GridPath.SegmentData.anchored
#print axioms GridPath.SegmentData.stationary
#print axioms GridPath.SegmentData.fixed
#print axioms GridPath.SegmentData.initial
#print axioms GridPath.reaches_optimal
#print axioms GridPath.covers
#print axioms GridPath.solver_sound
#print axioms GridPath.round_exact
#print axioms GridPath.expected
#print axioms GridPath.Meter.choose_spec
#print axioms GridPath.Meter.layer_spec
#print axioms GridPath.Meter.layers_spec
#print axioms GridPath.Meter.finish_spec
#print axioms GridPath.Meter.graph_eq
#print axioms GridPath.Meter.prepare_eq
#print axioms GridPath.Meter.lossCall_eq
#print axioms GridPath.Meter.sizes
#print axioms GridPath.Meter.call_bound
#print axioms GridPath.Meter.attempt_eq
#print axioms GridPath.Meter.attempt_bound
#print axioms GridPath.Meter.key_length
#print axioms GridPath.Meter.place_stored
#print axioms GridPath.Meter.raw_stored
#print axioms GridPath.Meter.anchored_suffix
#print axioms GridPath.Meter.free_suffix
#print axioms GridPath.Meter.local_price
#print axioms GridPath.Meter.stops
#print axioms GridPath.Meter.measurable_total
#print axioms GridPath.Meter.fee_le
#print axioms GridPath.Meter.total_le
#print axioms GridPath.Meter.expected_total
#print axioms GridPath.Meter.Serial.val_pack
#print axioms GridPath.Meter.Serial.add_cell
#print axioms GridPath.Meter.Serial.sub_cell
#print axioms GridPath.Meter.Serial.ripple_bound
#print axioms GridPath.Meter.Serial.ripple_spec
#print axioms GridPath.Meter.Serial.plus
#print axioms GridPath.Meter.Serial.minus
#print axioms GridPath.Meter.Serial.times_spec
#print axioms GridPath.Meter.Serial.divide_spec
#print axioms GridPath.Meter.Serial.div_mod
#print axioms GridPath.Meter.Serial.root_spec
#print axioms GridPath.Meter.Serial.ratio_spec
#print axioms GridPath.Meter.Serial.euclid_spec
#print axioms GridPath.Meter.Serial.gcd_spec
#print axioms GridPath.Meter.Serial.Op.spec
#print axioms GridPath.Meter.Serial.replay_spec
#print axioms GridPath.Meter.Serial.convert
#print axioms GridPath.Meter.Serial.bitTotal_le
#print axioms GridPath.Meter.Serial.expected_bits
#print axioms GridPath.Meter.Serial.tick_spec
#print axioms GridPath.Meter.Serial.anchored_tick
#print axioms GridPath.Meter.Serial.anchored_width
#print axioms GridPath.Meter.Serial.free_tick
#print axioms GridPath.Meter.Serial.anchor_le
#print axioms GridPath.Meter.Serial.tick_price
#print axioms GridPath.Meter.Serial.expected_ticks
#print axioms GridPath.Meter.Serial.trial_root
#print axioms GridPath.Meter.Serial.scan_le
#print axioms GridPath.Meter.Serial.scan_price
#print axioms GridPath.Meter.Serial.expected_scan
#print axioms GridPath.Meter.Serial.Code.Call.fits
#print axioms GridPath.Meter.Serial.Code.cpu_eq
#print axioms GridPath.Meter.Serial.Code.execute
#print axioms GridPath.Meter.Serial.Code.export_spec
#print axioms GridPath.Meter.Serial.Code.reduced_out
#print axioms GridPath.Meter.Serial.Code.norm_out
#print axioms GridPath.Meter.Serial.Code.imul_out
#print axioms GridPath.Meter.Serial.Code.div_out
#print axioms GridPath.Meter.Serial.Code.less_out
#print axioms GridPath.Meter.Serial.Code.rank_eq
#print axioms GridPath.Meter.Serial.Code.validP_out
#print axioms GridPath.Meter.Serial.Code.widthP_out
#print axioms GridPath.Meter.Serial.Code.trial_out
#print axioms GridPath.Meter.Serial.Code.decodeP_out
#print axioms GridPath.Meter.Serial.Code.keyList_out
#print axioms GridPath.Meter.Serial.Code.edgeKeys_out
#print axioms GridPath.Meter.Serial.Code.keyLE_out
#print axioms GridPath.Meter.Serial.Code.sorted
#print axioms GridPath.Meter.Serial.Code.ordered_out
#print axioms GridPath.Meter.Serial.Code.dataP_out
#print axioms GridPath.Meter.Serial.Code.bisect_out
#print axioms GridPath.Meter.Serial.Code.anchored_out
#print axioms GridPath.Meter.Serial.Code.placeP_out
#print axioms GridPath.Meter.Serial.Code.propose_out
#print axioms GridPath.Meter.Serial.Code.finishP_out
#print axioms GridPath.Meter.Serial.Code.probeP_out
#print axioms GridPath.Meter.Serial.Code.legalP_out
#print axioms GridPath.Meter.Serial.Code.arcsP_out
#print axioms GridPath.Meter.Serial.Code.solveP_out
#print axioms GridPath.Meter.Serial.Code.checkP_out
#print axioms GridPath.Meter.Serial.Code.program_out
#print axioms GridPath.Meter.Serial.Code.serial_round
#print axioms GridPath.Meter.Serial.Code.Tape.work_le
#print axioms GridPath.Meter.Serial.Code.instructions_spec
#print axioms GridPath.Meter.Serial.Code.retry_stop
#print axioms GridPath.Meter.Serial.Code.exact_sequence
#print axioms GridPath.Meter.Serial.Code.checked_work
#print axioms GridPath.Meter.Serial.Code.arithmetic_stop
#print axioms GridPath.Meter.Serial.Code.expected_arithmetic
#print axioms GridPath.Meter.Serial.Code.Count.instruction_bound
#print axioms GridPath.Meter.Serial.Code.Count.expected_of_width
#print axioms GridPath.Meter.Serial.Code.Width.width_bound
#print axioms GridPath.Meter.Serial.Code.Width.budget
#print axioms GridPath.Meter.Serial.Code.Width.expected_ramp_arithmetic
