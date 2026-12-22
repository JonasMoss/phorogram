import Count

/-! Axiom audit for the histogram bin-count development. Run after lake build Count. -/

-- Count.Absolute
#print axioms OracleCount.HasEnergyOn.of_absolute

-- Count.Active
#print axioms OracleCount.timeTubeSet_finite
#print axioms OracleCount.timeTubeSet_mono
#print axioms OracleCount.TimeTube.of_dyadic
#print axioms OracleCount.TimeTube.finer
#print axioms OracleCount.TimeTube.variance
#print axioms OracleCount.SupportedDiff.cell
#print axioms OracleCount.TimeTube.charge
#print axioms OracleCount.TimeTube.active_count
#print axioms OracleCount.RuleBand.smooth
#print axioms OracleCount.RuleBand.sign
#print axioms OracleCount.RuleBand.at_distance
#print axioms OracleCount.SupportedDiff.of_rules
#print axioms OracleCount.RuleBand.mono
#print axioms OracleCount.RuleBand.shifted

-- Count.Alphabet
#print axioms OracleCount.signedCode_mem
#print axioms OracleCount.exists_letter
#print axioms OracleCount.signedCode_card
#print axioms OracleCount.signedCode_card_le
#print axioms OracleCount.letter_card
#print axioms OracleCount.listCode_card

-- Count.ApproxGrid
#print axioms OracleCount.GridApprox.mono
#print axioms OracleCount.GridApprox.left_le
#print axioms OracleCount.GridApprox.left_tendsto
#print axioms OracleCount.GridApprox.leftCDF_eventually
#print axioms OracleCount.GridApprox.rounded_eventually
#print axioms OracleCount.GridApprox.rounded_loss
#print axioms OracleCount.PartitionOn.approx_grid

-- Count.Atoms
#print axioms OracleCount.poisson_atom_bounds

-- Count.Bernstein
#print axioms OracleCount.logWeight_lower
#print axioms OracleCount.boundary_sq
#print axioms OracleCount.crossing_log
#print axioms OracleCount.poisson_max_upper
#print axioms OracleCount.poisson_max_bernstein
#print axioms OracleCount.poisson_bernstein

-- Count.BlockChar
#print axioms OracleCount.iindep_counts_of_char

-- Count.BlockFrequency
#print axioms OracleCount.LocalBlock.extend
#print axioms OracleCount.block_frequency
#print axioms OracleCount.occupied_lower

-- Count.BlockLaw
#print axioms OracleCount.ZoneSuccess.append
#print axioms OracleCount.block_law

-- Count.BlockPath
#print axioms OracleCount.empZ_close
#print axioms OracleCount.window_postState
#print axioms OracleCount.blockCenter_bound

-- Count.Blocks
#print axioms OracleCount.independent_regions
#print axioms OracleCount.windowRecord_iIndep
#print axioms OracleCount.window_events_independent

-- Count.Bridge
#print axioms OracleCount.tubeConstant_ge
#print axioms OracleCount.SelectionEvent.chainControl
#print axioms OracleCount.MeshLaws.envelope

-- Count.BufferBase
#print axioms OracleCount.time_width
#print axioms OracleCount.time_surj
#print axioms OracleCount.time_grid

-- Count.BufferCost
#print axioms OracleCount.flat_bin_cost
#print axioms OracleCount.flat_edge_cost
#print axioms OracleCount.flat_bridge_cost

-- Count.BufferEnergy
#print axioms OracleCount.PartitionOn.buffer_energy
#print axioms OracleCount.PartitionOn.buffer_bin_cost

-- Count.BufferParams
#print axioms OracleCount.buffer_params

-- Count.BufferPatch
#print axioms OracleCount.Patch.singleton
#print axioms OracleCount.buffer_patch

-- Count.BufferTubes
#print axioms OracleCount.LinearTube.at_time
#print axioms OracleCount.BufferTubes.outer
#print axioms OracleCount.BufferTubes.envelope
#print axioms OracleCount.BufferTubes.good

-- Count.Chain
#print axioms OracleCount.timePeak_bounds
#print axioms OracleCount.roundingCost_ge
#print axioms OracleCount.timeTube_extra
#print axioms OracleCount.smooth_admissible
#print axioms OracleCount.SelectionEvent.chain
#print axioms OracleCount.SelectionEvent.estimates
#print axioms OracleCount.rounded_chain

-- Count.Charges
#print axioms OracleCount.dyadic_charges

-- Count.Coding
#print axioms OracleCount.listed_abs
#print axioms OracleCount.encode_live
#print axioms OracleCount.encode_increment
#print axioms OracleCount.encode_base

-- Count.Comparator
#print axioms OracleCount.common_comparator

-- Count.Compensated
#print axioms OracleCount.realization_congr
#print axioms OracleCount.timeVariance_congr
#print axioms OracleCount.realization_sub
#print axioms OracleCount.timeVariance_le
#print axioms OracleCount.timeVariance_mem
#print axioms OracleCount.meshPath_of_finset
#print axioms OracleCount.realization_bernstein

-- Count.Condition
#print axioms OracleCount.integrable_iid
#print axioms OracleCount.poissonSample_integral
#print axioms OracleCount.iid_transfer

-- Count.CoreTube
#print axioms OracleCount.CoreEvent.endpoint
#print axioms OracleCount.core_law

-- Count.Cost
#print axioms OracleCount.HasEnergyOn.unit_movement
#print axioms OracleCount.initial_of_hit
#print axioms OracleCount.base_bound
#print axioms OracleCount.approx_endpoint
#print axioms OracleCount.Tube.Path.cost_le

-- Count.Crossing
#print axioms OracleCount.robust_crossings
#print axioms OracleCount.robust_crossings_absolute

-- Count.Cuts
#print axioms OracleCount.Cuts.inc
#print axioms OracleCount.Cuts.mem
#print axioms OracleCount.Cuts.pre
#print axioms OracleCount.Cuts.jump_sum
#print axioms OracleCount.Cuts.intervals
#print axioms OracleCount.Cuts.variation
#print axioms OracleCount.exists_cuts

-- Count.Drift
#print axioms OracleCount.drift_endpoint
#print axioms OracleCount.drift_realization

-- Count.Dyadic
#print axioms OracleCount.Dyadic.mem_cells
#print axioms OracleCount.Dyadic.width_pos
#print axioms OracleCount.Dyadic.width_anti
#print axioms OracleCount.Dyadic.width_succ
#print axioms OracleCount.Dyadic.width_mul
#print axioms OracleCount.Dyadic.left_nonneg
#print axioms OracleCount.Dyadic.left_mono
#print axioms OracleCount.Dyadic.left_lt_right
#print axioms OracleCount.Dyadic.right_le
#print axioms OracleCount.Dyadic.right_sub_left
#print axioms OracleCount.Dyadic.level_intervals
#print axioms OracleCount.Dyadic.parent_valid
#print axioms OracleCount.Dyadic.parent_left
#print axioms OracleCount.Dyadic.parent_right
#print axioms OracleCount.Dyadic.compare_cells
#print axioms OracleCount.Dyadic.Fails.mono
#print axioms OracleCount.Dyadic.Leaf.osc
#print axioms OracleCount.Dyadic.Leaf.separate
#print axioms OracleCount.Dyadic.Leaf.disjoint
#print axioms OracleCount.Dyadic.passing_ancestor
#print axioms OracleCount.Dyadic.Leaf.refines
#print axioms OracleCount.Dyadic.width_depth
#print axioms OracleCount.Dyadic.Leaf.width_lower
#print axioms OracleCount.Dyadic.Leaf.depth
#print axioms OracleCount.Dyadic.passes_at_depth
#print axioms OracleCount.Dyadic.level_covers
#print axioms OracleCount.Dyadic.exists_leaf
#print axioms OracleCount.Dyadic.exists_last
#print axioms OracleCount.Dyadic.children_card
#print axioms OracleCount.Dyadic.cells_card
#print axioms OracleCount.Dyadic.cells_intervals
#print axioms OracleCount.Dyadic.mem_partition
#print axioms OracleCount.Dyadic.partition_intervals
#print axioms OracleCount.Dyadic.partition_covers

-- Count.Energy
#print axioms OracleCount.DisjointIntervals.subintervals
#print axioms OracleCount.DisjointIntervals.sum_integral_le
#print axioms OracleCount.DisjointIntervals.sum_width_le
#print axioms OracleCount.HasEnergyOn.increment
#print axioms OracleCount.HasEnergyOn.variation_sq
#print axioms OracleCount.HasEnergyOn.variation
#print axioms OracleCount.HasEnergyOn.mono
#print axioms OracleCount.HasEnergyOn.rescale
#print axioms OracleCount.HasEnergyOn.oscillation_sq
#print axioms OracleCount.HasEnergyOn.continuousOn
#print axioms OracleCount.HasEnergyOn.child_width
#print axioms OracleCount.HasEnergyOn.child_count
#print axioms OracleCount.restrict_interval
#print axioms OracleCount.integral_cauchy
#print axioms OracleCount.histogram_increment
#print axioms OracleCount.DisjointIntervals.pullback
#print axioms OracleCount.HasEnergyOn.of_increments
#print axioms OracleCount.HasEnergyOn.of_histogram

-- Count.Entropy
#print axioms OracleCount.dyadic_budget
#print axioms OracleCount.peel_variance
#print axioms OracleCount.exp_neg_nat_le_half_pow
#print axioms OracleCount.entropy_cost
#print axioms OracleCount.geometric_iUnion
#print axioms OracleCount.entropy_level
#print axioms OracleCount.entropy_catalogue

-- Count.Envelope
#print axioms OracleCount.Tube.level_exists
#print axioms OracleCount.Tube.firstGood_measurable
#print axioms OracleCount.Tube.firstGood_success
#print axioms OracleCount.Tube.firstGood_tail
#print axioms OracleCount.Tube.envelope_measurable
#print axioms OracleCount.Tube.envelope_ge_one
#print axioms OracleCount.Tube.envelope_dominates
#print axioms OracleCount.Tube.envelope_moment
#print axioms OracleCount.Tube.exists_envelope_fourth
#print axioms OracleCount.Tube.exists_tube_envelope

-- Count.Excursion
#print axioms OracleCount.excursion_event

-- Count.Exp
#print axioms OracleCount.exp_bernstein
#print axioms OracleCount.exp_bernstein_of_le

-- Count.Family
#print axioms OracleCount.physical_family
#print axioms OracleCount.tubeFactor_ge
#print axioms OracleCount.SelectionEvent.tube_mass

-- Count.FieldIndep
#print axioms OracleCount.indep_counts_of_char

-- Count.Fit
#print axioms OracleCount.PartitionOn.disjoint
#print axioms OracleCount.PartitionOn.union_eq
#print axioms OracleCount.PartitionOn.histogram_eq
#print axioms OracleCount.PartitionOn.integrate
#print axioms OracleCount.PartitionOn.histogram_integrable
#print axioms OracleCount.PartitionOn.loss_integrable
#print axioms OracleCount.PartitionOn.totalLoss_eq
#print axioms OracleCount.fitCurve_eq
#print axioms OracleCount.PartitionOn.fitCurve_energy_local
#print axioms OracleCount.PartitionOn.fitCurve_energy

-- Count.FixedBlocks
#print axioms OracleCount.fixed_sample_windows
#print axioms OracleCount.fixed_sample_crossings

-- Count.FixedSample
#print axioms OracleCount.measurable_sampleTimes
#print axioms OracleCount.sampleTimes_law
#print axioms OracleCount.sampleTimes_slice
#print axioms OracleCount.ae_sampleTimes
#print axioms OracleCount.fixed_sample_failure
#print axioms OracleCount.fixed_sample_envelope

-- Count.FlatBlock
#print axioms OracleCount.FlatBlock.competitor
#print axioms OracleCount.NearFit.buffer_loss

-- Count.ForceKnot
#print axioms OracleCount.NearFit.force_knot

-- Count.FreeCounts
#print axioms OracleCount.PartitionOn.free
#print axioms OracleCount.freeLoss_le
#print axioms OracleCount.freeLoss_lt_iff
#print axioms OracleCount.nearFit_free_iff
#print axioms OracleCount.mem_nearCounts
#print axioms OracleCount.nearCounts_mono
#print axioms OracleCount.nearCounts_nonempty
#print axioms OracleCount.mem_limitCounts
#print axioms OracleCount.nearCounts_stable
#print axioms OracleCount.limitCounts_nonempty

-- Count.FreeMeas
#print axioms OracleCount.freeLoss_lt_grid
#print axioms OracleCount.freeLoss_measurable
#print axioms OracleCount.mem_nearCounts_grid
#print axioms OracleCount.nearCounts_measurable
#print axioms OracleCount.limitCounts_measurable
#print axioms OracleCount.grid_eventually_in_limits

-- Count.FreeRange
#print axioms OracleCount.free_counts_stable
#print axioms OracleCount.freeMinCount_measurable
#print axioms OracleCount.freeMaxCount_measurable
#print axioms OracleCount.free_counts_bounds
#print axioms OracleCount.free_counts_mem
#print axioms OracleCount.free_counts_range
#print axioms OracleCount.free_counts_integrable
#print axioms OracleCount.grid_eventually_between
#print axioms OracleCount.freeMinCount_pos

-- Count.FreeRisk
#print axioms OracleCount.free_counts_lower
#print axioms OracleCount.expected_freeMaxCount_upper
#print axioms OracleCount.expected_free_counts

-- Count.Grid
#print axioms OracleCount.PartitionOn.split
#print axioms OracleCount.PartitionOn.split_loss
#print axioms OracleCount.NearFit.gridSplitBound
#print axioms OracleCount.NearFit.separate
#print axioms OracleCount.RobustCrossing.occupied_bin
#print axioms OracleCount.NearFit.crossings_le_occupied
#print axioms OracleCount.unit_partition
#print axioms OracleCount.mem_gridPartitions
#print axioms OracleCount.gridMinimizer_exists
#print axioms OracleCount.grid_extrema

-- Count.GridCounts
#print axioms OracleCount.expected_grid_counts

-- Count.GridRange
#print axioms OracleCount.gridMinCount_measurable
#print axioms OracleCount.gridMaxCount_measurable
#print axioms OracleCount.gridCounts_attained
#print axioms OracleCount.GridMinimizer.gridCounts
#print axioms OracleCount.gridMinCount_nonneg
#print axioms OracleCount.gridMinCount_le_gridMaxCount
#print axioms OracleCount.gridMaxCount_le_gridSup
#print axioms OracleCount.gridMaxCount_nonneg
#print axioms OracleCount.gridMaxCount_integrable
#print axioms OracleCount.gridMinCount_integrable
#print axioms OracleCount.gridMinCount_integral_lower

-- Count.GridSup
#print axioms OracleCount.PartitionOn.occupied_le
#print axioms OracleCount.measurable_sampleMass
#print axioms OracleCount.measurable_occupied
#print axioms OracleCount.PartitionOn.measurable_totalLoss
#print axioms OracleCount.measurableSet_gridMinimizer
#print axioms OracleCount.gridSup_measurable
#print axioms OracleCount.GridMinimizer.le_gridSup
#print axioms OracleCount.gridSup_nonneg
#print axioms OracleCount.gridSup_le
#print axioms OracleCount.gridSup_le_n

-- Count.Guards
#print axioms OracleCount.zone_guard

-- Count.Histogram
#print axioms OracleCount.integral_density
#print axioms OracleCount.density_mass
#print axioms OracleCount.density_bounds
#print axioms OracleCount.binLoss_eq
#print axioms OracleCount.binLoss_eq_integral
#print axioms OracleCount.scaled_binLoss
#print axioms OracleCount.binLoss_expand
#print axioms OracleCount.split_gain
#print axioms OracleCount.gain_pos_iff
#print axioms OracleCount.gain_central
#print axioms OracleCount.chordError_eq
#print axioms OracleCount.split_gain_chord
#print axioms OracleCount.gain_of_le_half
#print axioms OracleCount.gain_robust

-- Count.Isometry
#print axioms OracleCount.compensated_isometry
#print axioms OracleCount.MeshLaws.mesh_moments

-- Count.JointShift
#print axioms OracleCount.timePeak_le_of_tubeMass
#print axioms OracleCount.joint_shift_event

-- Count.JointTube
#print axioms OracleCount.tubeMass_formula
#print axioms OracleCount.MeshLaws.tube_event
#print axioms OracleCount.MeshLaws.tube_envelope
#print axioms OracleCount.MeshLaws.fourth_moment_envelope

-- Count.Jump
#print axioms OracleCount.meshTag_eq
#print axioms OracleCount.meshTag_spec
#print axioms OracleCount.tendsto_meshTag
#print axioms OracleCount.mesh_jump_sum
#print axioms OracleCount.tendsto_jump_sum

-- Count.Knots
#print axioms OracleCount.PartitionOn.integral_in_bin
#print axioms OracleCount.PartitionOn.at_knot
#print axioms OracleCount.PartitionOn.integral_eq_fittedCDF
#print axioms OracleCount.PartitionOn.crossing_iff

-- Count.LeafBound
#print axioms OracleCount.sampleTimes_injective
#print axioms OracleCount.potential_charge
#print axioms OracleCount.starts_cover

-- Count.LeafCharge
#print axioms OracleCount.leaf_charge

-- Count.LeafSum
#print axioms OracleCount.leaf_sum

-- Count.Limit
#print axioms OracleCount.measureReal_eventually_le
#print axioms OracleCount.bernstein_limit
#print axioms OracleCount.poisson_limit_bernstein
#print axioms OracleCount.bernstein_catalogue

-- Count.ListedTail
#print axioms OracleCount.preState_left
#print axioms OracleCount.cellData_sum
#print axioms OracleCount.listed_congr_state
#print axioms OracleCount.listedPolicy_eq
#print axioms OracleCount.cellData_no_fixed_jump
#print axioms OracleCount.listed_left_at
#print axioms OracleCount.listed_left
#print axioms OracleCount.listed_meshPath
#print axioms OracleCount.listed_bernstein

-- Count.Live
#print axioms OracleCount.mem_liveCells
#print axioms OracleCount.mem_liveList
#print axioms OracleCount.live_energy
#print axioms OracleCount.live_base_budget
#print axioms OracleCount.live_budget

-- Count.LocalCounts
#print axioms OracleCount.size_partition
#print axioms OracleCount.indep_complement

-- Count.LocalCrossing
#print axioms OracleCount.windowField_le
#print axioms OracleCount.window_crossings

-- Count.LocalEnvelope
#print axioms OracleCount.MeshLaws.trim
#print axioms OracleCount.local_envelope

-- Count.LocalTransfer
#print axioms OracleCount.local_transfer
#print axioms OracleCount.local_integral_transfer

-- Count.LocalWindow
#print axioms OracleCount.Dyadic.WindowTail.of_mesh_counts
#print axioms OracleCount.preState_windowTail

-- Count.Lower
#print axioms OracleCount.large_counts_of_blocks
#print axioms OracleCount.WithHighProbability.transfer
#print axioms OracleCount.lower_of_frequency
#print axioms OracleCount.lower_of_tube_frequency

-- Count.LowerBlock
#print axioms OracleCount.NearFit.block_crossings
#print axioms OracleCount.NearFit.blocks_le_occupied

-- Count.LowerScale
#print axioms OracleCount.lower_scale

-- Count.Majorant
#print axioms OracleCount.occupied_majorant
#print axioms OracleCount.cube_scale

-- Count.Margins
#print axioms OracleCount.postState_eq
#print axioms OracleCount.jumpRem_sum_le
#print axioms OracleCount.crossings_lower

-- Count.Mass
#print axioms OracleCount.time_le_tubeMass
#print axioms OracleCount.tubeMass_mono
#print axioms OracleCount.tubeMass_eq_zero
#print axioms OracleCount.tubeTime_integral
#print axioms OracleCount.covering_radius

-- Count.Merge
#print axioms OracleCount.NearFit.adjacent_heights
#print axioms OracleCount.NearFit.next_occupied

-- Count.Mesh
#print axioms OracleCount.tendsto_time_sum
#print axioms OracleCount.MeshPath.convergence
#print axioms OracleCount.fixed_list_bernstein

-- Count.Mixture
#print axioms OracleCount.measurable_draw
#print axioms OracleCount.measurable_batch
#print axioms OracleCount.measurable_size
#print axioms OracleCount.poissonSample_restrict
#print axioms OracleCount.poissonSample_size
#print axioms OracleCount.ae_poissonSample
#print axioms OracleCount.poissonSample_event

-- Count.Moments
#print axioms OracleCount.poisson_centered
#print axioms OracleCount.poisson_four
#print axioms OracleCount.MeshLaws.end_moments

-- Count.Nonattain
#print axioms OracleCount.two_unit_le
#print axioms OracleCount.two_better
#print axioms OracleCount.two_freeLoss
#print axioms OracleCount.two_nonattain

-- Count.Oscillation
#print axioms OracleCount.window_mesh
#print axioms OracleCount.mesh_detects
#print axioms OracleCount.poisson_window_oscillation

-- Count.PackScale
#print axioms OracleCount.pack_scale

-- Count.PackSuccess
#print axioms OracleCount.pack_success

-- Count.Packing
#print axioms OracleCount.packing
#print axioms OracleCount.packed_successes

-- Count.PhysicalCross
#print axioms OracleCount.block_sqrt
#print axioms OracleCount.centered_preState
#print axioms OracleCount.physical_crossings

-- Count.Poisson
#print axioms OracleCount.lintegral_poissonTilt
#print axioms OracleCount.poissonTilt_step
#print axioms OracleCount.past_indep
#print axioms OracleCount.measurable_past
#print axioms OracleCount.measurable_weight
#print axioms OracleCount.poisson_exp_identity
#print axioms OracleCount.poisson_log_tail
#print axioms OracleCount.poisson_log_max

-- Count.PoissonWindow
#print axioms OracleCount.measurableSet_batch_injective
#print axioms OracleCount.poissonSample_injective
#print axioms OracleCount.windowJumps_mem
#print axioms OracleCount.windowCell_subset
#print axioms OracleCount.windowCell_pairwise
#print axioms OracleCount.window_cellData_eq
#print axioms OracleCount.window_cellData_ae
#print axioms OracleCount.windowCell_rate
#print axioms OracleCount.window_mesh_laws

-- Count.Powers
#print axioms OracleCount.interpolate_cells
#print axioms OracleCount.CellBudget.length
#print axioms OracleCount.CellBudget.bernstein

-- Count.Process
#print axioms OracleCount.measurable_preState
#print axioms OracleCount.preState_zero
#print axioms OracleCount.MeshLaws.interior
#print axioms OracleCount.MeshLaws.good
#print axioms OracleCount.MeshLaws.simultaneous
#print axioms OracleCount.MeshLaws.continuous_tail
#print axioms OracleCount.MeshLaws.smooth_event

-- Count.Realize
#print axioms OracleCount.Cuts.mixed_sum
#print axioms OracleCount.segmentDrift_eq
#print axioms OracleCount.realize_scale

-- Count.Region
#print axioms OracleCount.region_le
#print axioms OracleCount.region_simple
#print axioms OracleCount.region_count
#print axioms OracleCount.region_mono
#print axioms OracleCount.window_region
#print axioms OracleCount.region_indep
#print axioms OracleCount.region_prod
#print axioms OracleCount.region_iInter
#print axioms OracleCount.region_pair

-- Count.Replacement
#print axioms OracleCount.IsKnot.allowed
#print axioms OracleCount.Patch.append
#print axioms OracleCount.Patch.disjoint
#print axioms OracleCount.Patch.loss_append
#print axioms OracleCount.PartitionOn.inside_patch
#print axioms OracleCount.NearFit.replace_loss
#print axioms OracleCount.PartitionOn.inside_loss

-- Count.ReturnTube
#print axioms OracleCount.return_tube

-- Count.Rounding
#print axioms OracleCount.Dyadic.clock_bounds
#print axioms OracleCount.Dyadic.clock_increment
#print axioms OracleCount.Dyadic.quantize_error
#print axioms OracleCount.Dyadic.anchors
#print axioms OracleCount.Dyadic.Leaf.owns_closed
#print axioms OracleCount.Dyadic.Leaf.left_order
#print axioms OracleCount.Dyadic.exists_rounded_energy
#print axioms OracleCount.Dyadic.exists_rounded_strong
#print axioms OracleCount.Dyadic.exists_rounded
#print axioms OracleCount.Dyadic.rounded_zero

-- Count.RuleIntegral
#print axioms OracleCount.Dyadic.Rounded.measurable_Ico
#print axioms OracleCount.Dyadic.Rounded.measurable_Icc
#print axioms OracleCount.Dyadic.Rounded.rule_integrable

-- Count.Sample
#print axioms OracleCount.sampleMass_card
#print axioms OracleCount.sampleMass_eq
#print axioms OracleCount.sampleMass_split
#print axioms OracleCount.sampleMass_unit
#print axioms OracleCount.leftCDF_mono
#print axioms OracleCount.rightCDF_le_leftCDF
#print axioms OracleCount.singleton_knot
#print axioms OracleCount.sampleGain_eq
#print axioms OracleCount.sampleMass_lower
#print axioms OracleCount.sampleHeight_le
#print axioms OracleCount.GridSplitBound.chord
#print axioms OracleCount.GridSplitBound.chord_zero
#print axioms OracleCount.exists_grid_crossing
#print axioms OracleCount.robust_grid_gain
#print axioms OracleCount.GridSplitBound.separate

-- Count.Selection
#print axioms OracleCount.selection_event
#print axioms OracleCount.SelectionEvent.apply_code
#print axioms OracleCount.CellBudget.rescale
#print axioms OracleCount.SelectionEvent.base
#print axioms OracleCount.SelectionEvent.increment

-- Count.Shift
#print axioms OracleCount.MeshLaws.piecewise_event
#print axioms OracleCount.terminalSign_admissible
#print axioms OracleCount.MeshLaws.sign_event
#print axioms OracleCount.uniform_chain_tail
#print axioms OracleCount.shift_cutoff
#print axioms OracleCount.simultaneous_shift

-- Count.SignMesh
#print axioms OracleCount.MeshLaws.sign_limit
#print axioms OracleCount.MeshLaws.sign_bound

-- Count.SignMoments
#print axioms OracleCount.MeshLaws.sign_moments
#print axioms OracleCount.MeshLaws.positive_excursion

-- Count.SignTail
#print axioms OracleCount.fewBreaks_of_continuous
#print axioms OracleCount.fewBreaks_sign
#print axioms OracleCount.FewBreaks.countable_hits
#print axioms OracleCount.listed_exceptional_times
#print axioms OracleCount.listed_bernstein_off

-- Count.Snap
#print axioms OracleCount.PartitionOn.occupied_grid_le
#print axioms OracleCount.snap_windows

-- Count.SnapCost
#print axioms OracleCount.snap_cost

-- Count.Splitting
#print axioms OracleCount.measurable_countIn
#print axioms OracleCount.phase_integrable
#print axioms OracleCount.poissonSample_char
#print axioms OracleCount.sum_countIn
#print axioms OracleCount.countIn_char
#print axioms OracleCount.countIn_law
#print axioms OracleCount.measurable_countTest
#print axioms OracleCount.countTest_sum
#print axioms OracleCount.countIn_independent

-- Count.Starts
#print axioms OracleCount.PartitionOn.starts

-- Count.Stopping
#print axioms OracleCount.HasEnergyOn.failing_card
#print axioms OracleCount.Dyadic.level_covers_Ioc
#print axioms OracleCount.energy_stopping

-- Count.Success
#print axioms OracleCount.few_successes

-- Count.Tanaka
#print axioms OracleCount.jumpRem_identity
#print axioms OracleCount.jumpRem_lower
#print axioms OracleCount.jumpRem_upper

-- Count.Terminal
#print axioms OracleCount.fixed_sample_terminal
#print axioms OracleCount.fixed_sample_potential

-- Count.Triples
#print axioms OracleCount.triples_path

-- Count.Tube
#print axioms OracleCount.Tube.grad_mem
#print axioms OracleCount.Tube.grad_core
#print axioms OracleCount.Tube.continuous_grad
#print axioms OracleCount.Tube.phi_support
#print axioms OracleCount.Tube.phi_lip
#print axioms OracleCount.Tube.phi_hasDerivAt
#print axioms OracleCount.Tube.remainder_nonneg
#print axioms OracleCount.Tube.remainder_core
#print axioms OracleCount.Tube.test_mem
#print axioms OracleCount.Tube.continuous_remainder
#print axioms OracleCount.Tube.continuous_test
#print axioms OracleCount.Tube.test_outside
#print axioms OracleCount.Tube.correction_le
#print axioms OracleCount.Tube.move_identity
#print axioms OracleCount.Tube.mass_le_payment
#print axioms OracleCount.Tube.path_identity
#print axioms OracleCount.Tube.path_mass_bound
#print axioms OracleCount.Tube.chainWeight_summable
#print axioms OracleCount.Tube.chain_bound
#print axioms OracleCount.Tube.bootstrap
#print axioms OracleCount.Tube.mass_le_budget
#print axioms OracleCount.Tube.Path.ratio_le
#print axioms OracleCount.Tube.peak_bounds
#print axioms OracleCount.Tube.chainFactor_ge_one
#print axioms OracleCount.Tube.uniform_tube_bound

-- Count.TubeMass
#print axioms OracleCount.tube_mass

-- Count.TubePath
#print axioms OracleCount.batchZ_sample
#print axioms OracleCount.batchZ_inc

-- Count.TubeProb
#print axioms OracleCount.zone_mean
#print axioms OracleCount.linear_tube

-- Count.TubeSteps
#print axioms OracleCount.linearTube_steps
#print axioms OracleCount.tube_steps_params

-- Count.TwoCost
#print axioms OracleCount.edge_one
#print axioms OracleCount.edge_two
#print axioms OracleCount.edge_inc
#print axioms OracleCount.edge_better
#print axioms OracleCount.merge_of_downward

-- Count.TwoEvent
#print axioms OracleCount.two_sample_measurable
#print axioms OracleCount.two_sample_positive

-- Count.TwoLimits
#print axioms OracleCount.two_limitCounts
#print axioms OracleCount.two_limits
#print axioms OracleCount.nonattainment_positive
#print axioms OracleCount.two_order_stats

-- Count.UniformTime
#print axioms OracleCount.hasDerivAt_cdf
#print axioms OracleCount.continuous_cdf
#print axioms OracleCount.strictMonoOn_cdf
#print axioms OracleCount.cdf_image_Ioc
#print axioms OracleCount.linearLaw_map_cdf
#print axioms OracleCount.linearLaw_pi_map_cdf
#print axioms OracleCount.linearLaw_pi_interior
#print axioms OracleCount.pi_ae_injective

-- Count.Upper
#print axioms OracleCount.expected_occupied_upper
#print axioms OracleCount.expected_gridSup_upper

-- Count.UpperScale
#print axioms OracleCount.upper_scales

-- Count.WindowCharge
#print axioms OracleCount.Starts.count_le
#print axioms OracleCount.Starts.charge

-- Count.WindowKnot
#print axioms OracleCount.window_preState
#print axioms OracleCount.window_knot

-- Count.WindowMax
#print axioms OracleCount.fixed_sample_max

-- Count.WindowRecord
#print axioms OracleCount.windowRecord_measurable
#print axioms OracleCount.windowField_count
#print axioms OracleCount.windowField_cells
#print axioms OracleCount.recordSet_measurable
#print axioms OracleCount.recordSet_subset
#print axioms OracleCount.recordSet_ae
#print axioms OracleCount.windowRecord_indep
#print axioms OracleCount.outside_rate

-- Count.Windows
#print axioms OracleCount.Dyadic.window_event
#print axioms OracleCount.Dyadic.WindowControl.oscillation
#print axioms OracleCount.Dyadic.WindowControl.at_scale
#print axioms OracleCount.Dyadic.WindowControl.global
#print axioms OracleCount.Dyadic.WindowTail.of_laws

-- Count.ZoneMax
#print axioms OracleCount.zone_max
