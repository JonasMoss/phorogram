import HaarRisk.CartAncestry
import HaarRisk.CartAlign
import HaarRisk.CartAnchor
import HaarRisk.CartAudit
import HaarRisk.CartBranch
import HaarRisk.CartCancel
import HaarRisk.CartFinite
import HaarRisk.CartGate
import HaarRisk.CartGrid
import HaarRisk.CartLayers
import HaarRisk.CartLocal
import HaarRisk.CartLong
import HaarRisk.CartMidpoint
import HaarRisk.CartParent
import HaarRisk.CartPeaks
import HaarRisk.CartRanges
import HaarRisk.CartRecovery
import HaarRisk.CartShort
import HaarRisk.CartSigned
import HaarRisk.CartSpine
import HaarRisk.CartSweep
import HaarRisk.CartTilt
import HaarRisk.CartWallStep
import HaarRisk.CartWedge
import HaarRisk.CartWindow
import HaarRisk.CartTwo
import HaarRisk.CartEqual
import HaarRisk.CartDepth

open OracleCount.Cart

#print axioms Ancestry.contact
#print axioms Ancestry.bridge_chord
#print axioms Ancestry.bridge_negative
#print axioms Ancestry.bridge_positive
#print axioms Ancestry.bridge_pair
#print axioms Ancestry.bridge_direct
#print axioms Ancestry.bridge_normal_tail
#print axioms Ancestry.bridge_likelihood
#print axioms Ancestry.bridge_thresholds
#print axioms Ancestry.bridge_excursion
#print axioms Ancestry.bridge_budgets
#print axioms Ancestry.bridge_transfer
#print axioms Ancestry.bridge_pair_mean
#print axioms Ancestry.bridge_direct_mean
#print axioms Ancestry.product_test_at
#print axioms Ancestry.product_test
#print axioms equal_best
#print axioms versus_equal
#print axioms middle_half
#print axioms middle_half_blocks
#print axioms Depth.any_pruning
#print axioms Depth.attainable
#print axioms Two.two_steps
#print axioms Two.tubes
#print axioms Two.compare
#print axioms Align.residual_bounds
#print axioms Align.localization
#print axioms Align.pruning
#print axioms Align.draw_bounds
#print axioms Align.exterior
#print axioms Align.bridge
#print axioms Align.variance
#print axioms Align.geometry
#print axioms Align.interval
#print axioms Align.same_cut
#print axioms Align.height_error
#print axioms Align.ratio_error
#print axioms Align.width
#print axioms Align.root_point
#print axioms Align.root_moments
#print axioms Align.accumulate
#print axioms Align.budgets
#print axioms Align.branch_gap
#print axioms Anchor.mean
#print axioms Anchor.factor_bounds
#print axioms Anchor.factor_mean
#print axioms Anchor.product_bound
#print axioms Anchor.false_positive
#print axioms Anchor.integer_factor
#print axioms Audit.fraction
#print axioms Audit.split_noise
#print axioms Audit.position_mean
#print axioms Audit.branch_cost
#print axioms Audit.moment_step
#print axioms Audit.moments
#print axioms Audit.draw
#print axioms Audit.accumulate
#print axioms Audit.address_mean
#print axioms Audit.match_loss
#print axioms Audit.Scale.bounds
#print axioms Audit.Scale.terminal
#print axioms Audit.Scale.compare
#print axioms Audit.Scale.loss_le
#print axioms Audit.telescope
#print axioms Audit.branch_gap
#print axioms Audit.gap_test
#print axioms Branch.witness
#print axioms Branch.chord
#print axioms Branch.possible
#print axioms Branch.gain_eq
#print axioms Branch.stump
#print axioms Branch.charge_one
#print axioms Branch.reserve
#print axioms Branch.enclosed
#print axioms Cancel.retained
#print axioms Cancel.centered
#print axioms Cancel.exterior
#print axioms Cancel.log_derivative
#print axioms Cancel.accumulate
#print axioms Cancel.clipped
#print axioms Cancel.budgets
#print axioms Cancel.branch_gap
#print axioms Long.candidate
#print axioms Long.noise_floor
#print axioms Long.band_lower
#print axioms Long.curvature_budget
#print axioms Long.cell_gap
#print axioms Gate.price_bounds
#print axioms Gate.early_bounds
#print axioms Gate.short_step
#print axioms Gate.short_loss
#print axioms Gate.pass_frontier
#print axioms Gate.midpoint
#print axioms Gate.screened
#print axioms Gate.horizon
#print axioms Gate.last_slope
#print axioms Gate.free_middle
#print axioms Gate.wall
#print axioms Gate.giant_loss
#print axioms Gate.weighted_test
#print axioms Gate.replace_score
#print axioms Gate.contact_test
#print axioms Gate.gap
#print axioms Grid.nearby
#print axioms Grid.cover
#print axioms Grid.sufficient
#print axioms Grid.all_sites
#print axioms Layers.envelope
#print axioms Layers.inside
#print axioms Layers.entry
#print axioms Layers.assign
#print axioms Layers.interpolate
#print axioms Layers.near
#print axioms Layers.join
#print axioms Layers.reflect
#print axioms Layers.mills
#print axioms Layers.child_failure
#print axioms Layers.switch_floor
#print axioms Layers.displaced
#print axioms Layers.restore
#print axioms Depth.upper_nonneg
#print axioms Depth.upper_le_bias
#print axioms Depth.upper_step
#print axioms Depth.charge_nonneg
#print axioms Depth.charge_step
#print axioms Depth.accumulated_bounds
#print axioms Depth.local_lower
#print axioms Long.score_le
#print axioms Long.same_cut
#print axioms Long.matching_offsets
#print axioms Long.both_turns
#print axioms Long.Estimates.converges
#print axioms Long.Estimates.tail
#print axioms Long.Estimates.endpoints
#print axioms Long.Estimates.continuous
#print axioms Long.Estimates.gap_iff
#print axioms Long.finite_certificate
#print axioms Long.cutoff_gap
#print axioms Midpoint.far_witness
#print axioms Midpoint.layer
#print axioms Midpoint.reserve
#print axioms Midpoint.offset
#print axioms Midpoint.long_root
#print axioms Midpoint.restore_noise
#print axioms Midpoint.shift
#print axioms Midpoint.energy
#print axioms Midpoint.guarded
#print axioms Parent.reach
#print axioms Parent.transfer
#print axioms Parent.radius
#print axioms Parent.probe
#print axioms Parent.collar
#print axioms Parent.escape
#print axioms Parent.no_small
#print axioms Parent.inside
#print axioms Parent.remove
#print axioms Parent.budget
#print axioms Parent.restore
#print axioms Peaks.subdivide
#print axioms Peaks.sign_at_edge
#print axioms Peaks.eliminate
#print axioms Peaks.product_step
#print axioms Peaks.look
#print axioms Peaks.joint
#print axioms Peaks.gap_test
#print axioms Ranges.reach
#print axioms Ranges.coefficient
#print axioms Ranges.wall
#print axioms Ranges.floor
#print axioms Ranges.failure
#print axioms Ranges.outermost
#print axioms Ranges.small
#print axioms Ranges.witness
#print axioms Ranges.contrast
#print axioms Ranges.restore
#print axioms Ranges.restore_peaks
#print axioms Recovery.side_error
#print axioms Recovery.halve
#print axioms Recovery.contract
#print axioms Recovery.retry
#print axioms Recovery.budgets
#print axioms Recovery.gap
#print axioms Short.small_noise
#print axioms Short.tube
#print axioms Short.constants
#print axioms Short.cutoff
#print axioms Short.residual
#print axioms Short.count
#print axioms Short.last_credit
#print axioms Short.gap
#print axioms Short.missed
#print axioms Short.narrow
#print axioms Short.price_cap
#print axioms Short.priced_mean
#print axioms Signed.early_delta
#print axioms Signed.early_cap
#print axioms Signed.early_split
#print axioms Signed.switch
#print axioms Signed.same
#print axioms Signed.negative_reserve
#print axioms Signed.negative_failure
#print axioms Signed.raw_strip
#print axioms Signed.compensate
#print axioms Signed.clip
#print axioms Signed.density_order
#print axioms Signed.grid_comparison
#print axioms Signed.height_switch
#print axioms Signed.height_layer
#print axioms Signed.two_tests
#print axioms Signed.nonpositive_stop
#print axioms Signed.omitted_wall
#print axioms Signed.crossing
#print axioms Spine.one_bounds
#print axioms Spine.cutoff
#print axioms Spine.squeeze
#print axioms Spine.credit_sum
#print axioms Spine.credit_lower
#print axioms Spine.prefix_sum
#print axioms Spine.gap
#print axioms Sweep.scaled
#print axioms Sweep.prices
#print axioms Sweep.endpoints
#print axioms Sweep.slope_order
#print axioms Sweep.direction
#print axioms Sweep.witness
#print axioms Sweep.price_le
#print axioms Sweep.contribution
#print axioms Sweep.cover
#print axioms Sweep.joint
#print axioms Sweep.full_octave
#print axioms Tilt.variation
#print axioms Tilt.covariance
#print axioms Tilt.penalty
#print axioms Tilt.tangent
#print axioms Tilt.constants
#print axioms WallStep.sum_sites
#print axioms WallStep.mass
#print axioms WallStep.passage
#print axioms WallStep.agreement
#print axioms WallStep.stop
#print axioms WallStep.descend
#print axioms WallStep.prune
#print axioms WallStep.stop_mono
#print axioms WallStep.step_mono
#print axioms WallStep.bracket
#print axioms WallStep.replacement
#print axioms WallStep.envelope
#print axioms WallStep.reflection_exponent
#print axioms WallStep.passage_error
#print axioms WallStep.strip_tests
#print axioms WallStep.sign_payment
#print axioms WallStep.winner_region
#print axioms WallStep.winner_mass
#print axioms WallStep.child_chord
#print axioms WallStep.child_strip
#print axioms WallStep.child_credit
#print axioms WallStep.tail_price
#print axioms WallStep.witness_price
#print axioms WallStep.witness_gain
#print axioms WallStep.witness_bonus
#print axioms WallStep.witness_mass
#print axioms WallStep.witness_optimal
#print axioms WallStep.cut_line
#print axioms WallStep.outer_line
#print axioms WallStep.peakStep_mono
#print axioms WallStep.peakStep_le
#print axioms WallStep.escape_noise
#print axioms WallStep.cap_credit
#print axioms Wedge.partial_credit
#print axioms Wedge.compensate_switch
#print axioms Wedge.envelope
#print axioms Wedge.agreement
#print axioms Wedge.witness
#print axioms Wedge.cap
#print axioms Wedge.small_switch
#print axioms Window.height
#print axioms Window.inverse_winner
#print axioms Window.inverse_secant
#print axioms Window.inverse_map
#print axioms Window.height_integral
#print axioms Window.maxima
#print axioms Window.products
#print axioms Window.height_error
#print axioms Window.ratio_error
#print axioms Window.slope_error
#print axioms Window.same_winner
