import RegularSecond
#print axioms OracleCount.RegularSecond.lower_tail
#print axioms OracleCount.RegularSecond.top_sum
#print axioms OracleCount.RegularSecond.rest_sum
#print axioms OracleCount.RegularSecond.holder_pieces

/-! The end theorems, against the statements in `Goals` and `GoalsHalf`. -/
example : OracleCount.RegularSecond.ThresholdUpper := OracleCount.RegularSecond.threshold_upper
example : OracleCount.RegularSecond.ThresholdSharp := OracleCount.RegularSecond.threshold_sharp
example : OracleCount.RegularSecond.ThresholdUpperHalf :=
  OracleCount.RegularSecond.threshold_upper_half
example : OracleCount.RegularSecond.ThresholdSharpHalf :=
  OracleCount.RegularSecond.threshold_sharp_half
#print axioms OracleCount.RegularSecond.threshold_upper
#print axioms OracleCount.RegularSecond.threshold_sharp
#print axioms OracleCount.RegularSecond.threshold_upper_half
#print axioms OracleCount.RegularSecond.threshold_sharp_half

/-! The constant and the ranking on [0,1], against `GoalsUnit`. -/
open OracleCount.RegularSecond
example : HindsightUnit := hindsight_unit
example : RankingUnit := ranking_unit
#print axioms hindsight_unit
#print axioms ranking_unit
#print axioms share_le
#print axioms bestWeights_share
#print axioms exact_failure_of_share_lt_one
#print axioms LagRule.share_lt_one
#print axioms exact_failure_lag
#print axioms exact_failure_bcv
#print axioms exact_failure_ls_leading

/-! All of H¹[0,1], against `GoalsFormula`. -/
example : GapUnit := gap_unit
#print axioms gap_unit
#print axioms Gap.second_rate_of_lt
#print axioms Gap.second_rate
example : FormulaUnit := formula_unit
#print axioms formula_unit
#print axioms Formula.limit_points_mem
example : LimitPointsUnit := limit_points_unit
#print axioms limit_points_unit
#print axioms Values.value_slow
example : ExactChoiceUnit := exact_choice_unit
#print axioms exact_choice_unit
#print axioms Spline.margin_rate
#print axioms spline_rate
#print axioms exact_choice_unit_rate
#print axioms other_choice_unit

/-! ℝ and [0,∞), against `GoalsLine` and `GoalsLineExact`. -/
example : GapLine := gap_line
#print axioms gap_line
#print axioms LineGap.uniform_gap_window
#print axioms LineGap.uniform_gap
#print axioms LineGap.gap_line_rate
#print axioms LineGap.gap_line_integer
example : FormulaLine := formula_line
example : HindsightLine := hindsight_line
example : LimitPointsLine := limit_points_line
#print axioms formula_line
#print axioms hindsight_line
#print axioms limit_points_line
example : ExactChoiceLine := exact_choice_line
#print axioms exact_choice_line
#print axioms Parity.large_diagonal
#print axioms Parity.window
#print axioms Parity.proposition_three
#print axioms Parity.proposition_three_sample
#print axioms Parity.score_remainder

/-! Continuous hindsight for the plain and leave-one-out spline scores. -/
#print axioms Continuous.share_rate
#print axioms Continuous.share_close
#print axioms Continuous.share_line
#print axioms Continuous.share_of_regret
#print axioms Continuous.mesh_list
#print axioms Continuous.far_probability
#print axioms Continuous.list_far
#print axioms Continuous.pair_moment
#print axioms Continuous.shifted_tail
#print axioms Continuous.diagonal_tail
#print axioms Continuous.wave_card
#print axioms Continuous.near_probability
#print axioms Continuous.bias_round
#print axioms Continuous.mesh_far_probability
#print axioms Continuous.round_close
#print axioms Continuous.snap
#print axioms Continuous.target_gap
#print axioms Continuous.mesh_comparator
#print axioms Continuous.mesh_control
#print axioms Continuous.representation
#print axioms Continuous.mesh_loss
#print axioms Continuous.exceptional_loss
#print axioms Continuous.localize
#print axioms Continuous.exc_sharp
#print axioms Continuous.tracking
#print axioms Continuous.mesh_regret
#print axioms Continuous.pick_spec
#print axioms Continuous.exists_selector
#print axioms Continuous.noise_regret
#print axioms Continuous.gap_regret
#print axioms Continuous.agreement

/-! Comparison of nested menus and the cost of integer reciprocal widths. -/
#print axioms LineFormula.nested_menu_value
#print axioms LineFormula.menu_comparison_of_formula
#print axioms LineFormula.menu_comparison
#print axioms LineFormula.integer_menu_cost
#print axioms LineFormula.menu_value_one
#print axioms LineFormula.integer_menu_hindsight

/-! The empirical selectors and both joint phase benchmarks. -/
#print axioms Aggregate.exact_empirical_unit
#print axioms Aggregate.second_order_regret
#print axioms Aggregate.gain_empirical_unit
#print axioms Aggregate.exact_empirical_line
#print axioms Aggregate.frozen_line_regret
#print axioms Aggregate.frozen_line_family_gain
#print axioms Aggregate.Phases.eight_phase
#print axioms Aggregate.Phases.eight_phase_discrete
#print axioms Aggregate.Origins.finite_origins
#print axioms Aggregate.Origins.anchor_regret
#print axioms Aggregate.Origins.family_gain
#print axioms Aggregate.Origins.bump_regret
#print axioms Aggregate.Phases.exact_eight_phase
#print axioms Aggregate.Phases.gap_eight_rate
#print axioms Aggregate.Phases.joint_rate
#print axioms Aggregate.Phases.pilot_rate
#print axioms Aggregate.Phases.regret_in_probability
#print axioms Aggregate.Phases.exact_eight_of_spread
#print axioms Aggregate.Phases.paper_bound
#print axioms Aggregate.Phases.window_error_rate
#print axioms Aggregate.Phases.pilot_polynomial
#print axioms Aggregate.Phases.recovery_rate
#print axioms Aggregate.Phases.joint_coarse
#print axioms Aggregate.Phases.Excess.comparator
#print axioms Aggregate.Phases.Excess.frozen_cost
#print axioms Aggregate.Phases.excess_rate
#print axioms Aggregate.Phases.mean_regret_rate
#print axioms Aggregate.Phases.mean_regret_small
#print axioms Aggregate.Phases.joint_recovery_rate
#print axioms Aggregate.Phases.exceptional_rate
#print axioms Aggregate.Phases.exceptional_probability
#print axioms Aggregate.Phases.localization_rate
#print axioms Aggregate.Phases.pick_localization
#print axioms Aggregate.Phases.local_comparison
#print axioms Aggregate.Phases.attainment_rate
#print axioms Aggregate.Phases.window_attainment_rate
#print axioms Aggregate.Phases.pilotTail_local

/-! Limits of deterministic polynomial lists against continuous hindsight. -/
#print axioms LineH1.grid_deviation
#print axioms LineH1.list_tail
#print axioms list_mean
#print axioms list_regret_of_gain
#print axioms polynomial_lists_half
#print axioms polynomial_lists

/-! Sobolev sharpness of the gain and failure of the plain spline. -/
#print axioms Counter.series_fractional
#print axioms Counter.series_modulus_sq
#print axioms Counter.dip
#print axioms Counter.construct
#print axioms Counter.sharp_unit
#print axioms Counter.trend_flat
#print axioms Counter.trend_likely
#print axioms Counter.random
#print axioms Counter.small_success
#print axioms Counter.spline_sharp
#print axioms Counter.line_dip
#print axioms Counter.line_fractional
#print axioms Counter.Bump.limit
#print axioms Counter.Bump.bias_close
#print axioms Counter.of_swings
#print axioms Counter.sharp_line

/-! General sample-dependent pilots and intermediate smoothness. -/
#print axioms Pilot.exists_pick
#print axioms Pilot.unit_regret_rate
#print axioms Pilot.unit_regret
#print axioms Pilot.line_regret
#print axioms Pilot.unit_gain
#print axioms Pilot.line_gain
#print axioms Pilot.continuous_regret
#print axioms Modulus.Fractional.shift
#print axioms Modulus.limsup_unit
#print axioms Modulus.limsup_line
#print axioms Modulus.gain_unit
#print axioms Modulus.gain_line
#print axioms Modulus.sobolev_unit
#print axioms Modulus.sobolev_line

/-! Tail-free concentration and the fine integer mesh. -/
#print axioms UnitH1.variance_search
#print axioms LineH1.variance_search
#print axioms UnitH1.centered_search
#print axioms LineH1.centered_search
#print axioms variance_unit
#print axioms variance_line
#print axioms sharp_probability
#print axioms sharp_probability_half
#print axioms Mesh.deterministic
#print axioms Mesh.cost_value
#print axioms Mesh.hindsight

/-! One compactly supported density separates the integer menu both ways. -/
#print axioms Split.waves
#print axioms Split.lens
#print axioms Split.Geometry.both
#print axioms Split.step
#print axioms Split.compact_limit
#print axioms Split.alternating
#print axioms Split.joint
#print axioms Split.separation

/-! Expected likelihood costs over all positive counts, and a density meeting the hypotheses. -/
example {f f' : ℝ → ℝ} {c : ℝ} (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    AIC.logCost f (@AIC.LogScore.classical) ∧
      ∀ b, AIC.logCost f (fun {n} => @AIC.LogScore.ideal n f b) :=
  ⟨AIC.LogScore.classical_cost hf hc hb, AIC.LogScore.perfect_cost hf hc hb⟩
#print axioms AIC.LogScore.classical_cost
#print axioms AIC.LogScore.perfect_cost
#print axioms AIC.LogScore.gain_limit
#print axioms AIC.LogScore.risk_level
#print axioms AIC.LogScore.likelihood_separated
#print axioms AIC.LogScore.away
#print axioms AIC.LogScore.likelihood_winner
#print axioms AIC.LogScore.likelihood_share
#print axioms AIC.LogScore.ramp_cost

/-! Both costs written out for the density 1/2+x, with a rule that exists. -/
#print axioms AIC.squared_costs
#print axioms AIC.first_winner
#print axioms AIC.ramp_aic
#print axioms AIC.ramp_lscv
#print axioms AIC.ramp_fisher

/-! One theorem for the share of every rule on equal bins, and its cases. -/
#print axioms share_law
#print axioms share_law_mean
#print axioms HasShare.over_gain
#print axioms hindsight_share
#print axioms lag_share
#print axioms best_share
#print axioms biased_cv_share
#print axioms cv_share
#print axioms spline_share
#print axioms plug_in_share
#print axioms geometric_coarse
#print axioms ramp_shares
#print axioms ramp_plug_in
