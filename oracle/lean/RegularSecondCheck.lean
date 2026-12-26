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

/-! All of H¹[0,1], against `GoalsFormula`. -/
example : GapUnit := gap_unit
#print axioms gap_unit
example : FormulaUnit := formula_unit
#print axioms formula_unit
#print axioms Formula.limit_points_mem
example : LimitPointsUnit := limit_points_unit
#print axioms limit_points_unit
#print axioms Values.value_slow
example : ExactChoiceUnit := exact_choice_unit
#print axioms exact_choice_unit

/-! ℝ and [0,∞), against `GoalsLine` and `GoalsLineExact`. -/
example : GapLine := gap_line
#print axioms gap_line
#print axioms LineGap.gap_line_integer
example : FormulaLine := formula_line
example : HindsightLine := hindsight_line
example : LimitPointsLine := limit_points_line
#print axioms formula_line
#print axioms hindsight_line
#print axioms limit_points_line
example : ExactChoiceLine := exact_choice_line
#print axioms exact_choice_line

/-! The empirical selectors and both joint phase benchmarks. -/
#print axioms Aggregate.exact_empirical_unit
#print axioms Aggregate.second_order_regret
#print axioms Aggregate.gain_empirical_unit
#print axioms Aggregate.exact_empirical_line
#print axioms Aggregate.frozen_line_regret
#print axioms Aggregate.frozen_line_family_gain
#print axioms Aggregate.Phases.eight_phase
#print axioms Aggregate.Phases.eight_phase_discrete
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
