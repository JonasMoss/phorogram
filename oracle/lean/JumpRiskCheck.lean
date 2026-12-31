import JumpRisk

/-! One histogram rule has the oracle's constant for every density of bounded variation, on
[0,1], on [0,∞) and on ℝ. The statements are in `JumpRisk/Interface.lean`,
`JumpRisk/LineStatements.lean` and `JumpRisk/LineRule.lean`. -/

open OracleCount.JumpRisk

#check (oracleLimit : OracleLimit)
#print axioms oracleLimit

#check (oneRule : OneRule)
#print axioms oneRule

#check (lineOracleLimit : LineOracleLimit)
#print axioms lineOracleLimit

#check (halfOracleLimit : HalfOracleLimit)
#print axioms halfOracleLimit

#check (lineOneRule : LineOneRule)
#print axioms lineOneRule

#check (halfOneRule : HalfOneRule)
#print axioms halfOneRule

#check @average_pilot
#print axioms average_pilot
#check @average_pilot_line
#print axioms average_pilot_line
#check @average_rule
#print axioms average_rule

#check @lik_pilot
#print axioms lik_pilot
#check @lik_rule
#print axioms lik_rule
#check @Weights.tree_rate
#print axioms Weights.tree_rate
