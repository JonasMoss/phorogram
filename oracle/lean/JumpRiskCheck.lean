import JumpRisk

/-! One histogram rule has the oracle's constant for every density of bounded variation on [0,1].
The statements are in `JumpRisk/Interface.lean`. -/

open OracleCount.JumpRisk

#check (oracleLimit : OracleLimit)
#print axioms oracleLimit

#check (onePilot : OnePilot)
#print axioms onePilot

#check (oneRule : OneRule)
#print axioms oneRule
#check @lineOracleLimit
#print axioms lineOracleLimit
#check @halfOracleLimit
#print axioms halfOracleLimit
#check @lineOneRule_of
#print axioms lineOneRule_of
#check @halfOneRule_of
#print axioms halfOneRule_of
