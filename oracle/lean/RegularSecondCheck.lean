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
