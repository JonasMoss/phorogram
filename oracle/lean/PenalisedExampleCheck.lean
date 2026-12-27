import Penalised.FastExample

/-! The fast-width hypotheses hold for concrete densities. -/
open OracleCount.Penalised.Extreme.Fast

#check @model_of_slope
#check @price_jump
#check @linear_jump
#print axioms model_of_slope
#print axioms price_jump
#print axioms dense_half
#print axioms linear_jump
