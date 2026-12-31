import Penalised.FastExample
import Penalised.FastFlatExample

/-! The fast-width hypotheses hold for concrete densities. -/
open OracleCount.Penalised.Extreme.Fast

#check @model_of_slope
#check @price_jump
#check @linear_jump
#print axioms model_of_slope
#print axioms price_jump
#print axioms dense_half
#print axioms linear_jump

#check @price_jump_pieces
#check @flat_jump
#print axioms price_jump_pieces
#print axioms flatLine_pieces
#print axioms flat_jump
