import Greedy.GrownExample
import Greedy.GrownRows
import Greedy.GrownTinyOrder
import Greedy.GrownMatch

/-! # Axiom audit for the trees grown from a sample

Theorems 1, 2 and 3 with their corollaries and the first case of
Theorem 4 of oracle/entries/fitted-trees.md. The model is in Greedy/Grown.lean, and the examples for
1/2 + x are in Greedy/GrownExample.lean and at the ends of Greedy/GrownOnly.lean,
Greedy/GrownTinyOrder.lean and Greedy/GrownMatch.lean. -/

open GrownTree

#check @floor_usual_rate
#check @floor_order
#check @real_order
#check @balance_rate
#check @menu_usual_rate
#check @no_floor
#check @no_floor_risk
#check @usual_rate_iff
#check @real_no_floor
#check @real_no_floor_risk
#check @ls_tiny
#check @log_tiny
#check @tiny_up
#check @ls_tiny_order
#check @log_tiny_order
#check @no_floor_up
#check @no_floor_order

#print axioms treeLoss_eq
#print axioms lsScore_eq
#print axioms logScore_eq
#print axioms rule_rate
#print axioms RiskLe.fit
#print axioms RiskGe.fit
#print axioms floor_usual_rate
#print axioms floor_order
#print axioms real_rate
#print axioms real_order
#print axioms balance_rate
#print axioms menu_rate
#print axioms menu_usual_rate
#print axioms line_smooth
#print axioms fits_exist
#print axioms poor_event
#print axioms no_floor
#print axioms no_floor_risk
#print axioms usual_rate_iff
#print axioms real_no_floor
#print axioms real_no_floor_risk
#print axioms ls_tiny
#print axioms log_tiny
#print axioms tiny_up
#print axioms ls_tiny_order
#print axioms log_tiny_order
#print axioms no_floor_up
#print axioms no_floor_order
#print axioms line_steep
