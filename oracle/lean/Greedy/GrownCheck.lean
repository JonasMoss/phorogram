import Greedy.GrownExample

/-! # Axiom audit for the trees grown from a sample

Theorem 1 (upper parts and part 2), the first row of Theorem 2, Theorem 3 and the first case of
Theorem 4 of oracle/entries/fitted-trees.md. The model is in Greedy/Grown.lean, and the examples for
1/2 + x are in Greedy/GrownExample.lean. -/

open GrownTree

#check @floor_usual_rate
#check @floor_order
#check @real_order
#check @balance_rate
#check @menu_usual_rate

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
