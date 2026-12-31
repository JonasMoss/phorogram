import Greedy.RateTheorem

/-! # Axiom audit for Theorem 1 of oracle/entries/greedy.md

The rule and its loss are in Greedy/RateTree.lean. -/

open GreedyStuck

#check @greedy_one_bin
#check @greedy_rate
#check @greedy_rate_of_slope
#check @oracle_le_tree
#check @density_rate

#print axioms Greedy.tendsto
#print axioms Tame.exists_greedy
#print axioms Tame.oneCut
#print axioms greedy_rate_of_slope
#print axioms greedy_rate
#print axioms oracle_le_tree
#print axioms greedy_one_bin
#print axioms density_tame
#print axioms density_rate
