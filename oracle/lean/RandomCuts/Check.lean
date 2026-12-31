import RandomCuts.Main

/-! # Axiom audit for greedy splitting with random candidate cuts -/

open OracleCount.RandomCuts
#check @random_cuts_constant
#print axioms random_cuts_constant
#print axioms greedyConst_spec
#print axioms final_tendsto
#print axioms ratio_limit
