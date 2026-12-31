import RandomCuts.Main
import RandomCuts.Stop

/-! # Axiom audit for greedy splitting with random candidate cuts, and for the two ways to stop -/

open OracleCount.RandomCuts
#check @random_cuts_constant
#print axioms random_cuts_constant
#print axioms greedyConst_spec
#print axioms final_tendsto
#print axioms ratio_limit

#check @early_safe
#check @early_unsafe
#check @price_unsafe
#check @price_optimal
#print axioms early_safe_at
#print axioms early_unsafe_at
#print axioms price_unsafe
#print axioms price_optimal
#print axioms run_sum
