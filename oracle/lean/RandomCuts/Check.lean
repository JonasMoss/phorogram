import RandomCuts.Main
import RandomCuts.Stop
import RandomCuts.CartMain
import RandomCuts.CalmMain

/-! # Axiom audit for greedy splitting with random candidate cuts, for the two ways to stop, and for
CART with random candidates -/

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

#check @cart_low
#check @cart_mean
#check @cart_unbounded
#print axioms cart_low
#print axioms cart_mean
#print axioms cart_unbounded
#print axioms bestPruned_le
#print axioms pruned_pruning

#check @greedy_bounded
#check @greedyConst_bounded
#print axioms greedy_bounded
#print axioms greedyConst_bounded
