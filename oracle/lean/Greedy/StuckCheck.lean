import Greedy.StuckFactor
import Greedy.StuckPeak

/-! # Axiom audit for Theorem 3 of oracle/entries/greedy.md

Cuts, heights, loss and its sum over bins are in Greedy/StuckSample.lean. -/

open GreedyStuck

#check @stuck_of_monotone
#check @gain_le_two_mul
#check @peak_example
#check @two_is_sharp

#print axioms loss_cons
#print axioms gain_eq
#print axioms stuck_general
#print axioms stuck_of_monotone
#print axioms gain_le_of_linear
#print axioms gain_le_two_mul
#print axioms one_observation
#print axioms peak_example
#print axioms two_is_sharp
