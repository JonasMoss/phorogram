import OneCount

/-! With a probability that tends to one, all best histograms have the same number of bins. The
statement is in `OneCount/Interface.lean`, and the named densities are in `OneCount/Named.lean`. -/

open OneCount

#check (oneNumber : OneNumber)
#print axioms oneNumber

#check @sameNumber
#print axioms sameNumber

#check @named_sameNumber
#print axioms named_sameNumber
