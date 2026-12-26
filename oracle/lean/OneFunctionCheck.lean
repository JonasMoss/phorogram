import OneFunction

/-! All best histograms for a positive, twice continuously differentiable density on [0,1] are the
same function, with high probability. The statement is in `OneFunction/Interface.lean`. -/

open OneFunction

#check (one_histogram : OneHistogram)
#check @knot_on_curve
#print axioms one_histogram
#print axioms knot_on_curve
