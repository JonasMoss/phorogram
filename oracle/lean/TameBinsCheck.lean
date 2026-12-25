import TameBins

/-! The definitions in `TameBins/Defs.lean`: best histograms exist, the counts are measurable, and
they agree with the definitions in the other libraries. -/

open TameBins

#check @best_nonempty
#check @counts_attained
#check @least_unit
#check @greatest_unit
#check @counts_half
#check @least_line
#check @greatest_line
#check @aemeasurable_least
#check @aemeasurable_greatest

#print axioms best_nonempty
#print axioms counts_attained
#print axioms least_unit
#print axioms greatest_unit
#print axioms counts_half
#print axioms least_line
#print axioms greatest_line
#print axioms aemeasurable_least
#print axioms aemeasurable_greatest
