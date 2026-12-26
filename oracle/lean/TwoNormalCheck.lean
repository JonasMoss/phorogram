import TwoNormal

/-! One smooth density on [0,1], constant on no interval, whose number of bins has two normal limits
with different variances. The statement is in `TwoNormal/Interface.lean`. -/

open TwoNormal

#check (twoVariances : TwoVariances)
#check @noVarianceLimit

#print axioms twoVariances
#print axioms noVarianceLimit
#print axioms pin_variance_mixture
