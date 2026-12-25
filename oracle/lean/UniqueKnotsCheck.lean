import UniqueKnots

/-! With high probability the best histogram is unique as a list of knots, for a positive, twice
continuously differentiable density on [0,1] with finitely many turning points. The statements are
in `UniqueKnots/Interface.lean`. -/

open UniqueKnots

#check (one_list : OneList)
#check (knot_at_observation : KnotAtObservation)
#check @shared_observation
#print axioms one_list
#print axioms knot_at_observation
#print axioms shared_observation
