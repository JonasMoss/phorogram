import Penalised.FastPrice

open OracleCount.Penalised.Price

#print axioms NearFit.stability
#print axioms NearFit.bounds
#print axioms NearFit.tie
#print axioms saturated_above
#print axioms transition_limit
#print axioms transition_prob

-- At the exact tie both endpoints of the loss interval are possible.
example : NearFit (1/2) 1 0 1 0 (1/2) 0 ∧ NearFit (1/2) 1 0 1 1 (1/2) 1 := by
  constructor <;> constructor <;> norm_num [benchmark, effective, root, noiseCap]
