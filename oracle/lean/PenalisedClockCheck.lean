import Penalised

/-! Clock freezing and the ordered-block empirical approximation. -/
open OracleCount.Penalised OracleCount.Penalised.Local
open MeasureTheory ProbabilityTheory Filter Topology

#print clockTime
#print scaledPath
#print modulus
#print clockBudget
#print blockSlope
#print goodApprox
#print pathError

#check @clockMean_limit
#check @clockBudget_integral
#check @bridgeCorrection_uniform_height
#check @bridgeCorrection_uniform
#check @empirical_coupling
#check @block_count
#check @clockDrift
#check @clockIdentity
#check @clockAlgebra
#check @observation_error
#check @freeze_clock
#check @scaledPath_independent
#check @scaledPath_ae
#check @scaledPath_aemeasurable
#check @scaledPath_map
#check @goodApprox.bound
#check @coupling_limit
#check @modulus_bound
#check @modulus_nonneg
#check @modulus_measurable
#check @modulus_limit
#check @modulus_sq_int
#check @modulus_sq_limit
#check @clock_tail
#check @clockTime_zero
#check @block_mass_eq_average
#check @clockTime_end
#check @clockTime_mem
#check @cellAverage_uniform
#check @clockTime_uniform
#check @clockAverage_uniform

#print axioms clockMean_limit
#print axioms clockBudget_integral
#print axioms bridgeCorrection_uniform_height
#print axioms bridgeCorrection_uniform
#print axioms empirical_coupling
#print axioms block_count
#print axioms clockDrift
#print axioms clockIdentity
#print axioms clockAlgebra
#print axioms observation_error
#print axioms freeze_clock
#print axioms scaledPath_independent
#print axioms scaledPath_ae
#print axioms scaledPath_aemeasurable
#print axioms scaledPath_map
#print axioms goodApprox.bound
#print axioms coupling_limit
#print axioms modulus_bound
#print axioms modulus_nonneg
#print axioms modulus_measurable
#print axioms modulus_limit
#print axioms modulus_sq_int
#print axioms modulus_sq_limit
#print axioms clock_tail
#print axioms clockTime_zero
#print axioms block_mass_eq_average
#print axioms clockTime_end
#print axioms clockTime_mem
#print axioms cellAverage_uniform
#print axioms clockTime_uniform
#print axioms clockAverage_uniform
