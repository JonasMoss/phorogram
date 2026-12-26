import Penalised

/-! Local bounds and the unconditional global sharp expected loss. -/
open OracleCount OracleCount.Penalised OracleCount.Penalised.Local
open MeasureTheory ProbabilityTheory Filter Topology

#print H1Density
#print NearMax
#print estimator
#print lsScore
#print mise
#print miseConstant
#print profileLoss
#print localSlope
#print lossConstant
#print EdgeOK
#print edgeEnergy
#print edgeLoss
#print edgeMean
#print edgeTarget

#check edge_dom
#print axioms edge_dom

#check edge_add
#print axioms edge_add

#check edge_assemble
#print axioms edge_assemble

#check sum_children_interval
#print axioms sum_children_interval

#check sum_children_loss
#print axioms sum_children_loss

#check fine_risk_children
#print axioms fine_risk_children

#check edge_bound
#print axioms edge_bound

#check edge_comparison
#print axioms edge_comparison

#check edge_cover
#print axioms edge_cover

#check edge_target_eq
#print axioms edge_target_eq

#check edge_mean_limit
#print axioms edge_mean_limit

#check estimator_mise_limit
#print axioms estimator_mise_limit

#check edge_mass
#print axioms edge_mass

#check edge_noise
#print axioms edge_noise

#check edge_window
#print axioms edge_window

#check edge_path
#print axioms edge_path

#check edge_rare
#print axioms edge_rare

#check edge_repair
#print axioms edge_repair

#check edge_small
#print axioms edge_small
