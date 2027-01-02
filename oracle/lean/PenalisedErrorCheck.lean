import Penalised

/-! Empirical comparison error and realised risk on complete blocks. -/
open OracleCount OracleCount.Penalised OracleCount.Penalised.Local
open MeasureTheory ProbabilityTheory Filter Topology

#print sumError
#print CloseCosts
#print empiricalSecant
#print patchLoss
#print PositiveCover
#print fittedSum
#print blockISE
#print BlockNear
#print BlockRiskOK
#print cellScore
#print blockScore
#print BlockMax
#print patchGrid
#print ScoreRiskOK

#check @sumError_small
#check @closeCosts_of_paths
#check @CloseCosts.secant
#check @sumError_coupling
#check @envelope_tight
#check @blockNear_exists
#check @BlockNear.cost
#check @BlockNear.sandwich
#check @grid_risk_limit
#check @positive_grid_risk
#check @empiricalBlockValue_bddBelow
#check @empiricalBlockValue_le
#check @scale_patch
#check @block_risk_limit
#check @fittedSum_tilt
#check @blockISE_nonneg
#check @empiricalBlockValue_measurable
#check @empiricalBlockSum_measurable
#check @patch_deriv
#check @patch_secant_limit
#check @Tiles.score_identity
#check @fittedSum_diff
#check @blockMax_iff
#check @empiricalSecant_measurable
#check @empiricalSecant_limit

#print axioms sumError_small
#print axioms closeCosts_of_paths
#print axioms CloseCosts.secant
#print axioms sumError_coupling
#print axioms envelope_tight
#print axioms blockNear_exists
#print axioms BlockNear.cost
#print axioms BlockNear.sandwich
#print axioms grid_risk_limit
#print axioms positive_grid_risk
#print axioms empiricalBlockValue_bddBelow
#print axioms empiricalBlockValue_le
#print axioms scale_patch
#print axioms block_risk_limit
#print axioms fittedSum_tilt
#print axioms blockISE_nonneg
#print axioms empiricalBlockValue_measurable
#print axioms empiricalBlockSum_measurable
#print axioms patch_deriv
#print axioms patch_secant_limit
#print axioms Tiles.score_identity
#print axioms fittedSum_diff
#print axioms blockMax_iff
#print axioms empiricalSecant_measurable
#print axioms empiricalSecant_limit
