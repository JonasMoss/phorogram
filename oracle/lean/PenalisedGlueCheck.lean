import Penalised

/-! Substitution, restriction, and sharp risk on fixed interior patches. -/
open OracleCount OracleCount.Penalised OracleCount.Penalised.Local
open MeasureTheory ProbabilityTheory Filter Topology

#print CutFamily
#print sectionBins
#print Restricts
#print physicalScore
#print PatchRiskOK

#check CutFamily.restrict
#print axioms CutFamily.restrict

#check glue_blocks
#print axioms glue_blocks

#check lsScore_sum
#print axioms lsScore_sum

#check restrict_nearMax
#print axioms restrict_nearMax

#check glue_patch_int
#print axioms glue_patch_int

#check risk_of_fitDistSq
#print axioms risk_of_fitDistSq

#check patch_mise_limit
#print axioms patch_mise_limit

#check patch_extend
#print axioms patch_extend

#check extract_tiles
#print axioms extract_tiles

#check patchGrid_disjoint
#print axioms patchGrid_disjoint

#check gridStart_bounds
#print axioms gridStart_bounds

#check patchGrid_bounds
#print axioms patchGrid_bounds

#check patchGrid_cuts
#print axioms patchGrid_cuts

#check block_integral
#print axioms block_integral

#check glued_grid_limit
#print axioms glued_grid_limit

#check mean_close
#print axioms mean_close

#check patch_measurable
#print axioms patch_measurable

#check patch_risk_limit
#print axioms patch_risk_limit

#check grid_family
#print axioms grid_family

#check repair_restrict
#print axioms repair_restrict

#check replace_block
#print axioms replace_block

#check grid_blockISE
#print axioms grid_blockISE
