import Penalised

/-! Deterministic insertion and the sparse-boundary probability limit. -/
open OracleCount OracleCount.Penalised
open MeasureTheory Filter Topology

#print Valid
#print NearMax
#print SeparatedCuts
#print HasCuts
#print FineAt
#print LocalHeights
#print HeightCap
#print BoundaryNoise
#print boundaryEnergy
#print fitDistSq
#print BlockCuts
#print InsertOK
#print RepairOK

#check @BlockCuts.sparse
#check @boundary_insertion_limit
#check @boundary_cap
#check @boundary_dist_int
#check @refinement_distance
#check @boundary_cost
#check @refine_at_cuts
#check @ChangedOnly.chain
#check @ChangedOnly.preserves
#check @ChangedOnly.add_sq
#check @boundaryEnergy_nonneg
#check @boundary_oscillation
#check @boundary_heights
#check @boundary_height_sq
#check @boundary_insert
#check @SeparatedCuts.mem
#check @boundary_insert_h1
#check @InsertOK.near
#check @InsertOK.tilt
#check @sparse_insertion
#check @fitDistSq_add
#check @fitDistSq_tri
#check @repair_many
#check @boundary_random
#check @FineAt.mono
#check @exists_fineAt_five
#check @exists_fineAt
#check @boundary_repair
#check @OracleCount.Penalised.boundary_small
#check @boundary_tail
#check @nearMax_tilt
#check @weight_change
#check @weight_refinement

#print axioms BlockCuts.sparse
#print axioms boundary_insertion_limit
#print axioms boundary_cap
#print axioms boundary_dist_int
#print axioms refinement_distance
#print axioms boundary_cost
#print axioms refine_at_cuts
#print axioms ChangedOnly.chain
#print axioms ChangedOnly.preserves
#print axioms ChangedOnly.add_sq
#print axioms boundaryEnergy_nonneg
#print axioms boundary_oscillation
#print axioms boundary_heights
#print axioms boundary_height_sq
#print axioms boundary_insert
#print axioms SeparatedCuts.mem
#print axioms boundary_insert_h1
#print axioms InsertOK.near
#print axioms InsertOK.tilt
#print axioms sparse_insertion
#print axioms fitDistSq_add
#print axioms fitDistSq_tri
#print axioms repair_many
#print axioms boundary_random
#print axioms FineAt.mono
#print axioms exists_fineAt_five
#print axioms exists_fineAt
#print axioms boundary_repair
#print axioms OracleCount.Penalised.boundary_small
#print axioms boundary_tail
#print axioms nearMax_tilt
#print axioms weight_change
#print axioms weight_refinement
