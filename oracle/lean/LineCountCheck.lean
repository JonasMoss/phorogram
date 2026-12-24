module

import LineCount

/-! Axiom audit for the sharp count and the Borel law on the line and on [0,∞). -/

-- Definitions and near fits
#print axioms OracleCount.LineCount.nearIn_univ
#print axioms OracleCount.LineCount.exists_nearIn
#print axioms OracleCount.LineCount.HalfDensity.h1On
-- The law on [0,1] between two knots
#print axioms OracleCount.LineCount.contacts_card
#print axioms OracleCount.LineCount.deficit_between
#print axioms OracleCount.LineCount.unit_law
-- A knot at a fixed point, and one window
#print axioms OracleCount.LineCount.H1On.global_err
#print axioms OracleCount.LineCount.H1On.cut_cheap
#print axioms OracleCount.LineCount.H1On.window_law
-- Tails
#print axioms OracleCount.LineCount.modulus
#print axioms OracleCount.LineCount.mesh_patch
#print axioms OracleCount.LineCount.flat_piece
#print axioms OracleCount.LineCount.exists_levels
#print axioms OracleCount.LineCount.H1On.right_tail
#print axioms OracleCount.LineCount.H1On.left_tail
-- Theorems
#print axioms OracleCount.LineCount.H1On.rate_integrable
#print axioms OracleCount.LineCount.count_law_on
#print axioms OracleCount.LineCount.line_count_law
#print axioms OracleCount.LineCount.line_counts
#print axioms OracleCount.LineCount.line_extreme_counts
#print axioms OracleCount.LineCount.half_count_law
#print axioms OracleCount.LineCount.half_counts
