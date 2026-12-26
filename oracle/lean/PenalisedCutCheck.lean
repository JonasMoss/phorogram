import Penalised

/-! Public statements, remaining assumptions and axiom dependencies. -/
open OracleCount.Penalised.Local

#print Agreement
#check @brownian_agreement
#check @finite_deriv
#check @mean_deriv
#check @optimal_loss_measurable
#print Good
#print Forces
#print HasForcingBlock
#check @common_cut_deriv
#check @common_cut_loss
#print SmallDrift
#print Peak
#print peakEvent
#print Visits
#print Localizes
#check @deriv_of_peak

#print axioms compact_pairs
#print axioms active_near
#print axioms value_deriv_of_active
#print axioms S_deriv_of_active
#print axioms bridge_independent
#print axioms best_measurable
#print axioms best_convex
#print axioms probe_eq
#print axioms risk_eq_of_response
#print axioms slice_ae
#print axioms brownian_agreement
#print axioms finite_deriv
#print axioms optimal_loss_measurable
#print axioms mean_deriv
#print axioms common_cut_cancel
#print axioms Good.cancel_D
#print axioms second_bound
#print axioms finite_slope
#print axioms slope_series
#print axioms deriv_of_summable_cuts
#print axioms osc_pow_int
#print axioms rare_cap
#print axioms deriv_of_rare_failures
#print axioms block_independent
#print axioms block_mass
#print axioms marks_bound
#print axioms deriv_of_marks
#print axioms pin_gain
#print axioms surrogate_middle_forced
#print axioms FourLocated.good
#print axioms common_cut_deriv
#print axioms common_cut_loss
#print axioms peak_closed
#print axioms Peak.drift
#print axioms locate_peak
#print axioms peak_forces
#print axioms deriv_of_peak
#print Punctured
#check @peak_grid
#print axioms punctured_closed
#print axioms punctured_unique
#print axioms peak_of_punctured
#print axioms peak_grid
