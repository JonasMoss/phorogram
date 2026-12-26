import Penalised

/-! Audit the deterministic comparison and its exact interface with the
Brownian probability estimate. -/
open OracleCount.Penalised.Local

#print Localizes
#print SmallDrift
#print tentScale
#check @optimal_three_knots
#check @three_knot_localization
#check @localizes_of_scale
#check @forcing_of_scale
#check @deriv_of_peak_mass
#check @deriv_of_unbounded_peaks

#print axioms energy_split
#print axioms single_clip
#print axioms double_clip
#print axioms energy_error
#print axioms Tiles.tube_error
#print axioms trial_energy
#print axioms kink_gap
#print axioms three_consecutive
#print axioms Tiles.rescale
#print axioms best_energy
#print axioms recentered_tube
#print axioms clipped_trial
#print axioms energy_knots
#print axioms tilt_price_bound
#print axioms optimal_three_knots
#print axioms three_knot_localization
#print axioms scale_bounds
#print axioms localizes_of_scale
#print axioms forcing_of_scale
#print axioms deriv_of_peak_mass
#print axioms deriv_of_unbounded_peaks

/-- The zero slope, zero price case at the smallest explicit amplitude. -/
example : Localizes 0 0 1 (1/32768) (1/32) := by
  apply localizes_of_scale <;> norm_num [tentScale]

/-- Check the uniform scale criterion at a positive slope and price. -/
example : Localizes 1 2 5000000 (1/32768) (1/32) := by
  apply localizes_of_scale <;> norm_num [tentScale,max_le_iff,Real.sqrt_le_iff]
