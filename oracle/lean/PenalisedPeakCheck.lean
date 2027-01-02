import Penalised

/-! Public peak theorem, differentiability and expected-risk audit. -/
open OracleCount.Penalised.Local
open MeasureTheory Filter Topology

#print Peak
#print peakEvent
#print wins
#print lossConstant
#check @survival
#check @outward
#check @brownian_peak
#check @unbounded_peaks
#check @brownian_forcing
#check @brownian_deriv
#check @brownian_deriv_signed
#check @mean_derivative_limit
#check @brownian_loss_limit
#check @brownian_near_loss_limit

#print axioms peak_grid_sum
#print axioms survival
#print axioms backwards_law
#print axioms forwards_law
#print axioms outward_independent
#print axioms outward
#print axioms probe_shift
#print axioms band_tail
#print axioms bounded_sum
#print axioms grid_exists
#print axioms raise_eq
#print axioms tent_estimate
#print axioms wins_disjoint
#print axioms raised_peak
#print axioms grid_mass
#print axioms peak_mass_of_wins
#print axioms wins_eq
#print axioms brownian_wins
#print axioms brownian_peak
#print axioms unbounded_peaks
#print axioms brownian_forcing
#print axioms brownian_deriv
#print axioms brownian_deriv_signed
#print axioms mean_derivative_limit
#print axioms brownian_loss_limit
#print axioms brownian_near_loss_limit

example (θ p : ℝ) : DifferentiableAt ℝ (H θ p) 0 :=
  (brownian_deriv_signed θ p).2.differentiableAt

example : lossConstant 0 0 = -H 0 0 0 := flat_free_deriv.deriv
