import SplineRule.Pilot
import SplineRule.Parts
import SplineRule.OneStep
import SplineRule.OneStepMean
import SplineRule.CapNeeded

/-! # Spline rules that use a pilot

Statements of splines/learning.md, for separate pieces and for smooth splines of any order s ≥ 1. All of
them hold at every sample with observations in [0,1), apart from the means in Proposition 6.

* Proposition 1, `rule_loss`: the fit that is closest to a pilot g is as good as the oracle's, up to 2‖g - f‖.
* Proposition 7, `implied_pilot`: the fit with the best score ∫ h² - (1+ε) ∫ (Qh)² is the closest one to the
  pilot (1+ε) Qh, made from itself.
* Lemma 1, `loss_eq_crit`, `gap_zeros`: the pilot acts on the choice of the cuts through g^(s) alone.
* Proposition 6, `oneStep_rate`: if the pilot finds f^(s) in the mean, then the pilot, corrected by a fit on equal
  cells, beats the rate n^(-2s/(2s+1)). `oneStep_mean` is the bound for fixed n and K, `oneStep_bound` the one at a
  fixed sample, and `noise_mean` the mean of the noise.
* A limit on the cells is needed, `flat_far`, `flat_loss`, `limit_needed`: if the pilot has g^(s) = 0 on [0,η], all
  near minimizers over separate pieces are bad. Theorem 1 of splines/explore/learning/cap.md.

`FitSpace.exists_represents` is behind the existence of all fits and projections. -/
