import SplineRule.Pilot
import SplineRule.Parts
import SplineRule.OneStep

/-! # Spline rules that use a pilot

Four statements of splines/learning.md, for separate pieces and for smooth splines of any order s ≥ 1. All of
them hold at every sample with observations in [0,1).

* Proposition 1, `rule_loss`: the fit that is closest to a pilot g is as good as the oracle's, up to 2‖g - f‖.
* Proposition 7, `implied_pilot`: the fit with the best score ∫ h² - (1+ε) ∫ (Qh)² is the closest one to the
  pilot (1+ε) Qh, made from itself.
* Lemma 1, `loss_eq_crit`, `gap_zeros`: the pilot acts on the choice of the cuts through g^(s) alone.
* Proposition 6, the part at a fixed sample, `oneStep_loss`, `oneStep_bound`: the pilot, corrected by a fit on
  equal cells.

`FitSpace.exists_represents` is behind the existence of all fits and projections. -/
