module

public import HalfRisk.Rule

/-! # The sharp risk of oracle histograms on the half-line

`half_sharp_risk` (Risk): n^{2/3} E min ‖H - f‖² → C ∫ (f |f'|)^{2/3} for every density f in
H¹[0,∞), with bins in [0,∞). The value f(0) may be positive. No condition on moments.
`half_any_knots` (Knots): one error bound for all fits to an accurate pilot and all sets of allowed
knots that contain 0, are fine on a slowly growing interval and not too sparse beyond.
`half_pilot_risk` (Knots): measurable fits to an accurate pilot have the sharp risk.
`half_cv_rule` (Rule): one rule computed from the sample, with a cross-validated kernel estimate.

* `Basic`, `Extend`, `Couple`: f cut off at 0, densities on the line equal to f on a window, and
  samples with equal counts in a window.
* `Window`: the loss of short bins. `Measurable`: near fits with rational knots.
* `Lower`, `LowerLimit`: the lower bound. `Middle`, `Upper`: the upper bound. -/
