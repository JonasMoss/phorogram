module

public import LineRisk.Scale
public import LineRisk.PilotRule

/-! # The sharp risk of oracle histograms on the line

`line_sharp_risk` (Risk): n^{2/3} E min ‖H - f‖² → C ∫ (f |f'|)^{2/3} for every density f in H¹(ℝ).
No condition on the support or on moments. `line_any_knots` (Knots): one error bound for all sets of
allowed knots that are fine on a slowly growing interval and not too sparse outside.
`line_scale_knots` (Scale): grids with location and scale estimated from the sample.
`gauss_pilot_sharp` (PilotRule): one rule computed from the sample with a Gaussian kernel estimate.

* `Embed`, `Couple`, `CopyBasic`: a window of the line as a sample on [0,1].
* `BlockLine`, `LineCompare`, `MidLimit`, `Lower`, `LowerLimit`: the lower bound.
* `WindowLine`, `Chain`, `Middle`, `Tails`, `Upper`: the upper bound. -/
