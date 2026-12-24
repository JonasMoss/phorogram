module

public import SlopeRule.Spline

/-! # A consistent slope is enough

`histLoss_slope`: the loss depends on the density through its slope only, up to a constant.
`slope_fits`, `slope_sharp`: a consistent slope gives the constant of the oracle, if the bins have
length at most β n^{-1/3} with β large. `slope_steep`, `slope_flat`: a slope that is wrong by a
factor. -/
