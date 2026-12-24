module

public import LineSlope.Kernel
public import LineSlope.CapSharp
public import LineSlope.AnyRule

/-! # A consistent slope is enough on the whole line

Densities f in H¹(ℝ), histograms with finitely many bins that contain all observations.

`lineLoss_slope`: the loss is ∫ H² - 2 ∫ G f' up to a term without H, where G is the empirical
distribution function minus the integral of H. There are no boundary terms.
`line_slope_oracle`: an oracle inequality for each n ≥ 2, for all slopes and all minimizers at once.
`line_slope_sharp`, `line_slope_sharp_grow`: a slope with mean squared error tending to zero gives
the constant of the oracle, if the bins have length at most β n^{-1/3} with β large or slowly growing.
`refine_loss`: every fit can be cut into bins of length at most w at a cost of order 1/(n w).

`exists_slope_rule`: a measurable rule for every slope that is measurable in (X,x).
`gauss_slope_sharp`: a complete rule, with the derivative of a normal kernel estimate as slope. The
growth of β may depend on f.

`lineWidth`: a bound on the length of the bins, computed from the sample and the slope.
`line_data_cap`: with this bound every consistent slope gives the constant of the oracle, for every
density in H¹(ℝ). `line_rule`: a measurable rule of this kind that does not depend on f.

`any_band_sharp`: the same for the slope of a normal kernel estimate with any bandwidth, also one
computed from the sample, that stays between lo n and hi n, where hi n → 0 and n (lo n)³ → ∞.
`scale_transfer`: a rule that is sharp for all densities stays sharp if the sample is first divided
by a scale 2^k computed from it. `median_tight`: the median distance between observations is such a
scale. `any_rule`: one rule with this scale and any measurable choice of the bandwidth. -/
