module

public import SlopeRule.Spline
public import SlopeRule.CapNeeded
public import SlopeRule.Minorant
public import SlopeRule.CosRule
public import SlopeRule.Guard
public import SlopeRule.Choice
public import SlopeRule.InProb
public import SlopeRule.Level

/-! # A consistent slope is enough

`histLoss_slope`: the loss depends on the density through its slope only, up to a constant.
`slope_fits`, `slope_sharp`: a consistent slope gives the constant of the oracle, if the bins have
length at most β n^{-1/3} with β large. `slope_sharp_grow`: the exact limit, if β grows slowly.
`slope_steep`, `slope_flat`: a slope that is wrong by a factor.

`data_cap`: the bound on the bins can be computed from the sample, for any consistent slope, with any
constant factor a ≥ 1. `dataWidth_small`: for n < 2^48 it is a n^{-1/3}.
`adaptive_sharp`: one measurable rule has the oracle's constant for every density in H¹[0,1].

`guarded_sharp`: consistency in probability is enough, if the slope is guarded by the cosine slope.
`guarded_rule`: for every slope that is measurable in (X, x) there is a measurable rule of this kind.

`fit_prob`: the rule without a guard. If the slope is consistent in probability, the loss is that of
the oracle plus o(n^{-2/3}) in probability. The ends of the bins can be restricted to a dyadic grid
with G/n^{1/3} → ∞ (`Rich.grid`).
`level_consistent`: the cosine series with the number of frequencies chosen by the unbiased estimate of
its squared error has a consistent slope. `level_program`: the rule of the program with this slope.

`cap_needed`: without a bound on the bins a consistent slope is not enough. `steep_limit`: if the
density increases, a very steep slope gives the greatest convex minorant. -/
