module

public import StringSlope.One
public import StringSlope.Program
public import StringSlope.Mix

/-! # The slope of the taut string

The slope is computed from the taut string of radius r n^{-1/2}: between consecutive extreme pieces
of the string, a line is fitted to the sample in windows of 2k+1 parts (`stringSlope`).

`string_slope_consistent`: its squared error tends to zero in probability for every density in
H¹[0,1], if k/log n → ∞ and k²(log n/n)^{1/2} → 0. `window_ok`: k = n^{1/6}, rounded, is allowed.
`string_sharp`: histograms that are chosen with this slope have the oracle's constant, if their loss is
measurable. `adaptive_string`: there is one such rule for all densities, and it is measurable.
`sixth_string`: the case r = 1/2, z = 1, k = n^{1/6}, rounded.

`string_program`: the procedure of `sim/slope/duel/string_rule.cpp`. No guard, bins with ends on a
dyadic grid, any taut string, any minimizer. The loss is that of the oracle plus o(n^{-2/3}) in
probability.

Steps: `run_count`, `run_rare`, `runs_event` (long runs of faces are rare), `gridErr_event` (the
errors of all intervals), `maxFn_sq` (the maximal inequality), `stretch_run` (the string gives a
run), `noise_window`, `sign_bound`, `long_bound`, `point_bound`,
`exists_measurable_slope`.

`between_consistent`, `mix_program`: every slope between that of the string and that of the cosine
series at each point, chosen from the sample in any way, has the same property. -/
