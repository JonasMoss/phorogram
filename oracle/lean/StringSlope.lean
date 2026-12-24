module

public import StringSlope.Sharp

/-! # The slope of the taut string

The slope is computed from the taut string of radius r n^{-1/2}: between consecutive extreme pieces
of the string, a line is fitted to the sample in windows of 2k+1 parts (`stringSlope`).

`string_slope_consistent`: its squared error tends to zero in probability for every density in
H¹[0,1], if k/log n → ∞ and k²(log n/n)^{1/2} → 0. `window_ok`: k = n^{1/6}, rounded, is allowed.
`string_sharp`: histograms that are chosen with this slope have the oracle's constant.

Steps: `run_count`, `run_rare`, `runs_event` (long runs of faces are rare), `gridErr_event` (the
errors of all intervals), `maxFn_sq` (the maximal inequality), `stretch_run` (the string gives a
run), `noise_window`, `sign_bound`, `long_bound`, `point_bound`. -/
