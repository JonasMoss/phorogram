module

public import SplineSure.Rule

/-! # One rule from the sample, almost surely as good as the oracle

f is a density in H¹[0,1], seen through one infinite iid sequence.

* `data_driven_ae` (Rule): one rule computed from the first n observations, a histogram fitted to the
  cross-validated linear spline, has almost surely the oracle's loss constant, its number of bins and,
  if f is not uniform, its bin contents in total variation.
* `cvSpline_close_ae`, `cvSpline_close_all` (Close): n^{2/3} ‖ĝ - f‖² → 0 almost surely for the
  cross-validated spline ĝ.
* `Maximal`, `Walks`, `Window`: Doob's inequality along the sequence for all n in [2^m, 2^(m+1)]. -/
