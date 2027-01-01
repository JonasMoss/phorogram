module

public import TautString.Risk
public import TautString.AnyTube
public import TautString.Chernoff
public import TautString.Penalty
public import TautString.Shortest

/-! # The taut string histogram on [0,1]

* `string_exists`, `string_unique`: the string of radius ε exists for ε > 1/n and is unique.
* `string_minimizes` (Penalty): its slope is the total variation penalized least squares fit.
* `IsString.shortest`, `IsString.convex` (Shortest): it is the only shortest path in the tube, and the only minimum of
  ∫ φ(R') for every strictly convex φ.
* `taut_string_risk`, `taut_string_rule` (Risk): for a piecewise monotone density f in H¹[0,1] and
  every radius ε with n^{2/3} ε → ∞ and ε = O(n^{-1/2}), n^{2/3} times the risk of the histogram, and
  of the slope, tends to G ∫ (f |f'|)^{2/3}.
* `any_tube`, `any_tube_l1` (AnyTube): the same limit for the loss in probability, and in mean, if the
  radius is chosen from the sample.
* `chernoff_constant` (Chernoff): G = 4^{2/3} Var argmax (W(t) - t²) for every two-sided Brownian
  motion W. -/
