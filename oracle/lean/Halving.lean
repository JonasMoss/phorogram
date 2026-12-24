module

public import Halving.Linear

/-! # The oracle that may only halve oscillates

The recursive oracle starts at [0,1] and at each node stops or cuts in the middle.

* `profile_gap`: its periodic limit profile P is not constant. P ≤ 0.7214 at h³ = 16 and
  P ≥ 0.7227 at h³ = 48.
* `linear_no_limit`: for every density α + c x on [0,1] with c ≠ 0, the scaled exact risk has no
  limit. So the condition of a dense group in the limit theorem cannot be dropped.

The steps are:

* `gain_law` (Gain): the gain of the best tree on an interval of length h has the law of
  (h³/16 - Y² + G' + G'')⁺ with independent terms.
* `Lo.step`, `Up.step`, `fin_lo`, `fin_up` (Order): bounds for this law on a grid, as an algorithm
  on lists of natural numbers.
* `chi_inc`, `tabLo_spec`, `tabUp_spec` (Chi): a table for P(Y² ≤ t).
* `cert_lo`, `cert_up` (Profile): the computation, run by the kernel (`decide +kernel`). Compiled
  code is not trusted.
* `risk_step`, `profile_near` (Profile): the profile is close to the risk of one interval.
* `bounded_const` (Linear): a constant limit would force P to be constant. -/
