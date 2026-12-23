module

public import FewKnots.Main

/-! # Few knots: choosing them after the sample does not help

f is a density in H¹[0,1], K → ∞ and K / n^{1/3} → 0. Let I = ∫|f'|^{2/3}.

* `few_knots` (Main): K² times the least mean loss tends to I³/12, both for the best histogram of the
  sample with at most K bins and for the best menu of K cells that is fixed before the sample.
* `few_free` and `few_menu`: the two halves. A menu with density r has the limit ∫ f'²/r² / 12.
* `few_placements`: I³/12 is the infimum of these limits over all densities r.
* `best_steps_lower` (Steps): a step function with K steps has squared distance to f at least
  (I³/12 - ε)/K². There is no probability in it.
* `few_whp`: the first half with probability tending to one. -/
