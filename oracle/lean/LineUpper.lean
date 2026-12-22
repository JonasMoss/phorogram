module

public import LineUpper.Order

/-! # Occupied bins on the line: upper bounds and exact orders

Partitions of the line are unrestricted. Fits, losses and `leastCount` are those of
`TailCounts.Line`. `greatestCount` is the supremum of `lineCounts`. Both counts are attained and at
most n (`lineCounts_range`). Measurability of the counts is not proved. Upper bounds for means are
bounds for `upperMean`, the least integral of an integrable majorant. Mathlib's `∫⁻` of a function
that may not be measurable is a lower integral, and the lower bounds use it.

## Plan used

A. Local bound (`Greatest`, `Consec`, `Uniform`, `Sup`, `Replace`, `Piece`, `Local`, `Subsample`,
   `UnitStat`, `PieceBound`, `Rescale`, `Interval`). Given their indices, the observations in
   S = [u,v) are iid from the conditional density, so the bound of `H1Counts` for arbitrary
   partitions of [0,1] applies. The line bins between the first and the last knot in S are completed
   by cells of a fixed grid. A bin that crosses an end of S costs at most one.
B. o(n) for every density in H¹(ℝ) (`Mean`, `Sublinear`): the local bound on [-R,R] and a count of
   the observations outside.
C. The heavy tails of `TailCounts` and `RateLadder` (`Shells`, `Rates`, `TwoSided`): dyadic shells
   carry at most C(1+(n g)^{2/3}) bins each, observations beyond the last shell are counted.
D. Order n^{2/3}. Upper bound under a moment and a bound for f'/f in the tails (`Moment`). Lower
   bound for every density in H¹(ℝ) (`Near`, `NearBlock`, `NearLower`, `NearMain`, `Embed`,
   `Transport`, `Place`, `Cheap`, `Compare`, `LowerLine`): the sample is moved to [0,1] by the
   increasing map that matches two distribution functions and is affine on one interval. The lower
   bound of `H1Counts` needs near optimality only inside such an interval. `Order` has the results.

The files `Interval` and `LowerLine` import their proofs privately, so only their statements are
visible to other files. -/
