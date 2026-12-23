module

public import GridH1.CountOrder
public import GridH1.ZeroOrder

/-! # Bins on grids, densities in H¹[0,1]

`grid_count_order` (CountOrder): for n^{1/3} ≤ G ≤ n^{3/4} the means of the least and of the largest
number of bins of an exact minimizer on the grid with G cells have order n^{4/15} G^{1/5}.
`grid_lower_probability` is the lower bound in probability, `grid_upper_mean` the upper bound in mean
for all n, also for the uniform density.

`grid_upper_zero` (ZeroOrder): the upper bound in mean for densities with zeros of power type, with
exponents in (0,2). `grid_upper_power`: the same from a pointwise bound on the derivative. -/
