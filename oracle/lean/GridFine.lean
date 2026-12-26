module

public import GridFine.FineOrder

/-! # Bins on fine grids, density 1/2 + x

For n^{1/3} ≤ G ≤ n^{8/9}, `fine_grid_order` gives the mean order n^{4/15} G^{1/5}
for the least occupied count. Starting at n^{3/4}, `grid_min_lower_fine` gives the
probability lower bound through n^{8/9}, and `grid_min_upper_fine` gives the mean
upper bound through n². The intermediate estimate `fine_charged_bound_sq` on
charged sites also allows G ≤ n². -/
