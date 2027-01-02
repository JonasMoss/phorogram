module

public import GridMiddle.Order
public import GridMiddle.GridHit
public import GridMiddle.Spacing
public import GridMiddle.Visits
public import GridMiddle.Overlap
public import GridMiddle.Excursion
public import GridMiddle.Main
public import GridMiddle.Quadratic
public import GridMiddle.Join

/-! Least occupied count for the linear oracle. Uniform lower tails and mean order
for n^3 ≤ G^4 and Room n G, including every fixed power from 1 to below 2.
Through G ≤ n² the lower bound loses at most (log n)^(63/10).
For any fixed D > 0 the quadratic lower bound holds simultaneously for
all G ≥ D n² and all exact minimizers. -/
