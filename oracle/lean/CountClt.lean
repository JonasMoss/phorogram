module

public import CountClt.Ballot
public import CountClt.Expected
public import CountClt.Glue
public import CountClt.Transfer
public import CountClt.Force
public import CountClt.IntervalMeas
public import CountClt.Sorted
public import CountClt.PoissonWindow
public import CountClt.Envelope
public import CountClt.Class
public import CountClt.ShapeProb
public import CountClt.BlockCut
public import CountClt.WindowClt
public import CountClt.Covariance
public import CountClt.Wave

/-! # Tools for the variance and the normal limit of the bin count

See `oracle/notes/clt-lean.md`. `ballot_low` and `ballot_high` (Ballot): k uniform points stay on
one side of a line. `expected_points` (Expected): the expected number of observations with a
property. `efron_stein` (Efron) and `efron_stein_blocks` (Glue): the variance and one block drawn
again. `defect_transfer` and `window_tv` (Transfer): from the Poisson model to a fixed sample
size. `winCounts_split` and `winLo_eq` (Splits): the problem on an interval, and additivity of the
counts at a common knot. `win_measurable` (IntervalMeas) and `field_of_counts` (Sorted): both
extreme counts of an interval, and all events that depend on counts only, are measurable for the
counts in the interval. `poisson_window` (PoissonWindow): one variable with all moments bounds the
up-crossings of every curve in a window. `envelope` (Envelope): the number of bins of optimal
partitions in a window has moments of the right order. `points_law` (PointsLaw), `near_start`
(Unit), `right_band` and `left_band` (Band), `curve_prob` (OnePoint) and `shape_prob` (ShapeProb):
an observation with the shape of `forced_knot` in each block, with positive probability.
`Sloped` (Class) is the class of densities, and `block_cut` (BlockCut) gives a cut in each block
with positive probability (`HasCutter` in Cutter). `guard_tail` (Guards), `window_clt` (WindowClt)
and `covariance_bound` (Covariance): the tail of the guards, the normal limit over windows at a
fixed sample size, and a lower bound for a variance. `wave_few` (Wave): a fast wave in the density
of the data reduces the number of bins. -/
