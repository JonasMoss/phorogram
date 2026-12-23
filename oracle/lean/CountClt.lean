module

public import CountClt.Ballot
public import CountClt.Expected
public import CountClt.Glue
public import CountClt.Transfer
public import CountClt.Force
public import CountClt.IntervalMeas
public import CountClt.Sorted
public import CountClt.PoissonWindow

/-! # Tools for the variance and the normal limit of the bin count

See `oracle/notes/clt-lean.md`. `ballot_low` and `ballot_high` (Ballot): k uniform points stay on
one side of a line. `expected_points` (Expected): the expected number of observations with a
property. `efron_stein` (Efron) and `efron_stein_blocks` (Glue): the variance and one block drawn
again. `defect_transfer` and `window_tv` (Transfer): from the Poisson model to a fixed sample
size. `winCounts_split` and `winLo_eq` (Splits): the problem on an interval, and additivity of the
counts at a common knot. `win_measurable` (IntervalMeas) and `field_of_counts` (Sorted): both
extreme counts of an interval, and all events that depend on counts only, are measurable for the
counts in the interval. `poisson_window` (PoissonWindow): one variable with all moments bounds the
up-crossings of every curve in a window. -/
