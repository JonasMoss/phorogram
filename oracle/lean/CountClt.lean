module

public import CountClt.Ballot
public import CountClt.Expected
public import CountClt.Glue
public import CountClt.Transfer
public import CountClt.Force

/-! # Tools for the variance and the normal limit of the bin count

See `oracle/notes/clt-lean.md`. `ballot_low` and `ballot_high` (Ballot): k uniform points stay on
one side of a line. `expected_points` (Expected): the expected number of observations with a
property. `efron_stein` (Efron) and `efron_stein_blocks` (Glue): the variance and one block drawn
again. `defect_transfer` and `window_tv` (Transfer): from the Poisson model to a fixed sample
size. -/
