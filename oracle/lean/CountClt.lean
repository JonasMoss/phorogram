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
public import CountClt.RunProb
public import CountClt.DefectVar
public import CountClt.OnePointDefect
public import CountClt.VarianceLower
public import CountClt.Normal
public import CountClt.PiecesNormal
public import CountClt.PiecesLocal
public import CountClt.PiecesCrit
public import CountClt.PiecesLower
public import CountClt.PiecesZone
public import CountClt.PiecesApprox
public import CountClt.PiecesExample
public import CountClt.LimitVar
public import CountClt.LimitPieces
public import CountClt.LimitFinal
public import CountClt.PeakLimit
public import CountClt.AnalyticLimit

/-! # The variance and the normal limit of the bin count

See `oracle/notes/clt-lean.md`. The main theorem is `count_normal` (Normal): for a density in the
class `Sloped`, the variance of the least and of the greatest optimal number of bins has the exact
order n, and the standardized count is normal in the limit. `count_normal_cdf` is the limit for the
distribution function, and `variance_upper` the upper bound for all n. `count_normal_kinked`
(PiecesNormal) has the same conclusion for the larger class `Kinked` (PiecesClass): f is positive
and Lipschitz, and every interval has a part of a fixed fraction of its length on which f is steep.
This covers finitely many steep pieces (`kinked_of_pieces`), for example a tent.

`count_normal_bumpy` (PiecesApprox) is the same theorem for densities with critical points, for
example with a smooth maximum (`count_normal_cos` in PiecesExample). `Bumpy` (PiecesCrit) is the
class of positive Lipschitz densities with finitely many critical points of finite order. It
contains `Kinked`, and every positive density with two derivatives and f'' ≠ 0 at the zeros of f'
(`bumpy_of_deriv`). `exists_local_cuts` (PiecesLocal) gives cuts in rows of blocks away from the
critical points, with constants that serve all densities with the same bounds, and `outer_defect`
(PiecesDefect) the size of the defect at such a place. For f in `Bumpy`, `Bumpy.mean_lower` and
`Bumpy.variance_low` (PiecesLower) are lower bounds of order n for the mean and the variance of the
count. The proof compares f with densities without critical points (`exists_outer` in PiecesFill).
`zone_variance` (PiecesZone): the count of a zone of radius ϑ around a critical point has a variance
of at most C ϑ n. The zone is cut into shells, and in suitable units the shells belong to densities
with common bounds (`exists_shell_density` in PiecesShell, `window_variance_unif` in PiecesUniform).
So the count is close to a sum over windows outside of short zones (`Bumpy.exists_approx`).

The parts. `ballot_low` and `ballot_high` (Ballot): k uniform points stay on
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
of the data reduces the number of bins. `run_prob` (RunProb): a row of k blocks has no cut with
probability at most C exp(-c√k). `defect_variance` and `defect_four` (DefectVar) and `point_defect`
(OnePointDefect): the count minus the sum of the counts of windows. `variance_lower`
(VarianceLower): the lower bound for the variance in the Poisson model. `normal_limit`
(NormalLimit): a normal limit from approximations.

The limit of Var m/n. `count_clt` (LimitFinal): if f is also continuously differentiable, then
Var m/n converges to a number v > 0 that is the same for all these densities and for both counts.
`count_clt_pieces` is the same limit, with the same v, for densities with finitely many smooth
pieces (`PieceSmooth`), for example a tent. `count_clt_normal`: for these densities the count,
centred at its mean and divided by √(v n), is normal in the limit. `count_clt_peak` (PeakLimit) is
the same theorem, with the same v, for the class `PeakSmooth` (PeakClass): smooth pieces and
finitely many critical points. `count_clt_smooth` is the case of a positive density with two
derivatives and f'' ≠ 0 at all zeros of f'.

The proof. `window_near` (LimitNear): the scaled count of a window with L units is close to one
function of the counts in k cells. It uses `rigid_window` (LimitRigid), `winFit_count` (LimitCount),
`winFit_tube` (LimitTube) and `winFit_chain` (LimitChain) for nearly optimal partitions of the
window. `window_var_of` (LimitVar) is the limit of the variance in a window. `grid_var` and
`grid_cov` (LimitGrid) are the sums over a grid, and `count_clt_of` (LimitClt) is the theorem from
the limits in the windows. `flat_density` (LimitFlat) is a density for which windows of equal
probability have the same number of units. `count_clt_near` (LimitVar) and `count_clt_pieces_near`
(LimitPieces) are the theorems with `WindowNear`, the statement of `window_near`, as a hypothesis.
For pieces, a short part of a piece is a part of a smooth density in other units (`exists_zoom` in
LimitZoomDens). `Zoomed` (LimitZoom) is the change of units: the counts of all windows and the law
of the data stay the same.

`count_clt_analytic` (AnalyticLimit): the same for every positive density that is analytic on a
neighbourhood of [0,1] and not uniform there, with the same v.

The least and the greatest optimal number of bins, `loCount` and `hiCount`, are the least and the
greatest number of occupied bins that occurs arbitrarily close to the least loss. The least loss is
an infimum and need not be attained. -/
