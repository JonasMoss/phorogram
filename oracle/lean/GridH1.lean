module

public import GridH1.CountOrder
public import GridH1.ZeroOrder
public import GridH1.SpotOrder
public import GridH1.SiteSupply
public import GridH1.Excess
public import GridH1.HeightExcess
public import GridH1.WideLower
public import GridH1.ArithmeticScale
public import GridH1.Resonance
public import GridH1.RunVisits
public import GridH1.BandProbability
public import GridH1.ReversalBudget
public import GridH1.FittedTurns
public import GridH1.ExcursionHoles
public import GridH1.HoleProbability
public import GridH1.JumpProbability
public import GridH1.MarkedLeaves
public import GridH1.PrefixTail
public import GridH1.OccupationTree
public import GridH1.NearNodes
public import GridH1.TubeRuns
public import GridH1.LargestBand
public import GridH1.ThreeBands
public import GridH1.CriticalOrder
public import GridH1.FineLower
public import GridH1.EdgeLower
public import GridH1.FineUpper
public import GridH1.AllUpper
public import GridH1.RunCount
public import GridH1.BandCrossings
public import GridH1.AllScale
public import GridH1.SparseRuns
public import GridH1.DyadicSupply
public import GridH1.PhysicalBand
public import GridH1.CappedSplit
public import GridH1.CappedLift
public import GridH1.FullCount
public import GridH1.EqualRun
public import GridH1.SubdivisionUpper

/-! # Bins on grids, densities in H¹[0,1]

`grid_count_full` proves the mean order of the least occupied count for every
strictly positive nonuniform H¹ density, uniformly over all deterministic G ≥ 1.
`grid_count_full_probability` gives both tails with constants depending on the
failure budget. The scale is min(G, n^(4/15) G^(1/5), n^(2/3)).

`fine_grid_lower` discharges the intermediate estimate `FineGridLower`.
`fine_count_probability` combines the dyadic supply, nonresonant count,
three variable-width bands and the capped small-denominator estimate.
`grid_coarse_probability` also permits zeros through n^(3/4).

`grid_adaptive_order` proves matching mean bounds of order n^(4/15) G^(1/5)
for strictly positive nonuniform H¹ densities, uniformly for n^(319/240) ≤ G ≤ n^p
for each fixed p < 13/9. `grid_adaptive_probability` gives the lower tail.
`grid_endpoint_order` reaches a density-dependent fraction of n^(13/9).
`grid_subendpoint_probability` allows deterministic sequences G = o(n^(13/9))
above the same lower threshold.
The earlier interval n^(4/3 ± 1/3120) follows in `grid_moving_order`.
`grid_critical_order` proves matching n^(8/15) mean bounds for the least occupied
count at G ≍ n^(4/3) for strictly positive nonuniform H¹ densities.
`grid_critical_probability` gives the uniform lower tail for deterministic grids.

`grid_count_order` (CountOrder): for n^{1/3} ≤ G ≤ n^{3/4} the means of the least and of the largest
number of bins of an exact minimizer on the grid with G cells have order n^{4/15} G^{1/5}.
`grid_lower_probability` is the lower bound in probability, `grid_upper_mean` the upper bound in mean
for all n, also for the uniform density.

`grid_upper_zero` (ZeroOrder): the upper bound in mean for densities with zeros of power type, with
exponents in (0,2). `grid_upper_power`: the same from a pointwise bound on the derivative.

`grid_lower_probability_all`, `grid_lower_mean` (SpotOrder): the lower bound for every density in
H¹[0,1] that is not uniform, with no condition on the zeros. `grid_count_order_zero`: both bounds, for
densities with zeros of power type, exponents in (0,2).

`grid_site_supply` gives a local lower bound on near-zero drift sites with no upper grid cutoff.
`SiteSupply.critical` specializes to n^3 ≤ G^4 and G ≤ n². These are site counts.
`grid_min_or_excess` reduces the missing occupied lower bound to excess visits in
occupied bins of controlled slope, after trimming both ends.

`arithmetic_scale` validates the critical walk width on n³ ≤ G⁴, G ≤ n².
`arithmetic_visits` and `arithmetic_slack` control visits at nonresonant rates.
`FewVisits.critical` retains the resonant site count and scaled loss explicitly.
`variation_band_count` controls a denominator band on any interval.
`resonant_sites_le` charges all but the high-visit bins to the resulting dyadic sum.
`resonanceCost_floor` proves a limitation of multiplying this count by a walk width.
`RunEdges.band` charges both ends of a resonant run to one chord.
`block_edges_probability` sums over visited cells for densities bounded away from zero.
`run_interior` excludes signed contacts by replacing a run of bins.
`equal_run_one_sided` gives the residual sign between deep equal-height contacts
under a local slope condition. `equal_run_log_likelihood` compares Poisson weights
on one-sided bridges.
`subdivision_total` bounds the weighted continuations of weakly admissible
pairs with only large-denominator ties. `subdivision_level_bound` controls
the number of bins plus a logarithmic reward per such tie, up to the level sum.
`pair_level_sum` sums the levels for every optimum without adjacent empty
bins. `grid_subdivision_upper` gives a simultaneous bound of mean O(gridOrder)
for m + b log h on all optimal chains with only large-denominator ties,
for strictly positive H¹ densities on n^(1/3) ≤ G ≤ n².
`RunPoints.band_swing_selection` sends sites with local swings to the run ends
under a mean slope certificate and a bound on reversals.
`run_interiors_probability` bounds the union of certified interior sites over
any family of flat runs with a single charge for the total loss.
`run_visits_probability` includes both ends of each run on the same event.
`band_run_cover` groups certified sites by visited cell and accumulated reversal.
`band_visits_probability` bounds their count under global positivity.
`extraRuns_zero` removes the reversal charge on patches with a fixed derivative sign.
`BandVisits.increment` controls reversals by derivative increments on the padded patch.
`extraRuns_bv` bounds the charge by a constant times cell width divided by the reversal budget.
`BandVisits.fitted_sites` charges only disjoint excursions between selected complete bins.
`fittedCharge_le` and `fittedCharge_le_turns` bound this by the target reversal charge
and by the less frequent direction of large fitted moves in each cell.
`fittedCharge_le_holes` restricts the cost to visited cells with a sufficiently wide
exceptional interval and a nearby Calm witness.
`visited_sparse` gains the eighth root of the candidate fraction in the main term.
`sparse_band_probability` and `SparseBandVisits.sites` apply it to the excursion count.
`fittedCharge_split` charges short reverse jumps to finer visited cells.
`jump_visits_probability` and `JumpVisits.sites` combine both resolutions.
`largest_band_probability` gives o_P(n^(17/15)) certified sites for one deterministic
largest band at G ≍ n^(4/3), with a fixed Calm set and a global positive density floor.
`three_bands` lifts every bounded resonant rate to one of three bands.
`three_band_sites` adds the three corresponding site budgets under their respective hypotheses.
`marked_leaves` controls sums over arbitrary dyadic leaves given local exponential moments.
`prefix_geometric` derives geometric tails from first crossings and independent suffixes.

`grid_wide_probability` and `grid_wide_mean` prove the unconditional lower bound
n^(5/12) / (1 + log n) on n^3 ≤ G^4, G ≤ n² for every nonuniform H¹ density.

`grid_fine_probability` and `grid_fine_mean` give a lower bound of order
n^(2/3)/(1+n/√G) for G ≥ C n. For any fixed D > 0 and G ≥ D n²,
`grid_quadratic_probability` and `grid_quadratic_mean` give n^(2/3).
These estimates allow arbitrary zeros and are uniform in deterministic G.

`grid_middle_alternative` forces order n^(2/3) robust crossings inside
intermediate bins if the least count falls below c gridOrder / D for a fixed D ≥ 1.
It controls the crossings covered by any family of separated rational bands.

`band_card_cube` bounds the number of bins in a separated rational band
using the variation of f lost to changes of direction on their enclosing interval.

`grid_edge_mean` and `grid_edge_probability` give the lower bound
n^(1/6) G^(1/4) / √(1 + log n) up to a constant on C n ≤ G ≤ n²
for every nonuniform H¹ density.

`grid_tube_runs` bounds the union of selected runs given the interior estimate.
`grid_tube_near_knots` controls grid sites close to selected positive knots.

`grid_near_nodes` bounds all ancestors of small-drift sites or observations.
`certified_transfer_dyadic` charges only cells meeting selected observations.

`occupation_tree` bounds tube occupation simultaneously over selected dyadic leaves
and unit-energy curves. `nodes_near_le` counts ancestors near a finite set of knots.

`grid_sup_upper` bounds the expected supremum over all grid sizes and ties by
C n^(2/3) for every H¹ density. `grid_sup_probability` gives a simultaneous upper tail.
`grid_quadratic_order` matches the two extremal means for nonuniform densities
on G ≥ D n² for each fixed D > 0.

`grid_min_upper_all` bounds the mean least occupied count by a constant times
min(G, n^(4/15) G^(1/5), n^(2/3)) for every strictly positive H¹ density.
`grid_min_upper_tail` gives the corresponding tail bound for deterministic grids. -/
