# Specification of the bin budget benchmark, frozen before the samples were drawn

This is the benchmark of issue 10. The commit that adds this file has all the code and no results.

**Question.** Can a histogram with at most $B=\max(1,\lfloor\lambda n^{1/3}\rfloor)$ bins, built without a pilot
density, replace the histogram obtained from a spline pilot?

**Laws.** Jones and Henderson 1 to 4, 6 to 9, 11 to 14, from the corrected generator (Git blob cf5e29ca, checked by
`run.sh`). Diagnostics outside the decision: $1+0.8\cos4\pi x$ (101), the same shifted by 1/16 (102), uniform
(103), $2x$ (104). $n=100,500,2000$, 500 draws per setting, seed $20261010+100000k+n$ for law $k$.
$\lambda=1$ is primary, $1/2$ and $2$ use the same draws.

**Common to all rules.** Support $[0,1]$, partitions of a grid of 128 cells, heights equal to the empirical masses
over the lengths, exact losses. The earlier study had 256 cells at $n=2000$. That is too slow for the residual rules,
so all rules get 128, and the others are repeated on 256 at $\lambda=1$ to see what the grid costs.

**Reference.** `spline`: the regular linear spline with the dimension chosen by leaving one out (`select_models`),
projected onto histograms with at most $B$ bins. `oracle`: the best such histogram for the true density.

**Candidates.**

1. *adaptive residual.* `../penalized/adaptive.py` with `geometry="haar"`, charge 6, width factor 1.5 and its
   safeguard, unchanged. Its scales come from `design` as in the original. The fit is on the common grid.
   The version on its own dyadic grid is reported as `native`. The solver is `width_fast.cpp`, the same
   recurrence as `width.cpp` with cheaper bookkeeping and pruning.
2. *string slope.* The slope is that of the piecewise quadratic density through the exact taut string of radius
   $\frac12n^{-1/2}$ averaged over $k=\mathrm{round}(n^{1/6})$ pieces, $z=1$, as in `../slope/duel/string_rule.cpp`.
   The histogram minimizes $\int H^2-2\int G_H\hat s$ over partitions with at most $B$ bins, none longer than
   $\max(3n^{-1/3},2/B)$.
3. *mixed slope.* The same with the average of the string slope and the cosine slope (at most $n^{1/3}$ terms).
   A hybrid, since the cosine series is a pilot.

**The width limit** was the only setting chosen here. On the eight densities of `../slope/duel` (not the laws above,
seed 777, 100 draws, $n=500,2000$, 256 cells) factors 1, 2, 3, 4, 6 and no limit gave geometric mean loss over oracle
at $\lambda=1$ between 1.503 and 1.524 at $n=500$ and between 1.339 and 1.356 at $n=2000$ for the string slope.
Factor 3 was best or within 0.001 of best at both. For the mixed slope 3, 4, 6 and no limit differ by at most 0.004.

**Benchmarks.** Cosine slope with the same limit, the equal-block residual rule (`relaxed.py`), $B$ equal bins.
In a separate table without a limit on the count: the slope rules as in `../slope/duel`, the ordinary taut string
with empirical heights, Freedman and Diaconis.

**Reported.** Losses, paired differences with standard errors, ratios of means, excess over the oracle, 95th
percentiles, bins, fallbacks, times.
`fallback` marks the residual safeguard, and for the slope rules a width limit that forces nearly equal bins
($WB<G+B$ in cells).

**Decision.** For each candidate let $R$ be its mean loss over that of `spline` at $\lambda=1$. It passes if at both
$n=500$ and $n=2000$ the median of $R$ over the 12 laws is at most 1.10, at least 10 laws have $R\le1.25$, and none
has $R>1.50$. $n=100$ is a stress test. 95% percentile intervals come from 4000 paired bootstrap samples within
settings. If the estimates pass but an interval crosses a cutoff the result is inconclusive. If a candidate does not
pass, the spline pilot stays the recommendation. Nothing is tuned and rerun after seeing the results.

**Checks.** `run.sh` first compares the slope program with exhaustive search on 3000 small problems and the residual
solver on 500 with exact arithmetic. Every fit is checked for total mass one, the bin limit and a loss at least that of
the oracle on the same grid. A failure stops the run.

**Seen before the freeze.** The pipeline was run once with 3 draws per setting and seed 888 in place of 20261010, to
see that it finishes. No setting was changed after it.
