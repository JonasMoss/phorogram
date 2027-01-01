# Exact capped residual histograms with optional TV

This solver minimizes
$\frac12\|(I-P_k)H\|_2^2+\gamma\sum_j|h_{j+1}-h_j|$
over the [dyadic menu](../../INTRINSIC-LEAN.md#pilot-free-budget-theorem), including empty bins.
The heights are empirical. It covers direct TV and the unpenalized rule.
The auxiliary taut-string energy in [the penalty note](../../notes/penalized-intrinsic.md)
is a separate objective.

## Run

From this directory, with a C++17 compiler, 64-bit long, GMP development
headers, Python 3 and NumPy, run

```sh
g++ -std=c++17 -O3 -Wall -Wextra rank_one.cpp -lgmpxx -lgmp -o /tmp/rank_one
export RANK_ONE=/tmp/rank_one
python3 check_rank.py
python3 study.py
```

```python
import numpy as np
from rank_one import fit
x = np.sqrt(np.random.default_rng(123).random(4096))
edges, heights = fit(x, lam=1, c=1)
```

The wrapper accepts at least two observations in $[0,1)$.
It computes the scale score with rational arithmetic, takes the smallest
minimizing index, and uses the regular fallback when required.
It sets $\gamma=c n^{-3/4}$ in floating point once. The solver is exact
for the supplied coefficient, including the exact binary rational value
of a float. For direct rational input call
`solve(count, k, d, budget, gamma=Fraction(1,1000))` with integer cell counts,
$k$ blocks and $d$ mandatory equal subblocks, $k\mid d\mid G$ and
$B\ge d$. This returns exact score and grid indices. The executable
takes one whitespace-separated row per problem, in the order
`G k d B gamma count_1 ... count_G`. It accepts up to one billion
observations and one million cells subject to memory and time.

## Why rank one suffices

The earlier [uncapped solver](../jh/intrinsic.cpp) searches an envelope
by repeated slope queries. Here we propagate lower hulls directly through
the capped dynamic program. There is no numerical slope search.

Let $G$ be the number of cells, $q=G/k$ and $m=G/d$. Index a bin by
its endpoints $i,j$ in cells. In a block beginning at $b$ let
$N$ be the bin count, $u=N/(j-i)$, and $z=N(i+j-2b-q)$.
After multiplying the objective by $2n^2/G$, its value is

$$
\sum_{\rm bins} Nu
+2n\gamma\sum_{\rm adjacent}|u-u'|
-\sum_{\rm blocks}\left(\frac{N_{\rm block}^2}{q}
+\frac{3}{q^3}\left(\sum_{\rm block}z\right)^2\right).
$$

The block means are fixed. The sole coupling inside a block beyond
adjacent heights is the square of a single integer moment.

**State.** Fix the number of bins used, current grid position and last
height. Store pairs $(Z,A)$ with a traceback. Here $Z$ is the current
block's partial moment and $A$ already includes $-aZ^2$, with $a=3/q^3$.
Adding a bin increments the cost by
$Nu+2n\gamma|u-u'|-az(2Z+z)$ and adds $z$ to $Z$. The first bin
pays no jump. At a block boundary reset the moment to zero and carry the
last height forward so the boundary jump is charged. Only edges within
one mandatory subblock are allowed. Take the best finish over all counts
up to the cap, including paths with empty bins.

**Pruning proof.** For any fixed continuation let $S$ be its remaining
moment in the current block. The only part depending on the stored pair
is $A-2aSZ$. A minimum of this linear functional occurs on the lower
convex hull. The minimum and maximum feasible $S$ ignoring the budget
come from a backward additive recursion. They bound every allowed
continuation, so discard vertices exposed only outside that slope
interval. Tied vertices can be dropped while preserving a minimizer.
At block completion only the smallest cost for each state survives.
Thus each pruning step preserves the optimal objective by induction.
The same argument applies to an intermediate merge before appending a
specified outgoing bin, since its moment is part of the continuation.

**TV transitions.** Sort incoming and outgoing bins by height. For an
outgoing height $u$, incoming heights $v\le u$ charge $2n\gamma(u-v)$.
Sweep upwards, adding incoming hulls shifted by $-2n\gamma v$ to a
running hull and shifting the query result by $2n\gamma u$. A reverse
sweep handles $v\ge u$. Merge the two answers. With zero TV only one
running hull is needed. This avoids a quadratic pairing of incoming
and outgoing heights per position.

**Cost.** Let $L$ bound the size of any hull, including running merges.
Each sorted merge costs $O(L)$ arithmetic operations. The upper bound is
$O(BGm(L+\log(m+1)))$ such operations, with $O(GmL)$ live layer
storage plus traceback (at most $O(BGmL)$). The integer moment gives
$L\le 2nq+1$, a loose pseudo-polynomial guarantee. Small empirical hulls
are not a worst-case guarantee. GMP integers clear denominators with
$\operatorname{lcm}(1,\ldots,m)q^3\operatorname{den}(\gamma)$.
Arithmetic cost depends on bit length. The program reports the largest
retained per-edge hull, excluding temporary sweep hulls.

## Checks and timings

[check_rank.py](check_rank.py) compares exact fractions against exhaustive
enumeration on 300 seeded cases, including ties, zeros, multiple blocks,
cross-block jumps and slack caps. Its independent objective integrates the
squared residual on each bin. Twelve further checks exercise the selector,
fallback and returned heights. This is executable validation, not a Lean
verification of the program.

Median milliseconds of three solves, including process startup and
excluding formation of counts and selection of scale. Each row uses one
sample from $2x$ with $\lambda=1$. The menu size is
$\sum_{j=0}^{B-d}\binom{G-d}{j}$.

| n | G | k | d | B | menu size | c=0 | c=1 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 125 |16|1|2|5|470|1.96|1.68|
| 1,000 |64|2|4|10|5.60e7|3.27|3.98|
| 4,096 |64|1|4|16|1.84e12|4.47|6.41|
| 32,768 |128|2|8|32|1.44e25|11.44|18.29|
| 100,000 |256|1|8|46|1.14e45|60.41|115.15|
| 1,000,000 |512|1|8|100|6.17e102|1082.88|1505.39|

[study.csv](study.csv) gives mean $n^{2/3}$ times integrated squared
loss over 100 paired samples per setting, $\lambda=1$.
The densities are $2x$ and $1+0.8\cos(4\pi x)$. The grid oracle knows
the truth, has the same cap and can omit all pins. It is a finite-grid
benchmark. The two standard errors refer to paired TV minus residual
differences. Fallbacks count samples where the mandatory cuts exceed
the cap. See [study.py](study.py) for seeds and analytical integration.

The last column counts samples where pins use the entire cap. On the
wave density at 32,768 all 100 menus had only one partition for this
reason. At 125 all 100 wave samples used the regular fallback. These
two rows cannot discriminate between penalties. In contrast at 4,096,
$c=1$ improved the wave mean by 0.089 (paired SE 0.016) and worsened
the rising mean by 0.024 (SE 0.003). There is no uniform winner here.

## Replacing mandatory cuts by a width limit

See the [width theorem](../../notes/relaxed-cuts.md) for the statistical
argument. Build both executables, then run the following from this directory.

```sh
g++ -std=c++17 -O3 -Wall -Wextra width.cpp -o /tmp/width
export WIDTH_SOLVER=/tmp/width
export RANK_ONE=/tmp/rank_one
python3 check_width.py
python3 relax_study.py > relax.csv
```

Use `from relaxed import fit` and `edges, heights = fit(x, lam=1)`.
The optional `pin=True` retains trend boundaries. TV is zero in both
cases. The input convention is the same as above. The width solver uses
long double arithmetic. Its recurrence optimizes globally in exact
arithmetic, but it has no rounding certificate. [check_width.py](check_width.py)
tests the output with exact rational scoring on 500 small exhaustive
problems and checks heights on four more fits.

The extra state in [width.cpp](width.cpp) is the bin entering a block.
Fixing it fixes the difference between fitted and empirical mass at
each subsequent knot in that block. The profile cost thus has a single
free moment again. In cell coordinates write $v$ for a height in counts
per cell. A piece from local coordinates $l$ to $r$ contributes
$v(r-l)$ to the mass, $v(r-l)(l+r-q)$ to the moment and $v^2(r-l)$
to the energy. The same lower-hull argument applies since any continuation
adds a concave quadratic in the moment at fixed prefix mass.

Charge the full energy of a crossing bin when it opens. At an exit,
subtract the completed block's mean and slope terms. Any intervening
complete blocks have constant height and zero residual. Keep the best
path per exit bin and total count. The unfinished part's energy is
already charged, so it must be included when computing the next
block's moments. As a lower bound on a partial solution, refit a line
on just the completed prefix of its current block. This can only
decrease the final residual. For the last block a backward sweep shares
suffix hulls across incoming bins. Crossing states can still cost much
more than in the original pinned solver.

[relax.csv](relax.csv) uses the same samples as [study.csv](study.csv).
The two SE columns describe paired differences from the original.
Guard columns count replacements by the regular reference, changed
counts differing partitions between the two width variants, and crossed
counts free fits omitting any original trend boundary (including cases
where the number of trend blocks was reduced).

Run `python3 width_sweep.py` for the [wave sensitivity study](width_sweep.csv).
The factor multiplies $G/d$ before rounding and clipping. The coarser
row also halves the trend count once when the original mandatory cells
exhaust the cap and at least two blocks are available.

## Adaptive trend knots

See the [rule, proof and paired results](../../notes/adaptive-trends.md).
With the width solver built and WIDTH_SOLVER set as above, run

~~~sh
python3 check_adaptive.py
python3 adaptive_study.py
python3 adaptive_plot.py
~~~

The plot requires Matplotlib. Calling adaptive.fit(x, lam=1) returns
histogram edges, empirical heights and the selected trend knots.

## Geometric trend costs

See [the local identities, proof and study](../../notes/knot-price.md).
With WIDTH_SOLVER set as above run `python3 check_geometry.py` and
`python3 geometry_study.py`. Use `adaptive.fit(x, geometry="haar")` for
the uncapped one-reference-bin charge, or `geometry="residual"` for a
quarter of it. The default remains the earlier capped rule.

## Trend block prices

See [block prices and search optimism](../../notes/block-price.md).
Use adaptive.fit(x, geometry="haar", charge="ure") for the local
fixed-partition correction. Numeric charge values still give a constant
divided by sample size. Run python3 check_price.py for exact checks,
python3 price_study.py for the paired study with WIDTH_SOLVER set, and
python3 search_study.py for the independent trend diagnostic.

## Search degrees of freedom

See [the deletion formula and finite-sample counterexample](../../notes/search-df.md).
For the full Haar trend with budget multiplier one, call
search_df.search_df(count) on counts of n+1 observations binned on
the grid for n. The three components sum to the search estimate.
Run python3 check_df.py and python3 df_study.py to reproduce the checks
and simulation. The latter uses search.csv for the independent comparison.
