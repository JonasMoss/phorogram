# How much does a run buy?

The [small-price theorem](../lean/PseudoRegular/StageH.lean) identifies
$R=c_U/c_P=\gamma_r/\gamma_b$ and proves $1/2<R<1$. See also the
[paper argument](../note/pseudo-constant.pdf). The estimate is **about 0.93**.
The finite-resolution summary is 0.92837 with a path bootstrap SE of 0.00077.
Allowing for the mesh choices below gives a rough sensitivity range of 0.926–0.933.
The numerical value, local-time simulation and mesh corrections are outside the Lean proof.

For the limiting curves of a fixed nonconstant $H^1$ density with finite $Q$,
the excess over $CJ$ behaves as $5^5 c_j^6 Q^6/(6^6\rho^5)$.
Hence equal large budgets give a run/bin excess ratio of $R^6\approx0.64$.
At equal small excess, the required run count divided by the required bin count
is $R^{6/5}\approx0.915$. This gives about 36% less excess at equal budgets,
or 8.5% fewer charged units at equal excess. These limits take sample size to infinity first.
The ratio of total risks tends to one.

![Depth convergence with path bootstrap standard errors](../sim/pseudo_regular/ratio.png)

## What is sampled

At price one, keep an ordered subset of the Brownian zero set containing
its two extremes. Pay one per bin or one per run, plus the sum of cubes of
retained spacings less the sum of cubes of original gaps, divided by 12.
The draft excludes four equally spaced zeros almost surely. Thus a run
can be a single or a pair, with successive pairs allowed to share a knot.

The normalization by local time can also be seen by integrating over starting
positions on a long time interval of length $T$. After first hitting zero,
mark successive increments of $L$ in local time. Each started block,
if completed even past $T$, has the same expected cost by strong Markov.
Integrated expected local time is $T$, so the integrated expected number
started is $T/L+O(\sqrt T)$ by the integrated hitting probability.
For fixed $L$, the last unfinished block has negligible integrated cost
per unit time. Indeed a complete block has integrable cost (the number
of occupied unit cells has a geometric tail for fixed $L$, by restarting
at a zero and allowing one full unit of time to accumulate $L$, skipping
at most two cells per trial). The partial cost is bounded by the complete
cost plus a constant by cutting. Truncate complete costs at $K$ to bound
the last block by $O((K+1)\sqrt T)$ plus the expected tail per started
block times the integrated expected count. Let $T$ then $K$ tend to infinity.
The draft's cut bound now gives the expected complete cost divided by $L$
within $O(1/L)$ of $\gamma_j$. The simulation uses approximately fixed
local time, and checks the effect of changing length empirically.

From a known zero, let $u$ be the time to the next mesh boundary.
The first zero beyond that boundary occurs a further $u C^2$ after it
for a fresh standard Cauchy variable $C$. Indeed the boundary value is
$\sqrt{u}N_1$ and the hitting time from there has law $u N_1^2/N_2^2$
for independent standard normals. Restarting at each such zero samples
the first hit of every occupied cell without interpolating a Brownian path.
Coarsening retains the first hit per larger cell.

We stop after round($L/\sqrt{\pi h/8}$) transitions at finest mesh $h$.
The scale uses the stationary fractional hit density $1/(2\sqrt x)$
on $(0,1)$, obtained by integrating the Brownian first-hit density over
Lebesgue starting positions conditional on a hit in a unit cell. Shifting
to the next occupied cell preserves this law by stationarity of the
two-sided Lebesgue-started process and recurrence (each hit cell has one
predecessor). Averaging the conditional expected local time to the next
boundary $\sqrt{2h(1-x)/\pi}$ gives $\sqrt{\pi h/8}$.
The initial hit here is at zero. The recorded sum of conditional expectations
is a scale diagnostic. The ratio uses only summed costs.

## Recognizing a pair

On the ordered occupied cell indices, minimize by dynamic programming over
last arcs. A single of span $D$ costs $1+D^3/12$ and a pair costs
$1+D^3/48$, each less the original grid gap cubes on the arc divided by 12.
All spans are in physical time. For three occupied indices $i<j<k$ we tried

* **Liberal** accepts $|2j-i-k|\le1$.
* **Centre** requires $2j=i+k$.
* **Strict** tests the first occupied interior cell at or above the grid midpoint
  and its interior predecessor (or the last interior cell if all are below).
  It requires $|2z_j-z_i-z_k|\le h/4$ for the actual first-hit times.

There is a consistency argument for the liberal rule on a fixed compact
zero set without four-term progressions, with no span cap. Any fixed
admissible finite solution rounds to distinct cells eventually, and each
true triple passes the liberal test by taking floors. This gives the upper
limit. Conversely, grid gaps converge in cubic sum by Hausdorff convergence.
The number of arcs of any minimizing sequence is bounded since the subtracted
gap term is bounded and one single always works. Take a subsequence with
fixed arc types and converging knots. Each limiting pair has an exact
midpoint or collapses entirely. Delete collapsed arcs and merge equal
neighbours if necessary. The resulting feasible cost is at most the lower
limit. The same argument works for singles alone. This gives no mesh rate,
and the three rules need not bracket the answer at finite depth.

## Error checks and reproduction

[Code and data](../sim/pseudo_regular/) · [Full bootstrap table](../sim/pseudo_regular/ratio_summary.txt)

Run `bash ratio.sh` in the simulation directory or `python3 ratio_summary.py`
to analyze the saved draws. The columns are seed, depth (or section count,
negative for a span override), local-time diagnostic, bin cost, liberal,
centre and strict costs. Each estimate divides total run cost by total bin
cost. Independent batches contribute the following additive terms.

* 450 paths at nominal length 120 give the depth 14 baseline. Add the
  depth 20 minus depth 14 change on 64 paths of length 80. Mesh is $2^{-d}$.
* At depth 12 split 60 paths of length 960 into equal sections by occupied
  cell count. Forcing endpoints every 30, 60, 120, 240 and 480 raises the centre
  ratio by 0.00524, 0.00259, 0.00118, 0.00052 and 0.00014. Assuming a leading
  inverse-length effect, add 8/7 times the 960 minus 120 contrast.
* On the first 20 long paths add the change from maximum pair span 12 to 48.
  This moved all ratios by less than 0.00003. Span 24 gave the same changes
  to six decimals. Singles have no span cap.

| Adjusted ratio | Liberal | Centre | Strict |
|---|---:|---:|---:|
| Depth 20 | .92776 | .92798 | .92937 |
| Extrapolate with $h^{1/4}$ | .92998 | .92908 | .92913 |
| With $h^{1/2}$ | .92850 | .92835 | .92929 |
| With $h$ | .92791 | .92805 | .92936 |

The summary averages the three depth 20 values, a descriptive choice.
Each extrapolation adds the depth 20 minus 16 change divided by $2^{4p}-1$
for exponent $p$. Resampling whole paths 4,000 times preserves pairing
across costs, meshes and sections. The outermost bootstrap 2.5% and 97.5%
quantiles over the table are 0.92614 and 0.93212. This sensitivity range
is **not a continuum confidence interval**. In particular the transfer of
the length and span corrections across meshes, residual span tail and
possible slower mesh convergence remain systematic uncertainties.

The reference solver checks all predecessor choices on 5,000 small inputs.
In 100,000 sampler checks the hit frequencies for cells 1, 4 and 16 were
0.49999, 0.29692 and 0.15440 against the arcsine predictions
0.50000, 0.29517 and 0.15596.
