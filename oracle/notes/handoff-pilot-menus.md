# Handoff for the histogram pilot comparison

Start from current `main`. The working question is whether one pooled
leave-one-out choice can avoid sensitivity to the alignment of features
and still give a sharp histogram at low computational cost.

## What is settled

* [The compact theorem](../lean/LinearTime/Theorem.lean) gives pointwise
  sharp risk for each fixed density in $H^1[0,1]$ and a linear bound on
  tabulated arithmetic work for the specified dyadic spline algorithm.
  [Construction](linear-time-sharp.md) and [implementation](../sim/linear_time/README.md)
  include the conventions for the grid and the numerical checks.
* [The paired benchmarks](linear-time-benchmarks.md) cover 2,880 bounded
  samples, 53,000 whole-line samples and a separate 500 versus 512 study.
  The [whole-line extension](linear-time-line.md) is a paper proof.
  [Core.lean](../lean/LinearStudy/Core.lean) verifies deterministic ingredients.
  [Waves.lean](../lean/LinearStudy/Waves.lean) verifies the quarter-cell
  cancellation and the half-wave integral.
* [Half.lean](../lean/LinearStudy/Half.lean) verifies the finite-grid
  half-amplitude identity and the comparisons below. The extension to the
  continuous Gaussian population pilot uses the argument below.

## Why half the amplitude matters

Let $x$ be the vector of density heights on equal cells and let $h$ be a
histogram made by averaging those heights within each bin. The entries can
come from true bin probabilities or empirical counts. Take
$q=1+t(x-1)$. Bin averaging implies
$\langle h-1,x-1\rangle=\|h-1\|^2$. Consequently

$$
\|h-q\|^2=t^2\|x-1\|^2+(1-2t)\|h-1\|^2.
$$

For normalized data the one-bin height is 1. Below $1/2$ it minimizes
loss, above $1/2$ the finest grid does, and at $1/2$ every grouping ties.
The conclusion is about the fitted heights. Distinct partitions can give
identical heights. The empirical statement applies exactly when the pilot
is a shrinkage of the very same empirical grid histogram.

In the population problem use $x$ equal to the cell averages of $f$.
Taking the cell averages of a continuous pilot changes squared error
against any grid histogram by a common constant. For
$f=1+0.7\cos(8\pi x)$, reflected Gaussian smoothing multiplies the cosine
by $t=\exp(-32\pi^2 b^2)$, so the switch occurs at
$b=\sqrt{2\log2}/(8\pi)$. A Gaussian estimate from the sample has noise
in many frequencies. The exact identity does not assert a deterministic
switch at this bandwidth for such an estimate.

## Reproduce the pilot experiments

From the repository root with the project toolchain and mathlib cache,

```sh
lake env lean oracle/lean/LinearStudy/Half.lean
cd oracle
node sim/linear_time/pilots.mjs
```

The simulation uses Node and base R. [draw-pilots.R](../sim/linear_time/draw-pilots.R)
reuses the six unit laws in the repository. [pilots.mjs](../sim/linear_time/pilots.mjs)
runs all 32-cell predecessor comparisons, replays all 24 corresponding
spline means in [holdout.csv](../sim/linear_time/holdout.csv) to tolerance
$10^{-10}$, checks non-spline scores by direct ordered pairs, and compares
20 small optimizations with all 128 partitions of eight cells. Re-running
overwrites the four study CSVs in that directory.

Each pilot uses least-squares leave-one-out CV. The first menu has
$j=1,2,4$ and the second adds $j=8$. In order, the models use $j$ equal
linear spline intervals, the first $j$ nonconstant cosine terms
$\cos(k\pi x)$ plus the constant, $j$ equal histogram cells, reflected
Gaussian bandwidth $1/(4j)$ and a Bernstein density mixture with $m=4j^2$
cells. An observation in zero-based cell $k$ contributes the density of
a Beta$(k+1,m-k)$ law. These choices compare menu changes within families.
They do not match degrees of freedom across families.

* [Menus](../sim/linear_time/pilot-menus.csv) uses 200 paired draws per law
  with seeds $7824100+i$ for law $i=1,\dots,6$. The first 500 observations
  of each draw are fitted on the original 12-cell grid, then 32 cells, then
  32 cells with the new menu. Only the last column of four losses adds
  the remaining 12 observations. The paired ratio SEs use the standard
  deviation of $L_1-rL_0$ divided by $\sqrt{200}\,\bar L_0$ with
  $r=\bar L_1/\bar L_0$.
* [Fixed menus](../sim/linear_time/pilot-fixed.csv) holds the grid at 32
  for both sample sizes. The cosine orders run from 0 to 32 and the
  Gaussian bandwidths are $2^{-k/4}/4$ for $k=0,\ldots,16$.
* [Phase](../sim/linear_time/pilot-phase.csv) uses 200 fresh Waves draws
  from seed 4126893. Shift the same 500 observations modulo one, and shift
  the true CDF accordingly. `Joint` chooses the least CV score across all
  five expanded families. `FixedJoint` uses just the two fixed menus above.
  The grid oracle knows the shifted density and uses the same 32 cells.
* [Sweep](../sim/linear_time/pilot-sweep.csv) compares a fitted Gaussian
  pilot with its noiseless population counterpart at the same bandwidth.
  Both fits use empirical histogram heights. The 500-point samples reuse
  the original Waves draws. The 8,000-point samples use seed 81732.

### Main empirical finding

Mean integrated squared error on the fresh shifted samples, rounded to
four decimals. All fits use 32 histogram cells. The first six rows use
the expanded menu. The final two rows give comparison points.

| Pilot | Original | Shift by 1/32 | Shift by 1/16 |
|---|---:|---:|---:|
| Linear spline | 0.0495 | 0.1370 | 0.2284 |
| Cosine series | 0.0484 | 0.0849 | 0.1250 |
| Regular histogram | 0.2476 | 0.1605 | 0.0600 |
| Reflected Gaussian | 0.0558 | 0.0566 | 0.0560 |
| Bernstein | 0.0564 | 0.0560 | 0.0554 |
| Joint CV | 0.0492 | 0.0571 | 0.0573 |
| Fixed cosine and Gaussian menus pooled | 0.0515 | 0.0552 | 0.0559 |
| Grid oracle | 0.0457 | 0.0444 | 0.0433 |

The favorable and unfavorable alignments for the histogram and the
spline reverse. The joint choice stayed close to the best individual
risk on this diagnostic. This is an exploratory comparison on one family
of waves. It does not establish general dominance.

## Next steps

1. Start with [the finite-menu CV inequality](../lean/GeneralPilot/CV.lean)
   and [the spline risk theorem](../lean/GeneralPilot/Spline.lean).
   Keep the dyadic spline candidates in the union. With common
   [GoodKernel bounds](../lean/GeneralPilot/Basic.lean), `cv_risk` gives
   at most four times the risk of any fixed candidate plus $C|M_n|/n$.
   Thus $|M_n|=o(n^{1/3})$ suffices for this remainder. Use the
   deterministic choice in the proof of `cvSpline_risk` as comparator.
   Verify both operator bounds and the kernel-column bound, especially
   for asymmetric kernels. Start on the compact interval.
2. Transfer the selected pilot risk through
   [grid_pilot_sharp](../lean/SharpRisk/FewBins.lean), proving measurability
   of the selection and the fitted loss. Separate risk from work. The
   study evaluates scores directly and does not prove linear running
   time for the pooled method.
3. Test on fresh densities and shifted features, separating the effect of
   grid size, pilot menu and sample size. Compare to a broad fixed menu
   as well as the Gaussian CV projection. Preserve the existing test
   seeds for regression checks.
