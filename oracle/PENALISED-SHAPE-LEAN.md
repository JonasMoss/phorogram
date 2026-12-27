# Local geometry of the fast-width fit in Lean

The results below concern the empirical maximisation in the
[global model](notes/critical-global.md). They supply parts of the
[rare-event argument](notes/critical-geometry.md) needed for the
[optimal price](notes/critical-optimum.md). The names are in
`OracleCount.Penalised.Extreme.Fast`. Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedShapeAudit.lean` from the root.

Write $L=2\log(n^{-1/3}/w)$ and $nh^3=L$. The
[regime](lean/Penalised/FastScanSampleRate.lean) requires $L\to\infty$
and $nw/(\log n)^3\to\infty$. The results hold along subsequences.
Use $b,U$ here for the positive lower and upper bounds on population
average heights. In particular, $b$ here is unrelated to the derivative
of the risk profile in the optimal price formula. Write
$Z_I=(N_I-nP(I))/\sqrt{nP(I)}$.

## Which bins can be selected?

[ShapeIsolate.uniform](lean/Penalised/FastShapeIsolate.lean) fixes a
fitting power $\alpha\ge0$ and a lower slope bound $s>0$. There exists
$B\ge1$ such that, for fixed $J,R\ge0$, there are $\delta,C>0$ with
the following property for all sufficiently large samples. Take any
deterministic window $[p,q]\subset[0,1]$ of length at most $Jh$ on
which $f$ is $R$-Lipschitz and differentiable in the interior with
$|f'|\ge s$. Outside a measurable event of probability at most
$C/L^6$, every one-unit near maximiser at every price
$0.98L\le\lambda\le 2L$ satisfies the following dichotomy.

For a bin meeting $[p+32Bh,q-32Bh]$,

* either $\delta h\le |I|<8Bh$,
* or $|I|\le h/L^6$, it has two immediate neighbours of width at
  least $\delta h$ contained in the window, and
  $$Z_I^2\ge\lambda-7-(b/2)^{-\alpha}.$$

The two width ranges are disjoint. The probability estimate is per
window. Within that window it holds simultaneously over the prices,
fits and bins. No independence between the fit and the event is required.

[ShapeWindow.uniform](lean/Penalised/FastShapeWindow.lean) supplies
one event for four estimates. They come from the polynomial
[height bound](lean/Penalised/FastShapeHeight.lean), a
[localised catalogue](lean/Penalised/FastPairGrid.lean) giving a shared
$L+C\log L$ cap for the two squared scores of a touching pair, a
[long interval bound](lean/Penalised/FastShapeLongNoise.lean) of
$C\log L$ above width $h/L^6$, and the
[split comparison](lean/Penalised/FastShapeUpper.lean). The split
uses two separated empirical averages inside a single long bin and
keeps admissible remainders. It works even if the bin crosses a
piece boundary.

The [residual estimate](lean/Penalised/FastShapeResidual.lean)
controls the power criterion after subtracting the affine part and
adding back the price in local units. For small bins its upper bound
is $Z_I^2+L/10$. For shorts it is $Z_I^2+6$.
[Merging four bins](lean/Penalised/FastShapeMerge.lean) rules out
four consecutive small bins. A run of up to three is compared with
its merger into a nonsmall neighbour. The reference is the neighbour's
empirical height, so its old residual is exactly zero. The
[adjacency argument](lean/Penalised/FastShapeRuns.lean) then gives
both neighbours of each surviving short.

## How much can exceptional tiles cost?

[ShapeSparse.uniform](lean/Penalised/FastShapeSparse.lean) verifies
the count and squared-noise bounds in section 2 of the geometry draft.
Fix $A,M\ge0$. Consider disjoint tiles of length at most $hL^3$.
Each is flat or has length at most $Ah$ and oscillation of $f$ at
most $Mh$. For any natural $k,j$ there are a measurable exception
of probability at most $C/n^k$ and a nonnegative integrable $R_n$
with $\mathbb E R_n\le C/(hL^{j+1})$. Almost surely off the exception,
simultaneously for the above prices and fits and any collection of
$m$ such tiles, both quantities below are at most
$12(4+44M^2 A/b)(m+R_n/L)$.

* Count all bins contained in individual tiles and add $L^{-1}$
  times their total squared noise.
* Count all bins meeting the tiles and add $L^{-1}$ times the total
  squared noise of the shorts among those bins.

The [global excess](lean/Penalised/FastShapePairRate.lean) is shared
across all choices. [ShapePacking](lean/Penalised/FastShapePacking.lean)
pairs consecutive bins within each tile, allowing one unmatched bin.
[ShapePatch](lean/Penalised/FastShapePatch.lean) telescopes the affine
terms exactly. [ShapeTile](lean/Penalised/FastShapeTile.lean) compares
with a single merged bin without assuming a local noise cap.
[ShapeAbsorb.expected_exceptions](lean/Penalised/FastShapeAbsorb.lean)
allows random collections charged to marginal failure probabilities
and an integrable remainder, for measurable quantities satisfying the
pointwise domination. The loss on the global exception needs a separate
estimate.

## Long spacings on a slope

[ShapeSpacing.uniform](lean/Penalised/FastShapeSpacing.lean) allows
any deterministic envelope $|\lambda-L|\le |Z_n|$ with $Z_n/L\to0$.
For any tolerance $\eta>0$ and fixed upper bound on the target spacing,
there is a finite buffer $P$ chosen before the window length multiplier
$J$. Under the slope conditions above and a fixed Hölder bound on the
derivative, take a reference point $y$ in the window. Set
$\rho=(6f(y)/f'(y)^2)^{1/3}$ within that upper bound. On the same
event as the geometry estimates every long bin $I$ meeting
$[p+Ph,q-Ph]$ satisfies
$$
 \left||I|/h-\rho\right|<\eta.
$$
Here long means $|I|>h/L^6$. The probability of the exception is
at most $C/L^6$ per window. The event works simultaneously over all
eligible reference points, prices and one-unit fits.

[ShapeChain](lean/Penalised/FastShapeChain.lean) constructs a block
of exactly $m$ longs starting at the given bin, including all
intervening shorts. [ShapeTrend.uniform](lean/Penalised/FastShapeTrend.lean)
bounds the error of the cubic approximation by $O(\sqrt{L\log L})$
per long bin. [ShapeUnequal](lean/Penalised/FastShapeUnequal.lean)
bounds the current score using actual long lengths. The short
lengths omitted from their sum total at most $m/L^6$ in local units.
[ShapeEqual](lean/Penalised/FastShapeEqual.lean) constructs feasible
competitors covering the full original span.
[ShapeBlock](lean/Penalised/FastShapeBlock.lean) compares with $m$,
$m+1$ and $m-1$ equal bins. The [error](lean/Penalised/FastShapeCompare.lean)
tends to zero after division by $L$ for fixed $m$.
[ShapeCubic](lean/Penalised/FastShapeCubic.lean) bounds the block
mean and the deviation of each long from that mean.

## From a selected cut to a scan

[ShapeInterface.Cut](lean/Penalised/FastShapeInterface.lean) records
two consecutive long bins and the optional short between them. Write
them as $[A,t)$ and $[u,B)$, with $t=u$ for an empty cut.
The collapsed location is $t$. On a tile shorter than the long-bin
lower bound from the spacing estimate, there is at most one such
location. [ShapeAnchor](lean/Penalised/FastShapeAnchor.lean) bounds
both anchor distances and the coefficient in the proxy variation.
It also handles a short straddling either end of the tile.

For $\lambda\in[L,2L]$, `ShapeSpacing.above` bounds the long-bin errors
and the positive excess of a short over its price by a fixed multiple
of $\sqrt{L\log L}$ under the window estimates. The bound holds even
for prices far above the transition. By replacing the patch with two
bins split at the midpoint, [ShapeBalance.of_estimates](lean/Penalised/FastShapeBalance.lean)
gives
$$
 |2t-A-B|/h \le K(\log L/L)^{1/4}.
$$
Here $K$ uses bounds on local slope, long spacings, span and score
errors. [ShapeCore.core_compared](lean/Penalised/FastShapeCore.lean)
uses this inequality for the observed proxy, given the motion and
empirical noise bounds.

[ShapeSwap.Optimal](lean/Penalised/FastShapeSwap.lean) allows a local
tolerance smaller than the global one. `ShapeCore.count_failures`
bounds the number of distinct interfaces violating a local tolerance
$\delta>0$ by $2/\delta$ for a one-unit fit. The proof separates
odd and even interfaces so that gains add without double counting
a shared long bin. The tolerance is in original score units.

`ShapeCore.tests` applies the scan tests to a selected interface.
Assume the anchor bounds, the actual score approximation and the
proxy variation bound with error $\epsilon$. The price shift $\xi$
must exceed $\delta/f_0^\alpha+3\epsilon$. A selected short at a
trimmed location forces a hit at offset $x-\xi$. A selected empty
cut in the core excludes a hit at $x+\xi$. The respective scan
coefficients are $a(2\rho-3\eta)$ and $a(2\rho+3\eta)$, where
$\eta$ is the spacing tolerance and $a=|f'(y)|/\sqrt{f(y)}$.

## What remains

[OuterJoint.uniform](PENALISED-OUTER-LEAN.md) now compares the selected
interface with every feasible exterior. The [tile bounds](PENALISED-EVENT-LEAN.md)
apply the pooled scans to actual marks and cuts. The [loss and
localisation theorems](notes/critical-geometry.md#expected-short-bin-loss) transfer these results
to expected short-bin divergence, including tails and flats, and
prove a strict risk gap for bounded-above offsets near ratio one.
