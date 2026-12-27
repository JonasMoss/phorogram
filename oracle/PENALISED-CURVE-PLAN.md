# Fixed-offset risk and the next penalty scale

For the current Lean coverage and upstream probability sources see the [scan, refresh and pressure audit](PENALISED-SCAN-LEAN.md).
The [curve](notes/critical-curve.md) is a paper proof draft. Two separate
agent reviews checked the [scan, bridge and transform](reviews/curve-local-ref.md)
and the [global selection argument](reviews/curve-selection-ref.md).
Neither reported a blocking error within its scope. Both rely on inputs
from the earlier reductions. They do not constitute external peer review.

## Status of the optimal penalty

The [scan proofs](PENALISED-SCAN-LEAN.md), [tile comparison](PENALISED-EVENT-LEAN.md)
and [endpoint limits](PENALISED-ENDPOINT-LEAN.md) now support the
[expected short-loss theorem](notes/critical-geometry.md#expected-short-bin-loss). The [first-order criterion](notes/price-localisation.md#first-order-risk)
covers all deterministic nonnegative prices. With $P=L+\tfrac{11}3\log L$,
the proposed correction is $s_*=2\log(A/(2c))$.

| Target | Lean status |
|---|---|
| Competitive price ratios | [Only ratio one can compete](lean/Penalised/FastAttainedGlobal.lean) |
| Risk at the reference price | [The long and total expected risks converge to the first-order optimum](lean/Penalised/FastAttainedRisk.lean) |
| Optimality of $P+s_*$ to precision $o(1/L)$ and necessity of $s\to s_*$ | [Conditional on a lower bound on long-bin risk changes](lean/Penalised/FastAttainedLower.lean) |
| Sufficiency of $s\to s_*$ | Also needs the upper bound along sequences with $s\to s_*$ |
| Long-bin risk bounds | [Conditional on the empirical pressure comparisons for both tilt signs](notes/response-profile.md#pressure-comparison) |

## Rare-event transfer

At $\lambda=L+(11/3)\log L+s$ only order $1/L$ of the cuts are
marked. The [local scan](notes/critical-rare.md),
[exterior comparison](notes/rare-exterior.md) and
[geometry and aggregation](notes/critical-geometry.md) give a paper
proof draft of the expected short contribution. The exterior supremum
allows the fit outside a tile to change when its cut moves.

The Lean target `lake build Penalised` includes these results.

* `exists_intervalKMT` gives one measurable envelope with exponential
  tail and raw count error at most twice that envelope on all half-open
  intervals simultaneously.
* [Finite selection](lean/Penalised/FastRareTransfer.lean) gives
  expectation bounds even when the selector sees the marks.
* [Tile comparisons](lean/Penalised/FastRareTile.lean) use explicit
  scan bounds and shifted event masses. The global violation bound
  assumes gains add for nonadjacent replacements. Phase averaging
  uses a common retention probability for every realised cut.
* [Rate and offset](lean/Penalised/FastRareRate.lean) gives the limit
  from relative bounds after phase averaging and the unique minimiser
  of the scalar profile, including the $11/3$ price coefficient.

The [global loss proof](lean/Penalised/FastMarkedRisk.lean) now includes
exceptional samples and flats. The [chain audit](reviews/price-chain.md) lists the remaining
dependencies of the [argmin theorem](notes/critical-optimum.md).

## Long-bin increment

The [long-bin draft](notes/critical-long.md) uses translated regular
grids to bound the mean squared spacing error and separate the
sampling variance. The [Lean checks](lean/Penalised/FastLongResponse.lean)
include the deterministic comparison and a conditional equivalence
with the response of the corrected count. The new
[pressure comparison](notes/response-window.md) combines
[short-bin surcharges](notes/response-pressure.md),
[Brownian dilation](notes/response-dilation.md) and a
[curvature estimate](notes/response-curvature.md). Conditional on
the paper inputs it gives the proposed price outside a sparse set
and a one-sided lower bound everywhere. The
[Lean secant results](lean/Penalised/FastResponseSecant.lean)
verify the abstract comparison and tilt ordering. The
[all-sequence profile](notes/response-profile.md) reduces the
conjecture to a unit-increment bound and gives a finite-horizon
price comparison. Its [deterministic lemmas](lean/Penalised/FastResponseProfile.lean)
are checked in Lean. The [interlacing draft](notes/response-interlace.md)
reduces the remaining question to a finite Brownian count difference
and bounds the coarse noise contribution.

## Fine-scale count response

The [finite Gaussian score bound](notes/response-tubes.md#finite-gaussian-score-bound)
is **Lean**. It controls the derivative of the expected winning count
per unit length with respect to log noise amplitude. The
[grid family](lean/Penalised/FastFlankExample.lean) includes the
horizon and mesh from the paper argument. The proof combines
[phase prediction](notes/response-tubes.md#prediction-for-coupled-gaussian-grids),
[control of the total count on a redraw](notes/response-tubes.md#total-count-comparison)
and [dyadic pruning in a common rotation](notes/response-tubes.md#dyadic-rotation).
[Convex hull conditioning](notes/response-hull.md) and the
[band calculation](notes/response-fine.md) are alternatives.

The [Brownian unit increment](notes/response-tubes.md#from-the-derivative-to-the-pressure)
is **Lean**. The [compact pool](notes/response-dilation.md#the-compact-wiener-pool)
realises the grid winners and has the continuous-cut pressure. The
[tilted Brownian blocks](notes/response-profile.md#tilted-brownian-blocks)
include the realised noise-square correction and the boundary cost.
The [regular-tile estimate](notes/response-profile.md#expected-pressure-on-regular-tiles)
is **Lean** for both signs with the uncapped loss, including the sum
over all slopes, integration of the frozen coefficients and removal
of exceptional samples. The [cut insertion theorem](notes/response-profile.md#inserting-prescribed-cuts)
is **Lean** for the original criterion with bounded additive marks.

The [local comparison for both signs](notes/response-profile.md#local-comparison-with-all-bin-widths)
is **Lean** with a remainder on the original fit for negative tilt.
The [missed loss on the slope union](notes/response-profile.md#removing-slope-bins-from-the-missed-charge)
is negligible at the required precision (**Lean**).
The [loss meeting flat pieces](notes/response-profile.md#long-loss-meeting-flats)
is **Lean** at price ratio one, including junctions.
The [fixed cap and terminal surcharge](notes/response-profile.md#fixed-cap-and-removal-of-short-bins)
and the [expected all-long comparison](notes/response-profile.md#count-tests-and-the-all-long-comparison)
are **Lean**. [SlopeSumLongMean.optimal](lean/Penalised/FastSlopeSumLongMean.lean)
is **Lean, conditional** on [two short-count tests](notes/response-profile.md#count-tests-and-the-all-long-comparison).
The [mixed-width geometry](notes/response-profile.md#geometry-with-both-short-and-long-bins)
and [coupled window comparison](notes/rare-exterior.md#tilted-fits-on-an-interior-window)
are **Lean**. [SlopeSumRunCore.optimal](lean/Penalised/FastSlopeSumRunCore.lean)
is **Lean, conditional** on [two interior count estimates](notes/response-profile.md#two-tests-on-interior-short-counts).
The short-count tests only concern a logarithmic range of prices and surcharges.
The positive tilt is needed throughout the first-order optimal region.
The negative tilt is needed along sequences tending to the proposed
offset. No human has read these proofs.

## Source search for Lean probability results

Checked declarations at the commits linked below. The project uses
Lean 4.37.1. Only the local excerpts and project files are already
part of the workspace. The other entries are source leads, not newly
built dependencies. No project pins changed.

### Reuse locally

* [KMT and DKW sources and pins](../vendor/kmt/README.md).
  [HaarRisk.exists_uniformKMT](lean/HaarRisk/PaperKmt.lean) already
  upgrades the rational-time coupling to the
  [all-times strict-left version](lean/HaarRisk/KmtCoupling.lean).
  The latter gives a measurable $D$ with
  $\Pr(D>C\log n+x)\le C e^{-cx}$. Retain this probability statement
  rather than just an integrated squared estimate.
* The [finite comparison audit](lean/Penalised/FastMarkAudit.lean)
  proves that if every coordinate combination is feasible and the
  separable score has uniform block error $e$, total deficit is at
  most the optimiser slack plus $2e$. No attainment is required.
  The mark sandwich bounds the two count errors by that budget
  divided by the test tolerance. The low-point witness on empty
  cuts is necessary near the boundary.

### Upstream candidates

1. **TauCeti.** The [interval bridge](https://github.com/TauCetiProject/TauCeti/blob/97a439ed295d98f5ea38737ce535ea895a6b6d7c/TauCeti/Probability/BrownianMotion/Bridge/Interval.lean)
   gives the law of the rescaled residual and its independence from
   the path outside the interval via
   `indepFun_standardBrownianBridgePathOn`. Iterate over deterministic
   disjoint cores before revealing minimum summaries. The
   [Gaussian field theorem](https://github.com/TauCetiProject/TauCeti/blob/97a439ed295d98f5ea38737ce535ea895a6b6d7c/TauCeti/Probability/RandomField/GaussianField/BorellTIS.lean)
   gives `borell_tis_of_continuous` on separable index spaces, with
   almost sure continuity and boundedness. Apply it to the difference
   field for opposite-sign excursions. This checkout uses Lean
   4.38.0-rc2. Neither file was present at the same path at our
   original TauCeti pin. The older [basic bridge module](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Probability/BrownianMotion/Bridge/Basic.lean)
   is available at that pin.
2. **Google DeepMind PaperLib at the original KMT pin (Lean 4.37.0).**
   [GaussianSupremum](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/Concentration/GaussianSupremum.lean)
   has `IsGaussianProcess.borell_tis_mean_sup_of_separable`.
   It asks for continuity and boundedness on every path and a uniform
   variance bound. Use a continuous path space or a verified modification.
   For the difference field the bound on the variance is two.
   [KilledBessel](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/BrownianMotion/KilledBessel.lean)
   provides the radial transition density including the entrance law,
   `IsPreBrownianVector.hasLaw_bessel3D` and `lintegral_bessel3D_grid`.
   The conditional minimum decomposition remains a separate task.
3. **Exact scan remains a gap.**
   [PaperLib PickandsPiterbarg](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/ExtremeValue/PickandsPiterbarg.lean)
   treats a stationary process indexed by one real variable. A movable
   interval has two free endpoints. This theorem does not supply
   [Kabluchko's compact rectangle result](https://arxiv.org/pdf/1007.0312#page=7).
   No exact Lean match was located in these searches. Keep this
   assumption visible in a conditional scan reduction.

Run the local checks from the repository root.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedCurveAuditCheck.lean
~~~
