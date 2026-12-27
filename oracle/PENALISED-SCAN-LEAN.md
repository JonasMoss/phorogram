# What Lean verifies on the way to 11/3

Run `lake build Penalised` followed by
`lake env lean oracle/lean/PenalisedScanAudit.lean` at the repository root.
The [audit](lean/PenalisedScanAudit.lean) lists the declarations. A clean
axiom report checks the proofs **under their stated hypotheses**. The
[expected short loss and localisation results](notes/critical-geometry.md#expected-short-bin-loss)
use these probability estimates. The [optimal price](notes/critical-optimum.md)
for actual samples is **Lean** in [SlopeSumOptimal.sharp](lean/Penalised/FastSlopeSumOptimal.lean).

The [empirical geometry results](PENALISED-SHAPE-LEAN.md) give local
length bounds and short-bin isolation for the actual near maximiser.

## Gaussian scans

The [endpoint square proof](notes/scan-squares.md) gives the sharp one-sided
square limit and a negligible probability of simultaneous separated
exceedances on a fixed window. [FastScanCompact](lean/Penalised/FastScanCompact.lean)
assembles these into the sharp one-sided and two-sided rectangle limits
and the rare scan limit with a fixed deterministic offset.

* [FastScanCover](lean/Penalised/FastScanCover.lean) treats a one-sided
  scan on a length-three window with minimum length one. The endpoint
  mesh has at most $16u^4$ pairs for $u\ge2$. Each valid pair leaves a
  core of length at least $1/2$. The larger of two strips suffices, giving
  two tests per pair. For a standard Gaussian core $G$ independent of $V$,
  integration of the tangent exponential to the Gaussian log density gives
  $P(G>u-V/u)\le e^{-u^2/2} E e^V/(u\sqrt{2\pi})$.
  Thus the one-sided bound is $32 M u^3 e^{-u^2/2}/\sqrt{2\pi}$
  for strip exponential moments bounded by $M$. The reflected normal
  moment estimate is proved separately.
* [FastScanReflection](lean/Penalised/FastScanReflection.lean) proves
  the law of the normalised running maximum and independence of each
  adjacent strip from its core. Bounding the whole range handles both
  orientations. [FastScanWindow](lean/Penalised/FastScanWindow.lean)
  gives the two-sided window estimate for a pre-Brownian process with
  measurable evaluations and everywhere continuous paths.
* [FastScanWiener](lean/Penalised/FastScanWiener.lean), theorem
  `wiener_scan`, proves [the continuous upper bound](notes/critical-extremes.md)
  for the canonical Wiener law. For $a\ge0$, $H>0$, $q\ge1$, $u\ge2$,
  the probability of any absolute standardised increment above $u$ in
  $[a,a+H]$ of duration at least $q$ is bounded by
  $1024 e^{32}(H/q) u^3 e^{-u^2/2}/\sqrt{2\pi}$. The constant is loose.
  [FastScanPacking](lean/Penalised/FastScanPacking.lean) proves the dyadic
  reduction and constructs separated start blocks of length $M^2$
  with gaps $M$. The discarded events are covered by one long-duration
  scan, one terminal window and a length-$2M$ scan for each gap.
* `ScanCompact.growing_window` instantiates [FastScanBlocks](lean/Penalised/FastScanBlocks.lean)
  for those Wiener events. With $J>0$, $L,x\to\infty$, $x=o(L)$,
  $v=L+(5/3)\log L+x+y$ and fixed $y$, scan with threshold $\sqrt v$,
  minimum length one and horizon $J/(L\,\mathrm{width}(L))$.
  The limit of the exceedance probability divided by $e^{-x/2}$ is
  $J e^{-y/2}/(2\sqrt{2\pi})$.
  Specifically, for each fixed $M>1$, starts in $[0,M^2]$ and durations
  in $[1,M]$, divide the two-sided exceedance probability by
  $v^{3/2}e^{-v/2}$. Theorem `compact_scan` gives the limit
  $M^2(1-1/M)/(2\sqrt{2\pi})$. The proof requires no compact-limit or pack hypothesis.
* [FastScanCovariance](lean/Penalised/FastScanCovariance.lean) proves the
  local expansion for that compact problem. For overlapping intervals
  of lengths at least $m>0$, first length $d$ and total absolute endpoint
  displacement $D$, the error in approximating $1-\mathrm{cov}$ by
  $D/(2d)$ is at most $D^2/m^2$. For lengths at most $M$ the global
  lower bound is $\min(1,D/(4M))$. The proof uses the global bound.
* [FastScanSteps](lean/Penalised/FastScanSteps.lean),
  [FastScanCapped](lean/Penalised/FastScanCapped.lean) and
  [FastScanLocal](lean/Penalised/FastScanLocal.lean) prove
  [the varying-offset formula](notes/scan-squares.md#compact-start-intervals-and-moving-thresholds)
  with both duration cutoffs, including its expectation for independent
  random continuous offsets bounded below and converging almost surely
  uniformly on a fixed compact interval.
* [FastScanPin](lean/Penalised/FastScanPin.lean) proves the
  [central mark probability](notes/scan-squares.md#compact-radial-bridges-at-the-proposed-price)
  with the correct constant for the explicit radial bridge model.
  [FastScanBessel](lean/Penalised/FastScanBessel.lean) and
  [FastScanRadial](lean/Penalised/FastScanRadial.lean) integrate the
  limiting Wiener paths.
* [FastScanCore](lean/Penalised/FastScanCore.lean) proves the
  [full trimmed probability](notes/scan-squares.md#the-full-trimmed-core)
  for the explicit bridge experiment, including an upper bound across
  all positions and a vanishing edge estimate. The proof uses the
  independent residual in [FastScanSplit](lean/Penalised/FastScanSplit.lean)
  and the summable estimate in [FastScanSum](lean/Penalised/FastScanSum.lean).
  For the transfer through empirical selection see the [shifted scan estimates](notes/rare-exterior.md#tilted-fits-on-an-interior-window).

* [FastScanPassage](lean/Penalised/FastScanPassage.lean) and
  [FastScanMesh](lean/Penalised/FastScanMesh.lean) verify the
  [first-passage convolution and the mesh density identity](notes/scan-squares.md#minimum-decomposition-on-a-fixed-mesh)
  for the proposed minimum disintegration.
* [ScanFDD.finite_law](lean/Penalised/FastScanFDD.lean) identifies the
  [finite-dimensional densities](notes/scan-squares.md#finite-dimensional-law-of-the-pinned-radius)
  of the pinned three-dimensional radius, including the entrance factor.
* [FastScanMix](lean/Penalised/FastScanMix.lean) integrates the two sides
  over minimum level and time, recovering the finite-dimensional densities
  of [ordinary Brownian motion](lean/Penalised/FastScanGaussian.lean).
  See [integration over the minimum](notes/scan-squares.md#integration-over-the-minimum).

* [ScanConditional.conditional](lean/Penalised/FastScanConditional.lean)
  proves the [conditional law at the minimum](notes/scan-squares.md#conditional-law-at-the-minimum)
  on the closed Wiener segment, with the endpoint among the marks.
  [FastScanCell](lean/Penalised/FastScanCell.lean) transfers the trimmed
  hit probability to a Wiener cell with an independent scan process.

* [ScanCellLimit.price](lean/Penalised/FastScanCellLimit.lean)
  proves the [averaged one-cell limit](notes/scan-squares.md#the-averaged-cell-at-the-proposed-price)
  at the proposed price, after integrating the marks over the full
  Wiener law. The second motion in this experiment is independent.

* [FastScanSelected](lean/Penalised/FastScanSelected.lean) applies the
  [bounds after revealing the exterior](notes/scan-squares.md#using-the-scan-after-revealing-the-exterior)
  with a two-margin Gaussian translation. The empirical event inclusions
  and estimates of the failures remain separate inputs.

* [FastScanSqueeze](lean/Penalised/FastScanSqueeze.lean) derives the
  [selection bounds](notes/scan-squares.md#from-comparisons-to-selected-marks)
  for the two-anchor exterior problem. This includes disjointness,
  measurability in the completion for Borel parameters, and replacement
  tests allowing a near maximiser. [OuterJoint.uniform](PENALISED-OUTER-LEAN.md)
  constructs the observed table and proves the exterior competition
  bound. [EventTile.uniform](PENALISED-EVENT-LEAN.md)
  proves the empirical probability bounds with explicit control of
  local tolerance failures across disjoint tiles.

* [FastScanHungarian](lean/Penalised/FastScanHungarian.lean) constructs
  the [conditional KMT experiment](notes/rare-exterior.md#lean-implementation-of-the-local-coupling)
  with a prescribed variance clock and a finite mesh exchange. The
  transfer estimates and density-power expansion include twice KL.

* [ScanActual.uniform](lean/Penalised/FastScanActual.lean) proves
  [uniform approximation of both empirical score differences](notes/rare-exterior.md#uniform-score-approximation)
  by a deterministic error tending to zero on the good outcomes. This
  works on the physical iid sample, with one exception on the sample
  space and an additional coupling exception per good label slice.
  [FastScanMidpoint](lean/Penalised/FastScanMidpoint.lean) controls
  anchor imbalance given a comparison with the midpoint.

## Resampling and empirical costs

* [FastBridgeRefresh](lean/Penalised/FastBridgeRefresh.lean) proves
  preservation of the joint law under a pilot-selected exchange of two
  finite product arrays. A retained weight may depend on the pilot and
  other coordinates but must ignore its own coordinate and vanish off
  the refresh mask. This gives exact cancellation, then a covariance
  bound involving the second moment of the change in count and that
  of the retained score.
* [FastBridgeInnovations](lean/Penalised/FastBridgeInnovations.lean)
  proves the joint product law of finitely many normalised midpoint
  innovations and a countable skeleton of Brownian values, under the
  geometric avoidance conditions in `skeleton_product`. The midpoint
  reconstruction and scale-score splitting identities hold pathwise.
  The [finite Gaussian score proof](notes/response-tubes.md#finite-gaussian-score-bound)
  uses an explicit [dyadic rotation](notes/response-tubes.md#dyadic-rotation)
  of the mesh increments to obtain the count and score estimates.
* [FastEmpiricalPressure](lean/Penalised/FastEmpiricalPressure.lean)
  centres the density-power criterion exactly, freezes the linear term
  and bounds the quadratic error for a coupled mass increment. The
  partition inequality is pathwise, so selection after seeing the data
  is allowed. It requires the cellwise estimates simultaneously on the
  selected cells. Obtain these from the coupling and regularity bounds,
  then control their sums and exceptional events on the pressure scale.

## Upstream probability sources checked

The local toolchain is Lean 4.37.1. These links are search results,
not new build dependencies.

* TauCeti (4.38.0-rc2) proves the interval bridge law and independence
  from the cut-out path in
  [Bridge/Interval](https://github.com/TauCetiProject/TauCeti/blob/7e5df5431275b4b4a2ed2abb835344a65ddb57ac/TauCeti/Probability/BrownianMotion/Bridge/Interval.lean).
  See also [product conditional expectation](https://github.com/TauCetiProject/TauCeti/blob/7e5df5431275b4b4a2ed2abb835344a65ddb57ac/TauCeti/Probability/ProductMeasure/CondExp.lean)
  and [Gaussian Mills ratios](https://github.com/TauCetiProject/TauCeti/blob/7e5df5431275b4b4a2ed2abb835344a65ddb57ac/TauCeti/Probability/Distributions/Gaussian/MillsRatio.lean).
* PaperLib (4.37.0) contains [Pickands double sums](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Probability/ExtremeValue/PickandsDoubleSum.lean)
  for Ornstein–Uhlenbeck processes and [Gaussian supremum bounds](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Probability/Concentration/GaussianIncrementSupremum.lean).
  The [vendored reflection law](../vendor/kmt/PaperLib/Probability/BrownianMotion/ReflectionHitting/ReflectionLaw.lean)
  already gives equality of maximum and absolute endpoint tails.
* Mathlib provides the normal density, moment generating function and
  independent product integration used here. Searches across these
  libraries did not locate a Lean proof of the exact two-endpoint
  result in [Kabluchko, Proposition 1](https://arxiv.org/pdf/1007.0312#page=7).
