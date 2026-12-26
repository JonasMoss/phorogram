# What Lean verifies on the way to 11/3

Run `lake build Penalised` followed by
`lake env lean oracle/lean/PenalisedScanAudit.lean` at the repository root.
The [audit](lean/PenalisedScanAudit.lean) lists the declarations. A clean
axiom report checks the proofs **under their stated hypotheses**. The
[optimal price](notes/critical-optimum.md) for actual samples still requires
the following applications.

## Gaussian scans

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
* For [the continuous scan](notes/critical-extremes.md), instantiate these
  variables with Brownian increments and maxima, proving their laws,
  measurability and independence. Apply to both signs and sum over
  windows and dyadic lengths. The local upper bound alone cannot yield
  the sharp asymptotic constant.
* [FastScanBlocks](lean/Penalised/FastScanBlocks.lean) proves the
  constant-offset limit $P(S_n)/e^{-x_n/2}\to J e^{-y/2}/(2\sqrt{2\pi})$
  when $L,x\to\infty$, $x=o(L)$ and separated packs exist for all large
  $M$. Pairwise independence gives a quadratic union error. The pack
  retains the factor $(M-1)/(M+1)$ before sending $M$ to infinity.
  Inspect `Pack.compact` and `Pack.gap` for the missing compact
  two-endpoint extreme-value limit and discarded-region bound.
  Construct the packs for Brownian motion, then extend to varying offsets.

## Resampling and empirical costs

* [FastBridgeRefresh](lean/Penalised/FastBridgeRefresh.lean) proves
  preservation of the joint law under a pilot-selected exchange of two
  finite product arrays. A retained weight may depend on the pilot and
  other coordinates but must ignore its own coordinate and vanish off
  the refresh mask. This gives exact cancellation, then a covariance
  bound involving the second moment of the change in count and that
  of the retained score. Construct these arrays on the [Brownian
  pilot space](notes/response-tubes.md) and prove the moment estimates.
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
