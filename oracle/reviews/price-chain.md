# Audit of the proposed 11/3 optimal price

**Verdict.** I found no counterexample within the stated model.
The paper argument has a route to the all-sequence conclusion after
the revisions below. This is an internal review, with separate
passes over [rare marks](price-marks.md), [pressure and risk](price-window.md)
and [Brownian slopes](price-brownian.md). It is not an end-to-end
Lean proof or external peer review.

## What changed

1. **The old argmin hypotheses were too strong for the supplied
   proof.** At negative diverging offsets the pressure comparison
   gives a remainder small relative to the rare term. That term
   can grow exponentially in the magnitude of the offset after
   multiplication by $L$. The earlier linear remainder would not
   follow. The [revised theorem](../notes/critical-optimum.md#risk-differences-and-the-argmin)
   uses $1+|s-s_*|+A e^{-s/2}$ throughout. The limiting risk
   gap dominates this denominator away from every neighbourhood
   of the minimiser. The conclusion and the constant are unchanged.
2. **The universal first-order floor does not imply localisation.**
   It is non-strict. At diverging price ratios, use the vanishing
   count theorem and a sloping piece. At ratio one, the new
   [weight comparison](../notes/price-localisation.md) uses the
   expected penalty at a slowly diverging offset as a probe.
   This removes the global fixed-offset distribution and the
   divergent-offset bracket from the required proof chain.
3. **The logarithmic surcharge can make the failure term larger
   than the mark probability.** Keep failure additive up to the
   terminal price, and fix the scan cap before choosing that price.
   The terminal merge error is $O(L^{-2})$ after normalisation.
4. **Tilt limits are sequential.** Take the sample limit for a
   fixed nonzero tilt before sending the tilt to zero. A uniform
   $o(1/L)$ error cannot be divided freely by a shrinking step.
5. **The Gaussian perturbation needs a slope bound at every
   displacement.** The taper must be continuous at the inner
   ends of the two boundary cells. A unit-step gain by itself would
   not control the Gaussian measure of an arbitrarily short tie
   interval. The deterministic classes give the full lower slope.

## Which proofs are needed

| Step | Required input | What it supplies |
|---|---|---|
| First-order ratio | Half-price escape, subcritical limit, fixed-ratio bias, overprice count | Only ratio one can approach the floor |
| Local scan | Compact Gaussian extremes, absolute-value correction, disintegration at the minimum | Mark intensity before selection |
| Selection | Conditional KMT and motion exchange, two exterior shifts, geometric estimates | Selected short weight and expected short loss |
| Localisation | Total penalty monotonicity and quantitative benchmark long count | Diverging offset above the transition |
| Pressure | Terminal merging, surcharge integration, empirical tangent expansion, homogeneous pressure comparison | Bounds by two long-only secants |
| Slope regularity | Translated-grid estimate, grid interlacing, pilot prediction, predictable pruning, dilation | Unit price increments of the supporting slope |
| Argmin | Telescoping the slope bound and the revised risk expansion | Optimal price and infimum difference |

The grid argument requires the path comparison, not the extension of
the count discrepancy to arbitrary active tuples. The independent
hull computation and the finite-band reduction are optional. There
is no need to differentiate an empirical optimum at a selected price.

## Constant and domain checks

I checked [Kabluchko, Proposition 1, equation (23)](https://arxiv.org/pdf/1007.0312#page=7)
against the compact scan used in the draft. In dimension one the
integral is $P(1-1/M)$ on the start-length rectangle with starts
of extent $P$ and lengths $[1,M]$. The prefactor is
$1/(4\sqrt{2\pi})$ for positive exceedances. Nonnegative covariance
of increments bounds the variance of differences by two. The two
signs therefore give the factor $1/(2\sqrt{2\pi})$ after the
compact-block overlap estimate. The [minimum calculation](../notes/critical-curve.md#2-two-sides-of-a-brownian-minimum)
uses a killed kernel, two reversed first-passage bridges and their
radial representation. The later [scan formalisation](../notes/scan-squares.md)
verifies these probability inputs in Lean.

The rare mark coefficient uses both sides of the minimum.
With $a^2 r^3=6$, the factor $16/(2ar)^2$ times the two-sign
coefficient gives $r/(3\sqrt{2\pi})$. Cancelling the cut density
$1/r$ leaves $A$. The long profile gives $b=T/3$, hence the
stationary equation $A e^{-s/2}=2b$. The additive $2\log L$ is
measured from $L+(5/3)\log L$. The coefficient $11/3$ uses the
doubled empirical criterion.

This audit covers strictly positive densities with at least one
sloping piece under the [stated assumptions](../notes/critical-global.md#statement).
The argument uses bounded reciprocal density, a nonzero long
coefficient, and the short-height Taylor bound at
$nw/(\log n)^3\to\infty$. It does not justify extrapolating to zeros,
a wholly flat density, raw forward KL in expectation or a selector
that optimises price using the same data. The Lean first-order
results use a packaged model. Deriving all its hypotheses from the
paper assumptions is still a separate formalisation task.

## Reproducible formal checks

Run these from the repository root.

```sh
lake build Penalised
lake env lean oracle/lean/PenalisedPriceAudit.lean
```

The audit file checks the 19 results from this pass and 20 results
from the subsequent [loss perturbation](../notes/price-loss-tilt.md).
For the local scan, [the scan audit](../notes/critical-geometry.md#the-scan)
now covers the two-sign constant, conditional law at the minimum,
averaged cell probability and the exterior scan inequalities.

* [Localisation](../lean/Penalised/FastPriceLocalisation.lean) uses
  the actual empirical criterion and a diagonal comparison with a
  lower bound on the benchmark weight.
* [Phase prediction](../lean/Penalised/FastPhasePrediction.lean)
  bounds the chance of competing labels from a Gaussian gain and
  given concentration tolerances.
* [Pruning](../lean/Penalised/FastPrunedScore.lean) checks the
  predictable second moment and selected-cell inequality given
  independence, measurability and moment inputs.
* [Profile limits](../lean/Penalised/FastOffsetLimit.lean) and
  [risk transfer](../lean/Penalised/FastRiskTransfer.lean) handle
  unbounded offsets and the exponential left tail.

An axiom check verifies the dependency list of the stated Lean
theorems. It does not validate hypotheses supplied as arguments.
The [selected event bounds](../notes/critical-geometry.md#the-exterior-and-the-tile-inequalities) and
[expected count comparison](../notes/critical-geometry.md#expected-counts-on-a-slope) transfer the
scan to the empirical selector on smooth slopes. The [endpoint limits](../notes/critical-geometry.md#expected-counts-on-a-slope)
evaluate both counts on each slope. The [expected short loss and
localisation results](../notes/critical-geometry.md#expected-short-bin-loss) prove the short formula
and the strict risk gap at bounded-above offsets near ratio one.
The [first-order proof](../notes/price-localisation.md#first-order-risk) now excludes
all other ratios and proves the reference upper bound. The open
long-bin response can be weakened to a lower bound for necessity
and an additional upper bound near the proposed minimiser for
sufficiency. The pressure route
to the response also needs the Brownian scale derivative, resampling
construction and empirical pressure approximation.
