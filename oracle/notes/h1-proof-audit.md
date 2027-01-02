# Proof audit of the fixed-width risk law

**Verdict.** I found no counterexample or unfilled implication in
the [revised draft](h1-fixed-width.md) under its stated hypotheses.
This is a mathematical self-audit. The homogeneous strict inequality
is a separate open question and is never used to obtain the limit.

## Brownian differentiability

* Finite-horizon uniqueness alone would be insufficient. A sequence
  of differentiable concave functions can converge to a corner.
  The [local argument](fixed-width-constant.md) instead changes the
  cost by exactly $q^2B/(1-q)$ **per partition**. Sandwich the two
  minima by using the original minimiser as a competitor. Its mean
  bias is $O(R)$ uniformly for small tilts by the dyadic bound.
  The error per length therefore vanishes after division by $|q|$.
* Common cuts must hold for a whole interval of tilts. Uniform path
  support in a tent-shaped tube alone cannot fix a cut at one point.
  The revised construction translates a sharp Brownian maximum by a
  deterministic tent with a short plateau. Both the plateau centre
  and its width are fixed by a countable cover before translation.
  The cone beats the divided drift uniformly. In the maximum proof
  the gap between mesh cells is at least $u/2$, giving the necessary
  Gaussian density bound. Exterior survival is conditional on the
  two cell paths and the gap, using independent outside increments
  relative to the adjacent cell endpoints.
* A long bin spanning a whole marked block cannot invalidate the
  comparison. Splitting at two feasible temporary boundaries weakly
  increases raw fit, and the replacement costs at most five extra
  cuts. The central three knots forced by the shape are original
  cuts, since temporary ones are at distance at least three.
* It would be invalid to invoke Cameron–Martin uniqueness directly
  conditional on random optimal endpoints. Extend two possible
  segment optimisers to the same deterministic block-aligned horizon.
  The cuts are compulsory on it. A countable family of such horizons
  suffices. Differentiation with respect to deterministic path
  perturbations identifies the fitted function, which fixes the loss
  even when partitions tie.
* Consecutive rewards can be dependent. Stationarity of forward
  rewards, a geometric bound on the distance to the next mark, and
  polynomial moment bounds suffice. The revised proof spells out the
  terminal overcount. The marking probability may tend to zero as
  parameters vary. Only fixed-parameter differentiation is used.
  The derivative at zero is bounded by two outer secants, uniformly
  by a constant times $1+\theta^2$ for fixed price.

## From blocks to the density

* On an interval with positive density the derivative may be
  unbounded. The proof controls the sum of squared approximation
  errors with weight $w$, at fixed block length $J$ in local units.
  Cauchy–Schwarz introduces $nw^3$ in (14), which is bounded.
  Strong $L^2$ convergence of block averages supplies uniform
  integrability. The variance bound needs no fourth moment of $f'$,
  because $\max_B w\theta_B^2\to0$.
* A repaired boundary may trim a very long parent. Only overlaps
  of the short repairs are charged as errors. Other refitted pieces
  give nonnegative gain by convexity. The revised (13) argument
  controls both the deficit and the squared change in one inequality.
  Only parents meeting the positive collar need tangent scores.
  Cancel untouched bins before evaluating a logarithmic derivative.
* The empirical optimisation may have an infimum only. Uniform
  cost comparisons and the secant argument use infima. For cost
  $V(t)$ and deficit $d$, the loss of the candidate lies between
  $(V(t)-V(0)-d)/t$ and $(V(0)-V(-t)+d)/t$ for $t>0$.
  First hold the patch fixed, take $n$ then $J$ large and only then
  send $t$ down to zero. For powers above one the allowable tilt
  can shrink with the patch minimum. There is no global tilt across
  the zero set.
* The global refinement estimate precedes the zero-set argument.
  At fixed $M$ the omitted portion in (10) is controlled off the
  zero set by convergence in measure, and on it by conservation on
  whole parents. Only after that step can $M$ diverge. This avoids
  assuming that small positive level sets have any prescribed rate
  of decay. The all-moment bound uses a deterministic score tolerance.
  A probability bound alone would not imply mean convergence.
* The two adversarial merges in §6 test the tolerance boundary.
  For powers above one the sequence of tents belongs to one fixed
  density. The diverging loss occurs on a subsequence of sample
  sizes, which suffices to refute convergence.

## Scope

The fixed-width result is pointwise in the density and tuning pair.
It does not authorise passing a sample-dependent tuning infimum
through the limit. The regular benchmark in the
[heterogeneity note](universal-heterogeneity.md) is the deterministic
equal-width optimum. Its new exterior comparisons have
[rational checks](../sim/h1_width/check_bounds.py). They do not
certify the finite Brownian expectation tests in the interior.
