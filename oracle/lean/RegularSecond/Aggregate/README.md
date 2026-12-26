# Empirical aggregation and exact recovery

Build with `lake build RegularSecond.Aggregate.Main` at the repository root.
All results concern exact real arithmetic and outer probabilities.
`Exact` means the probability of failure tends to zero. Success requires
the unique menu minimizer to equal the unique loss minimizer among **all**
positive integer counts. The unit-interval result below also bounds expected regret.

## Line and half-line

[Main](Main.lean) proves `exact_empirical_line` and `exact_cross_line`
for the anchored [empirical ensemble](../../../sim/regular/aggregate/unbounded/).
Use standardized coordinates with origin zero, fixed unit, and widths 1/m.
Take the ten indices in line.MULT, using the reciprocal of each multiplier
as its spacing constant. The statements allow any nonempty fixed finite
set of positive spacing constants. Each kernel must satisfy the project's
reproducing spline specification. Existence is part of `exact_choice_line`.

The inputs are H¹ on the domain, the half-order L² modulus bound on the
derivative, and either an integrable derivative or a log moment of order
1/2. The plain pilot uses all observations, even when CV chooses its weight.
On the half-line the derivative condition is intrinsic to the domain.
The theorem does not cover the eight-phase search. Use `shifts=False`
for the anchored line case.

* [Core](Core.lean) uses a finite union bound and uniqueness of the global
  loss minimizer. Arbitrary sample-dependent nonnegative weights work if
  their sum is positive and the same weights are used for every count.
* [Line](Line.lean) instantiates this with the empirical diagonal,
  projection CV formula, capped trace penalty and exponential weights.
* [Distance](Distance.lean) proves order equivalence for the cross-term
  objective, then transfers recovery under the sample law. Clearing the
  common positive denominator leaves the softmax ordering unchanged.

## Unit interval

[Empirical](Empirical.lean) proves `exact_empirical_unit` for the full frozen
selector under `UnitDensity` alone. This assumes a nonuniform H¹ density
and the half-order L² modulus bound on the derivative.

[Unit](Unit.lean) specifies the [frozen selector](../../../sim/regular/aggregate/regular.py)
by weighted distances. It includes the 18 spline multipliers with repeated
resolutions sharing one weight, the unconditional uniform component, the
centered unit-norm triangles and their positive-contrast screen. The
convention at the right endpoint is immaterial under the continuous law.
`exact_global` covers the bounded spline part under `UnitDensity`.

[Stability](Stability.lean) proves a sufficient condition for the **full**
rule. Take A equal to total unnormalized auxiliary weight. The error in
each auxiliary gap relative to A times the loss gap must be smaller than
total weight times a common lower margin for the loss and spline gaps.
There is no agreement check in the selector.

[Margin](Margin.lean) proves simultaneous margins of 1/(240n) with
probability tending to one. The [single-spline proof](../Spline/Main.lean)
now localizes any count within that tolerance of the best criterion by
subtracting the tolerance at that count before localization. The larger
loss gap then forces that count to be the unique loss winner.

### Controlling the auxiliary models

[Control](Control.lean) proves that `SmallAux` follows by centering each
component at a count-independent constant and subtracting its weight times
the loss. It suffices to control either one of two cases for each feature h.
The uniform component uses h = 0.

* [Reference](Reference.lean) uses the empirical spline risk bound and
  reproduction to lower bound the reference log weight per observation
  by any number strictly below (∫ f² − 1)/4, with probability tending to one.
  [Weights](Weights.lean) proves that a feature with (∫ f h)² < ∫ f² − 1
  has exponentially small relative weight. Its bounded effect on score
  differences is then negligible.
* In the other case, [Feature](Feature.lean) shows f = 1 + (∫ f h) h
  almost everywhere. [Sample](Sample.lean) and [Deviation](Deviation.lean)
  apply a fourth-moment bound to the coefficient and the bin averages.
  With probability tending to one the coefficient error is at most
  n^(−9/20), and the empirical average of h minus its bin average is
  bounded by C n^(−3/5) simultaneously on the menu. Their product is
  O(n^(−21/20)), small enough for the margin.

The finite sum preserves this control. The final theorem instantiates
the weight bounds for the exact screen, width-dependent center counts
and uniform offset.

### Expected regret on the unit interval

Under the same `UnitDensity` assumptions, [Regret](Regret.lean) proves

$$
0 \le \mathbb{E}[L_{\hat m}-\inf_{m\ge1}L_m] \le C_f n^{-17/24}
$$

for all sufficiently large n. The theorem `expected_regret` works for every
measurable choice among menu minimizers. Theorem `empirical_regret` uses
`pick`, the smallest minimizer, and `first_order_regret` gives convergence
to zero after multiplication by n^(2/3). [Selection](Selection.lean) proves
measurability of the scores and of the downward tie break. The arbitrary
fallback of one bin in the definition of `pick` is unused once the menu is
nonempty.

The proof controls losses even on samples where the empirical winner differs
from hindsight. [Budget](Budget.lean) bounds the mean squared spline error by
O(n^(−3/4)) and the mean squared coefficient error by O(1/n).
[WeightedRisk](WeightedRisk.lean) bounds the contribution of each auxiliary
model relative to its own weight plus the total spline weight. When the model
is misspecified, either it has negligible relative weight or the reference
fit or coefficient estimate has a large error. In the latter case a bounded
model error can be charged to that large squared error.

[Comparison](Comparison.lean) and [OracleBound](OracleBound.lean) combine the
finite collection into a single nonnegative remainder Y with mean
O(n^(−3/4)). For every menu count k and 0 < t ≤ 1/2, simultaneously,

$$
L_{\hat m}\le (1+4t)L_k + 4Y/t.
$$

[Benchmark](Benchmark.lean) chooses the ceiling of the leading optimal
count. Its expected loss is O(n^(−2/3)) and its expected regret is at most
O(n^(−3/4)). Balancing the two errors with t = n^(−1/24) yields the result.

The [paper proof](../../../sim/regular/aggregate/stability.md) gives the
sharper O(n^(−5/6−a)) bound for some a > 0 and treats more general
dictionaries. Matching that rate in Lean remains open. The bound above
does not establish the leading constant in the second-order gain.
The Python implementations, banded solver, tail truncation and
floating-point arithmetic are outside the formal claims.

### Transfer to the second-order gain

[Curvature](Curvature.lean) and [Transfer](Transfer.lean) reduce the leading
constant to a score comparison. Write F for the minimum of the smooth risk,
g(m) for its excess at m, k for the ceiling of the continuous minimizer,
and γ for the hindsight scale. A [remainder](Remainder.lean) is nonnegative
with expectation O(n^(−5/6)), hence o(γ). The condition `Tracks` asks that
for each fixed η > 0 there is such a remainder Y with

$$
L_{\hat m} \le L_k + \eta [g(\hat m)+g(k)] + Y.
$$

The strengthened [loss bound](../Select/Far.lean) retains a positive
fraction of g(m). Taking η sufficiently small and absorbing the winner's
gap gives a nonnegative slack

$$
U = 2L_k - F + D\gamma + Z - L_{\hat m}
$$

with Z another remainder. Exact recovery and the lower bound on hindsight
imply that U is at least (D+1−ε)γ with probability tending to one for each
fixed ε > 0. Integrating that lower bound cancels the entire leading term
in the upper bound on expected regret. No rate for recovery in probability
is required. The resulting theorems `regret_of_tracks` and `gain_of_tracks`
are conditional on `Tracks`.

[Sharp](Sharp.lean) shows how to sum the comparisons before dividing by
the total weight. [AuxSharp](AuxSharp.lean) proves the required comparison
for the entire auxiliary dictionary. For a correctly specified feature,
[FeatureMoment](FeatureMoment.lean) bounds the mean of a simultaneous
squared residual envelope by O(1/n). For a misspecified feature,
[Center](Center.lean) subtracts a common empirical mean. This saves at least
a factor n^(−1/8) on the earlier O(n^(−3/4)) error budget, including on
samples where the auxiliary weight is large.

[SplineTransfer](SplineTransfer.lean) isolates what remains. For each
global resolution, bound the absolute value of the count-dependent spline
error `Spline.exc` simultaneously over the menu by η g(m) plus a remainder.
The theorem `gain_of_spline_remainder` then gives the unit leading constant
for the frozen selector. Establishing this last spline estimate in Lean
remains open.
