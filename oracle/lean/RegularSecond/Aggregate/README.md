# Empirical aggregation and exact recovery

Build with `lake build RegularSecond.Aggregate.Main` at the repository root.
All results concern exact real arithmetic and outer probabilities.
`Exact` means the probability of failure tends to zero. Success requires
the unique menu minimizer to equal the unique loss minimizer among **all**
positive integer counts. There is no assertion here about expected regret.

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

The remaining hypothesis in `exact_unit_of_small_aux` is that `SmallAux`
holds with probability tending to one. Concretely, after dividing by total
weight, the auxiliary discrepancy above must be strictly below 1/(240n)
uniformly over menu pairs. For the fixed dictionary the derivative and
interval bounds on paper give order n^(−7/6) log^(5/2) n, which suffices. The [paper proof](../../../sim/regular/aggregate/stability.md)
gives the quantitative argument. Neither the Python implementations nor
the banded solver, tail truncation or floating-point arithmetic are verified.
