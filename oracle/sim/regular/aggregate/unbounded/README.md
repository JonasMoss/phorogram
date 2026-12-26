# First line and half-line experiment

Call `line.select(x, half=True)` for a half-line with known left endpoint
`origin` (default zero). It returns a width and a bin edge. On the line,
`shifts=False` fixes an edge at the origin. The default searches eight
phases, including zero. Bins are left closed. The fixed reference unit is
4 in this study. For other units of measurement transform the origin and
unit with the data. There is no data-driven scale estimation.

In coordinates y = (x − origin)/unit, take widths 1/m on the same integer
menu as the bounded experiment. Use the spline part alone with spacings
1/(c n^0.25) for the ten constants in line.MULT. The uniform density on
the entire domain cannot be normalized. We also leave out the bounded
triangle dictionary. For projection CV V and empirical mean kernel
diagonal T, weights are proportional to exp(−(nV + 2 min(T,2 n^0.25))/4).
The pilot is shared across all widths and phases. The histogram criterion
is squared distance to this pilot up to a constant. Equivalently sum
the weighted squared distances to each component, since the quadratic
term in the pilots is independent of the histogram.

[Lean](../../../../lean/RegularSecond/Aggregate/FrozenLine.lean) proves
that the ten-component anchored rule captures the full leading hindsight
gain under `LineH1` and `HalfSmooth`, without an additional tail condition.
Both benchmarks use all positive integer counts. The result covers the
half-line and the line with `shifts=False` in exact real arithmetic.
The [proof guide](../../../../lean/RegularSecond/Aggregate/README.md)
also covers continuous hindsight for that same anchored rule under
an additional quarter-log moment. For `shifts=True` on the line,
[Phases.eight_phase](../../../../lean/RegularSecond/Aggregate/PhaseGain.lean)
proves the full leading expected gain and negligible normalized regret
against all positive widths and origins under the same three assumptions.
[Phases.eight_phase_discrete](../../../../lean/RegularSecond/Aggregate/PhaseNoMoment.lean)
drops the tail assumption for hindsight over all positive integer counts
and eight phases. The [paired study](../validation/README.md) compares
both selectors with the same eight-phase oracle on the search window.

For the frozen eight-phase rule,
[exact_eight_phase](../../../../lean/RegularSecond/Aggregate/PhaseExact.lean)
proves that the probability of matching both count and phase tends to one
against all positive integer counts at those phases. This also assumes
an integrable derivative or a half-log moment.

The theory concerns exact kernels and arithmetic. Lean uses right-closed bins
and the simulation uses left-closed bins, which agree almost surely on
the fixed candidate menu for a sample from a density.
Numerical verification is tracked in [issue #17](https://github.com/JonasMoss/phorogram/issues/17).

The infinite Gram recurrence has decaying root √3−2. Eliminating exterior
knots gives the diagonal adjustment in line.py. At zero the half-line
Gram diagonal halves and the inverse kernel includes a reflected term.
Primitive evaluation omits tails beyond 32 extra knots (decay factor
below 6e−19). This dense prototype is for moderate data spans.
The exact-arithmetic anchored theory is discussed in
[Aggregate](../../../../lean/RegularSecond/Aggregate/README.md).
The shifted search is exploratory.

## Reproduction and interpretation

Run `python verify.py`, `python study.py`, then `python report.py` here
with NumPy, SciPy and pandas. Study and report overwrite their outputs.
The ignored draws.csv has 500 replicates per density at n=100 and 1000 and 100 at n=10000,
paired across rules and grids. Distribution parameters and seeds are in
study.py. Verification compares a dense finite Gram solve with explicit
deletions, integrated linear interpolants, and direct occupied-cell losses.

In summary.csv, ratio is mean integrated squared error divided by the
minimum expected loss on that grid menu. The latter uses CDF differences
and the analytic squared norm, truncating the sum of squared probabilities
at approximately 48 original units on either side (negligible for these
laws). The fixed row evaluates the best fixed grid on the draws.
Hindsight optimizes realized loss. Single takes c=1, cv_weights drops
the trace penalty, LSCV directly cross-validates the histogram.
SEs are Monte Carlo standard errors. Paired differences subtract weighted.
Exact counts identical choices to hindsight. Ceiling counts choices of
the largest m. In phases.csv, change is shifted minus anchored loss
divided by the **anchored** fixed risk for both, with a paired SE.

At n=1000 the anchored weighted ratios range from 0.798 to 0.942.
The single spline does well on smooth examples but reaches 5.80 on
the spike and 8.05 on fastslow. At n=100 the weighted rule still misses
the spike (1.279), and fastslow hits the menu ceiling 76% of the time.
All twelve line phase comparisons favour searching phases in mean loss.
The spike at n=100 is the weakest evidence (−0.021 ± 0.011 SE).
Exact matches often decrease on the larger menu.

The smaller follow-up at n=10000 gives anchored ratios of 0.775–0.931.
Fastslow now hits the ceiling on 1 of 100 draws. For the spike the
anchored ratio is 0.931 (SE 0.011), with just 20 of 100 exact choices.
The paired phase change there is −0.030 (SE 0.005).
