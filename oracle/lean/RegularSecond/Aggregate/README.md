# Empirical aggregation and exact recovery

Build with `lake build RegularSecond.Aggregate.Main` at the repository root.
All results concern exact real arithmetic and outer probabilities.
`Exact` means the probability of failure tends to zero. Success requires
the unique menu minimizer to equal the unique loss minimizer among **all**
positive integer counts. On all three domains the empirical selector attains
the full leading hindsight gain in expectation.

## Line and half-line

Use standardized coordinates, a fixed origin at zero, and widths $1/m$.
The [experiment](../../../sim/regular/aggregate/unbounded/) uses this
family for the half-line and for the line with `shifts=False`. The
eight-phase search on the line is covered below against free hindsight.

### Expected gain

[FrozenLine](FrozenLine.lean) instantiates the ten inverse knot spacing
multipliers in `line.MULT`. The rule uses the smallest minimizing count,
projection CV, and the capped empirical trace penalty. For
$L_*=\inf_{m\ge1}L_m$ and $R_n^\star=\inf_{m\ge1}\mathbb E L_m$,
`frozen_line_regret` and `frozen_line_gain` give

$$
\mathbb E[L_{\hat m}-L_*]=o(\gamma_n),\qquad
\frac{R_n^\star-\mathbb E L_{\hat m}}{\gamma_n}\longrightarrow 1.
$$

The inputs are `LineH1` and `HalfSmooth`, the intrinsic half-order L²
modulus bound on the derivative. On the half-line the density can be
positive at the endpoint. There is no extra moment assumption for these
limits. [LineGain](LineGain.lean) proves the same results for every
nonempty fixed finite ensemble of reproducing spline kernels with positive
spacing constants. The formal statements concern exact kernels and exact
arithmetic. The numerical solve and tail truncation are outside their scope.

### Continuous benchmarks and eight phases

[FreeGain](FreeGain.lean) keeps the anchored ten-component selector.
The deterministic benchmark can optimize over all positive widths on
either domain and also all origins on the full line.
`frozen_line_family_gain` gives the same normalized gain of one under
the assumptions above. The deterministic optima differ by
$O(\sqrt{m_0}/n)=o(\gamma_n)$.

With the additional assumption `LogMoment f (1/4)`,
`frozen_line_family_regret` gives expected regret $o(\gamma_n)$ against
samplewise hindsight over those continuous families. The moment is used
by the continuous hindsight theorem. This comparison concerns expected
loss and makes no claim of recovering the continuous optimizer.

[Phases](Phases.lean) models the full-line search with edges $p/(8m)$
for $p=0,\ldots,7$. It is the case of eight origins of the rule in
[Origins](../Origins/Rule.lean), and its theorems follow from those for any
finite number of origins. It breaks ties by count and then by phase. Lean uses
right-closed cells. Python uses left-closed cells. At each sample size the
finite menu has only countably many edges, a null set under a density.

[Phases](Phases.lean) proves **`Phases.eight_phase_discrete`**
under just `LineH1` and `HalfSmooth`. Expected regret is $o(\gamma_n)$
against all positive integer counts and eight phases, even beyond the
search window. Both the discrete hindsight gain and the selected rule's
gain against the best fixed width and origin are asymptotic to $\gamma_n$.
[PhaseFinite](PhaseFinite.lean) bounds the expected positive excess for
one deterministic origin per count. [Origins](../Origins/Main.lean) sums
these bounds over the origins.

[Phases](Phases.lean) also proves **`Phases.eight_phase`** for the
joint winner $W$ of the eight-phase search with the ten empirical pilots.
Under `LineH1`, `HalfSmooth` and `LogMoment f (1/4)`,

$$
\mathbb E[L_W-L_*^{\rm free}]=o(\gamma_n),\qquad
\frac{R_n^{\star,\rm free}-\mathbb E L_W}{\gamma_n}\longrightarrow 1.
$$

Both benchmarks range over every positive width and every origin on ℝ.
[Origins](../Origins/Rule.lean) proves integrability of the selected loss for
all sufficiently large sample sizes. The moment assumption enters via
the anchored comparison with continuous hindsight.

### Exact recovery of the joint count and phase

[PhaseExact](PhaseExact.lean) proves **`Phases.exact_eight_phase`**.
Under `LineH1`, `HalfSmooth` and either an integrable derivative or
`LogMoment f (1/2)`, the probability of `Recovers` tends to one.
This means the pair returned by the frozen rule uniquely minimizes
realized loss over every positive integer count and all eight phases.
The empirical score uses its specified tie breaking.

* [PhaseLocal](PhaseLocal.lean) uses Markov's inequality on the
  tail-free regret theorem. With high probability both winners beat the
  leading deterministic risk by at least $0.98\gamma_n$. Such grids lie
  in a narrow count window and beat their own risk by $0.96\gamma_n$.
* [PhaseFew](PhaseFew.lean) bounds the number of exceptional Fourier
  coefficients for each phase. [PhaseExceptional](PhaseExceptional.lean)
  proves a polynomial bound on the probability that any phase at any
  flagged count comes within one percent of the gain scale of the
  central minimum. The flag can come from any of the ten pilots at
  any phase.
* [PhaseLocalizationRate](PhaseLocalizationRate.lean) localizes every
  menu grid within one gain scale of the selected loss. For the paper
  window the failure probability is eventually at most $n^{-1/400}$.
  Its local comparison uses exceptional-count separation to restrict
  the fine pilot estimate to unflagged counts.
* [PhaseDiag](PhaseDiag.lean) and [PhaseSplit](PhaseSplit.lean) give
  a common center across phases for each pilot. [PhaseErrorBound](PhaseErrorBound.lean)
  and [PhaseSharp](PhaseSharp.lean) bound the centered score errors
  on the remaining grids at the scale of the gap between the best losses.
  The extra hypothesis controls the diagonal of the same-sample score.
* [PhaseTie](PhaseTie.lean) puts the global optimum on the search menu
  with high probability. [PhaseAttainment](PhaseAttainment.lean) proves
  that under $H^1$ alone the menu attains the infimum and contains every
  grid within one gap scale of it, with failure probability at most
  $2n^{-1/400}$ eventually. Under (S) the paper window suffices with
  failure probability at most $3n^{-1/400}$.
* Distinct pairs are separated by at least $1/8$
  in grid distance, including at the same count. [PhaseFinish](PhaseFinish.lean)
  uses the resulting near-tie bound and the positive common pilot weights
  to identify the selected pair.

[PhaseSpread](PhaseSpread.lean) gives the direct sufficient condition
$r_n\sqrt{\log n}\to0$ for exact recovery. Here $r_n$ is the largest
$L^1$ error of the bin averages on the central part of the menu. With
only `LineH1` and `HalfSmooth`, regret divided by $\sqrt{m_0}/n$ tends
to zero in mean and in probability.

[PhaseRate](PhaseRate.lean) proves a near-tie bound uniform in the
tolerance. [PhasePilotRate](PhasePilotRate.lean) proves polynomial
failure bounds for the two local pilot comparisons. Combining them,
[PhasePaper](PhasePaper.lean) gives an eventual upper bound
$K(n^{-\alpha}+r_n\sqrt{\log n})$ on failure to recover the unique
winner among all positive integer counts and eight phases.

[PhaseCompetitor](PhaseCompetitor.lean) bounds the expected cost of menu
restriction by $O(1/n)$. [PhaseCost](PhaseCost.lean) retains a shrinking
coefficient on the risk gap in the all-menu error bound.
[PhaseExcess](PhaseExcess.lean) integrates the regret above a fixed
multiple of $s=\sqrt{m_0}/n$ and proves the [joint rate](../../../notes/regular-eight-exact.md#formal-rate-reduction).
The separate mean regret bound is $O(s(n^{-\alpha}+r_n))=o(s)$
without a tail assumption.

### Direct comparison with phase zero

For a component pilot $g$, write $e=g-f$ and let $P_G$ average over the
cells of grid $G$. [PhaseKernel](PhaseKernel.lean) writes the component
score as loss plus a grid-independent term and

$$
D_g(G)=2\mathbb P_n(e-P_G e).
$$

The weights are positive and common to every grid. Some component thus
ranks the joint winner $W$ at least as highly as the anchored winner $A$.
For that component, $L_W-L_A\le D_g(A)-D_g(W)$. This comparison allows
the pilot, weights and both winners to use the same observations.

* [Noise](../Origins/Noise.lean) controls the difference between $D_g$
  and its population integral with the fitted pilot held fixed. The
  off-diagonal tail bound allows a different deterministic origin for
  each count. [PhaseKernel](PhaseKernel.lean) bounds the diagonal by
  $7h/(n\delta^2)$ before the factor of two.
* [PhaseWave](PhaseWave.lean) and [PhaseExpansion](PhaseExpansion.lean)
  translate the histogram cells while keeping the spline knots fixed.
  The population integral has a common center for every count and phase
  of a given pilot. Both error bounds cost an arbitrarily small multiple
  of the smooth risk gap plus a remainder of order $n^{-5/6}$ in mean.
* [Curvature](../Origins/Curvature.lean) bounds that gap by twice the
  realized regret plus an integrable error of order $\gamma_n$ in mean.
  The proof uses a lower bound on loss far from the optimum and a uniform
  deviation bound near it, both in [PhaseCurvature](PhaseCurvature.lean).
  It needs no extra moment.
* [Main](../Origins/Main.lean) absorbs the winner's gap and sends
  its coefficient to zero.

### Anchored proof details

* [LineSelection](LineSelection.lean) proves measurability under the
  sample law by cutting kernels to the open domain. The cut leaves both
  the weights and the objective unchanged almost surely.
* [LineMoment](LineMoment.lean), [LineDrift](LineDrift.lean) and
  [LineRandom](LineRandom.lean) bound the spline error, including the
  empirical diagonal. [LineComparison](LineComparison.lean) transfers
  the bound to the ensemble. If the sum prefers one count to another,
  at least one positively weighted component weakly prefers it too.
* [LineCurvature](LineCurvature.lean) bounds the loss from below by the
  smooth risk floor plus half the risk gap on the menu, up to a fixed
  multiple of $\gamma_n$ and a remainder of mean $O(n^{-5/6})$.
  Outside the menu the floor alone holds up to the remainder.
* [LineOracle](LineOracle.lean) compares the winner with the better of
  a menu challenger and the rounded optimum. For challengers outside the
  menu it uses the rounded optimum. The coefficient of the gap in the
  score comparison can be arbitrarily small. Absorbing that term bounds
  regret against all positive integer counts in mean without using exact
  recovery. The [hindsight theorem](../LineFormula/Hindsight.lean) then
  gives the leading constant.

### Exact recovery in probability

[Main](Main.lean) proves `exact_empirical_line` and `exact_cross_line`
under the additional assumption that the derivative is integrable or
the density has a log moment of order 1/2. The plain pilot uses all
observations even when CV chooses its weight.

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

Under the same `UnitDensity` assumptions, [Gain](Gain.lean) proves
`second_order_regret` and `gain_empirical_unit` for `pick`, the smallest
minimizer of the frozen empirical criterion. Write
$R_n^\star=\inf_{m\ge 1}\mathbb E L_m$ and
$L_*=\inf_{m\ge 1} L_m$. Then

$$
\mathbb E[L_{\hat m}-L_*]=o(\gamma_n),\qquad
\frac{R_n^\star-\mathbb E L_{\hat m}}{\gamma_n}\longrightarrow 1.
$$

Here $m_0=(n\|f'\|_2^2/6)^{1/3}$ and
$\gamma_n=\|f\|_2\sqrt{m_0\log m_0}/n$. Both benchmarks range over
all positive integer counts. Only the empirical selector uses the menu.

### A preliminary bound for any measurable tie break

[Regret](Regret.lean) proves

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
dictionaries. Matching that polynomial rate in Lean remains open.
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

[SplineTransfer](SplineTransfer.lean) reduces the global part to a bound
on the count-dependent spline error `Spline.exc` at each resolution.
[Gain](Gain.lean) proves this bound and discharges `Tracks`.

* [SplineMoment](SplineMoment.lean) uses the squared slope discrepancy
  estimate in [Drift](../Spline/Drift.lean). Relative to the deterministic
  threshold $n^{-1/8+1/200}$ the slope error has a multiplier with bounded
  second moment.
* [RhoLikely](../Spline/RhoLikely.lean) bounds the outer probability that
  the largest noise term on the menu exceeds $z n^{-5/6-1/100}$ by
  $C n^{-7/100}/z^4$ for every $z \ge 1$. [TailEnvelope](TailEnvelope.lean)
  sums measurable covers at integer thresholds to get an integrable
  majorant.
* [SplineGap](SplineGap.lean) uses the near-optimum oscillation bound and
  absorbs the far oscillation into the risk gap. Young's inequality trades
  the term linear in displacement from $m_0$ for a small fraction of the
  gap and a remainder quadratic in the slope multiplier. Its expectation
  is O(n^(−5/6)).
