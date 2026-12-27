# Computing the ramp oracle

**Resumed from [issue #16](https://github.com/JonasMoss/phorogram/issues/16).** The finite search now has a Lean proof. For the exact count questions, see [the conic reduction and its proof boundary](ramp-cones.md). Worst-case polynomial bit time remains open. The earlier [almost-sure uniqueness result](unique.md) is separate.

**Lean milestone reached.** [expected_ramp_arithmetic](../lean/LinearZero/RampCodeWidthExpected.lean) proves expected polynomial arithmetic bit complexity for the actual stopped ramp algorithm. Both the [instruction count](../lean/LinearZero/RampCodeCountRound.lean) and [maximum operand width](../lean/LinearZero/RampCodeWidthExpected.lean) have uniform bounds. The [implementation note](ramp-implementation.md#from-prefixes-to-the-complete-arithmetic-trace) spells out the sampling assumptions and cost model. Memory access, control flow and machine-level runtime stay outside the formalization.

## The question

We know the density $f(x)=2x$ on $[0,1]$ and see $n$ distinct observations in the interior. Each bin has height equal to its share of observations divided by its width. Where should we put the bin edges to minimize the integrated squared error $L_* = \min_H \int_0^1 (H(x)-2x)^2\,dx$?

An observation on a cut can count on either side. We count only occupied bins. Among optimal histograms the smallest count is $m^-$ and the largest is $m^+$. The ordered list of counts inside the occupied bins is the *composition*.

## One example worth remembering

Take the observations $1/5$ and $7/12$. The following histograms both have the minimum loss $11/60$. Each is zero before its first occupied bin.

| Composition | Occupied intervals | Heights |
|---|---|---|
| $(2)$ | $[1/5,1]$ | $5/4$ |
| $(1,1)$ | $[1/12,7/12)$ and $[7/12,1]$ | $1$ and $6/5$ |

Thus $m^-=1$ and $m^+=2$. [Lean checks both witnesses against all partitions](../lean/LinearZero/RampPotential.lean). Even with rational data, waiting for one count to win can run forever. Almost-sure uniqueness allows exceptional samples like this one.

The two histograms react differently to a small movement of an observation. Move the observation and any cut pinned to it together. The [loss derivatives at the two coordinates](../lean/LinearZeroCheck.lean) are $(-7/16,0)$ for $(2)$ and $(0,-39/25)$ for $(1,1)$. For example, moving $7/12$ slightly to the right decreases the two-bin loss to first order and leaves the one-bin loss unchanged.

## What Lean checks

| Question | Result | Limit |
|---|---|---|
| Can we skip enumerating compositions? | [The polynomial table](../lean/LinearZero/RampScan.lean) covers every optimum. [Rational code](../lean/LinearZero/RampBoxQ.lean) computes precisely that table. | A record describes a run. Its continuous cuts still have to be recovered. |
| Can we get a certified approximation? | [Rational witnesses](../lean/LinearZero/RampApproxGrid.lean) preserve the occupied counts and have error below $2^{-b}$. [Rational bisection](../lean/LinearZero/RampBisectQ.lean) bounds the error of every cut of an anchored run. | [The solver](../lean/LinearZero/RampCoverage.lean) achieves the loss tolerance even on ties. Its chosen path alone does not certify the exact composition. |
| Can we decide both counts at ties? | [The reduction](../lean/LinearZero/RampReduction.lean) now constructs the graph from the sample. [Executable Lean code](../lean/LinearZero/RampBoxEdges.lean) generates its rational edges and coefficients. | [Exact cone feasibility](ramp-cones.md) is still needed. Worst-case polynomial bit time is open. |
| Can we detect competing compositions? | [Force separation](../lean/LinearZero/RampSeparation.lean) gives a force difference of at least $1/(10^4 n^9)$ for some observation if two compositions are within $0\le e<1/(625 n^8)$ of optimal. | The witnesses may include a single exchange at a common observed cut after minimizing each composition. |
| How often do we need more precision? | [The rejection probability](../lean/LinearZero/RampGapProbe.lean) at round $j$ is at most $2nM 2^{-j}$ for iid samples of density bounded by $M$. [A passing round](../lean/LinearZero/RampGapResult.lean) certifies the whole composition and both exact counts. | [Lean verifies the loss tolerance](../lean/LinearZero/RampCoverage.lean) for the executable solver. A tie between compositions prevents acceptance. |
| How much work do the retries take? | [Lean bounds expected input digits](../lean/LinearZero/RampExpectedRead.lean) by $n(58+\lceil\log_2(n^{26})\rceil+\lceil\log_2(2nM)\rceil+2)$. [The arithmetic charges](ramp-bits.md) for scanning, reconstruction, path selection and integer probes have polynomial expectation for the concrete solver. | [Lean bounds the complete metered schedule](../lean/LinearZero/RampMeterExpected.lean). [Lean also bounds the expected bit cost of the complete arithmetic trace](../lean/LinearZero/RampCodeWidthExpected.lean). The memory and control analysis remains on paper. |
| Can the code run faster? | [Lean proves](../lean/LinearZero/RampBatch.lean) the integer scan can skip a block when the two endpoint traces agree. [Python](../sim/ramp_cert.py) uses this and integer bisection. | The two implementations use different scan meshes. The speed measurements below are examples. |

**What remains.** The [path solver](../lean/LinearZero/RampGridSolver.lean) checks feasibility and selects a minimum-loss path from supplied runs. The [bit cost note](ramp-bits.md) explains coverage and the [implementation note](ramp-implementation.md) gives the expected bit bound. The [gap proof](ramp-gap.md) gives almost sure eventual acceptance with accurate losses. The [exact comparison bounds](ramp-decisions.md) apply even when observations are chosen adversarially.

## Reproduce the checks

Run these from the repository root. The last command checks the rational tie, integer and rational bisection, path selection, generated runs and an adaptive round.

```sh
lake build LinearZero
lake env lean oracle/lean/LinearZeroCheck.lean
lake env lean oracle/lean/LinearZeroRun.lean
```

From `oracle/sim`, the first two commands need only Python's standard library. The second should print `Inconclusive` on the tie.

```sh
python ramp_cert.py --bits 40 1/4 3/4
python ramp_gap.py 1/5 7/12
```

The exact solver and unit tests use `z3-solver` (tested with 5.5.0). The last command uses SciPy for a separate floating-point comparison.

```sh
python ramp_cert.py 1/5 7/12
python -m unittest test_ramp_batch test_ramp_cones test_ramp_gap test_ramp_cert -v
python ramp_runs.py --check
```

At the latest check, 17 tests passed and the numerical search agreed with exhaustive run enumeration on 42 small samples. The searches share a reconstruction routine. These checks exercise examples and do not verify the complexity proofs.

## Timing a certificate

We timed one call to `certify(sample, 24)` for each size, comparing the original scan at `98a8254` with the grouped scan and integer bisection at `5d559fd`. The full return values agreed, including both count bounds and knot enclosures. These are individual wall-clock measurements in a shared workspace. The benchmark concerns the rational certificate, excluding the algebraic solver.

| Observations | Original seconds | Updated seconds |
|---:|---:|---:|
| 4 | 0.069 | 0.0027 |
| 8 | 0.91 | 0.020 |
| 12 | 5.15 | 0.101 |
| 16 | 14.22 | 0.160 |
| 24 | 63.10 | 0.412 |

To reproduce the samples, initialize `rng = random.Random(123)` for each size and sort $n$ draws of `Fraction(rng.randrange(1, 10**8), 10**8)`. The scan can still visit every cell. Distinguishing the two reasons for rejection is essential, since a trial can be too far left at one end, too far right at the other, and valid in the middle.
