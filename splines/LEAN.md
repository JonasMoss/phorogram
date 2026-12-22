# Checking the phorogram proofs

Use Lean and Mathlib v4.37.1. From the repository root run

```sh
lake update
lake exe cache get
lake build
lake env lean splines/lean/Check.lean
```

The first two commands fetch dependencies on a fresh checkout.

## Proof map

### Single histogram pilot

The main result is in [SinglePilot.lean](lean/SinglePilot.lean), with
the mathematical description in [histogram-pilot.md](notes/histogram-pilot.md).
The target is a one-dimensional density with two square-integrable
derivatives in the integral representation. Expectations are iterated
over the pilot and fresh sample spaces. Within each sample only pairwise
independence is needed. No independence between sample sizes is required.

| Lean file | Argument |
|---|---|
| [Pilot](lean/Pilot.lean) | Adjacent count differences, endpoint convention, optimizer, rounding, risk and pilot error bounds |
| [PilotRisk](lean/PilotRisk.lean) | Tiling identities that transfer pilot errors to the final grid |
| [Schedule](lean/Schedule.lean) | Integer pilot size, regularization and rate arithmetic |
| [OracleCost](lean/OracleCost.lean) | Matching upper and lower comparisons on sufficiently fine partitions |
| [PilotLimit](lean/PilotLimit.lean) | Integration over the finite table of pilot memberships and asymptotic squeeze |
| [Subdivision](lean/Subdivision.lean) | Explicit grid and proof of its tiling properties, general sample split |
| [SinglePilot](lean/SinglePilot.lean) | Square-root split and algebraic form of the limiting integrand |

The MISE proof only needs the lower bound on fine grids since every
final bin is contained in a pilot interval. The stronger unrestricted
deterministic oracle infimum in [optimal-placement.md](notes/optimal-placement.md)
and the separate knot-density convergence claim are outside this proof.

### Ordinary histogram

[Histogram.lean](lean/Histogram.lean) proves the concrete equal-width histogram
result directly by summing interval losses. The bins are $(j/m,(j+1)/m]$.
`Density f d` records the integral representation of a nonnegative
unit-mass density with square-integrable derivative $d$, using the
absolutely continuous representative. The equivalence to a weak-derivative
definition of $H^1$ is not needed or formalized. `Sample` assumes measurable,
pairwise independent observations with the specified interval probabilities.

* `least_squares` and `density_ae` verify minimization of the binwise
  empirical criterion and almost-sure feasibility.
* `mise` proves integrability and expected integrated squared error at
  most $\|d\|_2^2/m^2 + m/n$ for all positive sample and bin counts.
* `histogram_rate` gives $(\|d\|_2^2+2)n^{-2/3}$ using
  $m=\lceil n^{1/3}\rceil$. It uses the general rounding lemma.

### Irregular histograms

[Irregular.lean](lean/Irregular.lean) gives the exact bias and binomial variance
decomposition, local and maximum-width bounds, and the irregular-grid rate.
For deterministic sequences of partitions, `consistent` treats a fixed
$H^1$ density and `necessary` uses convergence at just two test densities.
The asymptotic statements index samples by $n+1$ to avoid empty samples.
See [irregular-knots.md](notes/irregular-knots.md) for the wider scope and limitations.

### General phorograms

* [Oracle.lean](lean/Oracle.lean) treats least squares in a real Hilbert space.
  `fit_iff` identifies it with nearest-point projection. `fit_exists` and
  `fit_dist` give existence and uniqueness on nonempty complete convex sets.
  `empirical_contrast` identifies the objective on finite orthonormal
  expansions when observation coordinates have the correct means.
  `risk_oracle` bounds integrated squared loss against any feasible competitor.
  `postprocess` proves the pointwise loss inequality for convex projection.
* [Phorograms.lean](lean/Phorograms.lean) proves the exact continuous optimum,
  an integer grid bound, and `selected_risk`. For the last theorem set
  $p=2\min(s,k+1)$ and $m=\lceil n^{1/(p+1)}\rceil$. It gives risk at
  most $(A+2B)n^{-p/(p+1)}$ for a feasible minimizing fit in the shifted
  contrast formulation. It uses square-integrable coordinates, pairwise
  independence across observations for each coordinate, a feasible
  competitor with squared error at most $Am^{-p}$ and a pointwise
  sum-of-squares bound $Bm$ on the observed coordinates.
* [Check.lean](lean/Check.lean) prints the logical dependencies of the main results.

For general generators the concrete interval density model, the two analytic bounds in
[fractional-phorograms.md](notes/fractional-phorograms.md), and the separate
positive-part normalization argument are not formalized here.
