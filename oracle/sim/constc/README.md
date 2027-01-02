# Histogram constants $C$ and $c$

## Research handoff

Start at [oracle loss](../../entries/oracle-loss.md). Uppercase $C$ is the
limiting Brownian cost. Lowercase $c$ is the [grid correction](../../notes/constant-c.md).

* **Computer-assisted.** [Sections 3b–3n](../../notes/brownian-constant.md#3b-the-cost-between-successive-contacts)
  give $0.172709<C<0.238192$. The [lower bound](../../notes/brownian-constant.md#3k-comparing-two-times)
  compares heights at two times, even across knots. It uses the [bin test](../../notes/brownian-constant.md#3j-a-test-using-both-ends-of-the-bin)
  and a [second derivative estimate](../../notes/brownian-constant.md#3i-a-second-derivative-from-moving-contacts)
  for the chord height. The upper construction uses contacts with an
  exponential smoother and five levels of parabolic splits.
* **Computer-assisted.** The [averaged test](../../notes/constant-c.md#averaging-the-bounded-test)
  and [Proposition 12](../../notes/constant-c.md#an-explicit-gap-below-the-upper-bound)
  give $0.034318<c<1.16475$. The lower bound uses the second derivative
  estimate from section 3i. The upper bound uses ground state uniqueness
  and compares the ground state to a curve minimizing derivative energy
  plus twice the absolute tracking error.
* **Review.** [AI reviews](../../reviews/histogram-constants.md) cover
  sections 3a through 3k, Proposition 11, both corollaries and
  Proposition 12. The [upper bound review](../../reviews/histogram-constants.md#partial-review-of-the-upper-bound)
  covers the arguments in sections 3m and 3n. A [second review](../../reviews/upper-constant-referee.md)
  also audits the rounding and replays all five meshes. Both bounds on $c$ use that upper bound on $C$.
  No human has read these proofs.
* **Simulation.** [Route 3](../../notes/constant-c.md#route-3-optimize-over-the-entire-range-of-each-cell)
  gives $C\approx0.220$ and $c\approx0.153$. The [finer grids](../../notes/constant-c.md#finer-grids-and-longer-windows)
  extend the calculation to 1024 cells per unit. The [paired rows](precision.csv.gz),
  the [window replication](prefix.csv.gz), the 59,904 rows in
  [ranges.csv.gz](ranges.csv.gz) and the [control variate](../placement/multilevel.txt)
  are tracked. No local run directory is needed.
* **Simulation.** The [independent interval](../../notes/brownian-constant.md#paired-confidence-limits-without-extrapolation)
  for $C$ is $[0.21743,0.22216]$ at 95% confidence under ideal sampling.
  It includes boundary and time discretization allowances. The proof
  of coverage and the slope sweep have an [AI review](../../reviews/histogram-constants.md#paired-confidence-limits-and-slope-sweep).
  No human has read these additions. [Replay the calculations](#fine-grid-study).
* **Lower bounds.** [Issue #39](https://github.com/JonasMoss/phorogram/issues/39)
  tracks the review. [Checks of (22)–(24)](../../reviews/histogram-constants.md#moving-contacts-and-the-bin-test)
  reproduced the reported bounds with the stated inputs.
  [Tuning the separation](../../notes/brownian-constant.md#how-much-can-the-separation-buy)
  in section 3k can gain less than $0.00000032$. To try several
  separations in (24), bound the total weight spent at each time by
  $|p'|$ and charge the square of the sum of the interval integrals.
  Adding the individual gains would count the same error repeatedly.
* **Upper bound.** The review of the [recursive calculation](../../notes/brownian-constant.md#3m-following-one-chain-of-hull-contacts) is complete.
  The margin is only $1.5\cdot10^{-7}$. The [self-audit](../../reviews/histogram-constants.md#self-audit-of-the-upper-bound-from-hull-contacts)
  lists the numerical cross-checks. The [supporting-slope calculation](../../notes/brownian-constant.md#3l-integrating-the-supporting-slopes)
  gives a separate statistical endpoint of $0.237763$ and awaits review.

## Verify the bounds

With Node.js, a C++17 compiler with OpenMP (`g++` by default) and [uv](https://docs.astral.sh/uv/) installed, run
this from the repository root.

```sh
uv run oracle/sim/constc/verify.py
```

uv installs `python-flint==0.9.0` in an isolated environment. Use
`uv run --no-cache oracle/sim/constc/verify.py` for a fresh environment
or a read-only cache. With the pinned package already installed, run
`python3 oracle/sim/constc/verify.py` directly. Keep assertions enabled.

Allow 15 to 25 minutes for the [verifier](verify.py) on four CPU cores
(tested with Python 3.12 and Node.js 24). Each run uses a fresh Python
bytecode cache and needs no simulation files. It prints each stage and
stops with a nonzero exit status at the first failure. Check for
`All numerical certificates passed` at the end.

* [The chord calculation](chord.py) checks the mean height used in the
  three shift tests. The two-time comparison supplies the lower bound on $C$.
* [Excursions](excursion.py) supply the two cost bounds for the
  [first split](split.py). [The second split](children.js) returns integer
  credits. Python checks the common scale $h=13/8$, the rounding of the
  constants involving $\pi$ and the combined cost using exact fractions.
* [The chain calculation](chain.py) uses the sharper [noise estimate](excursion.py) and a
  [sharper cubic estimate](longgap.py) at $h=7/4$. The [kernel test](test_longgap.py)
  compares the factorization in (30) with direct numerical integration.
  Run it with `uv run oracle/sim/constc/test_longgap.py`.
  The chain calculation computes moment tables with Arb and [integrates](chain.cpp)
  five levels of splits. Set `CXX` to choose the compiler or `OMP_NUM_THREADS`
  to change the default of four workers. Run this stage by itself with
  `uv run oracle/sim/constc/chain.py`. The [cross-check](test_chain.py)
  runs the compiled integrator on synthetic moments and compares it with
  direct polynomial integration at all five depths. It also checks how
  the lower sums change with mesh size for one split and two nested
  splits with zero excursion remainders. Run it with
  `uv run oracle/sim/constc/test_chain.py`.
* [The tracking calculation](tracking.js) checks the gain from a finite
  set of piecewise linear tests. Python rounds the Gaussian rewards
  down with Arb and combines the integer result with the upper bound on $C$.
* The lower bounds from grid tests use that upper bound on $C$. [The arithmetic check](bound.py)
  verifies the bounds on $\gamma$, recomputes the corollary with the rounded
  grid estimates and checks the sample-size factor. The fitted risk comparison
  assumes the [separate bound on $K_*$](../../notes/homogeneous-gap.md).

Running an individual script checks its step assuming its inputs.
The full run checks the numerical implications of the written arguments.
It does not review those arguments or build Lean.
Run `python3 oracle/sim/constc/test_verify.py` for fast tests of the
handoffs and an independent rational interpolation check of (23) in
section 3j. Run `python3 oracle/check_entries.py` to check the entries.

## Replay the supporting-slope test

**Simulation.** Under independent uniform seed words the [one-sided
test](../../notes/brownian-constant.md#a-statistical-test-with-integer-credits)
has error probability at most $10^{-12}$. No independent referee has
checked it. No human has read this proof. The deterministic verifier
above checks the cost inputs from sections 3b and 3n.

With uv and g++ supporting OpenMP on a little-endian machine, run

```sh
uv run oracle/sim/constc/hull.py
uv run oracle/sim/constc/test_hull.py
```

[The driver](hull.py) compiles the [interval calculation](hull.cpp)
in a temporary directory and reads the [recorded seed](hull-seed.bin).
It uses four threads by default. Expect a saving of at least $0.085556$
at the stated confidence. The same draw gives both statistical endpoints.

| Cost inputs | Exact endpoint | Rounded up |
|---|---|---|
| Original section 3b bounds | $17852749/75000000$ | $0.238037$ |
| Sharper noise and cubic bounds from sections 3b and 3n | $213986689/900000000$ | $0.237763$ |

The [second command](test_hull.py) checks the product rounding and
the endpoint arithmetic, then compares the first 1,024 paths with
a separate direct calculation. Neither command changes the
deterministic certificate.

## Replay the simulations

The following commands use NumPy and Node.js. They leave the stored data intact.

```sh
python3 oracle/sim/constc/precision.py
python3 oracle/sim/constc/bracket.py
python3 oracle/sim/constc/test_precision.py
python3 oracle/sim/constc/ranges.py
node oracle/sim/constc/pilot.js
```

[The pilot](pilot.js) separately replays one approximate path at 256
cells per unit, duration 12,000 and seed 921. At $h=1.75$ the two-level
heuristic costs about $0.23948$. It uses a child quartic candidate,
approximate within-cell minima and only complete gaps. Its output and
the lower hull comparison are **Simulation** only.

## Programs

The original point-grid runs are summarized in `constc.txt`.

| File | Content |
|---|---|
| `adapt.cpp` | optimal chains on the meshes $2^{-5},\dots,2^{-21}$ of one Brownian path, by adaptive refinement |
| `analyze.py` | means over the paths of one set of runs |
| `combine.py` | two level estimate from all runs, both routes, all fits of section 3 |
| `check_small.py` | `adapt` against all $2^{13}$ partitions of 40 short paths |
| `tol.py` | `adapt` with two tolerances on the same paths, and against the optimum over all mesh points |
| [`verify.py`](verify.py) | Run all numerical certificates in dependency order |
| [`tracking.js`](tracking.js) | Integer value iteration for [Proposition 12](../../notes/constant-c.md#an-explicit-gap-below-the-upper-bound) with rewards supplied by `verify.py` |
| [`bound.py`](bound.py) | Shared rounding thresholds and exact arithmetic for section 4 and the smoothing bounds for $C$ |
| `chord.py` | [Lower bounds for $C$, sections 3c and 3f](../../notes/brownian-constant.md) |
| `curvature.py` | [Lower bound with variable curvature, section 3g](../../notes/brownian-constant.md#3g-choosing-curvature-after-seeing-the-path) |
| `conditional_shift.py` | [Conditional shift, section 3h](../../notes/brownian-constant.md#3h-conditioning-and-shifting-the-chord) and [Proposition 11](../../notes/constant-c.md#a-bounded-test-for-the-slope-changes). Uses the mean height from section 3f and the upper bound from section 3e |
| `second_order.py` | [Second derivative of the chord height, section 3i](../../notes/brownian-constant.md#3i-a-second-derivative-from-moving-contacts) and both grid tests, [original](../../notes/constant-c.md#using-the-second-derivative) and [averaged](../../notes/constant-c.md#averaging-the-bounded-test). Uses the mean height from section 3f and the upper bound from section 3m |
| `bin_test.py` | [Bin test, section 3j](../../notes/brownian-constant.md#3j-a-test-using-both-ends-of-the-bin) and [two-time comparison, section 3k](../../notes/brownian-constant.md#3k-comparing-two-times). Uses the mean height from `chord.py` and the interpolation routines in `conditional_shift.py` and `second_order.py` |
| `excursion.py` | interval proof of the [excursion upper bound for $C$, section 3b](../../notes/brownian-constant.md). Run `python3 excursion.py` with `python-flint==0.9.0` |
| `split.py` | [Upper bound for $C$ with one extra knot, section 3d](../../notes/brownian-constant.md). Run `python3 split.py` after `excursion.py` with the same dependency |
| `children.js` | [Upper bound with two levels of splits, section 3e](../../notes/brownian-constant.md). Run `node children.js` after both Python upper bound scripts |
| [`hull.py`](hull.py), [`hull.cpp`](hull.cpp) | [Statistical test, section 3l](../../notes/brownian-constant.md#3l-integrating-the-supporting-slopes), using the recorded seed |
| [`chain.py`](chain.py), [`chain.cpp`](chain.cpp) | [Deterministic upper bound, section 3m](../../notes/brownian-constant.md#3m-following-one-chain-of-hull-contacts), using the estimates from sections 3b and 3n |
| [`longgap.py`](longgap.py) | [Long gaps, section 3n](../../notes/brownian-constant.md#3n-an-upper-estimate-for-the-long-gaps). Called by `excursion.py` |
| `pilot.js` | Simulation of the quartic and lower hull rules on the same path. Run `node pilot.js` |

Build: `g++ -O3 -march=native -ffast-math -fopenmp-simd adapt.cpp -o adapt`.

Runs, each with one core. DIR is any directory for the raw output (20 MB, not kept here).

| Command | Paths done | Time |
|---|--:|--:|
| `adapt 5 12 106 SEED 100000 > DIR/run12_SEED.txt`, seeds 201, 202 | 1372, 1337 | 700 s |
| `adapt 5 15 106 SEED 100000 > DIR/run15_SEED.txt`, seeds 401, 402 | 375, 380 | 1500 s |
| `adapt 5 18 106 SEED 100000 > DIR/run18_SEED.txt`, seeds 101, 102 | 80, 81 | 2400 s |
| `adapt 5 21 56 SEED 100000 > DIR/run21_SEED.txt`, seeds 301, 302 | 18, 17 | 3000 s |

The runs were stopped by time. Use the number of paths in place of 100000 to repeat them. The random numbers depend on the C++ library. Then `python3 combine.py DIR`.

Tolerances: `adapt 5 11 26 71 200 4 1 1 .5 > A` and `adapt 5 11 26 71 200 10 4 1 1.5 > B`, stopped after 270 s, then `python3 tol.py A B`. Small paths: `python3 check_small.py ./adapt`.

One output line of `adapt` is one path and one mesh $r=2^j$: seed, path, $j$, number of points used, bias, noise, bins, $\beta(r)$, sign changes of the kinks, then for $q=0,\dots,12$ the net kinks $\beta_\rho(r)$ with $\rho=2^{-q}$, then for the same $q$ the share of the length in bins shorter than $\rho$, then the longest bin. All but the last are per unit length in the window $[3,\ell-3]$.

## Fine-grid study

From the repository root use `python3 oracle/sim/constc/test_precision.py`
to check both stored studies in one command. The [tests](test_precision.py)
repeat the primary estimate from its components and independently
multiply the confidence factors with 50 decimal digits. Use
[precision.py](precision.py) for forecasts and paired errors, and
[bracket.py](bracket.py) for the [5,104 boundary costs](bracket.csv.gz)
and their implications. The coverage argument assumes exact independent
Brownian paths, exact ranges and exact minimization. The generator
uses pseudorandom normals, truncated series and floating-point arithmetic.

From this directory, run the first three commands below with
Python 3.10 or newer and NumPy. Only the regeneration commands require
a C++17 compiler with OpenMP. Use a fresh output directory to force a
new run. An interrupted run can reuse complete batches in that directory.

```sh
python3 precision.py
python3 bracket.py
python3 test_precision.py
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp precision.cpp -o /tmp/precision
/tmp/precision --check
OMP_NUM_THREADS=4 python3 precision.py /tmp/precision /tmp/study
OMP_NUM_THREADS=4 python3 bracket.py /tmp/precision /tmp/study
```

Allow several hours on four cores for full regeneration. The scripts
sort rows independently of scheduling. Use the same C++ standard library
to reproduce the normal generator. The primary study used the pinned
solver in `c0e8fca1`. The long base used the joint solver in `f5de8732`,
and subsequent paired batches used the faster cutoff in `e0a5abc3`.
The latter starts the search with an explicit feasible partition.

The [slope sweep](precision.cpp) checks both boundary conditions against
exhaustive minimization, checks pinned costs and variation against the
older optimizer and checks time reversal. The check also covers all
93,312 five-cell cases from the [independent review](../../reviews/histogram-constants.md#paired-confidence-limits-and-slope-sweep). In [precision.csv.gz](precision.csv.gz)
each seed identifies a path at finest resolution `R`. Each row uses its
first `T` units at resolution `r`. The convention for `cost`, `beta` and
`central` is as below. The `anchor` column is the same cost statistic on
the ordinary point grid at 16. The full-window costs per unit are
`pinned` and `free`, with zero for `free` when it was not computed.
The [analysis checks](test_precision.py) exercise the pairing, repeated
final increment and shared error in the forecasts.

## Continuous heights in each cell

[Route 3](../../notes/constant-c.md#route-3-optimize-over-the-entire-range-of-each-cell)
estimates both constants. From this directory, run the following to
read the stored paths, check the arithmetic and test the solver.

```sh
python3 ranges.py
python3 bound.py
g++ -O3 -march=native -fopenmp ranges.cpp -o ranges
./ranges --check
```

To regenerate [ranges.csv.gz](ranges.csv.gz), run
`OMP_NUM_THREADS=4 python3 ranges.py ./ranges` in this directory.
This replaces that file. The original runs took about eight minutes
on four cores with GCC and libstdc++. The normal generator depends on
the C++ library. Each path has its own seed. Output order from the
solver depends on scheduling, so the Python script sorts before saving.

The arguments of `ranges` are the number of paths, starting seed,
duration, finest resolution and coarsest resolution. Resolutions are
powers of two. A path is generated at the finest level and the
coarser range uses both extremes over each group of fine cells.
The solver uses all predecessor times. The [analysis](ranges.py)
lists the five runs and combines paired differences and independent
replicates. It uses the first four rows of
[the grid experiment](../placement/multilevel.txt) as a control variate.

In the CSV, `seed,T,r` identify a row. `cost` is the increment in pinned
optimum from time 10 to time T per unit of duration. `difference`
subtracts the same quantity for the point grid with 16 cells per unit.
`beta` and `central` are total slope variation per unit of duration after
trimming 5 and 10 units from each end. `pinned` uses the full duration
and `longest` gives the longest straight segment between successive
states, including any collinear knots in that segment.
