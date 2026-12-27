# Adaptive one-branch experiment

The [lower-score construction](../../../notes/cart-branch.md) follows a uniform location in one long CART tree. A shared dyadic Brownian path supplies all searches, including both children used to improve a charge. The stored midpoint of a cell never changes. This matters when a later search revisits part of an earlier window.

## Floating-point pilot

[branch.cpp](branch.cpp) searches the entire possible middle half, removing cells by the two witness tests. At the last dyadic depth it takes the hull of the surviving cells intersected with the outer search range. It gives up if the input length ratio exceeds 1.02, no enclosure remains, the location hull exceeds 0.001 times the lower length, or the midpoint budget runs out. An unresolved child supplies zero saving. Descent stops at an unresolved path node or an ambiguous turn. The location is represented by a uniform tick cell, with integer endpoints on a grid of $2^{61}$ ticks spanning the root.

The [four pilot rows](pilot.csv) use 4,096 trials per row with distinct seeds across rows, an absolute band constant of 3.6, depth 61, and at most 250,000 midpoint draws per trial. The table shows the mean after clipping each branch at 8, with Monte Carlo standard errors. The first column of scores uses no child savings.

| $\log_2 R$ | Base | With child savings | SE | Mean midpoint draws |
|---:|---:|---:|---:|---:|
| 20 | 3.074 | 3.183 | 0.026 | 49,254 |
| 20.25 | 3.072 | 3.183 | 0.026 | 49,731 |
| 20.5 | 3.128 | 3.233 | 0.026 | 50,232 |
| 20.75 | 3.093 | 3.195 | 0.026 | 50,470 |

In the CSV, `avg_charged` counts contributing nodes per trial, `searches` and `unresolved` are counts over node searches, and `exhausted` and `zero` count trials reaching the midpoint budget and returning a zero score, respectively. Every trial is included. In particular a trial stopped early can retain earlier charges.

Reproduce from this directory with GCC and libstdc++.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic branch.cpp -o /tmp/branch
/tmp/branch 20    4096 21763
/tmp/branch 20.25 4096 21764
/tmp/branch 20.5  4096 21765
/tmp/branch 20.75 4096 21766
```

Optional arguments after the seed set the depth and midpoint budget. These runs use `std::normal_distribution`, binary64 and ordinary rounding. Neither the intervals nor the RNG are certified. The band allowance in the paper argument controls unobserved Brownian motion under ideal sampling. It does not include rounding, Monte Carlo uncertainty or variation between lengths.

## Separate test at the first grid site

The [fixed-length test](../../../notes/cart-anchor.md) uses $R=2^{20}$, 16,384 fresh trials, depth 61 and at most 250,000 midpoint samples per trial. The `ANCHOR` build has a separate input sampler and explicit numerical padding. The assumptions on random bits and floating point in that note are part of the statistical interpretation.

For a fresh run on Linux, from this directory, use the following commands. The original build used GCC 14.2.0 on x86-64. Do not enable fast math.

```sh
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off -DANCHOR branch.cpp -o /tmp/anchor
for i in 0 1 2 3; do
  /tmp/anchor 4096 > "/tmp/cart-anchor-$i.csv" &
done
wait
cat /tmp/cart-anchor-{0,1,2,3}.csv > /tmp/cart-anchor.csv
python3 check.py /tmp/cart-anchor.csv
```

The five columns in the headerless records are the integer lower score in ten-thousandths, midpoint count, unresolved node count, exhaustion flag and ambiguous random proposal flag. Ambiguity gives a zero score. The checker requires the fixed sample count and performs the product comparison using integers. Its log output is for inspection only.

Each run uses fresh `getrandom` input. The score records permit rechecking the decision. They do not allow reconstruction of the paths, since raw random words are not stored. A further run is a separate experiment. Repeating until rejection would invalidate the fixed-test error guarantee.

### Recorded decision

Check [anchor.csv](../recovery/README.md#lost-files) (lost) without generating new randomness.

```sh
python3 check.py anchor.csv
```

The 16,384 records sum to 516,881,200 score units. The mean lower score was 3.154792, with five budget exhaustions and no ambiguous proposals. The product exceeded the fixed threshold of 10,000 (log product 16.416374). This concerns $R=2^{20}$ only. See [interpretation and limits](../../../notes/cart-anchor.md#4-observed-result-and-limits).

## Sweeping length intervals

The [shared-path calculation](../../../notes/cart-sweep.md) applies one search to many neighboring lengths. [search.h](search.h) contains the search used by both executables. [sweep.cpp](sweep.cpp) bisects groups of slabs at competing peaks and reuses the active time cells. A search that has more than 1024 active cells may give up. Adjacent successful groups with a combined cut hull of at most one million ticks are merged by taking conservative bounds. Neither heuristic is used as a mathematical exclusion rule.

A slab with index $i$ includes both endpoints of $[2^{20}+256i,2^{20}+256(i+1)]$. The executable emits one headerless row per trial with seven counters followed by an integer lower score in ten-thousandths per slab in increasing order. The counters give midpoint draws, calls to the search including retries, parameter bisections, merges, unresolved searches, exhaustion flag and ambiguous sampler flag. An unresolved node can affect several slab scores.

### Whole-octave pilot

The arguments are first slab, exclusive end index, number of trials, shared midpoint budget and seed. In this directory on x86-64 with GCC 14.2.0 and libstdc++, run

```sh
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off -march=native sweep.cpp -o /tmp/sweep
for seed in 5301 5302 5303; do
  /tmp/sweep 0 4096 192 500000 "$seed" > "/tmp/sweep-$seed.csv" &
done
wait
python3 check_sweep.py --pilot /tmp/sweep-530{1,2,3}.csv
```

The 576 paths used a mean 139,410.80 midpoint draws and a maximum of 223,196. Each path averaged 354.38 parameter bisections and 307.43 merges. No path exhausted the budget. The smallest sample mean was 3.131288 at slab 4063, the largest 3.339529. The largest individual standard error was 0.074995. The slabs are correlated. This is an ordinary floating-point pilot with no statistical decision.

The following regression covers two known changes of winner on piecewise linear paths. With a change between opposite signs, the separate bounds for $H$ and $S-H$ also lose a neighboring slab.

```sh
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off test_sweep.cpp -o /tmp/test-sweep
/tmp/test-sweep
```

### Fixed test over the first 128 slabs

The guarded build fixes the first 128 slabs and uses the same Linux sampler and 250,000-draw budget as the anchor. All 128 products must reach 10,000. See the [joint test and numerical assumptions](../../../notes/cart-sweep.md#4-joint-decision).

For a **new** 16,384-trial experiment use

```sh
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off -march=native -DANCHOR sweep.cpp -o /tmp/sweep-rounded
for i in 0 1 2 3; do
  /tmp/sweep-rounded 4096 > "/tmp/sweep-rounded-$i.csv" &
done
wait
python3 check_sweep.py --pack /tmp/new-sweep.csv.gz /tmp/sweep-rounded-{0,1,2,3}.csv
```

[check_sweep.py](check_sweep.py) validates all rows and compares the integer products exactly. With `--pack` it also writes a new gzip archive. The archived rows contain the seven counters, the first integer score and 127 successive differences of scores. Cumulative sums recover all 128 integer scores. The original random bits are not stored. Repeated attempts until rejection would invalidate the specified test.

### Recorded interval decision

Replay the decision from the [compressed integer records](../recovery/README.md#lost-files) (lost) without generating new randomness.

```sh
python3 check_sweep.py sweep.csv.gz
```

The recorded run gave 128 passes out of 128. The smallest product and smallest mean were both at zero-based index 2. Its 16,384 scores sum to 519,130,818 units. The log product was 22.497462. All 2,097,152 integer scores were checked against the original output after packing. See [scope of the result](../../../notes/cart-sweep.md#6-recorded-result-and-remaining-scope).

## Covering the remaining 3968 slabs

Compile with `-DPEAKS` to use [peaks.h](peaks.h). Each node first searches for all competing peaks on the common path. An approximate upper envelope of signed lines picks witnesses for parts of the drift range. Every exclusion still needs an interval bound. A second pass assigns surviving peaks to slabs. Different histories may share a child search when the hulls of their endpoints are sufficiently narrow. The original bisection search handles failed scans and unresolved runs longer than two slabs.

The seven leading columns have the same order as before. Calls include scans and fallback searches. Bisections and merges count scale subdivisions and recombinations, including those after time refinement. The unresolved count includes provisionally unresolved pieces before fallback. A scan may bisect or abandon many pieces, so these counts can exceed the number of calls. The last two flags retain their meaning.

### Reproduce the pilot and regressions

```sh
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off -march=native -DPEAKS sweep.cpp -o /tmp/peaks
for seed in 8751 8752 8753; do
  /tmp/peaks 128 4096 256 250000 "$seed" > "/tmp/peaks-$seed.csv" &
done
wait
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off -DPEAKS test_sweep.cpp -o /tmp/test-peaks
/tmp/test-peaks
```

This floating-point pilot averaged 3.197105 over 768 paths and 3968 slabs. Individual slab means ranged from 3.082708 to 3.281070, with marginal standard errors up to 0.0641. Mean midpoint count was 100,619. No path exhausted the budget. In the two deterministic tests only the slab containing the switch was unresolved, including the change between opposite signs.

The accelerated regression also compares the new enclosures with the original single-parameter search on the same path. It tests the two endpoints and midpoint of every resolved piece at 216 seeded nodes over nine root sizes. The location, path-value and squared-noise intervals overlapped on all 1,062 comparisons. There were 124 unresolved slabs in total across these nodes. These checks can detect contradictions but cannot certify either implementation.

### Fresh guarded experiment

The `-DANCHOR -DPEAKS` build fixes the index range to 128 through 4095 inclusive. Use fresh files in an empty directory. The earlier 128-slab test stays fixed. The first look uses four batches of 4096 fresh paths. Require every remaining product to reach 20,000. If needed the only further look uses 32,768 paths in total, combining the first four batches with four more and requiring the same threshold. Never replace a failed batch.

```sh
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off -march=native -DPEAKS -DANCHOR sweep.cpp -o /tmp/peaks-guarded
for i in 0 1 2 3; do
  /tmp/peaks-guarded 4096 > "/tmp/tail-$i.csv" &
done
wait
```

Keep the original worker order and all rows, including zeros. A new run has its own statistical interpretation.

Check the pilot using `python3 check_sweep.py --tail --pilot /tmp/peaks-{8751,8752,8753}.csv`. To check and save the first look from a fresh guarded run, use

```sh
python3 check_sweep.py --tail --pack /tmp/tail.csv.gz /tmp/tail-{0,1,2,3}.csv
```

Only if the first look fails, use `--tail --second` with **all eight** batches in order, or the first archive followed by batches four through seven. The same first-difference CSV format as the original interval test stores all scores. Do not mix pilot and guarded records. Run `python3 -m unittest test_check_sweep.py` for the checker regressions.

### Integer verification

For efficiency the [checker](check_sweep.py) accumulates integer lower and upper bounds for $10^{30} Q$ in blocks of 64 factors. A block's numerator and denominator $n,d$ are exact products. Starting at $l=h=10^{30}$, update

$$
 l\gets\lfloor l\,n/d\rfloor,\qquad h\gets\lceil h\,n/d\rceil .
$$

Both updates preserve the enclosure because the block multiplier is positive. If the interval straddles the decision threshold the checker multiplies the entire column exactly. It also computes the full product of every column whose lower endpoint is at most the smallest upper endpoint, so the identified minimum is exact. Only the diagnostic log and the decimal summaries use floating point. [CartPeaks.lean](../../../lean/HaarRisk/CartPeaks.lean) proves the integer update and the conditional statistical rule.

### Recorded octave decision

Replay the two prespecified rules on the [first 128 slabs](../recovery/README.md#lost-files) (lost) and the [other 3968 slabs](../recovery/README.md#lost-files) (lost) from this directory.

```sh
python3 check_sweep.py sweep.csv.gz
python3 check_sweep.py --tail tail.csv.gz
```

All 128 and all 3968 products passed. The second part passed at the first look on 16,384 paths. No second look was taken. Slab 3572 had the lowest mean (3.157071) and the smallest product (floor 24,477,464, log 17.013263). A separate check using GMP multiplied the full integer numerators of all 3968 columns and verified equality of all 65,011,712 archived scores with the raw output. The SHA-256 of `tail.csv.gz` is `d617773c168969a5f67389719be8aa005104c51db47630fdb247f83d28bc50e3`.

See [the joint test](../../../notes/cart-peaks.md) for the error guarantee and the remaining mathematical assumptions.

### Checks without drawing new paths

From this directory run

```sh
python3 audit_bounds.py
python3 -m unittest test_check_sweep.py
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off -DANCHOR test_sweep.cpp -o /tmp/test-guarded
/tmp/test-guarded
g++ -std=c++17 -Wall -Wextra -Werror -pedantic -O3 -ffp-contract=off -DANCHOR -DPEAKS test_sweep.cpp -o /tmp/test-guarded-peaks
/tmp/test-guarded-peaks
```

The [rational arithmetic checks](audit_bounds.py) cover scalar inequalities from the sampling, localization and alignment arguments. Roots are bracketed with integer square roots and positive exponential series are truncated from below. See [the audit](../../../notes/cart-audit.md) for the assumptions behind them.

Both `ANCHOR` fixtures run the padded interval code on synthetic paths with the winner changing within the octave. A fixed word buffer supplies zero innovations after the specified sites, with fewer possible draws than words. The search uses a smaller depth and length here. A separate midpoint-split example compares the guarded prices against a long-double calculation on every slab, including the two changes in child savings and the cap at the parent noise. These are regressions, with no statistical interpretation. The unguarded builds above retain the original deeper fixtures and seeded comparisons.
