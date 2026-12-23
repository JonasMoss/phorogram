# Linear-time histogram study

[Findings and numerical audit](../../notes/linear-time-benchmarks.md) ·
[Compact proof](../../notes/linear-time-sharp.md) ·
[Whole-line argument](../../notes/linear-time-line.md) ·
[Pilot comparison and handoff](../../notes/handoff-pilot-menus.md)

## Fit on [0,1]

From this directory in Python with NumPy,

```python
import numpy as np
from fit import fit
from certificate import certify

x = np.random.default_rng(17).beta(2., 4., size=500)
a = fit(x)                         # original resolution
b = fit(x, multiplier=4)           # four times both resolutions
print(b.edges, b.heights)
check = certify(x, multiplier=4)
print(check.cv_regret, check.path_regret, check.squared_distance)
```

The input is a nonempty vector in $[0,1)$. The returned `loss` scores the
histogram against the fitted pilot. It does not use the true density.
The optional certificate recomputes the entire optimization over the rationals
for the actual binary64 inputs. For exact output use `check.path` divided by
its last entry and `check.heights`. These heights are fractions. Different
paths with zero regret are ties. The distance includes edge and height
rounding in the returned histogram. There is no linear bit-cost guarantee
for the certificate.

## Fit on the real line

Run these commands from `oracle/` with a C++17 compiler and base R. The
preprocessor option neutralizes the Windows export annotation on Linux.

```sh
mkdir -p ../.lake
g++ -std=c++17 -O3 -fPIC -shared '-D__declspec(x)=' sim/whole/paths.cpp \
    sim/linear_time/spline.cpp -o ../.lake/linear_spline.so
```

In R from the same directory,

```r
dyn.load("../.lake/linear_spline.so")
source("sim/linear_time/spline.R")
set.seed(9)
h <- spline_hist(rcauchy(1000))
sum(h$core$count) + sum(h$tail$count)
u <- spline_hist(rbeta(500, 2, 4), domain="unit", wide=TRUE, resolution=4)
```

`wide` adds two dyadic spline levels. `resolution` multiplies the number
of histogram cells. The whole-line version optimizes inside the expanding
core and represents only occupied exterior bins. The core uses fixed
location zero and unit scale one. As in the original implementation,
`line_grid` raises an error if a tail index exceeds the safe range, or
if two consecutive tail edges coincide in double precision. For benchmark
scoring only we use the paper's `eval_grid` with its specific far-outlier
treatment. The Python certificate applies to the compact rule only.

## Reproduce the experiments

Use the same working directory `oracle/`. For the archived paired means and
standard errors only, run `Rscript sim/linear_time/report.R --archive`.
It reads [stored spline trials](runs/), the repository's archived unit
audit and the Berlinet–Devroye studies. The six bounded cases in the old
audit use `Fancy` for `bin_scale_hist`. Each standard error uses the sample
standard deviation of $L_1-r L_2$ divided by $\sqrt{N}\,\bar L_2$, where
$r=\bar L_1/\bar L_2$ and $N$ is the replicate count. Medians are over the
fixed densities.

For the full run, first compile the library above. The simulation uses
the R generators and paired trials from the existing repository. It
requires no external histogram packages.

```sh
export OPENBLAS_NUM_THREADS=1
lib=../.lake/linear_spline.so
Rscript sim/linear_time/validate.R "$lib"
Rscript sim/linear_time/study.R "$lib" 2
Rscript sim/linear_time/report.R
Rscript sim/linear_time/holdout.R "$lib"
python3 -B sim/linear_time/check.py
python3 -B sim/linear_time/audit.py
python3 -B sim/linear_time/crosscheck.py
python3 -B sim/linear_time/figure.py
```

* `validate.R` checks the fast spline scores, integrals and path objectives
  against dense solves, direct ordered pairs, quadrature and unpruned
  minimization on 32 cases. It writes the first ten binary64 samples in each
  compact setting under `../.lake/spline-study/` for `audit.py`.
* `study.R` takes the worker count and an optional replicate cap. It writes
  trial records under `../.lake/spline-study/`. A capped run is a smoke test.
  `report.R` requires the full results. It checks all 53,000 line oracles.
  The first and last compact BR losses are also checked in each setting
  during simulation. The stored trial files were generated with R 4.5.0.
* `holdout.R` runs the separate paired threshold study. `figure.py`
  uses Matplotlib. `check.py` and `audit.py` need only NumPy and the Python
  standard library. `audit.py` begins with exact dense leave-one-out refits
  and exhaustive partitions for small samples. The cross-check script scores
  the 480 Python fits with the same R loss function as the original unit audit.
* From `oracle/`, run `node sim/linear_time/pilots.mjs` with base R and
  Node.js 18 or newer for the five-pilot comparison. This regenerates the
  four `pilot-*.csv` files and checks the spline results against `holdout.csv`.
* Run the Lean checks from the **repository root** with the pinned toolchain
  and mathlib cache. The last three check additional results separately from
  the original compact proof.

```sh
python3 oracle/lean/LinearTime/check.py
lake env lean oracle/lean/LinearStudy/Core.lean
lake env lean oracle/lean/LinearStudy/Waves.lean
lake env lean oracle/lean/LinearStudy/Half.lean
```
