# The constant c

Programs for [constant-c.md](../../notes/constant-c.md). The original point-grid runs are summarized in `constc.txt`.

| File | Content |
|---|---|
| `adapt.cpp` | optimal chains on the meshes $2^{-5},\dots,2^{-21}$ of one Brownian path, by adaptive refinement |
| `analyze.py` | means over the paths of one set of runs |
| `combine.py` | two level estimate from all runs, both routes, all fits of section 3 |
| `check_small.py` | `adapt` against all $2^{13}$ partitions of 40 short paths |
| `tol.py` | `adapt` with two tolerances on the same paths, and against the optimum over all mesh points |
| `bound.py` | arithmetic for section 4 and the smoothing bounds for $C$ |
| `chord.py` | [Parabolic lower bound for $C$, section 3c](../../notes/brownian-constant.md). Run `python3 chord.py` with `python-flint==0.9.0` before using the last line of `bound.py` |
| `excursion.py` | interval proof of the [excursion upper bound for $C$, section 3b](../../notes/brownian-constant.md). Run `python3 excursion.py` with `python-flint==0.9.0` |
| `split.py` | [Upper bound for $C$ with one extra knot, section 3d](../../notes/brownian-constant.md). Run `python3 split.py` after `excursion.py` with the same dependency |
| `children.js` | [Upper bound with two levels of splits, section 3e](../../notes/brownian-constant.md). Run `node children.js` after both Python upper bound scripts |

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
