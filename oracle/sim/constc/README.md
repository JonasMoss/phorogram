# The constant c

Programs for [constant-c.md](../../notes/constant-c.md). Output of all of them: `constc.txt`.

| File | Content |
|---|---|
| `adapt.cpp` | optimal chains on the meshes $2^{-5},\dots,2^{-21}$ of one Brownian path, by adaptive refinement |
| `analyze.py` | means over the paths of one set of runs |
| `combine.py` | two level estimate from all runs, both routes, all fits of section 3 |
| `check_small.py` | `adapt` against all $2^{13}$ partitions of 40 short paths |
| `tol.py` | `adapt` with two tolerances on the same paths, and against the optimum over all mesh points |
| `bound.py` | the proved bounds of section 4, rational arithmetic |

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
