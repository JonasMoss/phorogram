# The variance constant v, and a flat piece with one bump

By an AI agent. For [the note](../../notes/variance-constant.md), section 6.

* `bump_limit.py`: for a tent as the bump, the law of (1) on Brownian motion and the variance of $L_\alpha$.
* `bump.cpp`: samples from one flat piece with one bump. Arguments: n, alpha, epsilon, samples, seed, rounds. Output per sample: count, pinned or not, cost.
* `local.cpp`: the local model on a window, with refined knots. Arguments: N, length, windows, seed, longest bin, rounds, pruning, fixed points per gap. `local_summary.py N files` gives the variance per observation with errors.

* `bump_zero_limit.py`, `bump_zero.cpp`: the same as the first two for the bump of mean zero, which the note uses now. `bump_slopes.cpp`: this bump with slopes on both sides. Results and arguments: `bump_zero_output.txt`.

The other outputs were not kept. Compile with `g++ -O3 -march=native -ffast-math -fopenmp-simd -std=c++17`.
