# Averages over dyadic trees as a first estimate

By an AI agent. For [the note](../../notes/practical-first-estimate.md).

* `pilot.hpp`: the first estimate. Exponential weights over all dyadic trees with constants and lines, or the best tree with a price, averaged over shifts of the grid.
* `study.cpp`: densities, closest histogram, best partition, kernel rule, RMG, and the simulation. Arguments: `n samples seed density [mode]`.
* `check.cpp`, `check.py`, `check.txt`: the same estimate computed from a list of all trees in two small examples.
* `results.csv`: main table. Seeds 11, 21, 31, 41 for n = 10^3, 10^4, 10^5, 10^6, with 400, 100, 20, 8 samples. The rows with 16384 steps are from mode `oracle`, on the same samples.
* `numerics.csv`: mode `numerics`, seed 51. The cap, finer blocks for lines, 4 and 64 shifts.
* `first_run.csv`: mode `dev`, seed 1, 40 and 8 samples. It was made with an earlier version of `pilot.hpp` (a rougher integral for more than 40 observations, and one kind of prior at nodes that are cut off by 0 or 1), so it cannot be reproduced exactly. The runs for *slope* and *uniform* were not kept.
* `table.py`, `table.txt`: the tables of the note.

Losses are divided by n^(-2/3) times the integral of (f|f'|)^(2/3). For the uniform density they are multiplied by n. Standard errors divide by the number of samples minus one.

```
g++ -O3 -march=native -ffast-math -fno-finite-math-only -std=c++17 study.cpp -o study
./study 1000 400 11 slope > out.csv
g++ -O3 -ffast-math -fno-finite-math-only -std=c++17 check.cpp -o check && python3 check.py ./check
python3 table.py
```
