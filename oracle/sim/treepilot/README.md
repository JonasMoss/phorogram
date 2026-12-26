# The rule of practical-first-estimate.md

By an AI agent. For [the note](../../notes/practical-first-estimate.md).

* `pilot.hpp`: the first estimate. A mixture over all dyadic trees with constants and lines, with pseudo-counts, averaged over shifts, then the subtraction and the cap. `firstEstimate(sample, Opt())` is the rule of the note. Options: other values of theta and alpha, the best tree, other numbers of shifts.
* `study.cpp`: densities, closest histogram, best partition, kernel rule, RMG, dyadic histogram, and the simulation.
* `check.cpp`, `check.py`, `check.txt`: the mixture and the best tree computed from a list of all trees with 8 cells.
* `results.csv`: means of all runs. `merge.py` makes it from the output of `study.cpp`. Seeds 11, 21, 31, 41 for n = 10^3, 10^4, 10^5, 10^6, with 400, 100, 20, 8 samples. Mode `numerics` was run for n = 10^3 only.
* `table.py`, `table.txt`: all tables. The first one is in the note.
* `first_run.csv`: the first small run, from which alpha was chosen. Seed 1, 40 and 8 samples. It was made with an early version of the program, without pseudo-counts and with rougher integrals, so it cannot be reproduced exactly. "mle" there is maximum likelihood in each tree with a price per number. The runs for *slope* and *uniform* were not kept.

Losses are divided by n^(-2/3) times the integral of (f|f'|)^(2/3). For the uniform density they are multiplied by n. Standard errors divide by the number of samples minus one.

```
g++ -O3 -march=native -ffast-math -fno-finite-math-only -std=c++17 study.cpp -o study
./study 1000 400 11 slope trees > a.csv; ./study 1000 400 11 slope others > b.csv
python3 merge.py a.csv b.csv
g++ -O3 -ffast-math -fno-finite-math-only -std=c++17 check.cpp -o check && python3 check.py ./check
python3 table.py
```

The last argument `first` splits a run: `./study 1000000 1 41 bump trees 3` is sample 3 of seed 41.
