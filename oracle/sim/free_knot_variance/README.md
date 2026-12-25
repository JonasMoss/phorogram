# Variance of the bin count, with free knots

The table in section 9 of [tame-variance-soft.md](../../notes/tame-variance-soft.md). By an AI agent.

* `exact.cpp`: best histograms of Poisson samples by dynamic programming. The places for free knots are refined in rounds, there is no fixed grid. `g++ -O2 -o exact exact.cpp`, then `./exact lin 300 100 4 0.3 12 1 1`: density, n, samples, places per unit at the start, tolerance, rounds, 1 for the greatest count or 0 for the least, seed. A ninth argument compares with a finer run.
* `unif.py`: the uniform density, by its exact formula. The rows `unif` in `runs.txt` are from `exact.cpp`, which does not find all exact ties. They are not used.
* `runs.txt`: the output for the table. The columns `0`, `3`, `7` are the largest variance over the 1, 8, 128 intervals of equal probability, divided by n times the probability.
