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
