# CART limits

Run from this directory with a C++17 compiler and Python 3.10 or later.

    sh mirror.sh > mirror.dat
    sh continuous.sh > continuous.dat
    python3 check.py

The saved runs include seeds and Monte Carlo standard errors. The check reads
both tables and the earlier ../adaptive_price/paired.dat. It compares all
four shared prices, then compiles small deterministic cases for each recursion.

* mirror.cpp generates Brownian bridge ordinates between the nearest revealed
  neighbours. Prices share the same path within a replicate. The reported
  risk is per unit length with the expected root mean noise added analytically.
  The finite lengths can give very different answers even for irrational log ratios.
* continuous.cpp samples the density 0.5+x on [0,1]. It searches legal ends
  and both allocations of each eligible observation in least squares CART.
  Empty nodes can be collapsed because all their descendants predict zero.
  Each width uses fresh samples. The oracle optimizes true integrated squared
  loss on the grown tree. The fixed rule stops at length at most 2.4/n^(1/3)
  or before a cut with smaller fraction below 0.05. Both costs are multiplied
  by n^(2/3)/J. The final two columns summarize the oracle leaf count.

These are finite simulations for the paper in ../../note/cart-limits.tex.
They do not test asymptotic rates in the sparse regime.
