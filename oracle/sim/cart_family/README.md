# Between CART and the taut string

*By an AI agent, simulation only.* Local model $S(x)=\frac{x^2}2+W(x)$. In a bin of length $l$ let $T(p)$ be the chord minus $S$ at the cut, $q=1-p$, so the signal part is $+\frac12l^2pq$. Cut where $T/(pq)^\gamma$ is largest. $\gamma=\frac12$ with $|T|$ is CART, $\gamma=0$ with signed $T$ is the [taut string](../../notes/raw-trees.md). Signed rules do not cut if $\max T\le0$, and they use that $f$ is increasing.

**Answers.**

* **No $\gamma$ beats the string for a rule that sees only the data.** With signed $T$ every $\gamma$ tried in $[0,1]$ gives the string itself, and the best price is 0 (a negative price is the same as 0, since gains are positive). For $\gamma<0$ it gets worse, slowly. For $\gamma=1.5$ and $2$ it is very bad.
* **With perfect pruning some do, by a little.** With signed $T$ and $\gamma$ from $-4$ to $-8$ the best subtree has 0.62 against 0.65. This needs $f$ and the noise.
* **The sign is the whole difference between CART and the string.** CART with signed $T$ is the string. With $|T|$ the weight matters, but going from $\gamma=\frac12$ to $0$ closes only 0.23 of the gap of 1.33 for pruned trees, and 0.38 of 0.62 for best subtrees.

**Why $0\le\gamma\le1$ gives the string.** A short argument, not refereed. $(pq)^\gamma$ is concave in $p$. At the best cut $T\le m(pq)^\gamma$ with equality at the cut, so $T$ is below the tangent line there. Hence $S$ is above a line that it touches at the cut, and the cut is on the convex minorant. All these trees stop when $S$ is nowhere below the chord, so they end in the same partition.

![Loss against gamma](gamma.png)

![How the two are built, on one sample](construction.png)

*One sample, picked to show the difference: `python picture.py construction.png 335`.*

## Main run

Loss per unit length, middle half, mesh $1/64$, $L=64$, 4000 paths, the same for all rules. Best $\lambda$ in brackets. Standard errors are at most 0.006. *Diff* is pruned minus the string, with paired standard error.

| Rule | Best subtree | Pruned | Stopped | Diff, pruned |
|:--|--:|--:|--:|--:|
| signed, $\gamma=\frac12$ | 0.659 | 0.660 (0) | 0.660 (0) | 0 on every path |
| signed, $\gamma=\frac14$ | 0.656 | 0.660 (0) | 0.660 (0) | 0 on every path |
| **signed, $\gamma=0$, string** | 0.652 | 0.660 (0) | 0.660 (0) | |
| signed, $\gamma=-\frac14$ | 0.647 | 0.661 (0) | 0.661 (0) | 0.0004 (0.00004) |
| signed, $\gamma=-\frac12$ | 0.642 | 0.662 (0) | 0.662 (0) | 0.0022 (0.0001) |
| signed, $\gamma=-1$ | 0.634 | 0.671 (0) | 0.671 (0) | 0.0108 (0.0003) |
| signed, $\gamma=-2$ | 0.625 | 0.701 (0) | 0.701 (0) | 0.041 (0.001) |
| signed, $\gamma=-8$ | 0.616 | 0.947 (0.75) | 0.886 (0.5) | 0.287 (0.002) |
| signed, midpoint | 0.721 | 1.361 (4) | 1.187 (2) | 0.701 (0.004) |
| $\lvert T\rvert$, $\gamma=\frac12$, **CART** | 1.274 | 1.991 (10) | 1.961 (9) | 1.331 (0.005) |
| $\lvert T\rvert$, $\gamma=\frac14$ | 0.977 | 1.856 (11) | 1.814 (9) | 1.196 (0.004) |
| $\lvert T\rvert$, $\gamma=0$ | 0.893 | 1.760 (10) | 1.714 (8) | 1.100 (0.004) |
| $\lvert T\rvert$, $\gamma=-\frac14$ | 0.855 | 1.705 (9) | 1.652 (7) | 1.045 (0.004) |
| $\lvert T\rvert$, $\gamma=-\frac12$ | 0.831 | 1.668 (9) | 1.620 (7) | 1.008 (0.003) |
| $\lvert T\rvert$, $\gamma=-1$ | 0.799 | 1.630 (9) | 1.580 (6.5) | 0.970 (0.003) |
| $\lvert T\rvert$, $\gamma=-2$ | 0.767 | 1.587 (8) | 1.524 (6) | 0.927 (0.003) |
| midpoint | 0.721 | 1.429 (5.5) | 1.258 (3) | 0.769 (0.003) |
| CART's cuts, no cut if $T\le0$ there | 1.282 | 1.282 (0) | 1.282 (0) | 0.622 (0.003) |

The last row uses the sign only to stop. It closes about half of the gap. Choosing the cut by signed $T$ closes the rest.

## Checks

* **Known values.** With seed 11 and 400 paths the code gives the same numbers as [`cart.cpp`](../cart/cart.cpp) for the string, the midpoint and CART. On those paths the midpoint, stopped, has 1.284 (0.014), against 1.25 in the [CART table](../cart/README.md). With 4000 other paths it has 1.258 (0.004).
* **Fresh paths** (seed 2, $\lambda$ from the main run) agree. Best subtree minus the string for $\gamma=-8$ is $-0.034$ (0.001), after $-0.036$ (0.001).
* **Mesh** $1/16$, $1/64$, $1/256$, $1/1024$. The best subtree of CART has 1.09, 1.27, 1.44, 1.55, and pruned CART has 1.85, 1.99, 2.11, 2.16. $\lvert T\rvert$ with $\gamma=0$ grows more slowly: 0.87, 0.89, 0.92, 0.92 and 1.70, 1.76, 1.80, 1.79. For signed $T$ and $\gamma\ge-8$ the differences from the string do not move with the mesh.
* **Length.** $L=256$ agrees. At $L=90.5$ some rules with $\lvert T\rvert$ and a price are better by up to 0.16, but the order and the answers stay the same.

## What is unclear

* For $\gamma=-\frac18$ the loss is 0.00006 (0.00002) above the string in the main run and 0.00003 (0.00002) on fresh paths. Values of $\gamma$ even closer to 0 were not tried.
* The split between weight and sign depends on the order and on the mesh, since the weight matters only with $|T|$.
* Whether the best subtree for $\lvert T\rvert$ and $\gamma=0$ has a limit as the mesh gets finer.

## Files

`family.cpp` (all rules are explained at the top), `summary.py`, `plot.py`, `results.csv` (all runs, best $\lambda$), `lambda.csv` (main run, all $\lambda$). In `results.csv` `s:` is signed, `a:` is $|T|$, `x:` uses the sign only to stop. `sh run.sh DIR` repeats everything in about five minutes on four cores. `DIR` should be empty and outside the repository.
