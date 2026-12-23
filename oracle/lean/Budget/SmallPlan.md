# Small prices: the route in Lean

Target: `priceP_order`. The proof is section 5 of `oracle/notes/bin-budget.md`. Files: `Budget/Small*.lean`. The changes below keep the argument and remove the measurability problems of stage D5.

## Redrawing one cell (D5)

* The observations in a cell $I$ are replaced by fresh ones. $\mathrm{redraw}_I(X,Z)_i=Z_i$ if $X_i\in I$, and $X_i$ otherwise. If $X$ is iid from $\mu$ and $Z$ is iid from $\mu(\cdot\mid I)$, independent of $X$, then the redrawn sample has the law of $X$. This is one line per coordinate and then a product measure. No conditional laws, no multinomial law.
* Let $C$ be a measurable set of samples and $A$ any set such that for each $X\in A$ the fresh points $Z$ put $\mathrm{redraw}_I(X,Z)$ into $C$ with probability at least $p_0$. By Fubini and Markov there is a measurable $A'\supseteq A$ with $p_0P(A')\le P(C)$. So "promising" need not be measurable.
* $\Phi^j$ and "important" do not appear. Fix one near minimizer $B^*(X)$ for the price $2t$, chosen measurably from countably many partitions with rational knots (as in `pinVal_measurable`). $C_j$ is the event that $B^*(X)$ has a knot in the open cell $j$. It is measurable, and $\sum_j1_{C_j}\le|B^*|\le(\Phi_{2t}-\Phi_t)/t+\frac12$.
* The cell $j$ is *promising* for $X$ if some $B$ without a knot in it has $|g_B|\le2aT$ at both ends and a value within $t/2$ of the value of every other partition without a knot in it. All these numbers depend only on the observations outside the cell and on their number inside. So the property is the same for $X$ and for the redrawn sample.
* If $X'$ is promising and has the pattern below in the cell, then three new knots lower the value by more than $t$, also after the price of three new bins. So $B^*(X')$ has a knot in the cell.

## The pattern (D4)

The cell is cut into eight parts of equal length in $x$. The seven inner points have the signs $+,-,\cdot,+,-,+,-$. The gap passes $0$, then $-y$, then $0$ downward, each time exactly, so no jump has to be controlled. The probability of the pattern is bounded below without a central limit theorem: tilt the eight probabilities by $O(N^{-1/2})$ so that the counts have the wanted means, use Chebyshev for the tilted law, and Cauchy-Schwarz to return. The second moment of the density is at most $(1+C/N)^N$.

## Escapes (D2)

The gap is a monotone function minus a continuous one, so it takes every value that it passes downward. If $j<k<l$ are cells with an upward passage of a level, a cell between $j$ and $k$ takes the level. So there are at most $2(V+1)$ such cells.

## Upper bound (C)

Among all partitions with knots of $B$ take one with the fewest bins such that $\sum_e(\mathrm{cost}(e)-n|e|^3/12)$ is not larger than for $B$ and each bin is a bin of $B$ or lies in one cell. No two neighbouring bins lie in the same cell, so there are at most two bins for each visited cell.
