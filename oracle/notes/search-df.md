# Search degrees of freedom for the adaptive trend

## Target

Use the [block price](block-price.md) convention. On the grid for training
size $n$, let $Y_i$ be the observed cell midpoints, $P$ their population
law and $P_n$ the sample law. Fit $A=P_M Z$ with the full scale choice,
bounded-length segmentation, $6/n$ block price and uncapped Haar fee.
Define the effective degrees of freedom in density units and the search
part by
$$
 D_n=nE[(P_n-P)A],\qquad S_n=D_n-E C_M,\qquad
 C_M=\frac{n}{n-1}\{P_n K_M(Y,Y)-P_n A\}.
$$
Here $K_M(x,y)$ is zero across pieces and on a common piece of length $l$
and center $u$ it equals $1/l+12(x-u)(y-u)/l^3$. Thus
$A(x)=P_n K_M(x,\cdot)$. The total expected optimism is $2D_n/n$.
$C_M$ is the usual sample covariance trace with the selected partition
treated as fixed. This definition measures exactly its missing correction.
For a fixed partition $S_n=0$. Outside the uniform case even the fixed
component need not equal the dimension minus one. We study the trend,
before fitting the empirical-height histogram.

## Theorem 1. An unbiased switch statistic

Take $N=n+1$ independent observations on the **training** grid and
refit after each deletion, obtaining partitions $M_i$. Rerun the scale
selector as well. For any partition put
$$
 u_i(M)=\sum_{a\ne i} K_M(Y_i,Y_a).
$$
Then $S_n$ equals the expectation of
$$
 \boxed{\widehat S =
 \frac{1}{N(N-2)}\sum_{i<j}
 [u_j(M_i)-u_i(M_i)-u_j(M_j)+u_i(M_j)].}
$$
A pair contributes only if its deletions produce different partitions.
The terms are signed. This works for any measurable deterministic choice
of partition with the projected fit above, including a fixed tie rule.

**Proof.** Write $A_i$ for the fit on the $n$ observations other than
$i$. Conditional on those observations, $Y_i$ is an independent test
point. Consequently the mean over deletions of
$n(P_{-i} A_i-A_i(Y_i))-C_{M_i,-i}$ has expectation $S_n$.
For $M=M_i$, the training term after subtracting $C_{M,-i}$ is the sum
of all ordered off-diagonal kernel entries on the training points divided
by $n-1$. The test term is $u_i(M)$. Together these give
$$
 \frac{\sum_j u_j(M)-2u_i(M)}{n-1}-u_i(M)
 =\frac{\sum_j[u_j(M)-u_i(M)]}{N-2}.
$$
Average and pair the two orientations. This proof also explains why
the ordinary fixed-model correction cancels exactly on stable samples.

## Theorem 2. One extra observation can be necessary

For the actual rule at $n=8$, budget multiplier one, $G=4$, $k=1$,
$b=2$. The admissible paths are one piece or two halves. Consider
cell probabilities $(t,1-t,0,0)$, attainable by mixtures of two smooth
densities supported inside the first two cells. Then
$$
 \boxed{S_8(t)=27t(1-t)^8.}
$$
In particular **no statistic of eight observations can estimate this
search cost unbiasedly for all compact smooth densities**. An expectation
under the indicated mixture is polynomial of degree at most eight,
whereas the target has degree nine. This obstruction also applies to
statistics using the original unbinned observations or independent
randomization. The nine-observation formula above attains the bound.

**Proof.** For observed first-cell fraction $r$, the unsplit and split
projection energies are $1+3(1/4+r/2)^2$ and $2+(3/2)(2r-1)^2$.
The extra charge is $6/8+1$ since all mass is in the left half.
The energy gain exceeds this only at $r=0$ on the nine-point grid
(check $0,1/8,1$ and use convexity on $[1/8,1]$).
Compare with always fitting one piece, whose expected search cost is
zero. On the switch event all observations agree, so both covariance
traces vanish. The fitted first-minus-second cell contrast changes
from $3/8$ to $-3$. Thus the increment in $8(P_8-P)A$ is $27t$
on an event of probability $(1-t)^8$, as claimed.

The expected number of interior knots here is $(1-t)^8$. The ratio
of expected search cost to expected knots is $27t$ for $t<1$.
Even an optional split at a known location can have substantial search cost.

## Computation and checks

[Implementation](../sim/penalized/search_df.py) for budget multiplier one.
With only $N$ draws the exact target is training size $N-1$. Bin on that
grid, especially at powers of eight. Repeated cell deletions are identical.
Batch the ordered-pair scale scores, then the dynamic programs by effective
scale. Each endpoint has at most seven predecessors. With $G$ occupied or
empty cells and $L$ distinct deletion groups the batch arrays take
$O(G^2)$ space. The pair calculation uses $O(L^2 G)$ time, grouping cells
by effective scale and winning partition. This is a numerical implementation
with floating-point path scores. The theorem holds for exact arithmetic.
The code checks an integer size bound.

Classify each pair by the first difference in effective scale, number of
pieces, or knot locations. These are additive categories of switches.
A change of scale can also change the count and locations, so these
are not separate causal effects.

[Exhaustive checks](../sim/penalized/check_df.py) compare rational
eight-draw expectations and all nine-draw count vectors for three laws.
For $t=1/9$ the result is $16777216/14348907$. For uniform cell masses
it is $4087/65536$. The tests also compare 48 batched cases to direct
deletion and refitting using the original selector.

[Simulation](../sim/penalized/df.csv), 3,000 independent samples of
size $n+1$ per row. Direct uses the independent 1,000-sample
[known-density experiment](../sim/penalized/search.csv), taking half its
optimism gap. Errors are Monte Carlo standard errors.

| Law | n | Scale | Count | Location | Switch estimate | Direct |
|---|---:|---:|---:|---:|---:|---:|
| Wave | 1000 | 0 | 0 | .03 | .03 ± .01 | .40 ± .16 |
| Shifted | 1000 | 0 | .38 | .07 | .44 ± .07 | .43 ± .18 |
| Wave | 4096 | .18 | .98 | .11 | 1.27 ± .14 | 1.40 ± .19 |
| Shifted | 4096 | 0 | 1.14 | .99 | 2.13 ± .17 | 2.37 ± .21 |
| Wave | 32768 | 0 | 3.93 | 4.25 | 8.18 ± .45 | 8.85 ± .30 |
| Shifted | 32768 | 0 | 4.66 | 4.38 | 9.05 ± .46 | 9.88 ± .31 |
| Rising | 4096 | .58 | .45 | .16 | 1.18 ± .17 | 1.01 ± .12 |
| Uniform | 4096 | .23 | .31 | .10 | .63 ± .10 | .58 ± .09 |

The largest discrepancy is the first row, about 2.3 combined standard
errors. At the largest size about half the search cost comes from moves
with unchanged scale and count. The remainder comes from count changes.
The search correction estimates expected optimism for a given rule.
It does not by itself choose an optimal price.
