# A linear-time histogram with sharp oracle risk on H¹[0,1]

The expensive choice appears to be where to put the bin boundaries. We can afford to
consider every way of merging adjacent cells of a sufficiently fine regular grid.
At a million observations the grid has 448 cells. A dynamic program compares 100,576
candidate last bins to optimize over all $2^{447}$ partitions. It needs no pruning.

The other cost is deciding what to fit. We use a cross-validated linear spline as a
temporary estimate of the density. Three sums per spline cell suffice to evaluate
**all** its leave-one-out scores exactly. The final histogram uses the ordinary
empirical count divided by sample size and bin width. The spline only guides the
choice of boundaries, and both steps use the whole sample.

## What is sharp

Fix any density $f\in H^1[0,1]$ and draw $X_1,\ldots,X_n$ independently from it.
Write $L_n=\int_0^1(\widehat H_n-f)^2$ for the loss of the algorithm below.
Let $L_n^*$ be the infimum of this loss over **all finite partitions with real
knots**, using the same data for the empirical heights. The oracle knows $f$.

[LinearTime.linear_time_sharp](../lean/LinearTime/Theorem.lean) proves

$$
 n^{2/3}\mathbb E_f L_n \longrightarrow
 C \int_0^1 (f(x)|f'(x)|)^{2/3}\,dx,
 \qquad
 n^{2/3}\mathbb E_f (L_n-L_n^*)\longrightarrow 0,
$$

where $C$ is the [unrestricted oracle constant](../lean/SharpRisk/Main.lean).
The same theorem bounds the number of bins by $G$ below and the work by $161n$
in the table model described at the end.

* For nonuniform $f$, $\mathbb E_f L_n/\mathbb E_f L_n^*\to1$ by `risk_ratio`
  and [positivity of the limit](../lean/Threshold/Enough.lean) (`sharp_pos`).
  For $f=1$ a single bin has zero loss almost surely, so use the additive result.
* For **every** such $f$, `sample_gap` proves that for each $\delta>0$,
  $\Pr_f\{L_n-L_n^*\ge\delta n^{-2/3}\}\to0$. The gap is nonnegative almost
  surely, so Markov's inequality gives this comparison on the observed sample.
* Zeros, flat intervals and changes of direction are allowed. The limits are
  pointwise in $f$. They give no uniform bound over a Sobolev ball, finite-sample
  approximation factor, or rate for the convergence of the scaled gap.

## The two grids

Let $M=2^k$ be the largest power of two with $M^3\le n$, let $L=k+1$, and
set $G=ML$. Start at $M=1$ and double while $(2M)^3\le n$.

1. The pilot candidates have $J=1,2,4,\ldots,M$ equal spline intervals.
   Every interval of the $M$-grid lies inside an interval of each candidate.
2. Histogram boundaries are chosen from $0,1/G,\ldots,1$. Each spline interval
   comprises whole histogram grid cells, so the pilot is affine on every cell.

The grid is fine enough statistically since $G/n^{1/3}>L/2\to\infty$.
It is small enough computationally since $(k+1)^2\le 4\cdot 2^k$ gives
$G^2\le 4M^3\le 4n$. This is why even quadratic work in $G$ is affordable.

## One pass for all cross-validation scores

Increment the empirical count in cell $\lfloor Gx\rfloor$ for each observation
$x$. On the spline grid take $i=\min(\lfloor Mx\rfloor,M-1)$, $u=Mx-i$,
and add the following triple to the totals in cell $i$,

$$
 \big((1-u)(1-2u),\quad 4u(1-u),\quad u(2u-1)\big).
$$

These are the Lagrange interpolation weights at the left endpoint, midpoint
and right endpoint. If $F$ is quadratic or lower on each cell, the dot products
of these totals with the three values of $F$, summed over cells, give
$\sum_a F(X_a)$ exactly. Denote this operation by $Q(F)$. Some weights can be
negative. They never enter the empirical counts.
See [Scan](../lean/LinearTime/Scan.lean) and [Compression](../lean/LinearTime/Compression.lean).

At level $J$, let $h$ be the vector of nodal hat functions, $A=\int hh^\top$,
$K(x,y)=h(x)^\top A^{-1}h(y)$, and $q_J(x)=n^{-1}\sum_a K(x,X_a)$.
The projection identity gives $\int q_J^2=S/n^2$, where
$S=\sum_{a,b}K(X_a,X_b)$. For $n\ge2$ the score is

$$
 \mathrm{CV}(J)=\frac S{n^2}-\frac{2(S-D)}{n(n-1)},\qquad
 D=\sum_a K(X_a,X_a).
$$

The kernel is affine in each argument separately on each fine cell, and
$x\mapsto K(x,x)$ is quadratic there. Thus $S=Q_xQ_y K(x,y)$ and
$D=Q_x K(x,x)$. Subtracting $D$ removes just the pairs with equal **indices**,
even for repeated observations. Keep the smallest minimizing $J$ and evaluate
$q_J$ at the $M+1$ nodes using $Q$ again. For $n=1$ there is just one candidate.
[Score](../lean/LinearTime/Score.lean) proves agreement with the original
scores and fitted values, and [Choice](../lean/LinearTime/Choice.lean) proves
measurable tie breaking.

## Fit the histogram

Use three prefix sums on the $G$-grid for the empirical mass $P$, pilot mass
$U$ and integral $V$ of the squared pilot. For pilot values $a,b$ at the ends
of a cell, the increments of $U,V$ are $(a+b)/(2G)$ and $(a^2+ab+b^2)/(3G)$.
For a candidate bin $[i/G,j/G)$, write $\Delta$ for the prefix difference from
$i$ to $j$ and $w=(j-i)/G$. Its empirical height is $\Delta P/w$ and its
integrated squared distance to the pilot is

$$
 c(i,j)=\Delta V+\frac{(\Delta P-\Delta U)^2-(\Delta U)^2}{w}.
$$

Set $d_0=0$. In increasing order compute $d_j=\min_{i<j}(d_i+c(i,j))$
and store the smallest minimizing $i$. Follow these parents from $G$ back to
zero. [Prefix](../lean/LinearTime/Prefix.lean), [Path](../lean/LinearTime/Path.lean)
and [DP](../lean/LinearTime/DP.lean) verify the cost, global grid optimum including
empty bins, and bottom-up algorithm.

## Why fitting the pilot works

Let $L_{n,G}^*$ be the best loss against $f$ on this grid. The triangle
inequality and optimality against the selected pilot $q$ give, sample by sample,

$$
 \sqrt{L_n}\le \sqrt{L_{n,G}^*}+2\|q-f\|_2.
$$

Upstream [cvSpline_risk](../lean/GeneralPilot/Spline.lean) gives
$\mathbb E_f\|q-f\|_2^2=o(n^{-2/3})$ for every fixed $H^1$ density.
[grid_pilot_sharp](../lean/SharpRisk/FewBins.lean) uses this inequality and the
fine-grid oracle limit. [Risk](../lean/LinearTime/Risk.lean) verifies its hypotheses
for this dynamic program and transfers the limit to the compressed version.
No independent pilot sample or estimate of the sharp constant is needed.

## What the work bound counts

Use indexed arrays with unit-cost arithmetic, floors, comparisons and reads.
Tabulate each entry once, retain the winning inverse, and reuse the selected
level, coefficients, prefixes and dynamic programming table. A unit of the
formal count is a bounded amount of work such as processing a point, one
sweep step, a kernel query, a prefix update or a predecessor comparison.

* $6JA$ is tridiagonal with diagonal $2,4,\ldots,4,2$ and off-diagonals $1$.
  Two sweeps per inverse row suffice. A kernel query interpolates four entries.
  See [Gram](../lean/LinearTime/Gram.lean) and [Solve](../lean/LinearTime/Solve.lean).
* [Tables](../lean/LinearTime/Tables.lean) charges $(J+1)(2J+1)+9M^2+3M+1$
  per candidate, then $3M(M+1)$ kernel queries for the selected spline.
* [Work](../lean/LinearTime/Work.lean) includes setup, $n$ sample updates,
  the pilot, up to $(G+1)(M+1)$ nodal terms, $G$ prefix updates,
  $G(G+1)/2$ predecessor comparisons and at most $G$ backtracking steps.

This gives deterministic $O(n)$ work. In fact, after reading the data the table
work is $O(n^{2/3}\log^2 n)$. The $161n$ bound is on this schedule. It is
neither a CPU instruction count nor a bit-complexity bound. Lean formalizes
the mathematics with exact reals and does not time evaluation of Lean terms.

## Reproduce

From the repository root, with the project Lean toolchain and NumPy installed,

```sh
python3 oracle/lean/LinearTime/check.py
OPENBLAS_NUM_THREADS=1 python3 -B oracle/sim/linear_time/check.py
```

The [Lean check](../lean/LinearTime/check.py) compiles the new modules in a fresh
directory and audits the axioms in [Check](../lean/LinearTime/Check.lean).
The [Python tests](../sim/linear_time/check.py) compare scores with direct
ordered pairs and dense solves, compare losses with independent quadrature,
enumerate partitions for $G\le12$ and check floating-point grid boundaries.

In [fit.py](../sim/linear_time/fit.py), `fit(sample)` returns the edges,
heights, scores, selected exponent $j$ with $J=2^j$, pilot nodes, grid size and
loss against the pilot. The NumPy example takes a nonempty sample in $[0,1)$.
The project uses half-open bins, so an observation exactly equal to 1 would be
outside the histogram. This has probability zero under the model. The tests
exercise a floating-point implementation. Roundoff and numerical tie breaking
are outside the Lean guarantee.
