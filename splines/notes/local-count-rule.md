# A local count rule for all three domains

See [implementation](../sim/local_hist.R) and [checks](../sim/local_check.R).
This is a mathematical argument, without formal verification. The rule
is a nested alternative to the current global quantile estimator.

## Construction

In fixed units use pilot bins of width $1/b$ anchored at zero, with
$b=\max(2,\mathrm{round}(n^{1/5}))$. For each block $B$ let $N$ be
its count and $M_i$ the counts in its immediate neighbors inside the
domain (one or two). Form
$$
T_B=\frac{\sum_i(N-M_i)^2}{\sum_i(N+M_i)},\qquad
l_B=\arg\min_{l=1,2,\dots}\left(l+\frac{T_B}{6l^2}\right).
$$
Use $0/0=0$, resolve ties downward, split into $l_B$ equal bins, and
fill from the original sample. An empty block contributes zero density
regardless of its nominal subdivision. Missing counts in existing neighbors
are zeros. Outside the support there is no neighbor.

The continuous optimum is $(T_B/3)^{1/3}$ when positive. Starting at
$k=\max(1,\lfloor(T_B/3)^{1/3}\rfloor)$, increment exactly when
$T_B>6k^2(k+1)^2/(2k+1)$. Thus the first split occurs at $T_B>8$.
This threshold comes from the discrete cost, not a significance test.

## Derivation and theorem

Let $r=n^{1/3}$, $e=b/r$, $F=bN/n$, $F_i=bM_i/n$, and define
$$
Z=\mathrm{mean}_i((F+F_i)/2),\qquad
d^2=\mathrm{mean}_i[b^2(F-F_i)^2].
$$
Here $d$ denotes the nonnegative root. Substitution of $Q=el$ into
$d^2/(12Q^2)+ZQ$ gives precisely $Ze(l+T_B/(6l^2))$.
Both $n$ and $b$ cancel in the decision once the counts are known.

**Theorem.** For $D=[0,1],[0,\infty)$ or $\mathbb R$ and any fixed
density $f\in H^2(D)$, the full-sample histogram satisfies
$$
n^{2/3} E\|\widehat f-f\|_2^2\longrightarrow
\frac{3}{2\,6^{1/3}}\int_D |ff'|^{2/3}.
$$
Hence its risk ratio to the deterministic irregular oracle tends to one
for nonconstant densities. More generally it suffices that
$r/b^2\to0$ and $b^3\log n/n\to0$. Any fixed unit of length on the
unbounded domains works by rescaling. A data-selected unit is outside
this statement.

**Proof.** We give the modifications to the [conditioning proof](unified-irregular.md).
For each block orient each neighboring slope in increasing coordinate
order. Let $d_*$ be their root mean square with the sign of their mean
(use positive sign at zero). For any real $g$,
$|d_*-g|^2\le 2\,\mathrm{mean}_i|s_i-g|^2$ for the oriented slopes
$s_i$: the difference between the signed root and the mean is bounded
by the standard deviation. The triangular slope approximation and
multinomial variance bounds for both directions give
$$
E\|d_*-f'\|_2^2=O_f(b^{-2}+b^3/n).
$$
For example the deterministic squared error on each block is bounded
by $2b^{-2}$ times the integral of $|f''|^2$ over that block and
its neighbor. Each mass enters only boundedly many variance terms.
Also $F,Z\to f$ in expected spatial $L^1$ as in the conditioning proof.

Every block already gets one child, hence $Q\ge e$. The squared
remainder in the line approximation inequality (1) in that proof has
expectation at most
$$
O_f((b^{-2}+b^3/n)/e^2)=O_f(r^2/b^4+b/r)=o(1).
$$
Writing $c(d,Z)=3|dZ|^{2/3}/(2\,6^{1/3})$, comparison with rounding
the continuous minimizer upward (at least one child) gives
$$
c(d,Z)\le d^2/(12Q^2)+ZQ\le c(d,Z)+eZ.
$$
Thus the proxy cost converges in sample-space times spatial $L^1$
to $c(f',f)$ by Hölder. As $F\le2Z$, the same replacement argument
as before gives $E\int |F-Z|Q\to0$. Cauchy–Schwarz transfers the
squared bias. This explains the choice $b\asymp n^{1/5}$: it balances
$r^2/b^4$ and $b/r$ in the squared remainder bound. This is not a
second-order optimality assertion.

For clarity, the last conditional step must allow $l_B=1$. Use
$p_B,\pi_i$ as in the conditioning proof (block probability and
conditional child probabilities), and $F^0=bp_B$. For $p_B>0$,
$$
Q_B\sum_i\pi_i^2\le Q_B\max_i\pi_i
\le e\,\sup_B f/F^0.
$$
This bound tends pointwise to zero where $f>0$ by continuity.
For domination let $d^0,Z^0$ be the population versions. The simultaneous
Bernstein event from the preceding proof, with $t=b\log n/n$, gives
$$
Q_B\le U_B=C_L[e+(b^2t)^{1/3}+((d^0)^2/Z^0)^{1/3}].
$$
Indeed $Q\le e+(d^2/(6Z))^{1/3}$, $d\le4bZ$ and every height
involved is at most $4Z$. For $Z^0=O_L(t)$ use $Z=O_L(t)$.
Otherwise $Z\ge Z^0/2$ and $|d-d^0|\le C_L b\sqrt{Z^0t}$ by the
reverse triangle inequality. As before $F^0 U$ is dominated by
$C_L[(e+(b^2t)^{1/3})F^0+|d^0 Z^0|^{2/3}]$, converging in spatial
$L^1$ to a multiple of $|ff'|^{2/3}$.

On this event use $V_B=\min(U_B,e\sup_B f/F^0)$ to bound
$Q_B\sum_i\pi_i^2$. The two conditional corrections, in expectation,
are each bounded on the event by $\sum p_B V_B$, since
$E(N_B/n)=p_B$ and $E[(N_B-np_B)^2/n]\le p_B$.
This sum vanishes: $F^0V\to0$ pointwise on $\{f>0\}$, and the
integrable majorants just exhibited converge in $L^1$ to a function
zero elsewhere. On the exceptional event $T_B\le n$ gives $Q=O(b)$
and both corrections together are at most $O(b(1+4n))$, negligible
with arbitrarily high polynomial probability. The exact conditional
decomposition therefore gives the asserted limit. $\square$

## Pilot checks

The script checks integer decisions, unit mass, reflection, evaluation
and endpoints. With fixed unit 1 and 200 replicates, mean ISE divided
by the asymptotic oracle expression (Monte Carlo standard error in parentheses):

| n | $3x^2$ | Exponential(1) | Standard normal |
|---:|---:|---:|---:|
| 500 | 0.890 (.024) | 1.049 (.026) | 1.143 (.028) |
| 5000 | 0.955 (.018) | 1.015 (.019) | 1.103 (.018) |
| 50000 | 0.959 (.012) | 0.991 (.012) | 1.119 (.012) |

These ratios use an asymptotic expression, not a finite-sample lower bound.
No novelty claim or inference about the relative performance of the
earlier quantile estimator follows from these checks.
