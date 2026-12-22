# Regular plug-in histograms without bounded support

See [R code](../sim/regular_unbounded.R), [checks](../sim/unbounded_check.R)
and the [bounded proof](regular-oracle.md). This is a mathematical proof
in exact arithmetic. The implementation rejects cell indices beyond
its floating-point precision limit.

## Theorem

Let $D=\mathbb R$ or $[0,\infty)$ and take iid observations from any
fixed density $f\in H^1(D)$. Write $R=\int_D|f'|^2$, $a=(R/6)^{1/3}$,
$r=n^{1/3}$. Necessarily $a>0$. Use equal cells of width $h$ anchored
at zero, indexed by all integers or all nonnegative integers, respectively.
Write $H_h$ for the empirical histogram. The rule below satisfies
$$
r\hat h\to 1/a,\quad
r^2\|H_{\hat h}-f\|_2^2\to 3a/2
\quad\text{in }L^1,
\qquad
\frac{\mathbb E\|H_{\hat h}-f\|_2^2}
{\inf_{h>0}\mathbb E\|H_h-f\|_2^2}\to1.
$$
There are no moment, tail-shape or positive lower bound assumptions,
and the half-line permits $f(0)>0$.

## Rule

Use a fixed unit $s>0$ or the empirical unit in the code. The latter
rounds $4$ times the sample IQR to the nearest power of two on a log
scale after clipping to $[1/n,n]$, with fallback 1 for zero IQR.
The multiplier 4 is exploratory. For $k=\max(2,\mathrm{round}(2n^{1/5}))$
and $b=k,2k$ count in bins of width $s/b$. Define
$$
T_b=\frac{b^3}{n(n-1)}
\left[\sum_j(N_{j+1}-N_j)^2-2n+
\mathbf1_{\{D=[0,\infty)\}}N_0\right].
$$
The sum uses adjacent pairs inside the domain only. $T_b$ estimates
the roughness of $g(y)=s f(sy)$, namely $s^3 R$. Use
$$
A=\tfrac12\sum_b([T_b]_+/6)^{1/3},\quad
m=\max(1,\mathrm{round}(r[A+n^{-1/6}(1-A)_+])),\quad
\hat h=s/m.
$$
Here $m$ is bins per unit, not a total bin count. Store only occupied
integer indices and give each cell density $N_j/(n\hat h)$.

## Proof

**Reduction to finitely many units.** For any fixed density, with
probability $1-O(e^{-c n})$ the sample IQR lies between two positive
finite constants. Indeed uniform convergence of the empirical cdf
within 0.05 has this tail by DKW. On this event the interpolated sample
quartiles for large $n$ lie between population quantiles of orders
0.15 and 0.35, and 0.65 and 0.85, respectively. Continuity of the cdf
strictly separates quantiles of distinct orders. Thus $s$ belongs to
a fixed finite set on this event, even for nonunique quartiles.
All good-event estimates below hold simultaneously over this set by
a union bound, without conditioning on the selected unit. Deterministically
$1/(2n)\le s\le 2n$ for the empirical choice and $T_b=O(b^3)$ in absolute
value by $\sum N_j^2\le n^2$. Thus $m=O(rk)$ and $\|H_{\hat h}\|_2^2
\le 1/\hat h$ grows at most polynomially, as does $r\hat h$.

**Pilot.** Fix a candidate unit and use the scaled coordinate $y=x/s$.
With cell probabilities $p_j$, the multinomial correction gives
$\mathbb E T_b=b^3\sum(p_{j+1}-p_j)^2$ for this deterministic unit,
since the sum of neighboring count pairs is $2n$ or $2n-N_0$.
The square root of this population expression is bounded by
$\|g'\|_2$ by averaging the derivative over neighboring cells and Jensen,
as in Step 1 of the bounded proof with weight $1/b$ per slope.
It converges to $\|g'\|_2$ by Riemann sums on smooth compactly supported
functions and density in $H^1$. On the half-line use restrictions of
smooth compactly supported functions on the line, allowing nonzero trace.

For empirical frequencies $\hat p$ one has
$\mathbb E\|\hat p-p\|_{\ell^2}^2\le1/n$. Changing one observation
changes the norm by at most $\sqrt2/n$. Bounded differences therefore
gives $\|\hat p-p\|_{\ell^2}=O_L(\sqrt{\log n/n})$ outside probability
$O(n^{-L})$ for any fixed $L$. The change in the root sum of squared
slopes is at most $2b^{3/2}\|\hat p-p\|_{\ell^2}=o(1)$, and the correction
is $O(b^3/n)=o(1)$. Hence $A=sa+o(1)$ and $m/(sr)=a+o(1)$ uniformly
on good events. Polynomial control handles complements.

**Loss.** For population averaging $P_h$ the same compact smooth
approximation and cell Poincaré argument as in the bounded proof gives
$\|f-P_h f\|_2^2/h^2\to R/12$. For sampling put
$S_h=n\|H_h-P_h f\|_2^2$. The fourth-moment proof in Step 3 of the
bounded note applies verbatim to $Y_i=h^{-1/2}(e_{J_i}-p)$ in
$\ell^2$. Its covariance has trace at most $1/h$ and operator norm
at most $\|f\|_\infty$ (finite by one-dimensional Sobolev embedding).
The trace formulas follow also by finite coordinate truncation and
dominated convergence. Thus for $1\le 1/h\le n$,
$\mathbb E|S_h-1/h|^4\le C_f/h^2$.
On good events $1/\hat h$ lies in $[ar/2,2ar]$ among $O_f(r)$
deterministic possibilities. Summing fourth moments bounds the expected
maximum discrepancy by $O_f(r^{3/4})=o(r)$. Pathwise orthogonality
and the bad-event bounds give scaled loss limit $R/(12a^2)+a=3a/2$.

**Oracle.** Fixed-width risk is squared bias plus
$(1/h-\|P_h f\|_2^2)/n$. Width $1/(ra)$ attains the stated limit.
Any sequence with bounded scaled risk must have $h\to0$. Indeed,
$\|P_h f\|_2^2\le1/h$ rules out divergent widths, and the bias is
continuous and strictly positive on compact width intervals away from
zero. Continuity follows first for compactly supported continuous
functions by integration over finitely many moving cells, then by
$L^2$ contraction. Zero bias would force a continuous density to be
constant on the domain. Consequently $1/(rh)$ stays bounded above
and away from zero by the variance and bias limits. Minimizing
$R/(12c^2)+c$ over subsequential limits $c$ proves the claim.
