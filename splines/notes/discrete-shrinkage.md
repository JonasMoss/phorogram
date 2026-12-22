# Discrete quantiles regularize the stationary-point pilot

The [local knot limit](local-knots.md) describes the phase, neighboring
knots and conditional loss near each interior stationary point.

This written proof concerns actual histogram bins. Its most useful
conclusion is an exclusion result, not an equivalent for the optimal
weight. At the scale where the [continuous optimum](stationary-points.md)
is positive, the discrete optimum is asymptotically zero.

## Setup and result

Use exactly the positive-density, finitely many nondegenerate
stationary-point assumptions and the nested count pilot $U$ of
[the stationary-point theorem](stationary-points.md). In particular
$f\in C^3$, $f\ge c>0$, $Z=\{f'=0\}$ is finite and nonempty,
$f''(z)\ne0$ for $z\in Z$, $h=1/K$, $K$ even, $K^5/n\to\kappa$
strictly positive and finite. No preliminary screen or within-cell
linear replacement is used. The latter needs more than the pilot counts.

Put $r=n^{1/3}\asymp h^{-5/3}$, $L=\log n$,
$a=(f'^2/(6f))^{1/3}$, $B=\max(1,\int a)$, $\hat B=\max(1,\int U)$,
$$
q=(1-t)U+t\hat B,\qquad v_t=(1-t)a+tB,\qquad 0\le t\le1.
$$
Use $m=\max(1,\mathrm{round}(r\int q))$ equal-mass quantile bins
of $q$, anchoring the outer endpoints at 0 and 1. At zero weight use
the left generalized inverse at interior knots. If $m=1$ use the
whole interval. Let $\mathcal R_n(t)$ be $r^2$ times the MISE of
the empirical histogram using the same observations for pilot and
counts, or an independent refill of size $n$.

**Theorem.** For either experiment, uniformly in deterministic $t$,
$$
\left|\mathcal R_n(t)-J(v_t)\right|
\le C\left(h^{5/3}L^{16}+t h L^4\right),\qquad
J(v)=\int\left(\frac{f'^2}{12v^2}+fv\right).
\tag{1}
$$
The logarithms are loose. In particular with $H=\int(3f/a)(B-a)^2$,
uniformly for $u$ in bounded subsets of $[0,\infty)$,
$$
\mathcal R_n(u h^{3/4})-\mathcal R_n(0)
=\tfrac12 H u^2 h^{3/2}+o(h^{3/2}).
\tag{2}
$$
Any deterministic choice doing at least as well as zero satisfies
$$
t=O(h^{5/6}L^8)=o(h^{3/4}).
$$
The same bound holds within $O(h^{5/3}L^{16})$ of the infimum, so
existence of an exact minimizer across bin-count jumps is unnecessary.
Zero itself attains the sharp first-order constant in this setting.
No conclusion about a positive optimal coefficient at a smaller scale
follows.

Indeed $J(v_t)-J(a)=\int f t^2(B-a)^2(2v_t+a)/(2v_t^2)$ is bounded
below by $c t^2$ and is asymptotic to $Ht^2/2$ by dominated convergence
since $1/a$ is integrable. Apply (1) and absorb $CthL^4$ into half
the lower bound plus $O(h^2L^8)$.

## 1. Geometry

All high-probability estimates can have failure probability $O(n^{-10})$
or smaller. Write $d(x)=\mathrm{dist}(x,Z)$, so $a\asymp d^{2/3}$.
On a simultaneous binomial Bernstein event all fine and coarse
population height errors are $O(h^2 L)$ and hence all incident
square-root slope errors relative to $s(x)=f'(x)/\sqrt{f(x)}$ are
$O(hL)$. As in the [local estimates](stationary-points.md),
$$
U\lesssim(d+hL)^{2/3},\qquad
|U-a|\lesssim hL d^{-1/3}\quad(d\ge hL^3).
$$
Thus $|\hat B-B|=O(hL)$, $m\asymp r$, and $q$ is bounded. Set
$b=m/\int q=r+O(1)$ and $Q_I=1/(r|I|)$ on each final bin.
Then $Q_I=(b/r)\operatorname{avg}_I q$. All widths are at least $c/r$.

On $d\ge hL^3$, $q\asymp d^{2/3}+t$ and an interval of length
$h/2$ in that region has $q$-mass larger than $1/b$ for large $n$.
Consequently bins meeting $d\le 2hL^3$ lie within $d\le 3hL^3$
(the critical region). Other bins have length below $h$ and at
each of their points
$$
|I|\lesssim r^{-1}d^{-2/3},\quad Q_I\asymp v_t,\quad
|Q_I-v_t(x)|\lesssim hL d^{-1/3}.
$$
These statements include $t=0$. A zero plateau can be crossed
by a bin, but it cannot make that bin wider than the critical region.
Even off this event the deterministic bound $\sup q=O(K)$ gives
minimum width $\gtrsim 1/(rK)$ whenever $m\ge2$, since each bin then
has mass at least $1/(2r)$. Polynomial bounds suffice on bad events.

## 2. Approximation and the independent experiment

For a partition $P$ write $P f$ for bin averages and
$V(P)=\sum_I p_I/|I|$, $p_I=\int_I f$. First compare
$r^2\|f-Pf\|_2^2+V(P)/r$ with $J(v_t)$. In the critical region
$|f'|=O(hL^3)$, and both total length and maximum bin width there
are $O(hL^3)$. Thus its scaled squared bias is at most
$C r^2(hL^3)^5=O(h^{5/3}L^{15})$. Its variance proxy
$\int fQ$ and corresponding target cost are each
$O(hL^3((hL^3)^{2/3}+t))$ by averaging and $v_t\gtrsim a$.

On the remaining bins a Taylor expansion about the midpoint gives
$$
\left|\int_I(f-Pf)^2-\frac{|I|^2}{12}\int_I f'^2\right|
\le C |I|^5.
$$
The odd cross term vanishes and $f'''$ is bounded. Summing the
scaled remainder costs at most $C r^{-2}\int_{d\ge hL^3}d^{-8/3}
=O(h^{5/3})$. For the integrand $j_x$ of $J$, the derivative at
$v_t$ is bounded by $Ct/a$ and the second derivative between
$v_t$ and $Q_I$ by $C/a$. Taylor's inequality bounds the remaining
difference by
$$
C\int_{d\ge hL^3}(t hL d^{-1}+h^2L^2 d^{-4/3})
=O(t hL^2+h^{5/3}L^2).
$$
This proves the desired comparison. The independent experiment
subtracts only $\|Pf\|_2^2/r=O(h^{5/3})$ from this conditional cost.

## 3. Reusing the pilot observations

We show that the expected sampling contribution differs from
$\mathbb E V(P)/r$ by at most $O(L^{10}/r)$. The first-order
entropy bound alone would be insufficient here.

### Conditional identity

Let $C_j$ count observations in fine pilot cell $J_j$, let
$p_j=\int_{J_j}f$, $p_{Ij}=\int_{I\cap J_j} f$, and put
$F_j^0=p_j/h$, $D_j=(C_j-np_j)/\sqrt{nh}$,
$R_j=C_j/(np_j)$. Given the fine counts the final grid is fixed.
Within each pilot cell the subcounts are multinomial with probabilities
$p_{Ij}/p_j$, independently between pilot cells. Consequently
$$
\mathbb E[S(P)\mid C]=
\sum_I\frac{\sum_j R_jp_{Ij}(1-p_{Ij}/p_j)
+n(\sum_j (R_j-1)p_{Ij})^2}{|I|},
\qquad S(P)=\sum_I\frac{(N_I-np_I)^2}{n|I|}.
\tag{3}
$$
Pathwise orthogonality gives scaled sampling loss $S(P)/r$.

On the event of section 1, $\max|D_j|=O(L)$ and
$\max|R_j-1|=O(h^2L)$. Set $l_{Ij}=|I\cap J_j|$,
$u_{Ij}=l_{Ij}/|I|$. Subtracting $V(P)$ in (3) gives, up to
$O(L^2)$,
$$
\sum_I\frac{|I|}{h}\left[
(\sum_j u_{Ij}D_j)^2-\sum_j u_{Ij}^2 F_j^0\right].
$$
Indeed the first linear term costs $O(mh^2L)$, and replacing
$p_{Ij}/p_j$ by $(l_{Ij}/h)(1+O(h))$ in the other two terms costs
$O(hL^2\sum_I |I|/h)$. The sum equals
$$
\sum_j(D_j^2-F_j^0)-
\sum_I\frac{|I|}{h}\sum_{j<k}u_{Ij}u_{Ik}
\{(D_j-D_k)^2-F_j^0-F_k^0\}. \tag{4}
$$
The first sum has expectation $-\sum_j p_j^2/h=O(1)$ without any
selection argument. The critical bins contribute $O(L^5)$ to the
second sum by their total length. Elsewhere only bins crossing
a single pilot boundary matter. Write
$Y_j=(D_j-D_{j+1})^2-F_j^0-F_{j+1}^0$ at $x_j=jh$.
We can omit all boundaries within $4hL^3$ of $Z$, and the first
and last four pilot boundaries, at cost $O(L^5)$ by the same bound
and the outer mesh estimate.

### Spacing and phase of a crossing

For a retained boundary let $\theta_j$ be the fractional part of
$b\int_0^{x_j} q$. If it is zero, the crossing weight is zero.
Otherwise the two lengths in the crossing bin are
$\theta_j/(bq_j)$ and $(1-\theta_j)/(bq_{j+1})$, with $q_j$ the
pilot-cell intensity. The coefficient of $Y_j$ in (4), ignoring
the minus sign, is thus
$$
\frac{\theta_j(1-\theta_j)}
 {hb[(1-\theta_j)q_j+\theta_j q_{j+1}]}.
$$
Set $\alpha=b(1-t)/r$, $\beta=bt\hat B/r$. The coefficient differs
from
$$
\frac{T(b\int_0^{x_j}q)}{hr(\alpha a(x_j)+\beta)},\qquad
T(v)=\{v\}(1-\{v\}),
\tag{5}
$$
by at most $C(h/d_j)^{2/3}hL/d_j$ where $d_j=d(x_j)$.
This follows from section 1 and the neighboring height estimates.
Here $\{v\}$ denotes fractional part. We have $\alpha,\beta\ge0$
bounded and $\alpha+\beta$ bounded away from zero.

Split retained boundaries into consecutive deterministic blocks on
which $D\le d_j\le 2D$ for dyadic $D$ starting at $4hL^3$.
There are $O(L)$ blocks since $Z$ is finite, each of length $O(D)$
and containing $O(D/h)$ boundaries. For a block starting at $x_0'$
we need the following bound for every prefix ending at $x_j$:
$$
\left|\int_{x_0'}^{x_j}(U-a)\right|
\le C h^2 L^2 D^{-1/3}. \tag{6}
$$

To verify (6), work at each resolution $\ell=h,2h$. The at most
two incomplete cells cost $O(h^2 L D^{-1/3})$ by section 1.
At each complete interior cell midpoint $x_i$ the intensity is
$$
a(x_i)+\frac{a(x_i)}{3s(x_i)}
\frac{\xi_{i+1}-\xi_{i-1}}{\ell}
+O(h^2L^2D^{-4/3}),\quad
\xi_i=(F_i-F_i^0)/\sqrt{F_i^0},
$$
where heights here are taken at that resolution. Indeed the two
incident slopes have deterministic terms $s\pm\ell s'/2+O(h^2)$
and noise terms given by the respective first differences of $\xi$
divided by $\ell$, up to $O(h^3L^2)$ by the square-root expansion.
The opposite linear deterministic shifts cancel in the pooled square.
All quadratic errors including noise subtraction are $O(h^2L^2)$
in that square. The cube-root remainder has the stated order because
$|s|\asymp D\gg hL$. Midpoint quadrature has the same error order
per unit length since $|a''|\lesssim D^{-4/3}$.
The remainder integrates to $O(h^2L^2D^{-1/3})$. The linear noise
sum telescopes by summation by parts: the coefficient $a/(3s)$ has
supremum and total variation $O(D^{-1/3})$ on the block, and
$\max|\xi_i|\lesssim h^2L$. This proves (6).

Consequently the phase in (5) can be replaced within each block by
$$
\gamma+r\alpha\int_{x_0'}^{x_j}a+r\beta(x_j-x_0'),
$$
where $\gamma$ is the starting phase modulo one. The phase error is
$O((h/D)^{1/3}L^2)$, and the periodic function $T$ is 1-Lipschitz.
After multiplication by $|Y_j|\lesssim L^2$ and summation over the
block, the phase error costs $O(L^4)$ because
$(D/h)(h/D)^{2/3}(h/D)^{1/3}=1$.
The earlier denominator replacement costs at most $O(L^3)$ per block.

### Uniform cancellation of the remaining weighted contrasts

The new weights depend on just three bounded parameters per block,
$\alpha,\beta,\gamma$. They may be chosen after seeing the data.
They have size $O((h/D)^{2/3})$ and are polynomially Lipschitz in
the parameters (for example $O(n^3)$ by (5) and the lower bound
$\alpha a+\beta\gtrsim D^{2/3}$). A deterministic net of mesh
$n^{-6}$ in this parameter region suffices with negligible total
error on the event of section 1.

For this bound alone take independent Poisson pilot counts of means
$np_j$. Then $Y_j$ has mean zero. Truncate to $[-C L^2,C L^2]$.
The probability of any change and the centering error are smaller
than any inverse polynomial by Poisson Bernstein and bounded fourth
moments of $D_j$. Within either parity the contrasts are independent.
Hoeffding's inequality on each parity and a union bound over the
polynomial net and all blocks give, simultaneously, a weighted sum
of absolute value at most
$$
C L^3 (h/D)^{2/3}\sqrt{D/h}\le C L^3
$$
per block, except with probability smaller than any inverse polynomial.
Condition on the total count $n$ at probability cost $O(\sqrt n)$
to transfer this bound to the original count vector. The deterministic
net justifies substituting the actual random parameters. Adding
the errors proves the asserted sampling bound from (4). Exceptional
events are harmless by the polynomial width and count bounds.
This finishes (1).

## Numerical diagnostic

[discrete.R](../sim/discrete.R) samples the pilot multinomial vector for
$f(x)=1/2+6(x-1/2)^2$, then evaluates (3) instead of simulating
within-cell locations. The projection error per final bin of width
$w$ and midpoint $x$ is $12(x-1/2)^2w^3+w^5/5$ by polynomial integration.
[Results](../sim/discrete.csv) use 3,000 pilots per resolution.
Both risks and differences are scaled by $n^{2/3}$. The paired
standard errors refer to reuse minus reuse at zero weight.
The comparison weight $1.85 K^{-3/4}$ approximates the earlier
continuous prediction. The best tested weight is an exploratory
grid minimum, not an estimate with post-selection uncertainty.

The log powers in (1) preclude numerical calibration. Removing them,
analyzing quantile phases at the finer scale, treating density zeros,
and including the within-cell slope fit remain open in this argument.
