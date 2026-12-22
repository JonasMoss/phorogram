# Uniform sampling error for adaptive histograms

The result concerns the empirical counts on a random partition. It imposes
no smoothness on the density beyond boundedness, and no independence,
stability, or optimality condition on the selection rule. The restriction
is on the family of possible grids. The proof and counterexample below
are mathematical arguments, not Lean formalizations.

## Statement

Let $X_1,\ldots,X_n$ be iid on $[0,1]$ with density $0\le f\le M$.
For a bin $I$ write $p_I=\int_I f$, $w_I=|I|$, and $N_I$ for its count.
Use one consistent half-open convention throughout. For a finite
partition $P$, let $P f$ be the histogram of population averages and
$\hat f_P$ the histogram of sample averages. Define
$$
Z_I=\frac{(N_I-np_I)^2}{nw_I},\qquad
S(P)=\sum_{I\in P} Z_I=n\|\hat f_P-P f\|_2^2,\qquad
V(P)=\sum_{I\in P}p_I/w_I.
$$
For a deterministic partition, $\mathbb E S(P)=V(P)-\|P f\|_2^2$.
The last term is at most $M$. In all statements one may therefore
replace $V(P)$ by this exact fixed-grid centering at additive cost $M$.

**Theorem 1 (uniform sampling error).** Let $\mathcal P_n$ be a
deterministic family of interval partitions with at most $m=m_n$ bins
and minimum width at least $w=w_n$. Suppose
$$
\log n=o(m),\qquad \log n=o(nw).
$$
For a resolution $\Delta=1/D$ with $D$ an integer, round every interior
knot to the nearest multiple of $\Delta$, breaking ties consistently.
Write $H(\Delta)$ for the natural logarithm of the number of distinct
rounded partitions, including all allowed bin counts. Suppose there is
a sequence $\Delta$ such that
$$
\Delta=o(w),\qquad n\Delta\ge\log n,\qquad H(\Delta)=o(m).
$$
Then uniformly over densities bounded by $M$,
$$
\boxed{\displaystyle
\mathbb E^*\sup_{P\in\mathcal P_n}|S(P)-V(P)|=o(m).}
$$
Outer expectation allows arbitrary families. All estimates below use
measurable majorants. The normalized supremum also converges to zero
almost surely for nested iid samples, by the polynomial tail bound below.

In particular for **any measurable selection** $\hat P\in\mathcal P_n$
using the very observations counted in the histogram,
$$
\mathbb E\|\hat f_{\hat P}-f\|_2^2
=\mathbb E\left[\|f-\hat P f\|_2^2+V(\hat P)/n\right]+o(m/n).
$$
Here $\hat P f$ means population averaging on the selected bins.
Equivalently the MISE differs by $o(m/n)$ from the expected risk of
refilling the selected partition with an independent sample of size $n$.
This follows by pathwise orthogonality and the fixed-grid identity.
It does not assert that the selected counts are conditionally multinomial.
The error is additive at the scale of the bin budget. A relative claim
requires a lower bound on the comparison risk.

### Quantitative version

For $n\ge3$, $n\Delta\ge\log n$ and $\Delta\le w/8$, put
$L=H(\Delta)+\log n$ and $\rho=\Delta/w$. For any fixed $B\ge 2$,
outside a measurable event of probability at most $C_{M,B}n^{-B}$,
$$
\sup_P |S(P)-V(P)|
\le C_{M,B}\{\sqrt{mL}+L+(m+L)\sqrt\rho\}. \tag{1}
$$
The same bound holds in outer expectation after changing the constant.
One may replace rounding by any finite cover with the same bin counts
and coordinatewise endpoint errors at most $\Delta$, using log cover
size in $L$. The proof only needs polynomially many distinct intervals
and endpoint neighborhoods for the truncation step below. For a cover
with arbitrary real centers, round the centers again at resolution
$\Delta/2$ and use neighborhoods of radius $2\Delta$ (or start with
a cover of radius $\Delta/2$). The order of (1) is unchanged.

## Proof

We give details because taking a fixed-grid variance formula and
conditioning on the selected grid would miss the central issue.

### A. Simultaneous concentration on the finite net

Use a Poisson process with mean measure $nf(x)\,dx$. Write
$Y(I)=N_I-np_I$. For fixed $I$, now $\mathbb E Z_I=p_I/w_I$.
For an interval $J$ of length at most $2s$, define
$$
U_J=\sup_{t\in J}|Y(J\cap(-\infty,t])|^2/(ns).
$$
The supremum includes left limits and zero. For either $U_J$ or
$Z_I$ with $s=w_I$, and $ns\ge c\log n$,
$$
\Pr(W>t)\le 2\exp\{-c_M\min(t,\sqrt{ns\,t})\}. \tag{2}
$$
Indeed, along prefixes with cumulative mean $\mu$, the exponential
$\exp(\theta Y-\mu(e^\theta-1-\theta))$ is a mean-one martingale
by independent Poisson increments. Stop at a crossing, use
$\mu\le2Mns$ and $e^\theta-1-\theta\le 2\theta^2$ for $|\theta|\le1$,
and take $|\theta|=\min(1,\sqrt{nst}/(8Mns))$ with either sign.
This gives (2), including the terminal value.

Here is a useful common bound. Suppose each of at most $\exp(H)$
collections consists of at most $m$ independent such variables, and
there are polynomially many distinct variables overall. For our nets
there are $O(n^2)$, since $D\le n$. With failure probability
$O(n^{-B-2})$, simultaneously for all collections,
$$
\left|\sum (W-\mathbb E W)\right|
\lesssim_{M,B}\sqrt{m(H+\log n)}+H+\log n. \tag{3}
$$
To see this, truncate at $b\log n$ for a sufficiently large fixed $b$.
By (2) the probability any truncation is active is $O(n^{-B-3})$.
The second moments are uniformly bounded by integrating (2), so by
Cauchy-Schwarz the total centering error is negligible ($m$ can be
capped at $1/w\le n$). Up to the truncation point the tail is bounded
by $2e^{-c_{M,b}t}$ since $ns\gtrsim\log n$. Thus the centered truncated
variables have absolute moments of order $j$ bounded by $j!C^j$.
Expanding the exponential shows their log moment generating functions
are at most $2C^2\theta^2$ for $|\theta|\le1/(2C)$. Multiplication and
the exponential Markov bound give a two-sided tail
$2\exp[-c\min(u^2/m,u)]$ at deviation $u$ for one collection.
A union bound gives (3). No independence across collections is used.

Apply (3) to each rounded partition $R$. Its bins have width at
least $w-2\Delta$, and their counts are independent. We get
$$
|S(R)-V(R)|\lesssim\sqrt{mL}+L,\qquad S(R)\lesssim m+L. \tag{4}
$$
This step alone gives a finite-family theorem for disjoint measurable
cells in any dimension with volumes at least $c\log n/n$, provided the
dictionary of cells has polynomial size. Only independence, volume
and the density bound were used. In that case take $H$ to be the log
number of candidate partitions and omit the snapping error.

### B. Moving the knots within the net

Around each interior rounded knot put a neighborhood $J$ of radius
$\Delta$. For any one rounded grid these neighborhoods are disjoint.
Use (3) again with $s=\Delta$ and the prefix variables $U_J$. Since
their means are bounded, simultaneously for all rounded grids
$$
\sum_{J} U_J\lesssim m+L.
$$
The increment of $Y$ between the rounded knot and any actual knot
in its neighborhood is bounded by $2\sqrt{n\Delta U_J}$, even if the
knot is an observation. Each neighborhood affects only two bins.
For corresponding bins $I,I'$ of $P,R$, this gives
$$
\sum\frac{(Y(I)-Y(I'))^2}{nw_I}\lesssim \rho(m+L).
$$
Moreover $|w_I-w_{I'}|\le2\Delta$, so changing the square-root
denominators costs at most $C\rho\sqrt{S(R)}$ in Euclidean norm.
The triangle inequality and (4) give
$$
|\sqrt{S(P)}-\sqrt{S(R)}|\lesssim\sqrt{\rho(m+L)}.
$$
Multiply by the sum of the square roots. The resulting bound is
$C\sqrt\rho(m+L)$. Also $|V(P)-V(R)|\lesssim M m\rho$ by the
density bound and the symmetric differences of corresponding bins.
Together with (4) this proves (1) under Poisson sampling.

Condition on total count $n$. Stirling's formula bounds the cost in
failure probability by $O(\sqrt n)$, yielding (1) for iid observations.
On every iid sample $S(P)\le 2n/w+2nM$ and $V(P)\le Mm$.
Taking $B$ larger if needed proves the expectation bound.
The asymptotic claims follow by division by $m$ and Borel-Cantelli.

## How many free knots?

**Corollary 2 (runs of equal widths).** Suppose each partition has
at most $m$ bins, each at least $c/m$ wide for a fixed $c>0$, and
consists of at most $k$ consecutive runs of equal widths. A singleton
counts as a run. Run lengths, endpoints and spacings may all be learned.
If $\log n\ll m\ll n/\log n$ (both ratios tend to zero in the indicated
direction) and $k=o(m)$, Theorem 1 holds. There is no upper width
restriction.

Here is the counting argument, also useful for smaller minimum widths.
For $1\le k\le m\le D$,
$$
H(1/D)\lesssim k\log(eD/k). \tag{5}
$$
For exactly $j$ runs, the rounded run boundaries have at most
$\binom{D+1}{j-1}$ choices and the positive run lengths summing to
at most $m$ have $\binom mj$ choices. Given both rounded endpoints
of a run of length $\ell$, the true endpoints vary inside two rounding
cells. Each interior knot is a convex combination of these endpoints,
so it varies over an interval of length at most $1/D$. Its rounding
can change only on at most two lines in this two-dimensional parameter
rectangle. The arrangement of $O(\ell)$ lines has $O((1+\ell)^2)$
faces including edges and vertices, by adding the lines one at a time.
Ignoring compatibility between runs only enlarges the count. The product
of these bounds is at most $[C(1+m/j)^2]^j$ by AM-GM. Use
$\binom ab\le(ea/b)^b$ and sum over $j\le k$ to get (5).

Choose $D=\lceil m t_n\rceil$ where $t_n\to\infty$ slowly enough that
$D\le n/\log n$ and $k\log t_n=o(m)$. This is possible under the stated
conditions. Now $k\log(em/k)=o(m)$, proving the corollary.
More generally, for $w\le1/m$ and $nw/\log n\to\infty$ it suffices
that $k\log(e/(kw))=o(m)$, by taking $D=\lceil t_n/w\rceil$.

**Application to the full-sample pilot.** On the good pilot events
of [the full-sample proof](full-sample.md), take a deterministic budget
$m_0=\lceil C n^{1/3}\rceil$ and $w=c_0 n^{-7/10}$.
There are $O(K)$ interior runs and crossing bins, and
$O(1+n^{1/3}K^{-1/3})$ boundary bins which may each be treated as
singletons. With $K\asymp n^{1/5}$ this total times $\log n$ is
$o(m_0)$. Apply the theorem to the deterministic family with those
bounds, intersect with the good pilot event, and use the deterministic
width bound on its complement. This justifies sample reuse without
conditioning on the pilot. All smoothness and pilot accuracy arguments
belong to the approximation and intensity analysis.

## Why unrestricted placement fails

**Proposition 3.** Even for $f=1$ and fixed $m$ at each sample size,
widths between $1/(2m)$ and $3/(2m)$ do not suffice. For even $m\to\infty$
with $m=o(n)$ there is a family of $2^{m/2}$ partitions and a measurable
selection for which
$$
\frac{\mathbb E S(\hat P)}{m}\longrightarrow
1+\frac{\sqrt{2/3}}{\pi}.
$$
Choosing the smaller local score instead gives the minus sign.
All these partitions have $V(P)=m$ and zero approximation error.

Divide the unit interval into $b=m/2$ blocks of length $1/b$. In
each block split at fraction $t=1/4$ or $1/2$, choosing the larger
contribution to $S$ with deterministic tie breaking. This rule uses
only observed counts, $n$ and lengths. Write $\mu=n/b$, let $N$ be
the block count and $N_t$ its left subcount. The two-bin contribution is
$$
\frac{(N-\mu)^2}{\mu}
+\left(\frac{N_t-tN}{\sqrt{\mu t(1-t)}}\right)^2.
$$
The first term has expectation $1-1/b$. The two standardized contrasts
converge jointly to standard normals $X,Y$ with correlation
$\rho=1/\sqrt3$: each observation contributes centered nested indicators
within the block, giving covariance
$(\min(s,t)-st)/\sqrt{s(1-s)t(1-t)}$ after summation and normalization.
Each normalized summand is bounded by $C/\sqrt\mu\to0$, so the
triangular-array central limit theorem applies. Fourth moments are
bounded since the sum of fourth moments of the independent centered
summands is $O(1/\mu)$ and the sum of variances is one. This gives
uniform integrability of the maximum of the squared contrasts.

Finally $X+Y$ and $X-Y$ are independent normals, hence
$\mathbb E|X^2-Y^2|=4\sqrt{1-\rho^2}/\pi$. The expected maximum of
the squares is $1+2\sqrt{1-\rho^2}/\pi$. Sum the block expectations
(no independence across blocks is required) and divide by $2b$.
The minimum follows from the same calculation.

Thus linear log complexity can cost a first-order term. This is a
worst-case obstruction, not a necessary entropy condition for every
family. In particular the minimum-score rule beats every deterministic
grid **with the same bin count** to first order at the uniform density.
There is no contradiction with the unrestricted deterministic oracle,
which uses one bin for this density.
