# Phorograms and density estimation

Start with [identifying the order and initial space](recognizing-phorograms.md)
to classify a smooth one-sided generator. See [ordinary Sobolev theory](ordinary-sobolev.md) for approximation
and risk. There are two separate ways to choose a grid.

* For a fixed family, use [knot density and the plug-in rule](ordinary-sobolev.md#3-knot-density-for-a-fixed-generator).
  The [general count theorem](phorogram-plugin.md) covers the one-sided
  class. The [histogram](fancy-histogram.md) and [spline](spline-knots.md)
  notes cover the practical pilots.
* For unknown smoothness, use [penalized selection](ordinary-sobolev.md#4-penalized-selection-and-adaptation)
  and the [adaptive rate theorems](sobolev-adaptation.md).

See [endpoint powers](endpoint-powers.md) for singular initial functions,
unknown exponents and rates based on smoothness of the remainder.

See [initial spaces, null spaces and knot density](phorogram-null-spaces.md)
for the role of the zero knot and a fixed-design expansion for smooth
one-sided generators.

See the [smooth-generator theorem and proof](phorogram-theorem.md) for
rates with both constrained fitting and post-processing.

All norms and integrals on the observation interval use Lebesgue measure on
$[0,1]$. Write $\mathcal D=\{f\in L^2:f\ge0\text{ a.e.},\ \int f=1\}$.

## Definition 1. Phorograms

Fix a finite-dimensional initial space $\mathcal A\subset L^2[0,1]$
containing $1$. For a real generator $G\in L^2_{\rm loc}(\mathbb R)$
and finite knots $\tau\subset[0,1]$, a **$G$-phorogram** is a function
$$
g(x)=a(x)+\sum_{t\in\tau} b_tG(x-t),\qquad a\in\mathcal A,\ b_t\in\mathbb R.
$$
Write $V=\mathcal P_{G,\mathcal A}(\tau)$ for this linear space and
$\mathcal D_{G,\mathcal A}(\tau)=V\cap\mathcal D$ for its phorogram
densities. A one-sided generator vanishes a.e. on $(-\infty,0)$.
The scale is fixed. The coefficients may have either sign.

Omitting $\mathcal A$ denotes the default $\operatorname{span}\{1\}$.
With partition left endpoints as knots, the Heaviside generator and
default start give histograms. For $G(x)=x_+^k$, integer $k\ge1$, choose
$\mathcal A=\mathbb P_{k-1}$, polynomials of degree at most $k-1$.
The zero knot supplies $x^k$. This is exactly the degree-$k$, $C^{k-1}$
spline space with simple interior knots. Indeed, subtract a multiple of
each interior truncated power to cancel the corresponding jump in the
$k$th derivative. The remainder is a single polynomial of degree at most $k$.

## Definition 2. Empirical phorogram and density estimate

For i.i.d. observations from a density $f$ and deterministic knots, define
$$
\widetilde f=\arg\min_{g\in V}
\left\{\|g\|_2^2-\frac2n\sum_{i=1}^n g(X_i)\right\}.
$$
Fix finite measurable representatives of a basis and evaluate by linear
extension. The choice is immaterial almost surely for a fixed space.
For any orthonormal basis $e_1,\ldots,e_D$ of $V$ with $e_1=1$,
completing the square gives $\widetilde f=\sum_j(P_ne_j)e_j$ where
$P_n$ denotes sample averaging. Thus $\int\widetilde f=1$.
Our default density estimate is the $L^2$ projection onto all densities
$$
\widehat f=\Pi_{\mathcal D}\widetilde f=(\widetilde f-\lambda)_+,
\qquad \int(\widetilde f-\lambda)_+=1.
$$
The integral is continuous in $\lambda$, at least one at zero, strictly
decreasing while positive and tends to zero at infinity. Thus a unique
$\lambda\ge0$ exists. For any $p\in\mathcal D$,
$\langle\widetilde f-\widehat f,p-\widehat f\rangle\le0$ since
$\widetilde f-\widehat f\le\lambda$ with equality wherever $\widehat f>0$,
and $\int(p-\widehat f)=0$. This proves the projection formula.
The result need not belong to $V$. Ordinary histograms are unchanged.

An alternative is $p=\widetilde f_+/\int\widetilde f_+$. The denominator
$Z$ is at least one and $Z-1\le\|\widetilde f_+-f\|_2$. Thus
$\|p-f\|_2\le(1+\|f\|_2)\|\widetilde f-f\|_2$. Projection gives the
sharper factor one. Neither correction requires the fit to remain in $V$.

## Proposition 1. Risk and consistency

For bounded $f\in\mathcal D$ and fixed design,
$$
\mathbb E\|\widehat f-f\|_2^2
\le\mathbb E\|\widetilde f-f\|_2^2
=\inf_{v\in V}\|v-f\|_2^2+
\frac1n\sum_{j=2}^D\operatorname{Var}_f(e_j(X))
\le\inf_{v\in V}\|v-f\|_2^2+\frac{(D-1)\|f\|_\infty}{n}.
$$
The first inequality holds sample by sample by projection. The equality
is Pythagoras and unbiasedness of the empirical coefficients. Each second
moment is bounded by $\|f\|_\infty$ and $D\le\dim\mathcal A+|\tau|$.

For any one-sided generator satisfying $\int_0^\epsilon G^2>0$ for every
$0<\epsilon\le1$, vanishing partition mesh and $m=o(n)$ suffice for
consistency with fixed initial space and $m$ partition left endpoints.
Indeed, if $v$ is orthogonal to all continuum translates, reflecting it
about $1/2$ and convolving with $G$ truncated to $[0,1]$ gives zero on
$(0,1)$. Titchmarsh forces the reflection to vanish a.e. on $(0,1)$.
Approximate finite sums by nearby available knots using continuity of
translation in $L^2$. No positive approximation lemma is needed.

## Optional variant. Requiring the estimate to stay in the space

For the remainder use the default initial space. Write
$\widehat f_V=\Pi_{\mathcal D_G(\tau)}\widetilde f$, equivalently the
empirical minimizer over phorogram densities. This projection exists
because the set is closed, convex and contains $1$. In this section
only, $\widehat f$ in the constrained risk proof denotes $\widehat f_V$.

## Proposition 2. Density approximation on arbitrary refining meshes

Let $G$ be one-sided and admit a bounded Riemann-integrable representative
on $[0,1]$. For each partition $0=t_0<\cdots<t_m=1$ use its left endpoints
as knots. The following are equivalent.

1. $\int_0^\epsilon |G(s)|^2\,ds>0$ for every $0<\epsilon\le1$.
2. Along every sequence with mesh tending to zero, for every $f\in\mathcal D$,
   $\inf_{g\in\mathcal D_G(\tau)}\|f-g\|_2\to0$.
3. $\overline{\bigcup_{\tau}\mathcal D_G(\tau)}^{\,L^2}=\mathcal D$,
   where the union runs over finite knot sets.

In particular, for any CDF supported on $[0,1]$ the exact condition is
$G(x)>0$ for every $x>0$. This includes jumps and singular continuous CDFs.

### Proof

Assume 1. We first approximate continuous functions uniformly. Set $G=0$
on the negative half-line and truncate beyond 1 for the convolution argument.
For continuous $q$ define
$$
Tq(x)=\int_0^1 q(t)G(x-t)\,dt.
$$
This is continuous by translation continuity in $L^1$, and vanishes at zero.
We claim that constants plus these functions are uniformly dense in $C[0,1]$.
By Hahn–Banach and the Riesz representation theorem it suffices to show
that any finite signed measure $\nu$ annihilating them vanishes.
Fubini and testing against all continuous $q$ give
$$
\int_{[t,1]} G(x-t)\,d\nu(x)=0\quad\text{for a.e. }t\in[0,1].
$$
Reflect $\nu$ by $x\mapsto1-x$ to obtain $\rho$. Then $G*\rho=0$ a.e.
on $(0,1)$. To use only the function version of Titchmarsh's convolution
theorem, put $H(s)=\rho([0,s])$ for $0\le s\le1$ and zero elsewhere.
For $0<s<1$, Fubini gives
$$
(G*H)(s)=\int_0^s(G*\rho)(u)\,du=0.
$$
The left essential support endpoint of $G$ is zero. Titchmarsh therefore
forces $H=0$ a.e. on $(0,1)$. Right continuity gives $H=0$ throughout
$[0,1)$, so $\nu$ is supported at zero. Since it annihilates constants,
$\nu=0$. This proves the claim.

Next approximate $Tq$ by the actual phorogram
$$
S_\tau q(x)=\sum_{j=0}^{m-1}G(x-t_j)\int_{t_j}^{t_{j+1}}q(t)\,dt.
$$
The uniform error is bounded by $\|q\|_\infty$ times the sum of interval
lengths times the oscillations of $G$ on $[x-t_{j+1},x-t_j]$. These
intervals partition $[x-1,x]\subset[-1,1]$. The bound tends to zero
uniformly in $x$. Indeed, fix a partition of $[-1,1]$ with arbitrarily
small upper minus lower Darboux sum. Intervals contained in its cells
contribute at most that difference. Those straddling a partition point
have total length at most the number of interior points times the mesh,
and oscillation at most $2\|G\|_{\rm sup}$. Thus each continuous target
can be approximated uniformly on all sufficiently fine meshes.

Continuous densities are dense in $\mathcal D$ in $L^2$ by continuous
approximation, taking positive parts, and normalizing. For a continuous
density $p$, choose $v\in\mathcal P_G(\tau)$ with $\|v-p\|_\infty\le\delta$.
Then
$$
g=\frac{v+\delta}{\int_0^1(v+\delta)}\in\mathcal D_G(\tau),\qquad
\|g-p\|_2\le 2\delta(1+\|p\|_2),
$$
since the denominator lies in $[1,1+2\delta]$. This proves 2, which
implies 3 by closedness of $\mathcal D$. If 1 fails, every phorogram
is constant a.e. on a common initial interval, precluding approximation
of the density $2x$. Thus 3 implies 1. $\square$

## Why unrestricted linear density is insufficient

Take $G(x)=x^{-1/4}\sin(1/x)$ on $(0,1]$ and zero elsewhere.
It is locally square integrable and starts immediately. Its translates
span a dense subspace of $L^2[0,1]$. Indeed, reflecting an orthogonal
function about $1/2$ gives a function whose convolution with $G$ vanishes
on $(0,1)$, so Titchmarsh forces it to vanish a.e.

Yet every nonnegative phorogram is constant a.e. At any knot $t<1$
with nonzero coefficient, that term is essentially unbounded below
immediately to the right of $t$, while earlier terms are locally bounded
there and later terms vanish on a sufficiently short interval. A knot
at 1 contributes zero a.e. Hence $\mathcal D_G(\tau)=\{1\}$ for every
finite $\tau$. The regularity hypothesis of Proposition 1 is sufficient.
This example does not establish its necessity.

## Corollary. Mean integrated squared error consistency

Under Proposition 2, condition 1, bounded $f\in\mathcal D$, deterministic
vanishing mesh and $m=o(n)$, the empirical phorogram satisfies
$$
\mathbb E_f\|\widehat f_{G,\tau}-f\|_2^2
\le \inf_{g\in\mathcal D_G(\tau)}\|g-f\|_2^2+
\frac{(m+1)\|f\|_\infty}{n}\longrightarrow0.
$$
Indeed let $e_j$ be an orthonormal basis of the space, $P_n$ the empirical
measure, $P$ the sampling law and $\xi=\sum_j[(P_n-P)e_j]e_j$.
The estimator is the metric projection of $f+\xi$ onto $\mathcal D_G(\tau)$.
For any feasible $g$, the projection inequality gives
$$
\|\widehat f-f\|_2^2\le\|g-f\|_2^2+
2\langle\xi,\widehat f-g\rangle-\|\widehat f-g\|_2^2
\le\|g-f\|_2^2+\|\xi\|_2^2.
$$
Take expectations and use $\mathbb E\|\xi\|_2^2=
n^{-1}\sum_j\operatorname{Var}_f(e_j(X))\le(m+1)\|f\|_\infty/n$.
