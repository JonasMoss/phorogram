# Full-sample selection among many linear smoothers

Working argument, separate from [007's report](../reviews/full-sample-007.md).
This extends [the projection calculation](full-sample-counts.md) to
nonprojections and much larger deterministic lists. It uses scalar Bernstein
bounds throughout. All risk assertions are pointwise in a fixed density.

## A sufficient condition

On the line or unit interval let $F=\|f\|_\infty<\infty$. For $p$ deterministic
measurable real kernels put $Q_j u(x)=\int K_j(x,y)u(y)\,dy$ and
$g_j(x)=n^{-1}\sum_i K_j(x,X_i)$. Suppose, uniformly over the list,
$$
 \|Q_j\|_{2\to2}\le B,\qquad
 \max\{\sup_x\int K_j(x,y)^2dy,\ \sup_y\int K_j(x,y)^2dx,\
 \sup_{x,y}|K_j(x,y)|\}\le L,\quad 1\le L\le C_0 n^{5/12}.
$$
Also assume $\sup_{j,x}\int |K_j(x,y)|dy\le B$, which ensures
$\|Q_j f\|_\infty\le BF$. Use bounded versions, and take $B,C_0$ fixed. No symmetry, positivity,
idempotence or common grid is needed. Write $s=\log(2p)$ and assume
$s=o(n^{1/3})$. Define
$$
 d_n=\frac{\sqrt{Ls}+s}{n},\qquad
 R_j=\|g_j-f\|_2^2,\quad r_j=\mathbb E R_j,\quad
 S_j=\|g_j\|_2^2-2U_n K_j ,
$$
where $U_n$ averages over ordered distinct pairs. For any nonempty
measurably chosen sublist $\mathcal A$ contained in
$\{j:S_j\le\min_i S_i+\eta\}$ with $\eta\ge0$, even random,
$$
 \mathbb E\max_{j\in\mathcal A}R_j
 \ \lesssim_{F,B,C_0}\ \min_j r_j+d_n+\mathbb E\eta . \tag{1}
$$
The statement holds also when $\mathcal A$ is the whole score band.
The proof below supplies constants independent of the list.

Thus a single good comparator with $r_j=o(n^{-2/3})$ protects the entire
near-winning set if $\mathbb E\eta=o(n^{-2/3})$ and $Ls=o(n^{2/3})$.
At $L=O(n^{1/3})$ this permits $\log p=o(n^{1/3})$, for example
$p=\lfloor\exp(n^{1/4})\rfloor$. At $L=O(n^{5/12})$ use $\log p=o(n^{1/4})$.
These are sufficient sizes, not impossibility thresholds.
For a dyadic list of logarithmic size, $s=O(\log\log n)$.

Let $\mathcal H_n$ be the common grid family with sharp oracle limit
and let $H_j$ minimize distance to $g_j$ there. By the pathwise triangle
inequality from the [paper](../note/histograms.tex),
$$
 \sqrt{\mathbb E\max_{j\in\mathcal A}\|H_j-f\|_2^2}
 \le \sqrt{\mathbb E\inf_{H\in\mathcal H_n}\|H-f\|_2^2}
       +2\sqrt{\mathbb E\max_{j\in\mathcal A}R_j}.
$$
Every data-dependent choice in this band attains the sharp constant.
A second choice can use histogram complexity or stability. This controls
the worst loss in the band, without guaranteeing that the band contains
many different histograms. The geometric construction in the report is
a different source of multiplicity.

## Proof of (1)

Suppress $j$. Put $a=Qf$, $b=a-f$, and
$\xi_y=K(\cdot,y)-a$. Set $A(x,y)=\langle\xi_x,\xi_y\rangle$,
$D(y)=\|\xi_y\|_2^2$ and $u(y)=\langle b,K(\cdot,y)\rangle$.
Expansion gives $r=\|b\|^2+PD/n$ and
$$
 R-r=2(P_n-P)u+n^{-1}(P_n-P)D+(1-1/n)U_n A .
$$
Double centering $K$ under $P$ (subtract both conditional means, add the
grand mean) gives the identity
$$
 S+\|f\|^2+2(P_n-P)f=R-2(P_n-P)b-2U_n K^\circ.
$$
In particular the noisy term common to all scores disappears in comparisons.

Here and below constants may depend on $F,B,C_0$. The two linear terms
$u,b$ have population second moments bounded by $C\|b\|^2$ by the
operator bound, and suprema at most $C\sqrt L$ by Cauchy-Schwarz
and $\|f\|_2\le\sqrt F$. Also $D\le4L$.
For $t=s+x$, $x\ge0$, $t\le n^{1/3}$, scalar Bernstein and a union bound
give, except with probability $C e^{-x}$, simultaneous bounds
$$
 |(P_n-P)u|+|(P_n-P)b|
 \le \epsilon r+C_\epsilon(\sqrt{Lt}+t)/n
$$
Indeed $b$ has bounded envelope. For $u$ the sharper envelope $\sqrt L\|b\|$ absorbs the
linear Bernstein part by Young since $Lt/n=O(1)$. The $D$ term after
division by $n$ costs $O(L\sqrt{t/n}/n)$, within the stated bound.

Both $A$ and $K^\circ$ are canonical under $P$ (both one-variable
means vanish), with supremum $O(L)$, row and column second moments
under $P$ at most $CL$, and operator norm on $L^2(P)$ at most $C$.
For $K$ the latter follows by multiplying by $\sqrt f$ on both sides,
then centering by orthogonal projections. For $A$ use the map
$v\mapsto\int \xi_y v(y)\,dP(y)$ from $L^2(P)$ into $L^2(dx)$.
It equals $Q$ applied to $f(v-Pv)$, so its norm is at most $B\sqrt F$.
Its Gram operator is $A$, and applying its adjoint to each $\xi_x$
also gives the section bounds.

The lemma below shows that the expected maximum of each absolute
canonical term is $O(d_n)$. Integrating the preceding linear bounds with
fixed sufficiently small $\epsilon$ gives a nonnegative common remainder
$Z$ with $\mathbb E Z=O(d_n)$ and simultaneously
$$
 |R_j-r_j|\le r_j/4+Z,\qquad
 |S_j+\|f\|^2+2(P_n-P)f-r_j|\le r_j/2+Z .
$$
For clarity, integrate the excess beyond the relative terms from $x=0$
to $n^{1/3}-s$ with tail $C e^{-x}$, using
$\sqrt{L(s+x)}+s+x\le (1+x/s)(\sqrt{Ls}+s)$.
The remaining probability is exponentially small and all quantities are
polynomially bounded. Comparing scores with the best deterministic $r_j$
and taking the maximum proves (1).

## Canonical maximum lemma

Under the canonical bounds above,
$\mathbb E\max_j|U_n H_j|\lesssim d_n$.
Take a uniformly random balanced split of the indices independent of the
data. The average over directed cross pairs has conditional mean $U_n H$
given the sample. Convexity reduces the expected maximum to that of a
single split with independent groups $X_i,Y_l$ of sizes comparable to $n$.

For one kernel write $S_j=\sum_{i\le j}H(X_i,\cdot)$ in $L^2(P)$
(here $j$ counts observations). With probability at least $1-e^{-t}$,
$$
 \max_j\|S_j\|\le R=C_1\sqrt{n(L+t)},\qquad 1\le t\le n^{1/3}.
$$
Indeed the sum of squared increments is at most $CnL$. The cross terms
$2\langle S_{i-1},H(X_i,\cdot)\rangle$ stopped after the first exit
form martingale differences of size at most $C R\sqrt L$ and conditional
variance at most $C R^2$ by the operator bound. The scalar martingale
Bernstein bound at the final stopped time gives an upper bound
$C R(\sqrt{nt}+\sqrt L\,t)$ except with probability $e^{-t}$.
This bound follows directly by iterating the scalar Bernstein mgf bound
conditionally. Since $Lt\le Cn$, the sum of both bounds is below $R^2$
for sufficiently large $C_1$, excluding an exit.

For the final sum $S$, clip $S(y)$ to $[-M,M]$, with
$M=C_2(\sqrt{nLw}+Lw)$, $w=t+5\log n$. At fixed $y$, Bernstein over
the first group bounds clipping probability by $2e^{-w}$.
The expected $P$-integral of the absolute clipping error is at most
$CnL e^{-w}$, since $|S|\le CnL$. Both the second-group empirical
average of this error and its population average are thus at most
$CL n^{-4}$ except with probability $C e^{-t}$ by Markov.
Conditionally on the first group the clipped function has variance at
most $R^2$ on the preceding good event. Bernstein on the second group,
using $PS=0$, then bounds the absolute cross average by
$$
 C\left(\frac{R\sqrt t}{n^{3/2}}+\frac{Mt}{n^2}+L n^{-5}\right)
 \lesssim(\sqrt{Lt}+t)/n .
$$
For the second inequality use $w=O(n^{1/3})$, $wt=O(n)$ and $Lw=O(n)$.
A union bound at $t=s+x$ (or $t=1+s+x$) and the same integration as
above give the result. The auxiliary $\log n$ in the clipping proof
does not appear in the final price of searching the list.

## Concrete lists and a way to select

* Retain the dyadic half-count or moment candidates up to $k\le n^{1/3}$.
  The proof in [full-sample counts](full-sample-counts.md) only needs
  this range. Their absolute row integrals are bounded since $|z|\le1/2$
  and $|r|\le8$. The list has a comparator with risk $o(n^{-2/3})$
  by taking the infimum over the fixed-$T$ bounds. The extra grid
  resolution used by the final histogram need not inflate $L$.
* At a dyadic resolution near $n^{1/3}$ group the blocks in $d$ consecutive
  groups inside $[0,1]$, $d=\lfloor n^{1/4}\rfloor$ for large $n$. In
  each group independently allow either count contrast. The kernels are
  block diagonal, so the bounds are uniform over all $2^d$ patterns.
  On the line fix the choice outside $[0,1]$. Append these candidates
  to the preceding list. Both terms of the score split over groups.
  The best pattern is found by $d$ binary comparisons. One can also
  permit patterns within a total deterministic score allowance
  $\eta=o(n^{-2/3})$. The theorem covers the winning band, not every
  losing pattern at this resolution.
* On the line one may include convolution kernels $k\psi(k(x-y))$
  for any fixed bounded, integrable, symmetric probability density with
  finite first absolute moment, at dyadic $k\le n^{1/3}$. Young's
  inequality verifies the bounds. These supply their own good comparator:
  $k(f(\cdot-u/k)-f)$ tends in $L^2$ to $-uf'$ and its norm is bounded
  by $|u|\|f'\|_2$. Integration against $\psi$ cancels the first-order
  term, giving squared bias $o(k^{-2})$ and variance $O(k/n)$.
  The construction includes Gaussian kernels and does not require
  the pilot to be a projection. Combining different families still
  requires a deterministic dictionary satisfying the bounds.
* A growing regular linear spline list also qualifies. Its nodal hat
  Gram matrix on a $k$-cell grid has strict row diagonal dominance
  margin at least $1/(6k)$. Its inverse has maximum absolute row sum
  at most $6k$ (test at a coordinate of maximum modulus). Nonnegative
  hats sum to one and their integrals are at most $1/k$. Hence the
  kernel has absolute row integral at most six and supremum at most
  $6k$. The other bounds and bias follow from orthogonal projection
  as in the full-sample note. Score before any density correction.

## A different log: the cost of unrestricted refinements

The $r\log n/n$ price in [the referee's refinement argument](../reviews/full-sample-007.md)
cannot generally be removed on a polynomially fine grid. Here is a
compact example. Take the uniform law, the one-bin histogram, and
$G\asymp n^{5/12}$ equal cells. Put $\lambda=n/G$ and
$r=\lfloor n^{1/3}/\log n\rfloor$. With probability tending to one there
are at least $r$ cells with
$$
 N_i\ge\lambda+\tfrac14\sqrt{\lambda\log n}.
$$
To see this, start with independent Poisson counts of mean $\lambda$.
Stirling's formula on the next $\lfloor\sqrt\lambda\rfloor$ integers
above this threshold gives each point probability at least
$\lambda^{-1/2} n^{-1/32-o(1)}$ (expand
$(1+x)\log(1+x)-x=x^2/2+O(x^3)$). Thus the expected number of high
cells is at least $n^{5/12-1/32-o(1)}\gg r$. The binomial lower tail
is exponentially small in this expectation. Conditioning on the total
being $n$ costs at most $O(\sqrt n)$, by Stirling again.

Choose the first $r$ such cells, isolate each with its two endpoints
and use all empirical frequencies. This adds at most $2r$ knots.
Each isolated cell contributes at least $\log n/(16n)$ to integrated
squared loss. Consequently the scaled loss is at least $1/16-o(1)$
with high probability, although the original risk was zero. Even if a
prescribed budget is $r$ knots, isolating $\lfloor r/2\rfloor$ cells
suffices for a positive excess. This establishes sharpness in order
for an unrestricted, worst-case guarantee at this grid size. It does
not say that ordinary or specially chosen refinements pay this cost.
