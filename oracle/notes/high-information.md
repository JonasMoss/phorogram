# A logarithmic correction to the information gap

**Verified in Lean.** [HighInformation.lean](../lean/HaarRisk/HighInformation.lean)
combines the [finite-rate machinery](finite-rate-gap.md) and the
[bin-budget theorem](bin-budget.md). Both rates charge the partition alone.
The heights are empirical. We use natural logarithms.

## Theorem

Let $m=n^{1/3}$, $R=m^2L$, $B=CJ(f)$ and
$Q=\int_{\{f>0\}} |f'|^{2/3}f^{-1/6}$. There are universal $0<c,K<\infty$
such that for each fixed nonconstant $H^1[0,1]$ density with finite $Q$,
for all sufficiently large $r$,
$$
0<c Q^6 (\log r/r)^5
\le D_f(r)-B \le D_f^{\rm menu}(r)-B
\le K Q^6 (\log r/r)^5 .
$$
In **high_information** the outer bounds also hold at every sufficiently
large sample size for each such fixed $r$. The lower bound applies to every
randomized description with mutual information at most $mr$. The upper
bound is attained as an inequality by a menu of log size at most $mr$.
The thresholds can depend on the density, and the sample threshold can
depend on the rate. For $Q=\infty$, **high_information_slow** proves that
both gaps divided by $(\log r/r)^5$ tend to infinity. The leading constant,
full curves and equality of the profiles remain open.

The intuition is that achieving the bin-budget risk with $\lambda m$ cells
costs order $\lambda\log\lambda$ nats per m. The price theorem forces many
effective cells. A fixed partition must get a large number of standardized
count errors simultaneously small. Independence after Poissonization supplies
the logarithm. For the reverse bound, polynomial positional precision suffices.

## Deterministic removal of short intervals

Write R as scaled squared bias plus scaled count noise. On a cell D of length h
these terms are $m^2\int_D(f-\bar f_D)^2$ and $m^2 e_D^2/h$, where
$e_D=P_n(D)-P(D)$. Set $E=\int|f'|^2$. For $0<\tau<1/4$ scan the cells
from left to right, merging until the accumulated length first reaches
$\tau/m$, then start again. Absorb a final undersized remainder into the
preceding group. This deterministic transformation of the partition alone
produces a coarsening with all lengths at least $\tau/m$ and
$$
 R_{\rm coarse}\le R+C_1\tau(R+E).
$$

Indeed noise decreases by Cauchy–Schwarz. Each merged interval either has
total length at most $3\tau/m$ or consists of one old cell D with extensions
of length at most $\tau/m$ on either side. In the first case use the interval
Poincaré inequality. In the second case compare with the old level $\bar f_D$
on the whole group. At either endpoint z of D,
$$
 |f(z)-\bar f_D|^2
 \le 2m\int_D(f-\bar f_D)^2 + 2m^{-1}\int_D |f'|^2 .
$$
For $h\ge1/m$ average over the adjacent $1/m$ of D, using absolute continuity
and Cauchy–Schwarz. For shorter D average $f(z)-f(y)$ directly over D.
On the extension the additional variation from z is bounded in square by
its length times the local derivative energy. Integrating and summing gives
the asserted scaled error. The same proof bounds the bias after moving each
endpoint by at most $\epsilon/m$ without crossing by the old scaled bias plus
$C_1\epsilon(R+E)$, using the old level on retained portions and the two
extension estimates on the rest.

## Lower bound via many small standardized errors

Fix $0<M<Q$. [HighPrice](../lean/HaarRisk/HighPrice.lean) chooses a
threshold $d>0$ such that the region $f\ge d$ carries at least $M$ of
the integral defining $Q$, and $\{f=d\}$ has zero length. This is possible
by monotone convergence and countability of positive-mass levels.
The price $s\,1_{\{f\ge d\}}$ is locally constant almost everywhere.
The price theorem implies that, simultaneously for every partition P on
a common event of probability tending to one,
$$
 R(P)+s N_d(P)/m\ge B+A s^{5/6}-\xi,\qquad A=c_0 M ,
$$
for fixed $\xi>0,0<s\le d$. Here $N_d$ counts left endpoints with $f\ge d$.
Use also the zero-price inequality.

[HighLower](../lean/HaarRisk/HighLower.lean) sets $k=64r/\log r$,
$s=(A/(4k))^6$ and $\delta=ks$. Eventually $s\le d$ and $\delta<1/2$.
Take $\xi=\delta/4$ and fix $\tau$ so small that coarsening costs at most
$\delta$ whenever $R\le B+1$. On the common event, any partition with
$R<B+\delta$ has a coarsening of risk at most $B+2\delta$. The price
inequality forces $N_d/m\ge(4-1/4-2)k$. By uniform continuity, a bin
starting at $f\ge d$ that dips below $d/2$ has length bounded below.
Discarding those boundedly many bins leaves at least $km$ with $f\ge d/2$
throughout for large n.

For each fixed original partition its coarsening is fixed too. If it has
too few qualifying cells, success on this event is impossible. Otherwise
let $j$ be their number. Independent Poisson counts have means
$\mu\ge (d/2)\tau m^2$. For $W=(N-\mu)^2/\mu$ and $a=d/(2(B+1))$,
[HighTest](../lean/HaarRisk/HighTest.lean) proves
$E\exp(-raW)\le r^{-1/8}$. Inside $|N-\mu|\le\sqrt{\mu}\,r^{-1/4}$
use the maximal Poisson atom bound $O(\mu^{-1/2})$. Outside, use
$\exp(-a\sqrt r)$. Take r sufficiently large and then n sufficiently large.
After conditioning on total n, the chance of success on the common event
is at most
$$
 O(\sqrt n)\exp\{rm-j\log(r)/8\}\le\exp(-4(r+1)m).
$$
The [profile gap lemma](../lean/HaarRisk/Gap.lean) gives
$D_f(r)-B\ge\delta/4=c M^6(\log r/r)^5$ with universal $c>0$.
Take $M=Q/2$ for finite Q and arbitrarily large M otherwise.

## Upper bound via a polynomial grid and sparse descriptions

Fix large $\lambda$, take $\tau=\lambda^{-6}$, $\epsilon=\lambda^{-40}$
and a uniform grid with $G=\lceil m/\epsilon\rceil$ cells. Start with any
partition of at most $\lfloor\lambda m\rfloor$ cells. Coarsen as above, then
round internal knots to the left grid endpoint. No collisions are possible.
Each new width is at least $1-2\epsilon/\tau$ times its old width.

[RoundWindow](../lean/HaarRisk/RoundWindow.lean) uses
[window_pairs](../lean/SharpRisk/Window.lean) to bound the fourth power
of each grid cell's largest absolute centered prefix count by a measurable
$K_j$, with $E\sum K_j=O_f(n^2/G)$ for large n at fixed $\lambda$.
For either left or right endpoints, at most $\lambda m$ distinct windows
contribute. Using $u^2\le a+u^4/a$ with $a=m^2/\lambda^{19}$ bounds
their summed squared count errors simultaneously by
$$
 Z=\lambda m a + \sum_j K_j/a,\qquad EZ=O_f(n/\lambda^{18}).
$$
The new widths exceed $\tau/(2m)$. Expanding the squared error with
$(u+v)^2\le(1+\tau)u^2+(1+1/\tau)v^2$ costs an additive
$O(Z/(n\tau^2))$ and inflates the old noise by $1+O(\tau)$.
Together with the [bias estimate](../lean/HaarRisk/ExtendBias.lean)
this yields [round_risk](../lean/HaarRisk/RoundRisk.lean). The common
additive term has expectation $O_f(\lambda^{-6})$. The common bound
permits taking the infimum before expectation without choosing a measurable
optimizer. [HighUpper](../lean/HaarRisk/HighUpper.lean) uses an arbitrarily
close comparator with scaled slack $\lambda^{-6}$.

[SparseCode](../lean/HaarRisk/SparseCode.lean) encodes a partition by its
set of left endpoints. Give a set of size $j$ weight $w^j$ with
$w=\lambda^{-40}$. The sum over all subsets is $(1+w)^{G+1}$ and each
admissible set contributes at least $w^{\lambda m}$. Hence log menu size
is at most $44m\lambda\log\lambda$ for large $\lambda$. Choosing
$\lambda=r/(44\log r)$ keeps this within $mr$. The bin-budget excess
is at most a universal constant times $Q^6/\lambda^5$, so for fixed
$0<Q<\infty$ the smaller rounding and coarsening terms are absorbed.
The large grid exponent is a proof device. This theorem gives no efficient
algorithm or data-only rule for choosing the best menu member.

## Verification

From the repository root run

    lake build HaarRisk
    lake env lean oracle/lean/HaarRiskCheck.lean
