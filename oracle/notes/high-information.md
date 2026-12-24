# A logarithmic correction to the information gap

Research proof draft. The [finite-rate theorem](finite-rate-gap.md) and the
[bin-budget theorem](bin-budget.md) are Lean inputs. The improvements here
are on paper. We use nats and empirical histogram heights throughout.

## Proposed result

Let $m=n^{1/3}$, $R=n^{2/3}L$, $B=CJ(f)$ and
$Q=\int_{\{f>0\}} |f'|^{2/3}f^{-1/6}$. For fixed nonconstant $H^1$ densities
with $Q<\infty$, as $r\to\infty$,
$$
 D_f(r)-B\ \asymp_f\ D_f^{\rm menu}(r)-B\
 \asymp_f\ (\log r/r)^5 .
$$
For $Q=\infty$ the ratio of either gap to $(\log r/r)^5$ tends to infinity.
These statements concern orders. The leading constant, the full curves and
equality of the two profiles are open. Take n to infinity at each fixed r
before sending r to infinity.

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

Fix a finite union I of disjoint half-open intervals with closures inside
$\{f>0\}\cap(0,1)$ and $Q_I>0$ defined by restricting Q to I. Write
$d=\min_{\bar I}f>0$. By the localized price theorem with price s on I
and zero elsewhere, simultaneously for every partition P on a common event
of probability tending to one,
$$
 R(P)+s M_I(P)/m\ge B+A s^{5/6}-\xi,\qquad A=c_0 Q_I ,
$$
for fixed $\xi>0,0<s\le d$. Here $M_I$ counts left endpoints in I. The
finite union price satisfies the hypotheses of [PriceFn](../lean/Budget/OrderPrices.lean)
since it is bounded, locally constant away from finitely many endpoints,
and pastes two integrable functions. Use also the zero-price inequality.

Set $k=K r/\log r$ with a sufficiently large universal K, say 64.
Put $s=(A/(4k))^6$ and $\delta=ks$. Eventually $s\le d$ and $\delta<1/2$.
Take $\xi=\delta/4$ and fix $\tau$ so small that coarsening costs at most
$\delta/4$ whenever $R\le B+1$. On the common event, any partition with
$R<B+\delta$ has a coarsening of risk at most $B+2\delta$ with at least
$km$ cells wholly inside I. Indeed the price inequality forces
$M_I/m\ge(4-1/4-2)k$, and at most one cell per component crosses its right
endpoint.

For each fixed original partition the coarsening is fixed too. If it has
too few such cells success on this event is impossible. Otherwise let j
be their number. Independent Poisson counts have means at least
$d\tau m^2$. With $W=(N-\lambda)^2/\lambda$ and fixed r, the Poisson CLT
gives $E\exp(-rdW)\le 2/\sqrt{1+2rd}$ for all these means once n is large.
For all sufficiently large r (depending on d) this is at most $r^{-1/4}$.
After conditioning on total n and applying Markov's inequality, the chance
of success on the common event is at most
$$
 O(\sqrt n)\exp\{r(B+1)m-j\log(r)/4\}.
$$
To make K universal, replace the tilt r by $r/(1+B)$ in the preceding
calculation. The bound $r^{-1/4}$ still holds eventually, and the first
term in the exponent becomes $rm$. Thus the probability is at most
$\exp(-4(r+1)m)$ for large n. These are precisely the hypotheses of
[profile_gap](../lean/HaarRisk/Gap.lean), giving
$D_f(r)-B\ge\delta/4=c Q_I^6(\log r/r)^5$ with universal $c>0$.
Exhaust the positive open set by finite unions after taking the lower limit
in r. This also proves the divergence assertion for infinite Q.

## Upper bound via a polynomial grid and sparse descriptions

Fix large $\lambda$, take $\tau=\lambda^{-6}$, $\epsilon=\lambda^{-40}$
and a uniform grid with $G=\lceil m/\epsilon\rceil$ cells. Start with any
partition of at most $\lfloor\lambda m\rfloor$ cells. Coarsen as above, then
round internal knots to the left grid endpoint. No collisions are possible.
Each new width is at least $1-2\epsilon/\tau$ times its old width.

For grid cell j let $U_j$ be the supremum of absolute centered **counts**
over all its prefixes. We have $E U_j^4\le C[(np_j)^2+np_j]$ for its mass
$p_j$. To see this, condition on its count K. The within-cell centered
supremum about the conditional CDF times K has fourth moment at most
$C K^2$ by integrating the Dvoretzky–Kiefer–Wolfowitz tail (zero for K zero).
The remaining discrepancy is bounded by $|K-np_j|$, controlled by the
binomial fourth moment. Half-open prefixes follow by one-sided limits.
Since f is bounded,
$\sum_j E U_j^4\le C_f(n+n^2\epsilon/m)$.

At most $\lambda m$ different grid cells contain moving endpoints. If the
centered masses change by $\Delta_i$, the correction to the scaled noise
vector has squared norm Z bounded by
$$
 Z=\sum_i m^2\Delta_i^2/h_i^{\rm new}
 \le \frac{C}{n\tau}\sqrt{\lambda m\sum_j U_j^4}.
$$
Indeed each shifted endpoint contributes at most $U_j/n$ to each of two
adjacent errors and the new widths exceed $\tau/(2m)$. Cauchy–Schwarz
gives the displayed bound simultaneously for all partitions. Denote the common right-hand side by Y. Hence
$\limsup_n EY\le C_f\tau^{-1}\sqrt{\lambda\epsilon}$, which is
$O_f(\lambda^{-13.5})$. The unshifted errors evaluated with the new
denominators cost at most $1+O(\epsilon/\tau)$ times the old noise.
Using $(a+b)^2\le(1+\tau)a^2+(1+1/\tau)b^2$ and the bias estimate gives
$$
 \limsup_n E\min_{\rm sparse\ grid}R
 \le G_f(\lambda)+O_f(\lambda^{-6}),
$$
where $G_f$ is the limiting bin-budget risk. This follows by taking the
infimum in the simultaneous bound before expectation. No measurable choice
of a free optimizer is needed. The budget risks stay bounded by monotonicity.

The menu of all grid partitions with at most $\lfloor\lambda m\rfloor$ cells
has log size at most $\lambda m\log(eG/\lfloor\lambda m\rfloor)+o(m)$ by
the binomial sum bound. This is at most $C_2\lambda m\log\lambda$ with
a universal constant for large $\lambda$ and n. Choose
$\lambda=r/(2C_2\log r)$ and use the bin-budget upper bound
$G_f(\lambda)-B\le C Q^6\lambda^{-5}$ when Q is finite.
This completes the proposed matching order.

For a future formalization [window_pairs](../lean/SharpRisk/Window.lean)
supplies measurable majorants of the fourth powers directly. Its extra
summed $O(G)$ term vanishes after normalization at fixed $\lambda$.
For the Poisson lower bound one can alternatively use the maximal atom
bound $O(\lambda_i^{-1/2})$ at mean $\lambda_i$. On the window
$|N-\lambda_i|\le\sqrt{\lambda_i}r^{-1/3}$ the total probability is
$O(r^{-1/3}+\lambda_i^{-1/2})$. Outside it the tilted exponential is at
most $\exp(-d r^{1/3}/(1+B))$. These bounds suffice in the stated order
of limits.
