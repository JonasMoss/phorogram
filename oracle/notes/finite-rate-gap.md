# A finite information rate leaves a positive oracle gap

**Verified in Lean** for the [information profiles](information-theorem.md).
The [main declarations](../lean/HaarRisk/FiniteRate.lean) are in the
OracleCount.HaarRisk namespace. The proof uses the [localized bin prices](bin-budget.md)
and applies to arbitrary finite empirical partitions.

**Theorem.** For any fixed nonconstant $H^1[0,1]$ density there is $c_f>0$ such that
for every finite $r\ge0$,
$$
 D_f^{\rm menu}(r)\ \ge\ D_f(r)\ \ge\ C J(f)+c_f(1+r)^{-5}.
$$
Consequently attaining unrestricted expected risk requires $I(X;P)/n^{1/3}$
to tend to infinity, by the same argument on any bounded-rate subsequence.
The diverging-budget construction gives the converse. The power here is a
lower bound only. The [subsequent high-rate draft](high-information.md) proposes matching bounds with a logarithmic correction. That extension is outside the Lean theorem.

Write $m=n^{1/3}$, $R=m^2L$, $B=CJ(f)$. We prove a useful stronger intermediate
statement. For every sufficiently large fixed $k$, there are measurable sample
sets $S_n$ of probability tending to one, and constants $c,t>0$ independent of
$k$, such that on $S_n$ all partitions have $R\ge B-\delta/4$, and
$$
 \sup_{P\ {\rm fixed}}\Pr(X\in S_n,\ R(X,P)<B+\delta)
 \le O(\sqrt n)\exp\{(B+\delta-tk)m\},\qquad \delta=c k^{-5}.
$$
The typical set matters. A fixed coarse partition can get unusually lucky on
an atypical sample.

## What is verified

* **finite_rate_gap** proves the displayed inequality and an eventual
  finite-sample lower bound at each fixed rate, uniform over all admissible
  selectors. The threshold sample size can depend on f and r.
* **interior_profiles** combines this with the strict improvement at positive
  rates. For $0<r<\infty$ we have $CJ<D_f(r)\le D_f^{\rm menu}(r)<KJ$.
* **sharp_budget_iff** handles any budget sequence $b_n$ in nats. There are
  achievable scaled expected risk bounds tending to $CJ$ if and only if
  $b_n/n^{1/3}\to\infty$. This holds separately for mutual information and
  log menu size. It concerns the existence of good rules under the budget.
* The proof of **finite_good_sets** uses the [Poisson estimate](../lean/HaarRisk/Occupancy.lean),
  [conditioning](../lean/HaarRisk/Condition.lean), [fixed-partition tail](../lean/HaarRisk/Test.lean),
  [empty-bin merge](../lean/HaarRisk/Merge.lean), [price gain](../lean/HaarRisk/Price.lean),
  [typical sets](../lean/HaarRisk/Typical.lean) and [parameter choices](../lean/HaarRisk/Parameters.lean).
  [Gap](../lean/HaarRisk/Gap.lean) transfers the resulting bound to data-dependent selection.
  For a fixed gap the formal statement only needs the typical set probability
  to be at least $1-\delta/(10(B+\delta))$.

To reproduce from the repository root, run

    lake build HaarRisk
    lake env lean oracle/lean/HaarRiskCheck.lean

## Information charges for occupied cells

Choose a closed interval $I$ strictly inside $(0,1)$ on which $f\ge d>0$ and
$f$ is nonconstant. Continuity and the intermediate value theorem give such
an interval by taking two distinct positive levels and the segment between
the last crossing of the first and the next crossing of the second. For fixed
P let O count occupied cells wholly inside I (endpoints immaterial for containment).
For a cell of length h and mass p, put $\lambda=np$ and $W=(K-\lambda)^2/\lambda$
with count K. Its noise contribution to $nL$ is $(p/h)W\ge dW$ inside I.

For $K\sim{\rm Pois}(\lambda)$,
$$
 E\exp\{t\,1_{K>0}-dW\}\le1,\qquad
 a=d/(1+10d),\quad t=\log(1+a/2)>0.
$$
For $\lambda<1/2$ a positive count gives $W\ge1/2$. Otherwise
$EW=1$, $EW^2=3+1/\lambda\le5$ and
$1-e^{-dw}\ge dw/(1+dw)\ge a(w-w^2/10)$ for $w\ge0$.
In this latter case the expectation is at most $(1+a/2)(1-a/2)$.
Multiply over independent Poisson cell counts and condition on total n.
That event has probability asymptotic to $1/\sqrt{2\pi n}$ and gives exactly
the multinomial law. Dropping all other nonnegative losses gives
$$
 E_X\exp(tO-nL)\le O(\sqrt n)
$$
uniformly over fixed P, irrespective of the number of empty cells.
Markov's inequality proves the displayed probability bound once we show that
$R<B+\delta$ on $S_n$ implies $O>km$.

## Charge only for bins starting in I

Use the existing [localized price theorem](../lean/Budget/OrderPin.lean)
with price s on $[u,v)$ and zero elsewhere, where $I=[u,v]$.
For a partition Q let $M_I(Q)$ count its left endpoints in $[u,v)$.
By that theorem and the [price identities](../lean/Budget/OrderPlace.lean),
for each fixed $0<s\le d$ and $\xi>0$, on a measurable sample set of probability
tending to one, simultaneously for **all** Q,
$$
 R(X,Q)+s M_I(Q)/m
 \ \ge\ B+\int_I(f|f'|)^{2/3}[P(s/f)-C]\,dx-\xi
 \ \ge\ B+A s^{5/6}-\xi .
$$
Here P in the integrand denotes the Brownian price function. The
[small-price bound](../lean/Budget/SmallLower.lean) gives
$A=c_0\int_I |f'|^{2/3} f^{-1/6}>0$, finite by the lower density bound
and positive by absolute continuity and nonconstancy on I.
Lean uses the equally sufficient constant
$c_0 M^{-5/6}\int_I(f|f'|)^{2/3}$ for a local upper bound $M$ on f.
It finds I around an interior point in the support of the positive risk weight.
The same theorem at zero price gives the common lower bound $B-\xi$.

Given an arbitrary original partition, merge each run of consecutive empty
cells into one, leaving every occupied cell intact. The fit and R are unchanged.
In the resulting Q the cells starting in $[u,v)$ form a consecutive list.
At most one occupied cell in this list can extend beyond v. Thus there are
at most $O+1$ occupied cells in the list and at most $O+2$ empty ones,
since no two empty cells are adjacent. In particular $M_I(Q)\le 2O+3$.
This works even when f vanishes on intervals elsewhere.

Choose $s=(A/(4k))^6\le d$ for k sufficiently large. Then $As^{5/6}=4ks$.
Take $\delta=ks=(A/4)^6 k^{-5}$, $\xi=\delta/4$, and let $S_n$ be the
intersection of the two sample sets above. If $O\le km$, then on $S_n$
$$
 R(X,P)=R(X,Q)\ge B+4ks-\xi-(2k+3/m)s\ge B+\delta
$$
for all sufficiently large n. This is exactly the implication needed.

## From a typical set to a risk bound

Choose $k=K(1+r)$ with K large enough that the fixed-partition probability
is at most $\exp(-4(r+1)m)$ for large n. For the event of success on $S_n$,
binary data processing against the product of the marginals gives
$$
 \Pr(X\in S_n,\ R(X,\widehat P)<B+\delta)
 \le \frac{I(X;\widehat P)+\log 2}{4(r+1)m}.
$$
For information at most $(r+1)m$ the right side is eventually below $1/3$.
The loss on $S_n$ is at least $B-\delta/4$ and on its unsuccessful part at
least $B+\delta$. Nonnegativity elsewhere gives expected risk at least
$B+\delta/4$ eventually, uniformly over selectors. This gives the claim by
taking the infimum over attainable risks. Joint measurability of the occupancy
count is unnecessary since we used it only for each deterministic partition.
