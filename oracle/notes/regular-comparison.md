# When do irregular bins beat regular bins in mean squared error?

See [Universal heterogeneity](universal-heterogeneity.md) for the exact
reduction, matching logarithmic bounds and improved exterior ranges.

See [the H¹ extension](h1-fixed-width.md) for the squared-loss limit
in expectation, including densities with zeros, and score tolerances.

Research draft, unrefereed. The expectation argument below upgrades the
[rate proof](fixed-relative-width.md) independently of the exact-constant
argument. The comparisons use the proposed [local loss law](fixed-width-constant.md).
They concern first-order integrated squared error, with deterministic
tuning allowed to know the density. The regular benchmark uses equally
spaced bins on the known support.

## 1. Mean convergence and its precise assumption

Let $X_i$ be iid from a positive continuous density $f$ on $[0,1]$,
piecewise $C^{1,\eta}$ on finitely many intervals, each flat or with
$0<b\le |f'|\le B_0$. Assume at least one sloping piece. Use all real
partitions with minimum width $w_n\sim c n^{-1/3}$, $0<c<\infty$,
and empirical heights $g_I=N_I/(n|I|)$. For a fixed fitting power
$\alpha\ge0$ maximise $Q_\alpha-\lambda W_\alpha$ with any fixed
finite $\lambda\ge0$, as in [Power penalties](power-penalties.md).
Use any measurable choice whose nonnegative total score shortfall
$\Delta_n$ satisfies $E\Delta_n=o(n^{1/3})$. Deterministic tolerance
1 suffices even if a maximum is unattained.

**Moment claim.** $n^{2/3}\|g-f\|_2^2$ is uniformly integrable. With
deterministic tolerance $O(n^{1/3})$ it even has bounded moments of
every fixed finite positive order. Thus the probability limit from
the local law also holds in $L^1$ and
$$
 \lim_n n^{2/3} E\|g-f\|_2^2
 =\frac1c\int f(x) C(c^{3/2}|f'(x)|/\sqrt{f(x)},\lambda)\,dx .
 \tag{1}
$$
An $o_P(n^{1/3})$ score gap alone is insufficient. For instance switch
to the one-bin fit on $X_1\le n^{-1/3}$. This preserves the probability
statement but the scaled expectation diverges for a nonconstant density.
The expectation claim here is for squared error, including when the
fit uses likelihood. Forward KL has a separate empty-bin issue.

**Proof.** Write $L=1/w_n$, $P$ for the true law, $N$ for the counting
measure, $\bar f_I=P(I)/|I|$, $B=n\int(f-\bar f)^2$ and
$Z_I=(N_I-nP(I))/\sqrt{nP(I)}$. For every fixed $A$ an event $E_A$
of probability at least $1-O_A(n^{-A})$ satisfies simultaneously
$$
 |N(I)-nP(I)|\le K_A(\sqrt{n|I|\log n}+\log n)
$$
for all intervals. Use Bernstein over endpoints on a mesh of $n^{-3}$
and bracket each interval. On this event every allowed fitted height
lies in a fixed positive compact interval for sufficiently large $n$.

For dyadic lengths $l=2^jw_n\le1$ tile the support with cells of
length $l$ (truncate the last). For each cell $Q$ let $Y_Q$ be the
supremum of the absolute centred count over subintervals of the cell
and its two following cells together, divided by $\sqrt{nl}$.
Condition on the count in this enlarged cell. Bernstein for that count
and the conditional empirical CDF inequality give
$P(Y_Q>K(\sqrt x+x/\sqrt{nl}))\le K e^{-x}$ for $x\ge1$.
Indeed the conditional interval discrepancy is at most twice the
conditional CDF discrepancy times that count, and the residual
centering error is bounded by its absolute count error. Thus
$Y=\sum_Q Y_Q^2$ has $\|Y\|_p\le K_p L$ for each fixed $p\ge1$,
by Minkowski and the $O(L)$ cells. One cell can represent at most
one bin of length in $[l,2l)$ with left endpoint there, so
$\sum_I Z_I^2\le K Y$ uniformly.

On $E_A$ the centred term $U$ of the baseline-subtracted score obeys
$$
 |U|=\left|\int(\phi'_\alpha(f)-\phi'_\alpha(\bar f))d(N-nP)\right|
 \le K\sqrt{BY}+K_A(\sqrt B\log n+\log n).
$$
On a sloping bin use integration by parts and
$n|I|^3\lesssim n\int_I(f-\bar f_I)^2$ as in the rate proof.
At a junction the integrand is monotone on a bounded number of
pieces. Apply the interval bound to its positive and negative level
sets. For each piece and integrand $u$, Cauchy–Schwarz with weights
$t$ and $1/t$ from $n^{-2}$ up to $\|u\|_\infty$ bounds
$\int\sqrt{|\{|u|>t\}|}\,dt$ by
$O(n^{-2}+\|u\|_2\sqrt{\log n})$ over all positive levels.
There are only finitely many junction bins.

By curvature and Young's inequality the penalised cost on $E_A$ is
bounded below by $b_1 B-K_A(Y+\log^2 n)$ for some $b_1>0$.
The comparator of $\lfloor L\rfloor$ equal bins has $B=O(L)$
and cost at most $K_A(L+Y)$, since its penalty is $O(L)$.
Use the exact orthogonal decomposition
$n\|g-f\|_2^2=B+\sum\bar f_I Z_I^2$ to get on $E_A$
$$
 n^{2/3}\|g-f\|_2^2\le K_A(1+Y/L+\Delta_n/L).
$$
Off $E_A$ use $\int g^2\le1/w_n$ deterministically. The scaled loss
is therefore $O(n)$ even on exceptional samples. Choose $A>p+1$
for the desired moment, or $A>2$ for uniform integrability using
$\Delta_n/L\to0$ in $L^1$. This proves the moment claim.

## 2. A distributional criterion

Put $J=\int f'^2>0$, take $X\sim f$, and define
$$
 Z=\frac{f'(X)^2}{f(X)J},\quad E Z=1,\quad
 a=cJ^{1/3},\qquad R_* =\frac{3}{2\sqrt[3]6}=0.82548\ldots .
$$
The law $\mu$ of $Z$ records *where the slope is large relative to
sampling noise*, weighted by probability mass. It ignores the sign and
order of the slopes. All dependence on overall slope scale is in $J$.

For a regular histogram of width $l\sim a(nJ)^{-1/3}$, divided by
$(J/n)^{1/3}$ squared, the mean loss tends to $a^2/12+1/a$.
Indeed the squared projection bias is $l^2 J/12+o(l^2)$ by Taylor
expansion on the smooth pieces, with $O(l^3)$ at junctions. The exact
integrated variance is $(1-\sum p_I^2)/(nl)$. Optimise at $a=6^{1/3}$
to obtain $R_*$. Rounding the count changes nothing to first order.
Widths outside this order cannot improve it by the same bias and
variance bounds (bounded counts have positive bias).

**Even a regular count oracle has this leading constant.** With the
support and endpoints fixed, let an oracle see the sample and truth
and pick any integer number $m$ of equal bins. The scaled realised
minimum converges to the same limit in probability and mean.
For each $m$ write $N_j,p_j$ for counts and masses. The loss is the
deterministic projection bias plus
$$
 (m/n)V_m,\qquad V_m=n^{-1}\sum_j(N_j-np_j)^2.
$$
Uniformly on $\epsilon n^{1/3}\le m\le C n$, $V_m=1+o_P(1)$.
To prove it, first take independent Poisson counts of means $np_j$.
The variables $m(N_j-np_j)^2/n$ have bounded eighth moments there:
$np_j\asymp n/m\ge1/C$ up to fixed constants, and the centred
sixteenth Poisson moment is a polynomial of degree eight without
constant term. The average has mean 1 and centred eighth moment
$O(m^{-4})$ by expanding and discarding singleton indices.
Condition on total $n$ at cost $O(\sqrt n)$ in probability.
A union bound costs $O(\sqrt n\sum_{m\ge\epsilon n^{1/3}}m^{-4})
=o(1)$ at fixed tolerance. For $m>Cn$ take $C>4\int f^2$ and use
$\int g^2\ge m/n$ and the reverse triangle inequality. For small
$m$ the bias excludes $m<\epsilon n^{1/3}$ by choosing $\epsilon$
small. The resulting uniform approximation proves the probability
limit. Nonnegativity gives the lower bound on limiting means and the
optimal deterministic count gives the upper bound. This result does
not include choosing a grid origin or changing the support.

**Criterion.** In units of the best regular risk the best irregular
leading constant is
$$
 \boxed{\quad \mathcal R(\mu)=
 \inf_{a>0,\,\lambda\ge0}
 \frac{E_\mu C(a^{3/2}\sqrt Z,\lambda)}{aR_*}.\quad}
 \tag{2}
$$
This is an infimum of fixed-parameter limits. A strict win means
$\mathcal R<1$, equivalently the law is in the union of open half-spaces
$\int[C(a^{3/2}\sqrt z,\lambda)-aR_*]d\mu(z)<0$ over rational positive
$a$ and nonnegative rational $\lambda$. Continuity and bounded support
for each density justify the countable reduction. Thus the densities
where regular wins or ties form a convex set **in the law of $Z$**.
For any fixed $a\ge\sqrt{12R_*}$ regular wins or ties regardless of
price since every local bias is at least $\theta^2/12$ per length.

This criterion needs one universal Brownian function. It is not a
closed-form decision for arbitrary densities. Here are two ways to
extract information without knowing that function exactly.

## 3. A sufficient condition using just one integral

Define the dimensionless quantity
$$
 H_f=E Z^{1/3}=\frac{\int(f|f'|)^{2/3}}{J^{1/3}}\in(0,1].
$$
It equals one when the absolute slope of $\sqrt f$ is constant
almost everywhere. It is small when the derivative energy is carried
by a small amount of probability mass.

**Bounds.** For universal positive constants $b,K$,
$$
 bH_f\le\mathcal R(\mu)\le
 K H_f\,[\log(e/H_f)]^{2/3}.
 \tag{3}
$$
Consequently along any sequence in this density class the optimal
irregular-to-regular ratio tends to zero **if and only if**
$H_f\to0$. These are iterated comparisons, taking the sample limit
first for each fixed density. The later [lower bound](universal-heterogeneity.md) shows that
the logarithm in the upper bound is necessary up to constants.
The upper bound in (3) with an unspecified constant is Lean,
[`order_upper`](../lean/WidthLog/Order.lean), by a different proof. The
explicit test (4) is Paper.

For the lower bound, on a nonzero slope scale Brownian motion to
unit slope, then relax the floor and let the partition minimise
true error. This costs the positive universal Brownian oracle constant
$C_{\rm or}$ times $|\theta|^{2/3}$ per length by the
[oracle bounds](brownian-constant.md). Integration gives
$b=C_{\rm or}/R_*$. The inequality at zero slope is automatic.

For the upper bound use the local unit floor on length $R$. Denote
by $B,N,X$ the local bias, noise and cross term in
[the local law](fixed-width-constant.md), and set
$\xi_I=\int_I(t-\operatorname{mid}I)dW(t)/\sqrt{|I|^3/12}$.
Then $2|X|\le B/2+2\sum\xi_I^2$. For each dyadic length cell as
in §1 (now $l=1,2,4,\ldots$), let $M_Q$ be the supremum over intervals
of length $[l,2l]$ starting in the cell of
$$
 \sqrt{W(I)^2/|I|+2\xi_I^2}.
$$
This is the supremum of a separable centred Gaussian family by taking
unit projections, with maximal variance at most 2. Integration by
parts bounds it by five times the Brownian range on the triple
cell divided by $\sqrt l$, so $E M_Q\le m_0=5\sqrt{24/\pi}$.
Extend the motion beyond the right end if necessary. Gaussian
concentration gives $P(M_Q>m_0+t)\le e^{-t^2/4}$.
For $\lambda=2(m_0+t)^2$, $t>0$, integration gives
$$
 E(M_Q^2-\lambda/2)_+\le4(1+m_0/t)e^{-t^2/4}.
$$
There are at most $4R$ cells for $R\ge1$. Hence simultaneously
$N+2\sum\xi_I^2\le \lambda m/2+Y$ where
$E Y/R\le T(t)=16(1+m_0/t)e^{-t^2/4}$ by summing the excesses.

The selected objective is at least $(B+\lambda m)/2-Y$.
Its true loss $B+N$ is therefore at most twice the objective plus
$3Y$. Compare to equal deterministic lengths $l\ge1$ (rounding the
count down). Their expected objective per length tends to
$\theta^2 l^2/12+(\lambda-1)/l$. Dropping the negative term, use
$l=\max(1,(6\lambda/\theta^2)^{1/3})$, or let $l\to\infty$ on flats.
Fatou along an almost surely converging subsequence yields
$$
 C(\theta,\lambda)\le
 \theta^2/6+2R_*\lambda^{2/3}|\theta|^{2/3}+3T(t).
$$
For the clamped case use $\theta^2\ge6\lambda$ to bound $\lambda$
by $R_*\lambda^{2/3}|\theta|^{2/3}$.
Thus an explicit sufficient test for a win is
$$
 \boxed{\quad a^2/6+2R_*\lambda^{2/3} H_f +3T(t)/a<R_* .\quad}
 \tag{4}
$$
Take $a=\sqrt{H_f}$ and $t=\sqrt{6\log(e/H_f)}$ for (3).
For example $a=1/5$, $t=8$ certifies every $H_f\le0.005$.
These deliberately conservative constants are for proving existence,
not a tuning recommendation.

If $p=P_f(f'(X)\ne0)$, Jensen conditional on the nonflat region
gives $H_f\le p^{2/3}$. Thus (4) proves a strict advantage for
sufficiently small slope mass. The proof does not require an exact flat:
$H_f$ can be small with $p=1$.

## 4. A family with a one-dimensional decision rule

Take
$$
 f_b(x)=\frac{(1+\min(x/b,1))^2}{4-5b/3},\quad 0<b\le1.
$$
The sloping part has mass $p=7b/(12-5b)$, or $b=12p/(7+5p)$.
Here $J=4p/b^2$, $Z=1/p$ on the ramp and zero elsewhere, so
$H_f=p^{2/3}$. The same two-point law occurs for **any** continuous
piecewise linear square root of a positive density whose nonflat
pieces have the same absolute slope. Their arrangement does not
affect the comparison once $p$ is given.

For a trial Brownian slope $u>0$ on the ramp, use
$a=(p u^2)^{1/3}$, $c=a/J^{1/3}$. Write $A=C(0,\lambda)$ and
$B=C(u,\lambda)$. The trial wins precisely when
$$
 A+(B-A)p < R_* u^{2/3}p^{1/3}. \tag{5}
$$
Thus each trial wins on an interval (possibly empty), obtained by
solving the cubic $(B-A)x^3-R_* u^{2/3}x+A<0$ on $0<x\le1$
and cubing the endpoints. The union over trials is the exact winning
set in this family. No monotone transition in $p$ is assumed. At
$p=1$ the full problem reduces to the still open homogeneous
unit-slope comparison $\inf_{u,\lambda} C(u,\lambda)/u^{2/3}$ versus
$R_*$. A finite grid cannot settle a lower bound on that infimum.

The [homogeneous gap draft](homogeneous-gap.md) now reduces this
last question to explicit Brownian expectation inequalities. Their
Monte Carlo estimates do not yet certify the universal sign.

## 5. Checks on the ramp family

Run from [the simulation directory](../sim/fixed_width/).

```sh
g++ -O3 -std=c++17 -DRAMP slopes.cpp -o /tmp/ramp
/tmp/ramp | python3 ramp.py > ramp.csv
g++ -O3 -std=c++17 samples.cpp -o /tmp/ramp-samples
/tmp/ramp-samples < ramp.csv > samples.csv
```

**Local experiment.** [slopes.cpp](../sim/fixed_width/slopes.cpp)
optimises over every grid partition with floor one and grid spacing
$1/12$. [ramp.py](../sim/fixed_width/ramp.py) chooses one of 120 pairs
$(u,\lambda)$ separately for each $p$ by the lowest mean ratio from
(5) on 60 Brownian paths of length 128. Evaluate those fixed choices
on 60 independent paths, sharing paths across settings. See the
[local results](../sim/fixed_width/ramp.csv) for lengths 64 and 128
and standard errors. Comparisons across masses are correlated.

**Actual samples.** [samples.cpp](../sim/fixed_width/samples.cpp)
uses the selected parameters unchanged on independent samples of
size 125,000 and 1,000,000. For each case it draws 120 independent
multinomial count vectors with the exact cell probabilities of $f_b$,
sufficient for the grid problem. It maximises $2\ell-\lambda m$ by
dynamic programming with $M=\lfloor16/w_n\rfloor$ grid cells and
minimum length 16 cells. A second search allows only even interior
indices on the same samples. These are finite-grid versions of the
continuous rule. There is no sample-based tuning in this experiment.

The measured loss uses exact integrals of $f_b$ and $f_b^2$ on bins.
The denominator is the exact minimum **mean** integrated squared
error over deterministic regular counts at that sample size, computed
by enumeration with the lower bound $(m-\int f_b^2)/n$ on integrated
variance. This benchmark even knows $f_b$. Both designs use population
information for tuning. See [all sample results](../sim/fixed_width/samples.csv).

Ratio to optimal regular MISE. The sample columns use the finer grid.
Parentheses give Monte Carlo standard errors, conditional on the chosen
tuning. A value below 1 favours the selected irregular method.

| Ramp mass | $u$ | Price | Local, length 128 | $n=125{,}000$ | $n=10^6$ |
|---:|---:|---:|---:|---:|---:|
| 0.05 | 5 | 10 | 0.351 | 0.362 (0.010) | 0.367 (0.007) |
| 0.10 | 3 | 10 | 0.530 | 0.585 (0.015) | 0.559 (0.010) |
| 0.20 | 3 | 8 | 0.789 | 0.833 (0.021) | 0.801 (0.013) |
| 0.25 | 3 | 8 | 0.900 | 0.970 (0.022) | 0.950 (0.015) |
| 0.30 | 4 | 6 | 1.001 | 1.093 (0.028) | 1.092 (0.017) |
| 0.40 | 3 | 6 | 1.157 | 1.253 (0.028) | 1.222 (0.019) |
| 1.00 | 3 | 0 | 1.253 | 1.334 (0.027) | 1.348 (0.018) |

The selected settings change sides between masses 0.25 and 0.30
in the samples. At 0.30 the local experiment is close to a tie.
The length, grid spacing, finite sample size and finite tuning set
matter. A losing trial does not rule out a better irregular choice.
These observations do not establish a universal cutoff.
