# Referee report on the heavy-tail counts

Report on [heavy-tail-counts.md](../notes/heavy-tail-counts.md), read against the [draft](../note/count-growth.tex) and
[general-densities.md](../notes/general-densities.md) (written [G] here). Notation as in the note.

## Verdict

**Correct.** I rederived sections 1 to 5 and found no fatal error and no gap. All orders in the table hold, as do the $o(n)$ claim for $H^1$ densities
and the absence of a universal sublinear rate. The issues below are minor. No disagreement with Theorem 2 or Proposition 4 of [G].

| Part | Verdict |
|---|---|
| 1. Densities, conventions, table | Correct (issue 1) |
| 2. Split calculation, relative accuracy, forced knots | Correct |
| 2. Rows 1 and 4, lower bound | Correct (issue 2) |
| 3. Upper bound per shell and its sums | Correct (issue 3) |
| 4. Fixed interval, $I(f)=\infty$ | Correct, given the draft's two Poisson lemmas |
| 4. Borderline $p=3/2$ | Correct, given the same lemmas (issue 4) |
| 5. $\mathbb E m_n^+=o(n)$ | Correct |
| 5. Construction for given $r_n$ | Correct, and a one-symbol change proves more (remark A) |
| 6. Tolerance | Correct as a remark, no theorem claimed |

## The delicate points

**Split calculation (section 2).**

* The reduction $\frac{ab}{a+b}D(2d-D)$ is exact.
* $u\ge f(x)$ holds for $l\ge-1$, since $|y|\le x$ on $[l,x)$ once $x\ge1$. "At least half of $[x,r)$ lies beyond $2x$" is equivalent to $r\ge3x$, so $v\le\frac12(1+f(2x)/f(x))f(x)\to\frac34f(x)$.
* $v\le0.8f(x)\le0.8u$ gives $u+v\le9d$, so $|D-d|\le0.45d$ and the gain is at least $0.79\,d^2ab/(a+b)$. $d$ is the true difference, so nothing is lost for very long bins.
* *Long bins.* The test covers all lengths $t\ge K$ up to the ends of $[0,n]$. A bin beyond the last observation is covered too. The bracketing between integers makes the sum over $t$ geometric.
* *Observations at the cut.* The centers are deterministic, so almost surely none is an observation. An observation at $l$ or $r$ is covered by the one-sided limits.

**Distinct bins.** Knots forced by $z_i<z_j$ lie at most at $z_i+K$ and at least at $z_i+5K$. The interval between has at least $4.75K-1.05K=3.7K>0$ observations, so some occupied bin lies entirely
between the two knots. Different consecutive pairs give different bins. The count is at least the number of good centers minus one.

**The infimum need not be attained.** This is handled. For a fixed sample there are finitely many centers, $\min(a,b)$ is bounded below by a quantile spacing and $d\ge0.2f(x)>0$. So one positive gain works for all
bins. The excluded bins with $l<-1$ cost a fixed amount. Hence the bound holds for the limiting counts.

**Conditioning.** Each test uses increments up to distance $A\log n$. Within a residue class modulo $O(\log n)$ the tests are independent. The failure probability is at most
$C\log n\,e^{-cn^\delta/\log n}+Cn^{1-cA}=o(n^{-1/2})$, and conditioning costs $O(\sqrt n)$. The number of centers is of order $n^{1/p}$, $n/\log n$ and at least $\sqrt n$ in the three uses, so it is polynomial each time.

**Upper bound per shell.** With $h=\lambda^{2/3}$ and $b\asymp wh/\lambda$ I get bias $n q b^3/w^3=h^3/\lambda^2=1$ and noise $(\Delta W)^2/h$ per piece, with $\lambda^{1/3}$ pieces. The constants use only $f\asymp q/w$ and $|f'|\le Cq/w^2$. These hold uniformly over the shells, since
$s$ changes by a factor at most $e$ and the logarithmic factors by a bounded one. The replacement keeps both end knots, so locality is exact. The Hölder step is right:
$$
T2^{-j/2}\,(T2^j)^{1/4}\,T^{3/4}=T^22^{-j/4},\qquad T^2=\lambda^{2/3}.
$$
It uses a common random bound on the number of selected leaves, so taking the supremum over near-minimizers is allowed.

**Sums.** With $M=n^{1/p}$:

| | $\sum_{j\le M}\lambda_j^{2/3}$ | $\sum_{j>M}\lambda_j$ |
|---|---|---|
| $1<p<3/2$ | $n^{1/p}$ | $n^{1/p}$ |
| $p=3/2$ | $n^{2/3}\log n$ | $n^{2/3}$ |
| $p>3/2$ | $n^{2/3}$ | $n^{1/p}$ |
| last row, cut at $\sqrt n$ | $\le n^{5/6}$ | $n/\log n$ |

**Borderline case.** On shell $j$: $w/\ell\asymp\lambda_j^{1/3}\ge cn^{1/6}$ and $M\asymp\lambda_j^{2/3}\ge cn^{1/3}$, uniformly for $j\le n^{1/3}$. So one choice of the local constants serves all shells, and a union over $n^{1/3}$ shells is harmless.

* *Anchors.* A bin without a knot in an outer quarter leaves at least $w/8$, hence probability time at least $c\lambda_j$, on each side of the cut. The derivative bound gives $v\le(1-\eta)f(x)$. With tolerance $\eta/4$ one gets $|D-d|\le\frac\eta4(u+v)\le\frac d2$.
  The failure probability $O(\sqrt n\sum_je^{-c\lambda_j})$ tends to zero, since $\lambda_j\ge c\sqrt n$.
* *Both signs of $f'$.* For decreasing $f$ one needs $A-P_n\in(2D,0)$ with $D<0$. Just left of the first upward passage this holds, and an observation there would force an earlier passage. This is right.
* *Sum.* $\sum_{j\le n^{1/3}}\lambda_j^{2/3}\asymp n^{2/3}\cdot\frac13\log n$. Buffer knots separate the counts within and between shells.

**The $o(n)$ claim.** $\{f>0\}$ is open because $f$ is continuous, so finitely many compact intervals in it carry mass $1-\epsilon$. On each $f$ is bounded above and below, and the pieces have length $O(n^{-1/3})$. The Poincaré bias is $O(n\cdot n^{-2/3})=O(n^{1/3})$.
Hence $\limsup\mathbb Em_n^+/n\le\epsilon$. No tail condition is used.

**The construction.**

* $n_k$ exists since $r_n/n\to0$. $\int g=1$, and all derivatives of $g$ converge uniformly because $L_k\ge16^k$. $f=O(1/x)$ and $f'=O(1/x^2)$, so $f\in H^1$.
* $yg(y)\le\int_0^yg\le1$ gives $n_k\{F(3x)-F(x)\}=O(n_k^{-1/2})$. The mass beyond $\exp(n_k^{3/2})$ is at least $c2^{-k}e^{-n_k^{-1/2}}$. $n_k\ge4^k$ gives $n_k2^{-k}\ge\sqrt{n_k}$ centers up to a constant.
* The split proof needs only monotonicity and $\limsup f(2x)/f(x)\le1/2$. The latter holds since $g$ decreases.
* $r_{n_k}\le4^{-k}n_k$ gives a ratio of at least $c''2^k$.
* $I(f)=\infty$: $|f'|\ge(x/s)f/s$ since $g'\le0$, and component $k$ alone gives $\frac32 2^{-2k/3}L_k^{1/3}\ge c\,2^{2k/3}$.

## Issues

All are minor.

**1. Section 1, table.** $a_n$ is zero or undefined at $n=1$ in rows 2 and 4. *Repair:* say $n\ge3$.

**2. Section 2, order of constants.** $K$ is fixed first, by the 3/4 success probability, and then $B$ with $C/B^p<K$. The text uses $B$ without saying so. *Repair:* one clause.

**3. Section 3, last generation.** "The tube lemma and first-observation charge give at most $K_b\sqrt b$ bins ... on all deterministic candidate leaves" is false for leaves of the last generation, whose energy may exceed one.
*Repair:* as in the draft, take the maximum of $K_b$ with the observation count there. Its fourth moment is bounded since $b<2$.

**4. Section 4, exposition.** The four bullets describe changes to the draft and are not a self-contained proof. For a fixed interval the full argument is now written and refereed as Theorem 1(a) of [G].
*Repair:* cite it for row 3 and for $I(f)=\infty$. Then only $p=3/2$ needs the bullets, for uniformity over shells and the new anchors. Theorem 1(a) alone does **not** give $p=3/2$, since its first step treats a fixed interval.
Say also that the comparison factors on a shell are about $e$ for $f$ and $e^2$ for $f'$, not two, and that $L_0,d,\rho,\gamma$ are chosen after them.

**5. Notation.** $M$ is $n^{1/p}$ in section 3 and the Poisson rate in section 4. $A$ is the fitted CDF, a truncation constant and, with an index, a distance. $B$ is a constant and a function.

**6. Section 1, loss.** The lower bound $cn^{-2/3}$ for the expected loss is cited, not proved. Nothing later uses it.

## Remarks: two stronger statements from the same proof

**A. The ratio can diverge along the full sequence.** Section 5 gives $m_n^-/r_n\to\infty$ only along $n_k$. Choose $n_k\ge4^k$ increasing with $r_n/n\le4^{-k}$ for **all** $n\ge n_k$, and set $L_k=n_{k+1}^2$ in place of $n_k^2$.
For $n_k\le n<n_{k+1}$ use the tail $x\ge\exp(n^{3/2})$. Again $n\{F(3x)-F(x)\}=O(n^{-1/2})$. Component $k$ gives mass at least $c2^{-k}\exp(-n^{3/2}/n_{k+1}^2)\ge c'2^{-k}$, and $n2^{-k}\ge\sqrt n$. So
$$
\Pr\{m_n^-\ge c\,2^kr_n\}\to1\quad(n\to\infty,\ k=k(n)),\qquad\text{hence } m_n^-/r_n\to\infty\text{ in probability and } \mathbb Em_n^-/r_n\to\infty .
$$
Every other check above is unchanged. (This is my argument. It has not been read by anyone else.)

**B. The logarithm in Proposition 4 of [G] can be removed.** Section 2 uses only a monotone tail and $f(Rx)\le\rho f(x)$ for some fixed $R$, $\rho<1$ and all large $x$, with $3x$ replaced by $(2R-1)x$. The plateau density of Proposition 4 satisfies this with $R=4$ and $\rho$ near $1/2$:
$A_j$ occupies about $[2^jj^{-a},2^{j+1}j^{-a}]$, so $4x$ lies at least one level further down. The mass of $(x,7x)$ is $O(j^{-a})$. So the region $j\ge Bn^{1/a}$ gives $m^-\ge cn^{1/a}$ with probability tending to one, in place of $(n/\log n)^{1/a}$.
This matches the upper bound of Theorem 2. (Also mine, also unread.)

## Comparison with other notes

* **Theorem 2 of [G].** On these shells $w_S\asymp q$, so its bound is the same sum $\sum\min(\lambda,\lambda^{2/3})$ and gives the same four orders. It is stronger, since it needs no lower bound on $f$ within a shell.
* **Proposition 4 of [G].** Consistent: $(n/\log n)^{1/a}\le Cn^{1/a}$. There $I(f)<\infty$, here $I(f)=\infty$ for $p\le3/2$. The threshold $3/2$ is the same.
* **Conventions.** [G] uses finite partitions with empty unbounded bins, this note locally finite partitions into finite bins. Infimum and occupied counts agree, since empty bins have height zero either way.
* **[tail-order-criterion.md](../notes/tail-order-criterion.md)** (not refereed here). I evaluated its formula for row 1. The bad cells of probability length $h$ contribute $n^{1-1/(2p)}h^{1-3/(2p)}$, for $1/n\lesssim h\lesssim n^{-1/3}$. Summing over dyadic $h$ gives $n^{1/p}$, $n^{2/3}\log n$ and $n^{2/3}$, as here.

## Numerical checks

*Identities.* Split formula: error below $2\cdot10^{-14}$ on 20000 random inputs. Average of $f$ over $[x,3x]$ divided by $f(x)$: at most 0.54 for rows 1 and 4 at $x=10^2,10^4,10^8$ (allowed: 0.8).
$\sum_j\min(\lambda_j,\lambda_j^{2/3})/a_n$ at $n=10^3,10^5,10^7$: 8.6, 9.3, 9.7 for $p=1.2$. 1.04, 0.89, 0.83 for $p=1.5$. 1.99, 2.09, 2.11 for $p=2.5$.

*Counts.* Dynamic program from right to left in $y=\log x$. Costs are stored as a factor times $e^{-y}$, so there is no overflow. The densities are one-sided, $(p-1)/(xy^p)$ for $y\ge1$ and $1/(xy\log^2y)$ for $y\ge e$. Knots are restricted to observations
(either side) and a few points per gap, so these are not exact oracles. Mean count over $a_n$, with 40, 20, 8 and 2 samples for the four sizes:

| | $n=60$ | 250 | 1000 | 3000 | standard error |
|---|---:|---:|---:|---:|---:|
| $p=1.2$, $a_n=n^{1/p}$ | 1.39 | 1.49 | 1.48 | 1.54 | $\le0.03$ |
| $p=1.35$, $a_n=n^{1/p}$ | 1.79 | 1.97 | 2.01 | | $\le0.03$ |
| $p=1.5$, $a_n=n^{2/3}\log n$ | 0.54 | 0.44 | 0.37 | 0.34 | $\le0.01$ |
| $p=1.5$, $a_n=n^{2/3}$ | 2.20 | 2.44 | 2.55 | 2.73 | $\le0.05$ |
| $p=2.5$, $a_n=n^{2/3}$ | 1.48 | 1.31 | 1.13 | 1.06 | $\le0.04$ |
| Last row, $a_n=n/\log n$ | 2.47 | 2.42 | 2.24 | | $\le0.06$ |

The case $p=1.5$ lies between $n^{2/3}$ and $n^{2/3}\log n$ at these sizes. That is expected for $n^{2/3}(\alpha+\beta\log n)$ with a large $\alpha$, but the numbers do not by themselves confirm the logarithm.

*Sparse tail of section 5.* One component with $L=n^2$: $m/n=0.779(5),\,0.785(6),\,0.771(7),\,0.774(6)$ at $n=125,250,500,1001$. So a tail this sparse gives a constant fraction of $n$, as claimed.

## Verified and taken on trust

*Verified by hand:* everything in sections 2, 3 and 5 except the items below, the unit computations and all four bullets of section 4, the anchoring for $p=3/2$, and the sums.

*On trust:* the tube and crossing lemmas of the draft, its local event, and its choice of constants for the flat buffers (I checked that they use only the rescaled Poisson process and the comparison factors). The lower risk bound in section 1.
Measurability of the extreme counts, for which the note could say "outer expectation" as [G] does.
