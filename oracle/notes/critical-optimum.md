# Which deterministic price minimises expected loss?

**Lean.** [SlopeSumOptimal.sharp](../lean/Penalised/FastSlopeSumOptimal.lean)
characterises all asymptotically optimal deterministic prices for the
empirical histogram. The coefficient of $\log L$ is $11/3$ for every
fixed fitting power $\alpha\ge0$ and evaluation power $\gamma\ge0$.

Use the [global model](critical-global.md#statement). Take iid data from
a positive continuous [density](../lean/H1Counts/Public.lean) on $[0,1]$
with [finitely many pieces](../lean/Penalised/FastMarkedPieces.lean).
Each is flat or $C^{1,\eta}$ with $\eta>0$ and $|f'|$ bounded above and
away from zero. Require at least one slope. The derivative may jump at
junctions. Such a density is Lipschitz and hence in $H^1[0,1]$.
Use continuous cut locations with minimum width $w=w_n>0$ eventually,
$L=2\log(n^{-1/3}/w)\to\infty$, $nw/(\log n)^3\to\infty$ and
$d=(n/L)^{1/3}$.

For every sufficiently large $n$ and each deterministic price
$\lambda\ge0$ per unit of $W_\alpha$, take an
[observable fit](../lean/Penalised/FastEventMeas.lean) within one unit
of the supremum of the [doubled score](../lean/Penalised/FastScore.lean)
almost surely. Observability means that the graph of bin membership
has a measurable version in the sample and the two endpoints.
The [family](../lean/Penalised/FastAttainedFamily.lean) can be arbitrary
in price. Write $R_n(\lambda)=d^2\mathbb E D_\gamma(f,\widehat f)$
for the [scaled expected loss](../lean/Penalised/FastMarkedSplit.lean).
Use raw heights for $\gamma>0$ and $1/n$ uniform mixing for twice
forward KL. Raw forward KL can have infinite expectation.

All integrals below are over the slopes. Set
$$
 r=(6f/f'^2)^{1/3},\quad T=\int f^\gamma/r,\quad C=T/2,\quad
 A=\frac{\int f^\gamma}{3\sqrt{2\pi}},\qquad b=2C/3=T/3.
$$
Put $P=L+\tfrac{11}{3}\log L$, $s_*=2\log(A/(2b))$ and
$m_n=\inf_{\lambda\ge0} R_n(\lambda)$. For every eventually
nonnegative deterministic price sequence the theorem gives
$$
 \boxed{L[R_n(\lambda_n)-m_n]\to0
 \quad\Longleftrightarrow\quad
 \lambda_n=L+\tfrac{11}{3}\log L+2\log\!\left(\frac{A}{2b}\right)+o(1).}
$$
Equivalently the constant is
$2\log(\int f^\gamma/(2\sqrt{2\pi}\,T))$. Thus any exact minimisers,
if they exist, obey the same expansion. The result controls risk
differences at precision $o(1/L)$ in scaled units, or $o(1/(d^2L))$
in expected divergence. The absolute risk at that precision is separate.

[SlopeSumOptimal.optimal](../lean/Penalised/FastSlopeSumOptimal.lean)
allows subsequences of sample sizes.
[SlopeSumOptimal.attainable](../lean/Penalised/FastSlopeSumOptimal.lean)
constructs an admissible family and verifies optimality of $P+s_*$.
[SlopeSumPriceExample.linear](../lean/Penalised/FastSlopeSumPriceExample.lean)
checks the density $f(x)=1/2+x$ and $w_n=n^{-1/2}$ for all fixed
nonnegative powers. No human has read these proofs.

The [counterexample at a zero](#when-a-zero-invalidates-the-sharp-histogram-price)
explains the positive floor. The [stationary-point question](#positive-stationary-points)
concerns positive densities whose derivatives can vanish.

## How the constants arise

Put $B_L=L+\tfrac53\log L$. For the proposed
[fixed-offset law](critical-curve.md), $I_0(z)=1+z^2/4+O(z^4)$ gives
$$
 F_r(x)=\frac{r}{3\sqrt{2\pi}}e^{-x/2}+O(e^{-x}),\qquad
 \int(f^\gamma/r)F_r(x)=A e^{-x/2}+O(e^{-x})
$$
as $x\to\infty$, uniformly in the allowed $r$. This computes the
tail of a limiting function. The [long-bin profile](../lean/Penalised/FastOptimal.lean)
gives $C(\lambda/L)^{2/3}$, with slope $b/L$ at $L$. Balancing the
two changes per unit price suggests $x=2\log L+s$. At
$P=B_L+2\log L$ the limit of $L[R_n(P+s)-R_n(P)]$ for fixed $s$ is
$$
 G(s)=bs+A(e^{-s/2}-1).
$$
Its unique minimum is at $s_*=2\log(A/(2b))$. For constant $r$ this
is $2\log(r/(2\sqrt{2\pi}))$. By [AttainedShort.balance](../lean/Penalised/FastAttainedShort.lean),
at price ratio one the short contribution is asymptotic to $2b/L$
exactly for these optimal prices. The direct proof of the price uses
the rare-event estimates below and is independent of the proposed
fixed-offset law at $B_L$.

## Risk differences and the argmin

Split $R_n=H_n+S_n$ by integrating the pointwise Bregman loss on
long and short bins respectively, shorts having width at most
$d^{-1}L^{-6}$. Both contributions are nonnegative. The argument uses two
[sequential estimates](#how-the-stochastic-estimates-fit-together),
valid also along subsequences.

1. $R_n(P)\to C$, and any prices with $R_n(\lambda)\le R_n(P)+o(1)$
   satisfy $\lambda/L\to1$ and $\lambda-B_L\to+\infty$.
2. For every $s=o(L)$ with $2\log L+s\to+\infty$, put
   $D(s)=1+|s-s_*|+A e^{-s/2}$. Then
   $$
    L[H_n(P+s)-H_n(P)]=bs+o(D(s)),\qquad
    LS_n(P+s)=A e^{-s/2}+o(D(s)).
   $$

**Lean.** [SlopeSumPriceProfile.fixed_gap](../lean/Penalised/FastSlopeSumPriceProfile.lean)
and [SlopeSumPriceProfile.infimum_shift](../lean/Penalised/FastSlopeSumPriceProfile.lean)
give, for each fixed $t$,
$$
 L[R_n(P+t)-m_n]\to G(t)-G(s_*),\qquad L[m_n-R_n(P)]\to G(s_*).
$$

**Proof.** By 1 any $o(1/L)$ near minimiser has an offset covered
by 2. Set $U_n=L[R_n(P+s)-R_n(P+s_*)]$. By 2,
$$
 U_n=G(s)-G(s_*)+o(D(s)).
$$
Outside any fixed neighbourhood of $s_*$ the ratio
$(G(s)-G(s_*))/D(s)$ has a positive lower bound. Indeed it is
continuous and positive there and tends to $b$ and $1$ at the
right and left ends respectively. Thus $\limsup U_n\le0$ forces
$s\to s_*$. Conversely at $s=s_*+o(1)$ we have $U_n\to0$.
Applying both facts to prices within $L^{-2}$ of the infimum
gives the infimum expansion and proves the converse for all
such offsets. No attainment or continuity of the selector in price
is required. [Lean](../lean/Penalised/FastRiskTransfer.lean)
checks this transfer from the displayed expansion, including
unbounded offsets.

## How the stochastic estimates fit together

**Lean.** For 1 use [localisation by comparison of weights](price-localisation.md#first-order-risk).
For 2 the [expected short-loss theorem](critical-geometry.md#expected-short-bin-loss)
gives the exponential term throughout the stated range.

For the long formula, [SlopeSumPriceProfile.responses](../lean/Penalised/FastSlopeSumPriceProfile.lean)
compares the fit at $P+s$ with the fit at $P+s_*$, with error $o(D(s))$
after multiplication by $L$. Subtract the comparison at $s=0$ to use
$P$ as reference. The proof tests the realised long loss at opposite
small tilts. The [Brownian pressure estimate](response-tubes.md#from-the-derivative-to-the-pressure)
controls the change of the homogeneous cost. The
[regular-tile comparison](response-profile.md#expected-pressure-on-regular-tiles)
transfers it to the sample. The [missed-loss bounds](response-profile.md#long-loss-meeting-flats)
include junctions and flats.

Short bins change the optimum of each tilted tile. To bound the
change, charge each short a surcharge and integrate its selected
count until all shorts disappear. The
[two interior count tests](response-profile.md#two-tests-on-interior-short-counts)
control the tail and match the two tilts at any fixed positive
surcharge. [SlopeSumOptimal.counts](../lean/Penalised/FastSlopeSumOptimal.lean)
proves both from the [shifted scan](rare-exterior.md#tilted-fits-on-an-interior-window).
Pairing the [resulting bounds at opposite signs](response-profile.md#why-the-signs-suffice)
and sending the tilt to zero gives the response. The [paper audit](../reviews/price-chain.md)
discusses a separate route via selected sampling noise.

To reproduce the endpoint and its axiom report, run from the repository root

    lake build Penalised
    lake env lean oracle/lean/PenalisedSlopeSumAudit.lean

## Why first-order risk estimates alone are insufficient

Even monotonicity of a hypothetical short contribution would not
justify the short estimate in 2. In the limiting excess function one could replace $x$ by
$x+c(x-\sqrt{\log L})_+$ for any fixed $c>0$. This preserves every
fixed-offset limit and both divergent endpoints while changing the
decay at $2\log L$ and hence the predicted logarithmic coefficient.
The [local rare-mark calculation](critical-rare.md) derives the predicted tail before selection. The
[exterior comparison](rare-exterior.md) and
[aggregation argument](critical-geometry.md#4-from-the-tile-inequalities-to-the-expected-short-loss)
lead to the [Lean short-loss formula](critical-geometry.md#expected-short-bin-loss)
including the exceptional bins and expectation tails. The [Lean profile calculation](../lean/Penalised/FastRareRate.lean)
proves strict minimality at $s_*$ for $G$. Its theorem
`priceRisk_min` also gives the exact minimiser $P+s_*$ for
$b(\lambda-L)/L+A\exp(-(\lambda-B_L)/2)$ for every $L,A,b>0$.

For 2 the profile itself has the stated increments by the mean value
theorem. Its error may be larger than $1/L$. For example, in the
[local long score](critical-curve.md#3-candidate-sequences-that-can-actually-compete)
moving an interior cut by $u$ in units $1/d$ from equal spacing costs
order $Lu^2$ deterministically against Brownian fluctuations of order
$\sqrt{L|u|}$. Their balance suggests spacing errors of order
$L^{-1/3}$ and a quadratic bias correction of order $L^{-2/3}$ in
scaled risk. The [long-bin draft](critical-long.md) bounds this
spacing correction up to logarithms about the price-dependent
target and finds a common sampling variance $T/L$. It relates the long estimate in 2
to the response of the weighted count less a cubic spacing defect.
It gives the long estimate for positive $s$ growing faster than $L^{2/3}\log L$.
This spacing argument alone leaves bounded offsets undecided. A correction common to nearby prices cancels
in 2. A correction $L^{-1}g(s)$ varying on bounded offsets instead
adds $g(s)-g(0)$ to $G$, potentially moving its minimiser. First-order
risk control alone cannot distinguish these possibilities.

## When a zero invalidates the sharp histogram price

**Paper.** This is a mathematical counterexample to extending [the sharp price theorem](../lean/Penalised/FastSlopeSumOptimal.lean#L51) to densities with zeros while retaining all fitting powers, all evaluation powers and all observable one-unit fits. No human has read this proof.

**Lean** for $f(x)=2x$, $\alpha=1$, $\gamma=0$ and $w=n^{-1/2}$ ([`price_fails`](../lean/NearZero/Price.lean), [`stated_price_fails`](../lean/NearZero/Price.lean)). It covers every price sequence with $0\le p_n\le C\log n$ for large $n$. One AI agent checked the steps below in this case, with $w=1/\lceil\sqrt n\rceil$, and found no error. The other densities, powers and widths have had no independent review.

The Lean proof is simpler in two places. It needs no uniform bound for the heights. Let $S$ be the sum of the squared empirical masses of the cells $[jw,(j+1)w)$ up to about $2t$. By Cauchy's inequality all bins in $[0,a)$ together have $\sum_I|I|g_I^2\le 6S/w$, whatever the partition, and $nS/w$ is small in mean ([`piece_squares`](../lean/NearZero/Squares.lean)). The two fits differ on an event of chance at least $1/2$, which Markov's and Chebyshev's inequalities give, together with $\mathbb E\sup_x|F_n(x)-F(x)|^2\le1/n$ ([`price_row`](../lean/NearZero/PriceRow.lean)).

The simplest case is $f(x)=2x$, least-squares fitting and twice forward KL evaluation with the prescribed $1/n$ mixing. The derivative is identically $2$. A change of partition costing $o(1)$ in the doubled empirical score can change expected loss by much more than the regret tolerance. Even requiring a vanishing score error without specifying its rate leaves this problem.

## Counterexample for polynomial densities

Write $w_n=1/\lceil n^\beta\rceil$, $L=2\log(n^{-1/3}/w_n)$, $d=(n/L)^{1/3}$ and $R_n(p)=d^2\,\mathbb E D_\gamma(f,\widehat f_p)$. The project compares $R_n(p)$ with the infimum over deterministic $p\ge0$ in the **same** family of fits. The target gap is $o(1/L)$ in $R_n$.

Fix an integer $k\ge1$ and nonnegative fitting and evaluation powers $\alpha,\gamma$. Put
$$
 f(x)=(k+1)x^k,\qquad H_j=1+k(1+j),\qquad \rho=\frac{2}{3H_\gamma}.
$$
Suppose
$$
 H_\alpha\ge\tfrac32 H_\gamma
 \quad\Longleftrightarrow\quad
 \alpha\ge \frac{1+3\gamma+1/k}{2},
 \qquad \frac13<\beta<1-k\rho .
$$
This interval of width exponents is nonempty. The width satisfies both $L\to\infty$ and $nw_n/(\log n)^3\to\infty$.

For **any** prescribed deterministic $p_n\ge0$ of order at most $\log n$, there exists an observable family of one-unit fits such that
$$
 L\left[R_n(p_n)-\inf_{p\ge0}R_n(p)\right]\longrightarrow+\infty .
$$
In particular take the proposed $p_n=L+(11/3)\log L+2\log(A/(2b))$, modifying finitely many initial terms if necessary. The [constants](#which-deterministic-price-minimises-expected-loss) are finite and strictly positive here. Indeed $f^\gamma/r$ is proportional on $(0,1)$ to $x^{k\gamma+(k-2)/3}$ for $r=(6f/f'^2)^{1/3}$. Thus even the sufficiency direction fails in the proposed extension.

| Density | Fit $\alpha$ | Loss $\gamma$ | Example $\beta$ |
|---|---:|---:|---:|
| $2x$ | 1 | 0, mixed KL | $1/2$ |
| $3x^2$ | 1 | 0, mixed KL | $1/2$ |
| $2x$ | 4 | 1, squared error | $1/2$ |

This inequality on the powers is sufficient for the construction. The construction gives no necessity claim.

## Proof of the counterexample

### The score and a uniform event

For iid observations let $P_n(I)$ be the empirical proportion on the half-open interval $I$, $g_I=P_n(I)/|I|$, and $\bar f_I=P(I)/|I|$. The [score](../lean/Penalised/FastScore.lean#L14) of a partition $\pi$ of $[0,1)$ is
$$
 S_p(\pi)=n\sum_{I\in\pi}|I|\phi_\alpha(g_I)-pW_\alpha(\pi),\qquad
 W_\alpha(\pi)=\sum_{I\in\pi}g_I^\alpha(1-P_n(I)).
$$
Here $\phi_j(z)=2(z^{1+j}-z)/(j(1+j))$ for $j>0$ and $\phi_0(z)=2z\log z$, continuously extended at zero. Every bin must have length at least $w=w_n$. The risk integrates the Bregman loss with truth first, using the raw height for $\gamma>0$ and $(1-1/n)g_I+1/n$ for $\gamma=0$.

Choose
$$
 t=n^{-\rho}L^{-1/(6H_\gamma)}.
$$
Then $w=o(t)$, $nwt^k/\log n\to\infty$, and
$$
 nt^{H_\alpha}\longrightarrow0,\qquad Ld^2t^{H_\gamma}=L^{1/6}\longrightarrow\infty .
$$
On an event $E_n$ of probability tending to one, simultaneously for all intervals of length at least $w$,
$$
 |g_I-\bar f_I|\le C\left(
     \sqrt{\frac{\bar f_I\log n}{n|I|}}+\frac{\log n}{n|I|}\right).
$$
To see this, impose Bernstein's binomial bound with parameter $12\log n$ on all intervals with endpoints on the grid of mesh $n^{-3}$. There are $O(n^6)$ such intervals. Inner and outer grid approximations differ from the true interval in probability mass by $O(n^{-3})$ because $f$ is bounded. Sandwich the empirical masses, absorb these errors, and divide by length. Use this finite grid event for $E_n$.

In particular $g_I=\bar f_I+o(t^k)$ uniformly on intervals in $[0,2t]$. An interval of length at least $w$ contained in $[0,t+v]$ has $g_I=O((t+v)^k)$ for $v\ge0$. These bounds apply also to data-dependent intervals.

### Two fits sharing the entire right-hand part

Start with a measurable partition within $1/n$ of the supremum at $p_n$. Such a fit exists at every price. Enumerate rational feasible partitions and take the first within $1/n$ of their supremum. To see that this supremum suffices, round the knots of any given partition down on successively finer grids with denominators divisible by $\lceil n^\beta\rceil$. Widths stay feasible, and for a fixed sample all half-open counts are eventually unchanged, even at ties. The scores converge. This selection is measurable since the enumeration is countable and the scores are Borel functions.

Work on $E_n$. Create a boundary $a$ within $w$ of $t$. Use an existing boundary if one is that close, and otherwise split the bin containing $t$ at $a=t$. Both new widths are feasible. Convexity makes the unpenalised score weakly increase. The possible increase of the penalty costs $o(1)$ in score units, as follows.

If a split is needed, write $v$ for the old width and $g,g_l,g_r$ for the old, left and right heights. The left width $u$ is at most $t$. We have $g_l=O(t^k)$ and $g,g_r=O((t+v)^k)$. Hence
$$
 |g_r-g|=\frac{u}{v}|g_r-g_l|=O(t)
$$
by treating $v\le t$ and $v>t$ separately, using $k\ge1$. The increase in $W_\alpha$ is bounded above by
$$
 g_l^\alpha+|g_r^\alpha-g^\alpha|+g^\alpha P_n(I_l)
 =O(t^{k\alpha}+t^{\min(1,\alpha)}+t^{k+1}).
$$
Indeed $P_n(I_l)=ug_l$, and the power function is Hölder of exponent $\min(1,\alpha)$ on bounded sets. Multiplication by $p_n=O(\log n)$ still gives $o(1)$.

Keep the partition to the right of $a$. Replace the whole prefix $[0,a)$ either by one bin (fit $B$) or by its two equal halves (fit $G$). The halves are feasible since $a\sim t\gg w$. The linear term in $\phi_\alpha$ cancels by conservation of empirical mass. All old prefix heights are $O(t^k)$, so the decrease in unpenalised score is at most
$$
 Cna(t^k)^{1+\alpha}=O(nt^{H_\alpha})=o(1).
$$
The old penalties there are nonnegative, and the new penalty costs at most $O(p_n t^{k\alpha})=o(1)$. Both fits are therefore within $o(1)$ of the supremum at $p_n$, uniformly on $E_n$. On $E_n^c$ use the same starting fit for both.

### Assign the two fits to distinct deterministic prices

Set $q_n=p_n+n^{-(\alpha+2)}$. Every feasible partition satisfies $0\le W_\alpha\le w^{-(1+\alpha)}$, by counting bins and using $g_I\le1/w$. Thus changing the price from $p_n$ to $q_n$ changes every score by $o(1)$ uniformly. Choose $B$ at $p_n$ and $G$ at $q_n$. At all other prices use the rational near-maximiser above. This defines a single family whose score error tends to zero uniformly in price, so it meets the one-unit requirement for all large $n$. All steps are measurable. The construction only uses deterministic thresholds, a finite grid event and operations on a countable family of partitions. Finitely many initial sample sizes can use the rational rule alone.

### How much risk the split saves

Let $D_j(x,y)=\phi_j(x)-\phi_j(y)-\phi_j'(y)(x-y)$ for $x\ge0$ and $y>0$. For $c>0$,
$$
 D_j(cx,cy)=c^{1+j}D_j(x,y).
$$
For $j=0$ the extra linear term in the scaled generator cancels. In units of $a^k$ the true prefix and half-prefix averages are $1$, $z_-=2^{-k}$ and $z_+=2-2^{-k}$ respectively. On $E_n$ the empirical heights in these units converge uniformly to the same constants. So do the smoothed heights for KL since $1/n=o(t^k)$.

Put $x=au$ in the prefix loss integral. The rescaled truth is $(k+1)u^k$, bounded on $[0,1]$, and all rescaled fitted heights stay bounded away from zero. Continuity and the scaling identity imply, uniformly on $E_n$,
$$
 D_\gamma(f,\widehat f_B)-D_\gamma(f,\widehat f_G)
 =a^{H_\gamma}(J_{k,\gamma}+o(1)),\qquad
 J_{k,\gamma}=\tfrac12\{\phi_\gamma(z_-)+\phi_\gamma(z_+)\}-\phi_\gamma(1)>0.
$$
Here $D_\gamma$ between functions denotes integrated loss. The linear terms in the limiting integrals vanish because each fitted constant is the average of the rescaled truth on its own cell. Strict convexity gives the positive sign. Off $E_n$ the two losses agree pointwise. The common right-hand part cancels on every sample, and all losses are integrable at each fixed $n$ by the width bound and KL mixing. Therefore
$$
 L[R_n(p_n)-\inf_{p\ge0}R_n(p)]
 \ \ge\ L[R_n(p_n)-R_n(q_n)]
 \ =\ (J_{k,\gamma}+o(1))L^{1/6}\to+\infty .
$$
This proves the claim without assuming anything about the risk on the rest of the density.

For $k=1,\alpha=1,\gamma=0$, the explicit numbers are $t=n^{-1/3}L^{-1/12}$, $nt^3=L^{-1/4}$ and $J_{1,0}=\frac12\log(1/2)+\frac32\log(3/2)>0$. For $k=2,\alpha=1,\gamma=0$, even $r=2^{-1/3}$ is constant on the open slope.

The construction uses unequal powers and the freedom to choose approximate fits. It leaves open the optimal price for exact or specified canonical selectors with zeros, and for matched powers on tame densities with zeros.

## A separate obstruction for general Sobolev densities

**Paper.** No independent AI or human referee has checked this argument. Even for matched KL powers the proposed constant need not be finite. Normalize
$$
 f(x)=c x^5(2+\sin(x^{-3})) \quad (x>0), \qquad f(0)=0
$$
to unit mass. This is $C^1$ on $[0,1]$ and belongs to $H^1$. Its derivative is $c[5x^4(2+\sin(x^{-3}))-3x\cos(x^{-3})]$. Near zero on $|\cos(x^{-3})|\ge1/2$ we have $|f'|\gtrsim x$ and $(f'^2/f)^{1/3}\gtrsim1/x$. The substitution $v=x^{-3}$ gives a divergent integral of $1/v$ over a fixed positive fraction of every period. Consequently $T_0=\int (f'^2/(6f))^{1/3}=\infty$.

Finite monotonicity pieces prevent this particular divergence. On each monotone piece of a nonnegative absolutely continuous density, $\int_{\{f>0\}} |f'|/\sqrt f$ is at most twice the variation of $\sqrt f$, by applying the chain rule first to $\sqrt{f+\varepsilon}$ and taking a monotone limit. The integrand in $T_0$ is a constant times the two-thirds power of this quantity's integrand. This helps with the constants but the polynomial counterexamples still apply.

## Positive stationary points

**Conjecture.** The sharp price equivalence at the start of this note holds for every strictly positive nonconstant polynomial density on $[0,1]$, with the same assumptions on widths, powers and observable fits. Use $S=\{x:f'(x)\ne0\}$ for the two integrals. A natural larger class has a positive floor, finitely many flat and smooth pieces, and isolated finite-order stationary points with controlled derivatives. These conditions exclude an infinitely flat critical point. Tameness should be specified explicitly when used.

### Loss on bins meeting a stationary neighbourhood

**Lean.** Let $f$ be a strictly positive polynomial density on $[0,1]$.
Retain the iid sampling, widths, fixed powers $\alpha,\gamma\ge0$,
evaluation rule and observable one-unit fits of the [main theorem](#which-deterministic-price-minimises-expected-loss).
Write $h=d^{-1}=(L/n)^{1/3}$. For a deterministic interval $J=[u,v)$ put
$$
 M_n(J)=\frac{L}{h^2}\mathbb E\sum_{I\in\widehat\pi:\ I\cap J\ne\varnothing}
          \int_I D_\gamma(f(x),\widehat f_I)\,dx.
$$
This counts the **entire** loss of each intersecting bin, including short
bins selected by the fit and bins crossing either boundary. This is the
scale at which the price correction affects expected loss.

Take $\lambda_n/L\to1$. Let $x_0\in[0,1]$ and suppose $(X-x_0)^m$
divides the polynomial derivative $f'$ for an integer $m\ge1$. Write
$J(x_0,t)=[\max(0,x_0-t),\min(1,x_0+t))$.
[StationaryCore.negligible](../lean/Penalised/FastStationaryCore.lean)
gives, for any eventually positive radii,
$$
 L^3\delta_n^{2m+3}\to0
 \quad\Longrightarrow\quad M_n(J(x_0,\delta_n))\to0 .
$$
For example, a simple stationary point allows any $\delta_n=o(L^{-3/5})$.
[StationaryExample.quadratic](../lean/Penalised/FastStationaryExample.lean)
constructs a family for $f(x)=3/4+3(x-1/2)^2$ and $w_n=n^{-1/2}$,
and checks this limit at $x_0=1/2$ for all $\delta_n=L^{-\beta}$,
$\beta>3/5$, and every fixed price offset $s$ at $P+s$.
No human has read these proofs.

**Proof.** [StationaryMean.uniform](../lean/Penalised/FastStationaryMean.lean)
gives the following more general **Lean** estimate. For the same polynomial
model and any fixed $T_0\ge0$, there are constants $K,K'>0$ such that for
all large $n$, all $0.98L\le\lambda\le2L$ and all such fits,
$$
 M_n(J)\le K\left(hL+\frac{4L|J|}{a}\right)+\frac{K'}{L^2}.
$$
Here $0\le u<v\le1$, $s_0\ge0$ is any Lipschitz bound for $f$ on $[u,v]$,
$1\le a\le L^3$ and $s_0^2 a^3\le T_0^2$. The constants are uniform
in these choices. For a stationary neighbourhood take $s_0=T_0\delta_n^m$
by bounding the polynomial quotient $f'(x)/(x-x_0)^m$, and
$a=\min(L,\delta_n^{-2m/3})$. Then $L|J|/a$ is at most
$2\delta_n+2L\delta_n^{1+2m/3}$, which tends to zero.

To see why the estimate works, rescale the derivative on a bin to
$[0,1]$. Compactness in fixed degree gives a
[subinterval of fixed relative length](../lean/Penalised/FastStationaryGeometry.lean)
where the magnitude of the derivative stays above half its maximum.
A split on this subinterval controls the
[projection loss on the whole bin](../lean/Penalised/FastStationaryCost.lean).
The squared slope cancels against the inverse squared slope in the
length bound. For a constant polynomial the projection loss is zero.
[Tile the window](../lean/Penalised/FastStationaryWindow.lean) at length
$ah$. In units of $L$ the drift costs at most a constant times $s_0^2a^3$
per tile. The resulting count bound includes the crossing bins. The
[common random remainder](../lean/Penalised/FastStationaryEnvelope.lean)
controls the scan errors and the exceptional event for empirical heights.
Its expectation contributes at most $K'/L^2$.

### Removing all stationary neighbourhoods at once

**Lean.** [StationaryExterior.discard](../lean/Penalised/FastStationaryExterior.lean)
also handles offsets that depend on $n$. Keep the same assumptions
including $\lambda_n/L\to1$, require $f$ nonconstant and
$\lambda_n-B_L\to+\infty$. Put
$$
 s_n=\lambda_n-P,\qquad q_n=e^{-(\lambda_n-B_L)/2}+1/L
          =\frac{1+e^{-s_n/2}}{L}.
$$
At each distinct zero $x_j$ of $f'$ in $[0,1]$, including endpoints,
let $m_j$ be its multiplicity and $\delta_{j,n}=q_n^{3/(2m_j+1)}$.
Then
$$
 \frac{\sum_j M_n(J(x_j,\delta_{j,n}))}{1+e^{-s_n/2}}\longrightarrow0 .
$$
Furthermore, for every fixed $B>0$, eventually
$$
 |f'(y)|^2>Bq_n^3
 \quad\text{for every }y\in[0,1]\text{ with }
 |y-x_j|\ge\delta_{j,n}\text{ for all }j .
$$
[StationaryExample.admissible](../lean/Penalised/FastStationaryExample.lean)
checks the hypotheses in the quadratic example. No human has read these proofs.

**Proof.** Write $t=q_n^{1/(2m_j+1)}$ so that the radius is $t^3$.
In the [window estimate](../lean/Penalised/FastStationaryTransition.lean)
take $a=t^{-2m_j}\le L$. Then $L|J|/a\le 2Lq_n t^2$. Dividing by
$Lq_n\ge1$ makes all terms vanish. For the exterior bound factor
$f'(y)=(y-x_j)^{m_j}Q_j(y)$ near each zero. The quotient stays away
from zero, so $|f'(y)|^2/q_n^3$ outside the band is bounded below there
by a positive constant times $t^{-3}$. Compactness makes the bound uniform.

### Growing local bin lengths

At the nominal drift, the unshifted scan probability on the cells
[specified for polynomials](#positive-polynomials) is asymptotic to
$r e^{-x/2}/(3\sqrt{2\pi})$. The factor $r$ matters near a stationary
point, where the typical long bin can grow. The fitted histogram
also compares scores outside the cell. Its choice of cuts
[remains open](#from-scans-to-selected-cuts).

All limits below are along deterministic sequences. Inequalities on
sequence terms are required only for sufficiently large indices.
No human has read these proofs.

#### The two-path scan

**Lean.** [StationaryGrowing.shared](../lean/Penalised/FastStationaryGrowing.lean)
takes $L\to\infty$, $1\le r\le L$, $\rho=e^{-x/2}$ with $r\rho\to0$,
$o\ge0$ and $C\sqrt r\to c>0$. Write $\ell(L)=\exp(-L/2-\log L/3)$,
the minimum duration $w/h$ on the sample scale. In this section $A$
denotes the adjusted level. Put
$$
 A=L+2\log r,\qquad \Delta=\log(A/L),\qquad
 D=r e^{\Delta/3},\qquad Y=x-2\log r-\tfrac53\Delta .
$$
For a fixed real shift $u$, take $v\to\infty$ with $Y+u\le2v$. Put
$V=\max(1,v)$, $T=DV^4/A$ and $b=DV^3/A$. Assume $T\to0$.
For independent standard Wiener processes $W,U$, the
[scan event](../lean/Penalised/FastStationaryClock.lean) $E_u$ asks
whether some $t\in[0,T]$ and $\ell(L)\le a\le L^{-6}$ with
$b\le t\le T-b$ satisfy
$$
 \frac{[U(o+t+a)-U(o+t)]^2}{a}>
 L+\tfrac53\log L+x+u+
 C\sqrt L\left(W(t)-\min_{[0,T]}W\right).
$$
Then, with $c_*=1/(2\sqrt{2\pi})$,
$$
 \frac{\Pr(E_u)}{r\rho}\longrightarrow
 \frac{16c_*}{c^2}e^{-u/2}.
$$

**Lean.** If $x\le2\log L+s_0$ for fixed $s_0$, use $v=Y$.
[StationaryGrowing.surcharge](../lean/Penalised/FastStationaryGrowing.lean)
gives $T\to0$ and the displayed limit for each fixed $u$ on this
same cell with unchanged trim. On this choice of cell,
[StationaryGrowing.escape](../lean/Penalised/FastStationaryGrowing.lean)
gives $\Pr(E_{u_n})/(r\rho)\to0$ for every $u_n\to+\infty$.

**Proof.** The [level identities](../lean/Penalised/FastStationaryRates.lean) are
$$
 D\ell(A)=\ell(L),\qquad
 A+\tfrac53\log A+Y=L+\tfrac53\log L+x,\qquad
 e^{-Y/2}=r\rho e^{5\Delta/6}.
$$
Since $A/L\to1$, we have $\Delta\to0$ and $Y\to\infty$.
For the choice $v=Y$, $D/A\le e^{s_0/2}e^{-Y/2}$, which proves
$T\to0$. [Scale both motions](../lean/Penalised/FastStationaryClock.lean)
by time $D$ and height $\sqrt D$. On the adjusted clock the origin
is $o/D$, the cell length is $v^4/A$, the trim is $v^3/A$ and the
coefficient is $C\sqrt{LD/A}\to c$. The upper duration becomes
$L^{-6}/D$, which lies in $[A^{-8},1]$ eventually.

[Changing this cutoff](../lean/Penalised/FastStationaryCutoff.lean)
to $A^{-6}$ costs at most $8K A^8 z^{3/2}e^{-z/2}$ in probability,
where $K$ is the Wiener scan constant and
$z=A+\tfrac53\log A+Y+u$. Indeed, the extra term at the minimum is
nonnegative eventually. A missed increment has duration at least
$A^{-8}$ and lies in an interval of length at most two. Speed up that
interval by $A^8$ and use the scan bound with minimum duration one.
Since $v^4/A\to0$, $(Y+u)/A\to0$ and the bound is $o(e^{-(Y+u)/2})$.
Apply [ScanCellLimit.averaged_limit](../lean/Penalised/FastScanCellLimit.lean)
at level $A$. The relative trim is $1/v$, and the endpoint ratio
$v^2\sqrt{8(Y+u)}/v^3$ tends to zero. The last level identity gives
the claimed normalisation.

#### Conditioning on the minimum

**Lean.** [StationaryConditional.estimates](../lean/Penalised/FastStationaryConditional.lean)
retains the assumptions on $L,r,x,o,C,c$ from the two-path scan and
requires $Y/A\to0$. Choose any adjusted duration $0<t_0\le1$ and
$B\to\infty$. In $E_0$ use $T=Dt_0$ and $b=DB/A$ in place of the
previous cell and trim. There is no assumption that $Dt_0\to0$.

Write $p(e,m,z)$ for the probability in
[ScanCell.given](../lean/Penalised/FastScanCell.lean) with mark
$(\sqrt D\,e,\sqrt D\,m,Dz)$. These coordinates represent the terminal
height, minimum and earliest minimising time of $W$ on the cell.
[ScanMinimum.disintegrate](../lean/Penalised/FastScanMinimum.lean)
gives the conditional law via radial bridges. The bounds apply to this
specific kernel, including its values at $z=0$ and $z=t_0$.
Allow $e,m,z$ to vary, with $0\le z\le t_0$ and
$$
 \frac{\sqrt A\max(|m|,|e-m|)}{B}\longrightarrow0.
$$
Then
$$
 \limsup\frac{p(e,m,z)}{r\rho}\le\frac{16c_*}{c^2}.
$$
If **both** $Az-B\to\infty$ and $A(t_0-z)-B\to\infty$, the ratio
converges to $16c_*/c^2$. For a fixed shift use $x+u$ throughout,
including in the denominator $r e^{-(x+u)/2}$.

**Proof.** [Rescale the two radial bridges](../lean/Penalised/FastStationaryGiven.lean)
and the independent scan process. Each bridge is the norm of a
three-dimensional Gaussian bridge, so lengths and endpoints scale as
above. The cutoff estimate uses only $U$ and the fact that the bridges
are nonnegative. It therefore holds for every conditioning triple.
In [ScanCore](../lean/Penalised/FastScanCore.lean) the two lengths are
$Az$ and $A(t_0-z)$, and the norm of the endpoint pair divided by $B$
is exactly the displayed ratio. Apply the all-positions upper bound
and, under the two extra limits, the interior limit. The same intensity
identity converts both bounds back to the original clock.

#### Positive polynomials

**Lean.** Let $L\to\infty$ and fix a polynomial $f$ whose derivative
is not identically zero. Set $q=e^{-x/2}+1/L$. A pair $(y,r)$ is
[eligible](../lean/Penalised/FastStationaryPolynomial.lean) if
$y\in[0,1]$ lies at distance at least $q^{3/(2k+1)}$ from each zero of
$f'$ of multiplicity $k$ in $[0,1]$, $r\ge1$ and
$$
 f'(y)^2r^3=6f(y).
$$
Along every sequence of eligible pairs,
[StationaryShared.polylog](../lean/Penalised/FastStationaryShared.lean)
gives $r(\log L)^{16}/L\to0$ for arbitrary $x$. If $x\to\infty$,
[StationaryPolynomial.sparse](../lean/Penalised/FastStationaryPolynomial.lean)
also gives $rq\to0$. In particular $r\le L$ eventually and $r\rho\to0$.

**Proof.** The bound in [StationaryExterior.exterior](../lean/Penalised/FastStationaryExterior.lean)
and boundedness of $f$ give the sparse limit. For the logarithmic
factor, [StationaryShared.exterior](../lean/Penalised/FastStationaryShared.lean)
uses $q\ge1/L$. Near a zero of order $k$, factor out the zero and use
the minimum distance $L^{-3/(2k+1)}$. The remaining polynomial factor
stays away from zero, so $r=O(L^{2k/(2k+1)})$ there. Away from these
finitely many neighbourhoods $r$ is bounded.

**Lean.** Suppose $x\to\infty$ and $x\le2\log L+s_0$ for fixed $s_0$.
For eligible pairs, $o\ge0$ and $C\sqrt r\to c>0$,
[StationaryShared.shared](../lean/Penalised/FastStationaryShared.lean)
gives $T\to0$ and the [two-path limit](#the-two-path-scan) for every
fixed shift $u$ with the common choice $v=(\log L)^4$.

**Lean.** Now take $f>0$ on $[0,1]$. The nominal coefficient
$C=2r|f'(y)|/\sqrt{f(y)}$ satisfies $C\sqrt r=2\sqrt6$ by
[StationaryPolynomial.nominal](../lean/Penalised/FastStationaryPolynomial.lean).
Take $x=2\log L+s_n$ with $s_n\to s$, so the price is
$L+\tfrac{11}3\log L+s_n$. For eligible pairs and $o\ge0$,
[StationaryPolynomial.price](../lean/Penalised/FastStationaryPolynomial.lean)
uses $v=Y$ and gives
$$
 \boxed{\displaystyle \frac{L}{r}\Pr(E_0)\longrightarrow
       \frac{e^{-s/2}}{3\sqrt{2\pi}}.}
$$

**Paper.** Two illustrations of the hypotheses, without independent
AI review. For $f(t)=3/4+3(t-1/2)^2$ at $y=1/2+L^{-1/2}$ the excluded
radius is $q=O(1/L)$ at the stated price. Substitution gives
$r^3=L/8+1/2$, so $r\sim L^{1/3}/2$ and the probability has order
$L^{-2/3}$. For the common choice $v=(\log L)^4$, the trim satisfies
$b\sim(r/L)(\log L)^{12}$. If the physical endpoint heights above the
minimum are $O(\sqrt{T\log L})$, the endpoint ratio in the
[conditional bound](#conditioning-on-the-minimum) is
$O(\sqrt{\log L}/v)$, which tends to zero.

#### Empirical scores with distant anchors

**Lean.** [StationaryTiles.empirical](../lean/Penalised/FastStationaryTiles.lean)
takes iid observations from a strictly positive polynomial
[$H^1$ density](../lean/H1Counts/Public.lean) $f$ on $[0,1]$.
Use the [sample scales](../lean/Penalised/FastScanSampleRate.lean)
$n,L\to\infty$, $h=(L/n)^{1/3}$, $w=h\ell(L)$ and
$nw/(\log n)^3\to\infty$. Fix $\alpha\ge0$, $0<\tau\le1$,
$R\ge0$, $a_0>0$ and a sequence $x=o(L)$.

There are coupling constants $K\ge0$, $k>0$, a bound $J\ge1$ and
a deterministic error sequence $\varepsilon_n\to0$. For all large $n$, take any
$0<y<y+h\tau<1$, $|\sigma|=1$ with $\sigma f'(y)=|f'(y)|$, and
$1\le r\le L$ with $f'(y)^2r^3=6f(y)$. No stationary band exclusion
is needed here. Measure positions relative to $y$ in units of $h$.

For each such choice there is a measurable exceptional event on the
original sample of probability at most $J/L^6$. The
[conditional experiment](../lean/Penalised/FastScanPooled.lean)
groups samples by the set of labels falling in $[y,y+h\tau)$. Let
$\mu=n\int_y^{y+h\tau}f(t)\,dt$. A set of $j$ labels passes the
[count test](../lean/Penalised/FastScanBinomial.lean) if
$|j-\mu|\le8\sqrt{\mu\log L}$. The probability of a bad count is at
most $2/L^6$ by [ScanPooled.Setup.bad_le](../lean/Penalised/FastScanPooled.lean).
Each good group admits a coupling with paired Wiener motions $W,U$ by
[ScanPooled.Setup.couple](../lean/Penalised/FastScanPooled.lean).
For any such coupling, [ScanPooled.Coupled.miss_le](../lean/Penalised/FastScanPooled.lean)
bounds the mass of the coupling failure by $(K+10\tau+12)/L^6$ times
the group's mass. The original exceptional event may depend on the
tile and radius. All label sets for that choice share it.

Almost surely in each coupled experiment, outside the two exceptional
events, the [score tests](../lean/Penalised/FastScanActual.lean) hold
simultaneously for every cell $[o,o+T]$ with $o,T\ge0$ and
$o+T+L^{-6}\le\tau$, every pair of anchors $l,u\in[-Rr,Rr]$ with
$y+hl,y+hu\in[0,1]$ and
$$
 l+a_0 r\le o,\qquad o+T+L^{-6}+a_0 r\le u ,
$$
and every common additive exterior score. In
[units of $f(y)^\alpha$](../lean/Penalised/FastScanPower.lean),
write $H(t)$ for the [empty-cut proxy](../lean/Penalised/FastScanObserved.lean)
using $W$, the observed anchor values and the exterior score. At local position
$o+t$, for $0\le t\le T$ and $\ell(L)\le a\le L^{-6}$, the
[empty and marked scores](../lean/Penalised/FastScanTest.lean) differ
by at most $\varepsilon_n$ from, respectively,
$$
 H(t),\qquad H(t)+[U(o+t+a)-U(o+t)]^2/a
       -\left(L+\tfrac53\log L+x\right).
$$

**Proof.** [StationaryEmpirical.uniform](../lean/Penalised/FastStationaryEmpirical.lean)
allows the fixed [smoothness bounds](../lean/Penalised/FastScanActual.lean)
with an additional local derivative bound $m$ on the enlargement
$[y-hRr,y+hRr]\cap[0,1]$ such that $mr^{3/2}\le U_0$ uniformly.
For a polynomial use $m=|f'(y)|+MhRr$ with $M$ a Lipschitz constant
of $f'$. The nominal equation and $hL^3\to0$ give this bound.
In the [long interval envelope](../lean/Penalised/FastScanLongEnvelope.lean)
the size parameter increases by at most a factor $r$ and the amplitude
by at most $\sqrt r$, compared with the bounds using $U_0,R$.
Indeed $mr\le U_0$ and $mr^2\le U_0\sqrt r$. The amplitude factor
cancels against the square root of the minimum length $a_0 r$.
The score tolerance decreases as that minimum increases, so the
[fixed error sequence](../lean/Penalised/FastScanScoreRate.lean)
still tends to zero.

#### From scans to selected cuts

The [sharp price conjecture for positive polynomials](#positive-stationary-points)
still needs a comparison with the best competing fit outside the cell.
Start with the spacing and midpoint bounds for growing radii in the
[exterior comparison](rare-exterior.md#two-shifts). Control the variation
of the optimised proxy across the cell and transfer the conditional scan
to selected cuts with summable errors. The
[two risk comparisons](#risk-differences-and-the-argmin) also need
the weighted sums for ordinary and tilted fits, the long-bin response
up to the stationary bands and first-order price localisation.

**Paper.** For the common trim with $v=(\log L)^4$, the shift
$\delta=\sqrt{r/L}(\log L)^4$ satisfies
$\delta\sqrt{\log L/b}\sim(\log L)^{-3/2}\to0$ by substitution.
No independent AI agent has checked this calculation. The shift's
effect on competing fits remains open.
