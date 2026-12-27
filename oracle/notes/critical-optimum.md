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

**Paper.** This is a mathematical counterexample to extending [the sharp price theorem](../lean/Penalised/FastSlopeSumOptimal.lean#L51) to densities with zeros while retaining all fitting powers, all evaluation powers and all observable one-unit fits. There has been no independent AI review or Lean verification. No human has read this proof.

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

The scan probability at a Wiener minimum grows in proportion to the
local bin length $r$. At the nominal drift its leading coefficient per unit length stays
constant as the tile approaches a stationary point. This is a candidate short
bin on a deterministic cell. Selection by the fitted histogram also
involves the competing scores outside the cell.

The linked Stationary modules in this section compile in Lean, with
standard axioms only. Nobody has compared their statements with the text
below, so the marks there still say **Paper**. No independent AI agent has
checked these arguments. No human has read these proofs.

#### The two-path scan

**Paper.** Take any sequences $L\to\infty$, $1\le r\le L$,
$\rho=e^{-x/2}$ with $r\rho\to0$, $o\ge0$ and $C\sqrt r\to c>0$.
Write $\ell(L)=w/h=\exp(-L/2-\log L/3)$. In this section $A$ denotes
the adjusted level. Define
$$
 A=L+2\log r,\qquad \Delta=\log(A/L),\qquad
 D=r e^{\Delta/3},\qquad Y=x-2\log r-\tfrac53\Delta .
$$
For a fixed real shift $u$, take $v\to\infty$ such that $Y+u\le2v$
eventually and $T=Dv^4/A\to0$. Trim $b=Dv^3/A$ units of time from
each end. For independent standard Wiener processes $W,U$ let $E_u$
be the event that some $b\le t\le T-b$ and $\ell(L)\le a\le L^{-6}$
satisfy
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
[StationaryGrowing.shared](../lean/Penalised/FastStationaryGrowing.lean)
uses the same cell for every fixed shift satisfying these conditions.
If $x\le2\log L+s_0$ for fixed $s_0$, one can take $v=Y$ for all
fixed shifts. On this cell the ratio tends to zero for $u_n\to+\infty$,
by comparison with every fixed positive shift.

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

**Paper.** Retain $L,r,x,o,C,c$ from the two-path scan and take
$Y/A\to0$. More generally allow any adjusted duration $0<t_0\le1$
and trim $B/A$ with $B\to\infty$. The actual duration and trim are
$Dt_0$ and $DB/A$. Use the [radial bridge version](../lean/Penalised/FastScanCell.lean)
of the conditional law given the terminal height, minimum and time
of the minimum of $W$ on this cell. Write those values as
$(\sqrt D\,e,\sqrt D\,m,Dz)$, with $0\le z\le t_0$. They may vary
with the index. Require
$$
 \frac{\sqrt A\max(|m|,|e-m|)}{B}\longrightarrow0.
$$
[StationaryConditional.estimates](../lean/Penalised/FastStationaryConditional.lean)
gives an upper limit of $16c_*/c^2$ for the conditional probability
of $E_0$ divided by $r\rho$ at **all** such locations. If both
$Az-B$ and $A(t_0-z)-B$ tend to infinity, the ratio converges to
$16c_*/c^2$. A fixed shift uses $x+u$ in place of $x$ throughout.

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

**Paper.** Let $f$ be a strictly positive nonconstant polynomial
density. Take $x\to\infty$, $x\le2\log L+s_0$ and any retained
point $y$ outside the stationary bands above for $q=\rho+1/L$,
with $r=(6f(y)/f'(y)^2)^{1/3}\ge1$. Then uniformly on this region
$$
 r q\to0,\qquad r(\log L)^{16}/L\to0.
$$
The first assertion follows from the exterior derivative inequality
and boundedness of $f$. At a zero of order $k$ of $f'$, the distance
to the zero is at least $L^{-3/(2k+1)}$. Factoring out the zero gives
$r=O(L^{2k/(2k+1)})$ there. The complement of these finitely many
neighbourhoods has bounded $r$. This proves the second assertion.

Thus [StationaryShared.shared](../lean/Penalised/FastStationaryShared.lean)
allows the common choice $v=(\log L)^4$ regardless of the price in
this range. Its trim is $b\sim(r/L)(\log L)^{12}$. For example the
conditional endpoint hypothesis holds for endpoint heights above
the minimum bounded by a constant times $\sqrt{T\log L}$.

At the nominal coefficient $C=2r|f'(y)|/\sqrt{f(y)}$ we have
$C\sqrt r=2\sqrt6$. For $x=2\log L+s_n$, $s_n\to s$, the price is
$L+\tfrac{11}3\log L+s_n$. The two-path limit gives
$$
 \boxed{\displaystyle \frac{L}{r}\Pr(E_0)\longrightarrow
       \frac{e^{-s/2}}{3\sqrt{2\pi}}.}
$$
[StationaryPolynomial.price](../lean/Penalised/FastStationaryPolynomial.lean)
uses $v=Y$. For $f(t)=3/4+3(t-1/2)^2$ at $y=1/2+L^{-1/2}$ the band
has radius $O(1/L)$ and $r^3=L/8+1/2$. Thus $r\sim L^{1/3}/2$ and
the probability is of order $L^{-2/3}$.

#### Empirical scores with distant anchors

**Paper.** Use the sample and width assumptions at the start of the
note, $h=(L/n)^{1/3}$, $\alpha\ge0$ fixed, $x=o(L)$ and a deterministic
observation tile $[y,y+h\tau]\subset(0,1)$ with $0<\tau\le1$ fixed.
For a positive polynomial density and nominal $1\le r\le L$, take
fixed $R\ge0$ and $a_0>0$. In units of $h$ relative to $y$ consider
any cell $[o,o+T]$ with $0\le o$ and $o+T+L^{-6}\le\tau$.
Allow all anchors $l,u$ in $[-Rr,Rr]$ with their physical locations
in $[0,1]$ and
$$
 l+a_0 r\le o,\qquad o+T+L^{-6}+a_0 r\le u .
$$
Use the orientation of $f'(y)$ and the paired motions of the
[conditional experiment](../lean/Penalised/FastScanPooled.lean).
In the [local score units](../lean/Penalised/FastScanTest.lean),
write $H(t)$ for the [empty-cut proxy](../lean/Penalised/FastScanObserved.lean)
including the common exterior score. For $0\le t\le T$ and
$\ell(L)\le a\le L^{-6}$ the empty and marked scores differ by
at most $\varepsilon_n\to0$ from, respectively,
$$
 H(t),\qquad H(t)+[U(o+t+a)-U(o+t)]^2/a
       -\left(L+\tfrac53\log L+x\right).
$$
[StationaryTiles.empirical](../lean/Penalised/FastStationaryTiles.lean)
uses one deterministic error sequence for all these choices. For each
tile and scale a single original-sample event of probability at most
$J/L^6$ is excluded. All eligible cells, anchors and exterior scores
are covered simultaneously on that tile. The bad count and the coupling
failure are separate, bounded by $2/L^6$ and by a constant times
$L^{-6}$ times each good label slice's mass, respectively.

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

**What remains.** The [exterior comparison](rare-exterior.md#two-shifts)
requires a growing-radius version of the spacing and midpoint bounds,
control of how the optimised proxy varies across the cell, and a
transfer from the conditional scan to selected cuts with summable errors.
The common trim leaves room for a path shift of size
$\delta=\sqrt{r/L}(\log L)^4$, since $\delta\sqrt{\log L/b}\to0$.
The shift's effect on competing fits still needs proof. The
[two risk comparisons](#risk-differences-and-the-argmin) also need
the weighted sums for ordinary and tilted fits, the long-bin response
up to the stationary bands and first-order price localisation.
The positive polynomial price equivalence remains open.
