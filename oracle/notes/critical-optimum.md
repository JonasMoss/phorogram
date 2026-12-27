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
