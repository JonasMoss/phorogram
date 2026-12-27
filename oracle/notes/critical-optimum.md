# Which deterministic price minimises expected loss?

**Proposed theorem for the histogram, conditional on the paper reductions below.** Use the
[global model](critical-global.md#statement), including continuous cut
locations, at least one sloping piece, $L=2\log(n^{-1/3}/w)\to\infty$,
$nw/(\log n)^3\to\infty$ and $d=(n/L)^{1/3}$. Fix a measurable
one-unit near maximiser at each deterministic price $\lambda\ge0$ per
unit of $W_\alpha$. Write $R_n(\lambda)=d^2\mathbb E D_\gamma(f,\widehat f)$,
using raw heights for $\gamma>0$ and $1/n$ uniform mixing for twice
forward KL. Raw forward KL can have infinite expectation.

All integrals below are over the slopes. Set
$$
 r=(6f/f'^2)^{1/3},\quad T=\int f^\gamma/r,\quad C=T/2,\quad
 A=\frac{\int f^\gamma}{3\sqrt{2\pi}},\qquad b=2C/3=T/3.
$$
The predicted price, on the project's doubled score scale, is
$$
 \boxed{\lambda_* = L+\tfrac{11}{3}\log L
           +2\log\!\left(\frac{\int f^\gamma}
                                  {2\sqrt{2\pi}\,T}\right)+o(1).}
$$
Here optimality means within $o(1/L)$ of the infimum of **scaled**
expected loss over deterministic prices. The conjecture concerns
price differences. It does not give the absolute risk to that precision.

**Lean checkpoint.** [The global first-order result](price-localisation.md#first-order-risk)
proves 1 below, including the reference risk limit and exclusion of
other price ratios. The [expected short loss](critical-geometry.md#expected-short-bin-loss)
supplies the short formula in 2. [AttainedShort.balance](../lean/Penalised/FastAttainedShort.lean)
proves $L S_n\to2b$ if and only if $\lambda-P\to s_*$ at ratio one.
Whether optimality forces this balance remains open.
[AttainedLower](../lean/Penalised/FastAttainedLower.lean) shows that a
one-sided estimate suffices to prove optimality of the proposed price
and necessity of its correction. It asks for
$$
 \liminf\frac{L[H_n(P+s)-H_n(P+s_*)]-b(s-s_*)}{D(s)}\ge0
$$
throughout the first-order optimal region. To prove sufficiency of
$s\to s_*$ the matching upper estimate is needed only there, along
sequences converging to $s_*$. The full profile below uses the stronger
two-sided estimate.

[WienerCriterion.optimal](../lean/Penalised/FastWienerCriterion.lean)
is **Lean, conditional**. The [Brownian pressure step](response-tubes.md#from-the-derivative-to-the-pressure)
is proved in Lean. The remaining hypotheses are [empirical pressure
comparisons for the two signs](response-profile.md#empirical-comparison).
These use the uncapped realised long loss, including flats and junctions.
The [expected regular-tile pressure bound](response-profile.md#expected-pressure-on-regular-tiles)
is **Lean** for both signs, including summation over all slopes.
[SlopeSumSupport.signed](../lean/Penalised/FastSlopeSumSupport.lean)
is **Lean** for [both signs at the original fit](response-profile.md#local-comparison-with-all-bin-widths).
[SlopeSumExterior.expected](../lean/Penalised/FastSlopeSumExterior.lean)
is **Lean** for [clipping and tiling on the slope union](response-profile.md#removing-slope-bins-from-the-missed-charge).
[SlopeSumFlats.tail](../lean/Penalised/FastSlopeSumFlats.lean)
is **Lean** for the [entire missed charge, including flats](response-profile.md#long-loss-meeting-flats).
[SlopeSumFlats.optimal](../lean/Penalised/FastSlopeSumFlats.lean)
is **Lean, conditional** on [the change in expected tile gain at both signs](response-profile.md#from-regular-tiles-to-the-proposed-price).
The [fixed cap and terminal surcharge](response-profile.md#fixed-cap-and-removal-of-short-bins)
and the [expected all-long comparison](response-profile.md#count-tests-and-the-all-long-comparison)
are **Lean**. [SlopeSumLongMean.optimal](../lean/Penalised/FastSlopeSumLongMean.lean)
is **Lean, conditional** on [short-count tests in the logarithmic window](response-profile.md#count-tests-and-the-all-long-comparison).
The [mixed-width geometry](response-profile.md#geometry-with-both-short-and-long-bins)
and [coupled comparison](rare-exterior.md#tilted-fits-on-an-interior-window)
are **Lean**. [SlopeSumRunCore.optimal](../lean/Penalised/FastSlopeSumRunCore.lean)
is **Lean, conditional** on [two interior count estimates](response-profile.md#two-tests-on-interior-short-counts).
No human has read these proofs.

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
$P=B_L+2\log L$ the predicted scaled risk difference, multiplied by
$L$, is
$$
 G(s)=bs+A(e^{-s/2}-1).
$$
Its unique minimum is at $s_*=2\log(A/(2b))$. For constant $r$ this
is $2\log(r/(2\sqrt{2\pi}))$. The predicted short contribution there
is $2b/L$ to leading order.

## Conditional argmin theorem

Split $R_n=H_n+S_n$ by integrating the pointwise Bregman loss on
long and short bins respectively, shorts having width at most
$d^{-1}L^{-6}$. Both contributions are nonnegative. Assume the
following sequential estimates, also along subsequences.

1. $R_n(P)\to C$, and any prices with $R_n(\lambda)\le R_n(P)+o(1)$
   satisfy $\lambda/L\to1$ and $\lambda-B_L\to+\infty$.
2. For every $s=o(L)$ with $2\log L+s\to+\infty$, put
   $D(s)=1+|s-s_*|+A e^{-s/2}$. Assume
   $$
    L[H_n(P+s)-H_n(P)]=bs+o(D(s)),\qquad
    LS_n(P+s)=A e^{-s/2}+o(D(s)).
   $$

Then a sequence achieves the stated optimality **if and only if**
$\lambda=P+s_*+o(1)$, and
$$
 \inf_{\lambda\ge0}R_n(\lambda)=R_n(P)+G(s_*)/L+o(1/L).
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

## How the paper inputs fit together

For 1 use [localisation by comparison of weights](price-localisation.md).
This avoids using the global fixed-offset curve and the divergent
bracket. The [local Gaussian scans](../PENALISED-SCAN-LEAN.md) enter the weight comparison.

For 2 the [expected short-loss theorem](../lean/Penalised/FastMarkedRisk.lean)
works throughout the stated range. In particular the short expectation
is $o(1/L)$ for $s\to+\infty$ with $s=o(L)$.

For the long formula use [the pressure comparison](response-window.md#secants-in-the-tilt).
The [unit-increment theorem](response-tubes.md#from-the-derivative-to-the-pressure) gives
$\sqrt p[j(p+1)-j(p)]\to0$ for $j(p)=F'_-(p^{-1/2})$.
For any two prices in $[L/2,2L]$, telescoping unit steps bounds
$\sqrt L$ times the slope variation by $o(1)$ times one plus
their separation, uniformly. For a fixed tilt $v=\pm a$,
$0<a\le1$, both price arguments of each secant in that calculation
lie within $O(1+|s|)$ of $P$. Enlarge the interval by one unit at
each end to cover left and right derivatives at any corners.
This supplies the required slope bound without an exceptional set.

Consequently the long-only negative secants have the common expansion
$c_n+bs/L+O(a/L)+o((1+|s|)/L)$. The surcharge transfer adds the
common $T/L$ and errors $o((1+e^{-s/2})/L)$ for each fixed $a$.
Compare to the two bounds at zero offset, divide by $D(s)/L$,
take the limit superior in absolute value and finally send $a$ to
zero. This proves 2. In particular the long error need not be
$o((1+|s|)/L)$ at negative diverging offsets.

These are paper reductions. See the [chain audit](../reviews/price-chain.md)
for the checks, dependencies and remaining Lean work.

An [alternative loss perturbation](price-loss-tilt.md) charges the
realised long-bin loss, including sampling noise. It avoids the
separate selected-noise limit. Its coefficient error and a localisation
argument using qualitative long-weight convergence have Lean proofs.
The empirical comparison and homogeneous slope estimates are still
required.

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
The [conditional infimum theorem](../lean/Penalised/FastAttainedInfimum.lean)
now compares with the actual infimum over prices, using the long-risk
response relative to the fit at $P+s_*$. The response hypothesis still
needs proof.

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
The remaining scales include all bounded offsets. A correction common to nearby prices cancels
in 2. A correction $L^{-1}g(s)$ varying on bounded offsets instead
adds $g(s)-g(0)$ to $G$, potentially moving its minimiser. First-order
risk control alone cannot distinguish these possibilities.
