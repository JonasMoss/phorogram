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

Split $R_n=H_n+S_n$ by integrating the pointwise Bregman loss on the selected
long and short bins respectively, with shorts of width at most
$d^{-1}L^{-6}$. Both contributions are nonnegative (for KL use
$2[f\log(f/\widehat f)-f+\widehat f]$ before integrating). Assume the
following sequential estimates, also along subsequences.

1. $R_n(P)\to C$, and any prices with $R_n(\lambda)\le R_n(P)+o(1)$
   satisfy $\lambda/L\to1$ and $\lambda-B_L\to+\infty$.
   This localisation follows if the strict first-order gaps away from
   ratio one in [the price comparison](../PENALISED-UNIVERSAL-LEAN.md), the
   [divergent-offset bracket](critical-tight.md) and the fixed-offset
   law hold for the chosen evaluation. Indeed take subsequential limits
   of the ratio and then of the offset. Every finite offset has strictly
   positive excess, and the lower endpoint gives $3C$. Lower gaps in
   probability suffice by nonnegativity.
2. For every $s=o(L)$ with $2\log L+s\to+\infty$,
   $$
    L[H_n(P+s)-H_n(P)]=bs+o(1+|s|).
   $$
3. For bounded $s$, $LS_n(P+s)=A e^{-s/2}+o(1)$. For
   $s\to-\infty$ with $2\log L+s\to+\infty$, assume only
   $LS_n(P+s)/|s|\to\infty$.

Then a sequence achieves the stated optimality **if and only if**
$\lambda=P+s_*+o(1)$, and
$$
 \inf_{\lambda\ge0}R_n(\lambda)=R_n(P)+G(s_*)/L+o(1/L).
$$

**Proof.** Choose prices within $L^{-2}$ of the infimum, or any
$o(1/L)$ near minimisers. By 1 their offsets $s=\lambda-P$ are in
the range of 2. Along $s\to+\infty$ the rescaled difference from
$P$ tends to infinity by 2 and $S_n\ge0$, since $LS_n(P)\to A$.
Along $s\to-\infty$ the same follows from 3. Thus $s$ is bounded.
Along each converging subsequence the rescaled difference tends to
$G(\lim s)$ by 2–3. Comparison with the fixed $s_*$ forces the unique
minimum since $G''>0$. This gives the infimum expansion and the
converse by the same bounded-offset estimates. No differentiation
of the empirical fit or attainment of the infimum is required.

## Proposed resolution of the exceptional prices

The [pressure comparison](response-window.md) first obtains a
one-sided bound everywhere and the full formula outside a sparse
set. The [scalar profile](response-profile.md) then reduces the
all-sequence claim to a unit-increment estimate on the Brownian
pressure slope. The [fine-noise proof draft](response-tubes.md)
derives this estimate via Gaussian scale differentiation and
prediction of the cut locations. On these paper inputs the boxed
optimal price holds without exceptional prices.

This route uses [short-bin surcharge integration](response-pressure.md)
and only needs a weaker lower bound along negative diverging offsets.
It need not prove condition 2 as written on those sequences.
The stochastic inputs, including first-order localisation,
still require verification. The complete argument is not formalised.

## Why first-order risk estimates alone are insufficient

Even monotonicity of a hypothetical short contribution would not
justify 3. In the limiting excess function one could replace $x$ by
$x+c(x-\sqrt{\log L})_+$ for any fixed $c>0$. This preserves every
fixed-offset limit and both divergent endpoints while changing the
decay at $2\log L$ and hence the predicted logarithmic coefficient.
The [local rare-mark calculation](critical-rare.md) derives the predicted tail before selection. The
[exterior comparison](rare-exterior.md) and
[aggregation argument](critical-geometry.md#4-from-the-tile-inequalities-to-the-expected-short-loss)
give a proposed proof of 3, including exceptional bins and expectation
tails. The [Lean profile calculation](../lean/Penalised/FastRareRate.lean)
proves strict minimality at $s_*$ for $G$. Its theorem
`priceRisk_min` also gives the exact minimiser $P+s_*$ for
$b(\lambda-L)/L+A\exp(-(\lambda-B_L)/2)$ for every $L,A,b>0$.
The histogram conclusion
still requires the stochastic inputs, in particular 1 and 2.

For 2 the profile itself has the stated increments by the mean value
theorem. Its error may be larger than $1/L$. For example, in the
[local long score](critical-curve.md#3-candidate-sequences-that-can-actually-compete)
moving an interior cut by $u$ in units $1/d$ from equal spacing costs
order $Lu^2$ deterministically against Brownian fluctuations of order
$\sqrt{L|u|}$. Their balance suggests spacing errors of order
$L^{-1/3}$ and a quadratic bias correction of order $L^{-2/3}$ in
scaled risk. The [long-bin draft](critical-long.md) bounds this
spacing correction up to logarithms about the price-dependent
target and finds a common sampling variance $T/L$. It reduces 2
to the response of the weighted count less a cubic spacing defect.
It gives 2 for positive $s$ growing faster than $L^{2/3}\log L$.
The remaining scales include all bounded offsets. A correction common to nearby prices cancels
in 2. A correction $L^{-1}g(s)$ varying on bounded offsets instead
adds $g(s)-g(0)$ to $G$, potentially moving its minimiser. First-order
risk control alone cannot distinguish these possibilities.
