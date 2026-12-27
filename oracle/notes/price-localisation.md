# First-order localisation without the fixed-offset curve

This paper lemma supplies condition 1 in the
[optimal-price argument](critical-optimum.md). Assume its positive
piecewise-smooth model and the first-order results for that model.
Write $B=L+(5/3)\log L$, $P=B+2\log L$,
$T_j=\int_{\rm slopes} f^j/r$, $C=T_\gamma/2>0$ and
$A_j=\int_{\rm slopes}f^j/(3\sqrt{2\pi})>0$.
Put $W(\lambda)=\mathbb E W_\alpha(\widehat D_\lambda)/d$,
using the actual empirical penalty weight. The selector is
measurable and within one score unit. All arguments apply along
subsequences.

**Claim.** $R_n(P)\to C$. If $R_n(\lambda)\le R_n(P)+o(1)$
then $\lambda/L\to1$ and $\lambda-B\to+\infty$.

**Lean checkpoint.** [AttainedRisk.fixed](../lean/Penalised/FastAttainedRisk.lean)
and [AttainedGlobal.attainment](../lean/Penalised/FastAttainedGlobal.lean)
prove the claim under the stated piecewise assumptions. In fact,
[AttainedInfimum.first_order_iff](../lean/Penalised/FastAttainedInfimum.lean)
gives both directions relative to the infimum over all nonnegative prices.

At $P$ the [long estimate](critical-long.md) gives $C+o(1)$
and [the rare contribution](critical-geometry.md) is $O(1/L)$.
For the ratio, pass to a subsequential limit $q\in[0,\infty]$.
The relevant first-order inputs are as follows.

* At $q\le1/2$ use [escape at half price](../lean/Penalised/FastUniversal.lean).
  For $1/2<q<1$ the [subcritical limit](../lean/Penalised/FastSubMean.lean)
  is $C(s^2+2/s)$ with $s^3=2q-1$, strictly above $C$.
* For $1<q<\infty$ the [projection limit](../lean/Penalised/FastOptimal.lean)
  in probability is $C q^{2/3}$. For the truth-first Bregman
  loss the bin mean minimises integrated loss over all constant
  fits on that bin, including a uniformly mixed fit.

* For $q=\infty$ the [overprice result](../lean/Penalised/FastOverprice.lean)
  gives vanishing normalised weight. [AttainedSeparation.overpriced](../lean/Penalised/FastAttainedSeparation.lean)
  uses the supporting inequality at arbitrary fixed scales. As the
  weight vanishes, the resulting lower bound on projection loss can
  be made arbitrarily large since $T_\gamma>0$.

Nonnegativity transfers these bounds to lower limits of expectations.
[AttainedModel.build](../lean/Penalised/FastAttainedModel.lean)
supplies the [packaged hypotheses](../lean/Penalised/FastAssembly.lean)
from the piecewise assumptions.

## Total weight when the ratio tends to one

For $\lambda/L\to1$, the good slope geometry of
[§§1–3](critical-geometry.md) still holds at every fixed length
tolerance. Here are the changes needed for possibly negative
$\lambda-L$. Coarse count control, the upper length test and the
four-bin merge require only $\lambda=(1+o(1))L$. In a run of
at most three small bins, each short's net gain is at most
$O(\log L+|\lambda-L|)=o(L)$. Thus a saving of order $L$
still rules out an intervening small long or consecutive shorts.
On an isolated short one still has $\lambda-O(1)\le Z_I^2\le
L+O(\log L)$. For a fixed block the common-spacing comparison
now gives $o(1)$ dispersion in local units, which suffices for
the $m\pm1$ comparison. No quantitative rate for adjacent
spacings at these prices is being asserted.


Tile at a fixed multiple of $h$ as in the geometry argument.
The expected count on failed tiles, flat pieces and end buffers
is $o(d)$, using §2 and counting straddlers once. On the global
event the heights are bounded and positive, so the same holds
for weights. Its complement costs arbitrarily small polynomial
tails. Long bins on good slopes have lengths within any fixed
tolerance of $hr$ in local units, and cover all but $o(1)$ of
the slope length in mean. Indeed the expected length of discarded
regions and their fixed enlargements vanishes and the total
length of good shorts is $O(L^{-6})$. Their long neighbours have
bounded local length. Integrating $f^\alpha/r$ over those longs
and sending the tolerance to zero gives $T_\alpha+o(1)$ in
normalised expected long weight. The mass discount costs $O(1/d)$
since all bin masses sum to at most one.

On each such long the population projection loss multiplied by
$d^2$ is $f(x_i)^\gamma(z_i^3/2+o(1))/d$, where
$z_i=|I_i|/(h r(x_i))$. This follows by Taylor expansion of the
slope with its uniform Hölder remainder. Thus these longs alone
contribute at least $C-o(1)$ in expectation as the tolerance
decreases. Each good short contributes at least $c/d$ by the
short loss calculation using $Z_I^2/L\to1$. Therefore a fit
with expected scaled risk at most $C+o(1)$ has $o(d)$ good
shorts in expectation. In particular
$$
 W(\lambda)=T_\alpha+o(1).
$$


## Comparison at a slowly diverging offset

For any deterministic $\rho\to0$, $\rho\ge L^{-1/4}$ eventually,
take $Q=B-2\log\rho$. The [rare mark formula](critical-geometry.md#4-from-the-tile-inequalities-to-the-expected-short-loss)
with $v=f^\alpha$ gives $A_\alpha\rho+o(\rho)$ for the
normalised expected weight of slope shorts. Replacing left-end
weights by empirical ones costs $o(\rho)$ since the uniform
height error is $o(1/L)$ and the mass discount costs $O(1/d)$.
By the [quantitative long count](critical-long.md#back-to-risk)
at evaluation exponent $\alpha$, the population left-end weight
of slope longs is
$$
 T_\alpha(L/Q)^{1/3}+O(L^{-1/3}\log L)=T_\alpha+o(\rho).
$$
To replace left-end by empirical weights, the additional variation
within long bins costs $O(1/d)$ by Lipschitz continuity and summing
the lengths. Thus $W(Q)\ge T_\alpha+(A_\alpha/2)\rho$ eventually.

Testing both fits against each other gives
$(Q-\lambda)(W(Q)-W(\lambda))\le2/d$. Hence whenever
$\lambda+1\le Q$ we have
$$
 T_\alpha+(A_\alpha/2)\rho\le W(\lambda)+2/d.
$$
Take $\rho=L^{-1/4}+\sqrt{|W(\lambda)+2/d-T_\alpha|}$,
which tends to zero. The inequality is impossible eventually,
since $|W(\lambda)+2/d-T_\alpha|\le\rho^2$. Thus
$\lambda-B>-2\log\rho-1\to\infty$.

The [Lean argument](critical-geometry.md#expected-short-bin-loss) uses a qualitative
long-weight limit. Write $W=S_\alpha+(W-S_\alpha)$ for every comparison
fit. The second term converges to $T_\alpha$ along every price sequence
with ratio one. [LossProbe.localise](../lean/Penalised/FastLossProbe.lean)
chooses $\rho$ slowly enough to absorb its error as well as the
original weight error. [LocateMenu](../lean/Penalised/FastLocateMenu.lean)
supplies observable comparison fits. [LocatePower.iff_offset](../lean/Penalised/FastLocatePower.lean)
then gives the equivalence for every fixed evaluation power.
[LocateGap.uniform](../lean/Penalised/FastLocateGap.lean) rules out all
bounded-above offsets by a uniform positive risk gap near ratio one.

## First order risk

The answer is exact for the [positive piecewise model](critical-geometry.md#model-and-notation).
Let $R_n(\lambda)$ denote the scaled expected loss of the fit at price $\lambda$,
and let $m_n=\inf_{\lambda\ge0}R_n(\lambda)$. Then
$$
 m_n\longrightarrow C,\qquad
 R_n(\lambda_n)-m_n\longrightarrow0
 \quad\Longleftrightarrow\quad
 \frac{\lambda_n}{L_n}\longrightarrow1
 \quad\text{and}\quad
 \lambda_n-L_n-\tfrac53\log L_n\longrightarrow+\infty .
$$
[AttainedInfimum.best_limit and first_order_iff](../lean/Penalised/FastAttainedInfimum.lean)
prove this over all deterministic nonnegative prices. There is no assumption
that the ratios have a limit, that a finite-sample minimiser exists, or
that the choices vary continuously with price.

For example, $\lambda=L+a\log L+t$ for fixed $a,t$ attains this risk
exactly when $a>5/3$. The proposed $11/3$ is one of these coefficients.
Distinguishing it requires the finer comparison below.

### Scope and constants

Take iid observations from a positive $H^1[0,1]$ density bounded away
from zero. [MarkedPieces.Conditions](../lean/Penalised/FastMarkedPieces.lean)
requires a finite partition into flats and slopes, with a Hölder extension
of the derivative on each slope and a positive lower bound on its absolute
value there. At least one slope is required. Let
$$
 L=2\log(n^{-1/3}/w)\to\infty,\qquad
 nw/(\log n)^3\to\infty,\qquad h=(L/n)^{1/3},\qquad d=1/h .
$$
For any fixed fitting power $\alpha\ge0$ take an observable almost sure
one-unit near maximiser of the empirical score at each price. A
[Family](../lean/Penalised/FastAttainedFamily.lean) of these fits exists.
For any fixed evaluation power $\gamma\ge0$, use
$R_n=d^2\mathbb E D_\gamma(f,\widehat f)$ with raw heights for
$\gamma>0$ and $1/n$ uniform mixing for twice forward KL at $\gamma=0$.
All conclusions also hold on sample-size sequences tending to infinity.

Integrate over the sloping pieces to define
$$
 r=(6f/f'^2)^{1/3},\qquad T=\int f^\gamma/r,\qquad C=T/2,\qquad
 A=\frac{\int f^\gamma}{3\sqrt{2\pi}},\qquad c=T/3.
$$
Use $B=L+\tfrac53\log L$. Split the scaled risk into the long contribution
$H_n$ from widths above $h/L^6$ and the [short contribution](critical-geometry.md#expected-short-bin-loss)
from the other bins.

### How the first-order proof works

1. [AttainedModel.build](../lean/Penalised/FastAttainedModel.lean) derives
   the packaged first-order model and the allocation identity from the
   pieces. The proof supplies the cell geometry, regularity of the
   transformed profile and the layout for the matching partition.
2. [AttainedRisk.long_limit](../lean/Penalised/FastAttainedRisk.lean)
   gives $H_n\to C$ whenever $\lambda/L\to1$, from either side.
   On the event of controlled heights, [the cell estimate](../lean/Penalised/FastAttainedCell.lean)
   bounds $n$ times the loss above the projection gap by $K(1+Z_I^2)$,
   where $Z_I$ is the standardised count. The [simultaneous bound](../lean/Penalised/FastAttainedNoise.lean)
   gives $\sum_{\rm long}Z_I^2\le K'\#D\log L+d$ with probability tending
   to one. The count is $O_P(d)$, so this costs $O_P((1+\log L)/L)$ in
   scaled risk. The projection limit and an estimate for omitted short
   cells give [convergence in probability](../lean/Penalised/FastAttainedProbability.lean).
   A [mean absolute convergence argument](../lean/Penalised/FastAttainedMean.lean)
   uses a separate polynomial envelope on exceptional samples.
   The rate for the count error alone gives no such rate for $H_n-C$.
3. The short contribution vanishes exactly when $\lambda-B\to+\infty$
   at ratio one. For other ratios [AttainedSeparation](../lean/Penalised/FastAttainedSeparation.lean)
   gives a strict gap. At $q\le1/2$ the risk diverges. For $1/2<q<1$
   use the lower bound $C(s^2+2/s)$ with $s^3=2q-1$. For $1<q<\infty$
   use the projection bound $Cq^{2/3}$. For $q=\infty$ the normalised
   count vanishes. [Model.escape_support](../lean/Penalised/FastOptimal.lean)
   applies a supporting inequality at any fixed positive scale, so
   the scaled loss exceeds every fixed bound in probability and its
   expectation diverges.
4. [AttainedGlobal.attainment](../lean/Penalised/FastAttainedGlobal.lean)
   extracts subsequences and excludes every nonunit limit when
   $\limsup R_n\le C$. [AttainedUniform.gap](../lean/Penalised/FastAttainedUniform.lean)
   strengthens this to a common gap over fits. For each $\eta>0$ and
   real $M$ there is a $\delta>0$ such that eventually
   $R_n<C+\delta$ implies both $|\lambda/L-1|<\eta$ and $\lambda>B+M$.
   [AttainedFamily.approx](../lean/Penalised/FastAttainedFamily.lean)
   chooses prices within $1/L^2$ of $m_n$, which suffices to pass to
   the infimum.

### The exact 11/3 threshold for short bins

Put $P=L+\tfrac{11}3\log L$, $s=\lambda-P$, $s_*=2\log(A/(2c))$,
and $\lambda_*=P+s_*$. Write $S_n=R_n-H_n$ for the scaled short loss.
For any sequence with $\lambda/L\to1$, [AttainedShort](../lean/Penalised/FastAttainedShort.lean)
proves all three equivalences without a long-risk response assumption.
For every fixed $t\in\mathbb R$,
$$
\begin{aligned}
 L S_n\to+\infty &\iff s\to-\infty,\\
 L S_n\to A e^{-t/2} &\iff s\to t,\\
 L S_n\to0 &\iff s\to+\infty.
\end{aligned}
$$
In particular $L S_n\to 2c$ **exactly when** $s\to s_*$. At
$\lambda=L+a\log L+t$, the three cases correspond to $a<11/3$,
$a=11/3$ and $a>11/3$, respectively.

For the reverse implication at a finite limit, bounded $L S_n$ implies
$S_n\to0$, so $\lambda-B\to+\infty$. Write $Y=e^{-s/2}$. The short law
gives $e_n=(L S_n-A Y)/(1+Y)\to0$, hence
$Y=(L S_n-e_n)/(A+e_n)$ eventually. To handle divergence, any bounded
subsequence of either nonnegative quantity has a further convergent
subsequence and the finite-limit result applies there.

### What would prove optimality for total loss?

With $D(s)=1+|s-s_*|+Ae^{-s/2}$, define the normalised error in the
predicted long-bin risk change by
$$
 E_n(s)=\frac{L[H_n(P+s)-H_n(P+s_*)]-c(s-s_*)}{D(s)} .
$$

The [one-sided theorems](../lean/Penalised/FastAttainedLower.lean) are
**conditional**. The following two estimates remain open.

| Input | Where needed | What follows |
|---|---|---|
| Lower bound $\liminf E_n(s)\ge0$ | Every $s=o(L)$ with $2\log L+s\to+\infty$ | $L(R_n(\lambda_*)-m_n)\to0$. Every sequence with $L(R_n(\lambda)-m_n)\to0$ has $s\to s_*$. |
| Also $\limsup E_n(s)\le0$ | Only sequences with $s\to s_*$ | Every such sequence satisfies $L(R_n(\lambda)-m_n)\to0$. |

To see why the lower bound suffices for necessity, set
$G(s)=cs+A(e^{-s/2}-1)$ and $\Delta=L[R_n(P+s)-R_n(P+s_*)]$.
The [short formula](../lean/Penalised/FastMarkedResponse.lean) gives
$$
 E_n(s)+\frac{G(s)-G(s_*)-\Delta}{D(s)}\longrightarrow0.
$$
If $\limsup\Delta\le0$, the minimum property $G(s)\ge G(s_*)$
and $D(s)\ge1$ already give $\limsup E_n(s)\le0$. Combining with
the missing lower bound gives the full comparison on competitive
sequences. The [price argument](../lean/Penalised/FastAttainedPrice.lean)
then forces $s\to s_*$. Applying this to approximate minimisers proves
the claim about $m_n$.

Under the stronger assumption $E_n(s)\to0$ throughout the first-order
optimal region, [AttainedInfimum.fixed_gap and infimum_shift](../lean/Penalised/FastAttainedInfimum.lean)
also give the whole fixed-offset profile
$$
 L[R_n(P+t)-m_n]\to G(t)-G(s_*)\quad(t\text{ fixed}),\qquad
 L[m_n-R_n(P)]\to G(s_*).
$$
The [pressure reduction](response-profile.md#pressure-comparison) derives the
one-sided risk estimates from a finite Gaussian count comparison,
homogeneous cost approximation and empirical pressure bounds.
See the [research draft](critical-optimum.md) for proposed
routes to these remaining inputs.

### Verification of first order risk

Run from the repository root.

    lake build Penalised
    lake env lean oracle/lean/PenalisedAttainedAudit.lean

The audit checks 72 declarations. All reported only propext,
Classical.choice and Quot.sound. The audit includes conditional
implications and does not discharge their hypotheses.
