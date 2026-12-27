# Which prices attain the optimal first-order risk?

The answer is exact for the [positive piecewise model](PENALISED-MARKED-LEAN.md#model-and-notation).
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
[AttainedInfimum.best_limit and first_order_iff](lean/Penalised/FastAttainedInfimum.lean)
prove this over all deterministic nonnegative prices. There is no assumption
that the ratios have a limit, that a finite-sample minimiser exists, or
that the choices vary continuously with price.

For example, $\lambda=L+a\log L+t$ for fixed $a,t$ attains this risk
exactly when $a>5/3$. The proposed $11/3$ is one of these coefficients.
Distinguishing it requires the finer comparison below.

## Scope and constants

Take iid observations from a positive $H^1[0,1]$ density bounded away
from zero. [MarkedPieces.Conditions](lean/Penalised/FastMarkedPieces.lean)
requires a finite partition into flats and slopes, with a Hölder extension
of the derivative on each slope and a positive lower bound on its absolute
value there. At least one slope is required. Let
$$
 L=2\log(n^{-1/3}/w)\to\infty,\qquad
 nw/(\log n)^3\to\infty,\qquad h=(L/n)^{1/3},\qquad d=1/h .
$$
For any fixed fitting power $\alpha\ge0$ take an observable almost sure
one-unit near maximiser of the empirical score at each price. A
[Family](lean/Penalised/FastAttainedFamily.lean) of these fits exists.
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
$H_n$ from widths above $h/L^6$ and the [short contribution](PENALISED-MARKED-LEAN.md)
from the other bins.

## How the first-order proof works

1. [AttainedModel.build](lean/Penalised/FastAttainedModel.lean) derives
   the packaged first-order model and the allocation identity from the
   pieces. The proof supplies the cell geometry, regularity of the
   transformed profile and the layout for the matching partition.
2. [AttainedRisk.long_limit](lean/Penalised/FastAttainedRisk.lean)
   gives $H_n\to C$ whenever $\lambda/L\to1$, from either side.
   On the event of controlled heights, [the cell estimate](lean/Penalised/FastAttainedCell.lean)
   bounds $n$ times the loss above the projection gap by $K(1+Z_I^2)$,
   where $Z_I$ is the standardised count. The [simultaneous bound](lean/Penalised/FastAttainedNoise.lean)
   gives $\sum_{\rm long}Z_I^2\le K'\#D\log L+d$ with probability tending
   to one. The count is $O_P(d)$, so this costs $O_P((1+\log L)/L)$ in
   scaled risk. The projection limit and an estimate for omitted short
   cells give [convergence in probability](lean/Penalised/FastAttainedProbability.lean).
   A [mean absolute convergence argument](lean/Penalised/FastAttainedMean.lean)
   uses a separate polynomial envelope on exceptional samples.
   The rate for the count error alone gives no such rate for $H_n-C$.
3. The short contribution vanishes exactly when $\lambda-B\to+\infty$
   at ratio one. For other ratios [AttainedSeparation](lean/Penalised/FastAttainedSeparation.lean)
   gives a strict gap. At $q\le1/2$ the risk diverges. For $1/2<q<1$
   use the lower bound $C(s^2+2/s)$ with $s^3=2q-1$. For $1<q<\infty$
   use the projection bound $Cq^{2/3}$. For $q=\infty$ the normalised
   count vanishes. [Model.escape_support](lean/Penalised/FastOptimal.lean)
   applies a supporting inequality at any fixed positive scale, so
   the scaled loss exceeds every fixed bound in probability and its
   expectation diverges.
4. [AttainedGlobal.attainment](lean/Penalised/FastAttainedGlobal.lean)
   extracts subsequences and excludes every nonunit limit when
   $\limsup R_n\le C$. [AttainedUniform.gap](lean/Penalised/FastAttainedUniform.lean)
   strengthens this to a common gap over fits. For each $\eta>0$ and
   real $M$ there is a $\delta>0$ such that eventually
   $R_n<C+\delta$ implies both $|\lambda/L-1|<\eta$ and $\lambda>B+M$.
   [AttainedFamily.approx](lean/Penalised/FastAttainedFamily.lean)
   chooses prices within $1/L^2$ of $m_n$, which suffices to pass to
   the infimum.

## The exact 11/3 threshold for short bins

Put $P=L+\tfrac{11}3\log L$, $s=\lambda-P$, $s_*=2\log(A/(2c))$,
and $\lambda_*=P+s_*$. Write $S_n=R_n-H_n$ for the scaled short loss.
For any sequence with $\lambda/L\to1$, [AttainedShort](lean/Penalised/FastAttainedShort.lean)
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

## What would prove optimality for total loss?

With $D(s)=1+|s-s_*|+Ae^{-s/2}$, define the normalised error in the
predicted long-bin risk change by
$$
 E_n(s)=\frac{L[H_n(P+s)-H_n(P+s_*)]-c(s-s_*)}{D(s)} .
$$

The [one-sided theorems](lean/Penalised/FastAttainedLower.lean) are
**conditional**. The following two estimates remain open.

| Input | Where needed | What follows |
|---|---|---|
| Lower bound $\liminf E_n(s)\ge0$ | Every $s=o(L)$ with $2\log L+s\to+\infty$ | $L(R_n(\lambda_*)-m_n)\to0$. Every sequence with $L(R_n(\lambda)-m_n)\to0$ has $s\to s_*$. |
| Also $\limsup E_n(s)\le0$ | Only sequences with $s\to s_*$ | Every such sequence satisfies $L(R_n(\lambda)-m_n)\to0$. |

To see why the lower bound suffices for necessity, set
$G(s)=cs+A(e^{-s/2}-1)$ and $\Delta=L[R_n(P+s)-R_n(P+s_*)]$.
The [short formula](lean/Penalised/FastMarkedResponse.lean) gives
$$
 E_n(s)+\frac{G(s)-G(s_*)-\Delta}{D(s)}\longrightarrow0.
$$
If $\limsup\Delta\le0$, the minimum property $G(s)\ge G(s_*)$
and $D(s)\ge1$ already give $\limsup E_n(s)\le0$. Combining with
the missing lower bound gives the full comparison on competitive
sequences. The [price argument](lean/Penalised/FastAttainedPrice.lean)
then forces $s\to s_*$. Applying this to approximate minimisers proves
the claim about $m_n$.

Under the stronger assumption $E_n(s)\to0$ throughout the first-order
optimal region, [AttainedInfimum.fixed_gap and infimum_shift](lean/Penalised/FastAttainedInfimum.lean)
also give the whole fixed-offset profile
$$
 L[R_n(P+t)-m_n]\to G(t)-G(s_*)\quad(t\text{ fixed}),\qquad
 L[m_n-R_n(P)]\to G(s_*).
$$
The [pressure reduction](PENALISED-PRESSURE-LEAN.md) derives the
one-sided risk estimates from a finite Gaussian count comparison,
homogeneous cost approximation and empirical pressure bounds.
See the [research draft](notes/critical-optimum.md) for proposed
routes to these remaining inputs.

## Verification

Run from the repository root.

    lake build Penalised
    lake env lean oracle/lean/PenalisedAttainedAudit.lean

The audit checks 72 declarations. All reported only propext,
Classical.choice and Quot.sound. The audit includes conditional
implications and does not discharge their hypotheses.
