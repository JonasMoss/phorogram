# Expected short-bin loss and localisation of the penalty

## The strict gap

Fix any real ceiling $M$. [LocateGap.uniform](lean/Penalised/FastLocateGap.lean)
proves that there is a $\delta>0$ such that, for every sufficiently large
sample size, **every** admissible fit satisfies
$$
 |\lambda/L-1|<\delta,\qquad
 \lambda\le L+\tfrac53\log L+M
 \quad\Longrightarrow\quad
 R_{\gamma,n}(\lambda)\ge T_\gamma/2+\delta .
$$
Here $R$ is the scaled expected loss and the constants are defined below.
The gap can depend on the model, the powers, the width sequence and $M$.
[AttainedUniform.gap](lean/Penalised/FastAttainedUniform.lean)
now removes the ratio restriction for nonnegative prices and also
gives a strict gap outside every fixed neighbourhood of ratio one.
The [first-order criterion](PENALISED-ATTAINED-LEAN.md) is an equivalence.
It leaves open how fast the offset must grow for optimality at order $1/L$.

## Model and notation

Use iid samples from a positive $H^1[0,1]$ density bounded above and
bounded away from zero. [Conditions](lean/Penalised/FastMarkedPieces.lean)
specifies a finite partition into flats and slopes. On each slope the
interior derivative extends to a Hölder continuous function bounded
away from zero in absolute value. The extensions can disagree at a
junction. Assume at least one slope for the strict gap and the price
conclusions.

Use the [fast-width regime](lean/Penalised/FastScanSampleRate.lean)
$L=2\log(n^{-1/3}/w)\to\infty$, $nw/(\log n)^3\to\infty$ and
$h=(L/n)^{1/3}$. Sample sizes may follow any subsequence tending to
infinity. At a deterministic price $\lambda$, the fit is an observable
almost sure one-unit near maximiser of the empirical criterion at power
$\alpha\ge0$. Fix the evaluation power $\gamma\ge0$ independently.
Use truth-first density-power loss with raw heights at positive powers
and a $1/n$ mixture with the uniform density for twice forward KL.

Write $R_\gamma=h^{-2}\mathbb E D_\gamma(f,\widehat f)$.
[MarkedSplit.split](lean/Penalised/FastMarkedSplit.lean) gives the exact
eventual decomposition $R_\gamma=S_\gamma+H_\gamma$ according to
whether a bin has width at most $h/L^6$ or greater than $h/L^6$.
With integrals over the slopes, put
$$
 r=(6f/f'^2)^{1/3},\qquad T_j=\int f^j/r,\qquad
 A_j=\int f^j/(3\sqrt{2\pi}),\qquad B=L+\tfrac53\log L.
$$

## The short contribution

[MarkedRisk.mean, price and fixed](lean/Penalised/FastMarkedRisk.lean)
give the following results for the actual selected bins.

* If $x=\lambda-B\to+\infty$ and $x=o(L)$, then
  $$S_\gamma=A_\gamma e^{-x/2}+o(e^{-x/2}+1/L).$$
* Equivalently, at $\lambda=L+\tfrac{11}3\log L+s$ with
  $s=o(L)$ and $2\log L+s\to+\infty$,
  $$L S_\gamma=A_\gamma e^{-s/2}+o(1+e^{-s/2}).$$
  In particular $L S_\gamma\to A_\gamma e^{-s/2}$ for fixed $s$.

[MarkedCell.uniform](lean/Penalised/FastMarkedCell.lean) compares the
realised cell loss to the squared standardised count.
[MarkedTransfer.transfer](lean/Penalised/FastMarkedTransfer.lean)
controls exceptional tiles and the global exceptional event.
[MarkedLimit.mean](lean/Penalised/FastMarkedLimit.lean) uses the
[endpoint count limits](PENALISED-ENDPOINT-LEAN.md) on each slope.
The proof assigns left endpoints to half-open pieces and bounds
[flat contributions](lean/Penalised/FastMarkedFlat.lean) by $o(1/L)$.

## What holds throughout the ratio-one regime

Suppose only $\lambda/L\to1$ for the price, as in
[LocateBudget.Row](lean/Penalised/FastLocateBudget.lean).
Let $W=h\mathbb E\sum_I g_I^\alpha(1-N_I/n)$, with $g_I$ the empirical
height. The [population weight comparison](lean/Penalised/FastLocateWeight.lean)
gives $W-S_\alpha\to T_\alpha$. It includes the empirical mass discount
and the terminal bin. For every fixed $\gamma\ge0$,
[LocateOffset.paid_iff](lean/Penalised/FastLocateOffset.lean) and
[LocatePower.iff_offset](lean/Penalised/FastLocatePower.lean) prove
$$
 W\to T_\alpha
 \quad\Longleftrightarrow\quad S_\gamma\to0
 \quad\Longleftrightarrow\quad \lambda-B\to+\infty .
$$
The comparison uses [observable alternative fits](lean/Penalised/FastLocateMenu.lean)
and a [slowly diverging offset](lean/Penalised/FastLossProbe.lean).
Qualitative convergence of the long weights suffices. Bounded positive
density makes the short population weights comparable across powers.

[LocateFloor.long_floor and attainment](lean/Penalised/FastLocateFloor.lean)
give $\liminf H_\gamma\ge T_\gamma/2$. Hence
$\limsup R_\gamma\le T_\gamma/2$ forces $S_\gamma\to0$,
$R_\gamma,H_\gamma\to T_\gamma/2$ and $\lambda-B\to+\infty$.
Applying this implication along a sequence of putative counterexamples
gives the uniform gap above.

The lower bound uses the [profile identity](lean/Penalised/FastLocateProfile.lean)
and [inverse modulus](lean/Penalised/FastLocateVariation.lean) derived
from the finite pieces. For fixed $v$ arbitrarily close to one from below,
the [projection tangent](lean/Penalised/FastLocateTangent.lean) and
[expected count bound](lean/Penalised/FastLocateExpected.lean) yield
$\tfrac32 v^2 T_\gamma\le H_\gamma+T_\gamma+o(1)$.
No packaged first-order model or rate of convergence for long counts
is assumed here.

## The short-loss threshold

At ratio one, [AttainedShort](lean/Penalised/FastAttainedShort.lean)
identifies $P=L+(11/3)\log L$ by the size of the short contribution.
For each fixed $t$, $L S_\gamma\to A_\gamma e^{-t/2}$ if and only
if $\lambda-P\to t$. The two endpoint cases also hold in both
directions. $L S_\gamma$ vanishes exactly when $\lambda-P\to+\infty$
and diverges to infinity exactly when $\lambda-P\to-\infty$.

## What remains for the optimal price

The [global first-order theorem](PENALISED-ATTAINED-LEAN.md)
proves $H_\gamma\to T_\gamma/2$ at ratio one and excludes every
other limiting price ratio from first-order optimality. Put
$c=T_\gamma/3$, $A=A_\gamma$, $s_*=2\log(A/(2c))$ and
$P=L+\tfrac{11}3\log L$. The remaining question concerns increments
of $H_\gamma$ at this finer scale.

[AttainedLower.necessary](lean/Penalised/FastAttainedLower.lean)
would force $s\to s_*$ for every price $P+s$ within $o(1/L)$ of
the infimum if
$$
 \liminf\frac{L[H_\gamma(P+s)-H_\gamma(P+s_*)]-c(s-s_*)}
                   {1+|s-s_*|+Ae^{-s/2}}\ge0
$$
whenever $s=o(L)$ and $2\log L+s\to+\infty$. The converse only
needs the matching upper estimate when $s\to s_*$. See the
[optimal-price draft](notes/critical-optimum.md).

## Verification

From the repository root run

    lake build Penalised
    lake env lean oracle/lean/PenalisedMarkedAudit.lean
    lake env lean oracle/lean/PenalisedLocateAudit.lean

The audits cover 49 marked-loss results and 69 localisation results.
All 118 reported only propext, Classical.choice and Quot.sound.
