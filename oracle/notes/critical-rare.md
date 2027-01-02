# Rare marks at a Brownian minimum

Paper argument for the local experiment of
[the fixed-offset draft, Sections 1–2](critical-curve.md).
The threshold can move before taking the limit. The result concerns
a candidate core conditional on its summaries, **before selection**.

## Statement

Use $q=e^{-L/2}L^{-1/3}$, $B_L=L+\tfrac53\log L$,
$p=L^{-9/10}$ and $b=p/(100\lceil(\log L)^2\rceil)$.
On a deterministic core $I$ of length comparable to $p$, condition
Brownian motion $W$ on its endpoints, its minimum and the minimising
time $z$. The endpoint heights above the minimum are at most
$C\sqrt{p\log L}$. Use the radial bridge version of the conditional
law in the draft. Take an independent Brownian motion $U$ with room
for the scan, and write
$$
 V(D)=\sup_{v\in D,\ q\le u\le L^{-6}}
 \left\{\frac{(U(v+u)-U(v))^2}{u}-B_L-c\sqrt L(W(v)-W(z))\right\}.
$$
Write $I_j$ for $I$ trimmed by $jb$ at either end. Take $c$ in a
fixed compact subset of $(0,\infty)$, $x\to\infty$, $x=o(L)$ and
$\rho=e^{-x/2}$. Uniformly over the indicated summaries and
coefficients, with $c_*=1/(2\sqrt{2\pi})$,
$$
 \Pr\{V(I_2)>x\}\le \rho(16c_*/c^2+o(1)).
 \tag{1}
$$
There is equality to this precision if $z\in I_3$. For $z\in I_1$,
$\Pr\{V(I)>x\}\ge\rho(16c_*/c^2-o(1))$. For $z\notin I_1$,
the left side of (1) is $o(\rho)$.

Thus at $x=2\log L+s$ for bounded $s$, $c=2ar$, $a^2r^3=6$,
the interior trimmed probability is
$(1+o(1))r e^{-s/2}/(3\sqrt{2\pi}L)$. The estimates tolerate
$o(1)$ threshold perturbations and either strict or weak exceedance
by sandwiching.

## Keeping the small factor in the scan

In coordinates $t=L(v-z)$, take a fixed compact interval $J$.
For continuous $g_L\to g$ uniformly there, the probability of any
scan square above $B_L+x+g_L(t)$, divided by $\rho$, tends to
$$
 c_*\int_J e^{-g(t)/2}\,dt.                                      \tag{2}
$$
Indeed, for constant $g=y$ and $u_0^2=B_L+x+y$,
$$
 (Lq)^{-1}u_0^3e^{-u_0^2/2}=\rho\,e^{-y/2}(u_0^2/L)^{3/2}.
$$
In units $q$, use starts in blocks of length $P$ separated by
gaps $M>1$, with durations in $[1,M]$. By the
[compact Gaussian scan asymptotic and sign check](critical-curve.md#1-extreme-scan-at-the-microscopic-scale),
the sum of the block probabilities divided by $\rho$ tends to
$c_* |J|e^{-y/2}(1-1/M)P/(P+M)$. The blocks use independent
increments, so replacing the sum by their union costs $O(\rho^2)$
before division. The [scan upper bound](critical-extremes.md#1-continuous-scan-estimates)
on each gap enlarged by $M$ costs in total
$O(\rho M/(P+M))$, plus $o(\rho)$ for the residual end block at
fixed $P,M$. For longer durations use the whole start interval
enlarged by $L^{-6}$ in the original units and minimum length $Mq$,
at cost $O(\rho/M)$. Send $P$ then $M$ to infinity. For finitely
many steps use the same blocks inside each step, dropping a final
gap of length $M$ at each boundary. Upper and lower step bounds
give (2).

For $g_L\ge0$ the divided probabilities are bounded by $C_J$ by
the scan upper bound at $g_L=0$. On $[-H,H]$ for $z\in I_1$ take
$g_L(t)=c\sqrt L(W(z+t/L)-W(z))$. Along any subsequence with
$c\to c_0$, the two scaled radial bridges converge on compacts
to independent BES(3) paths joined at zero, denoted by $R$.
Indeed both durations are at least $Lb\to\infty$ and the terminal
vectors divided by these durations are uniformly $o(1)$.
Couple for uniform convergence on the compact and apply (2) and
bounded convergence. The divided probability thus tends to
$c_*\int_{-H}^H\mathbb E e^{-c_0R(t)/2}dt$.

## Tails and endpoint effects

On a scaled side of duration $T$, cover the trimmed starts outside
$[-H,H]$ by unit intervals $[j,j+1]$ in outward time. Here
$j\ge H-1$ and $T-j\ge 2Lb$. With $m_j$ the least radial height
on this interval, the conditional scan bound is
$$
 C\rho(1+m_j/L)^{3/2}e^{-cm_j/2}\le C'\rho e^{-\kappa m_j}
$$
for fixed sufficiently small $\kappa>0$. At $j$ the bridge vector
has density bounded by $C\min(j,T-j)^{-3/2}$. Given its value $X$,
the mean vector over the next unit has norm at least $|X|/2-o(1)$
by the terminal height bound. The centred fluctuation has a uniformly
sub-Gaussian supremum by the Brownian bridge representation.
Integrating $C e^{-\kappa |X|/2}$ against the density and summing
therefore costs at most
$C\rho(H^{-1/2}+(Lb)^{-1/2})$ for $H\ge2$. If $z\notin I_1$,
all trimmed starts are at distance at least $Lb$ in scaled time
on the longer side, so this estimate alone suffices.

Otherwise use the compact limit as an upper bound for the compact
part, and as a lower bound when the whole compact fits. Let
$H\to\infty$. On each side the time integral of the three-dimensional
Gaussian density at $y$ is $1/(2\pi |y|)$ by direct integration.
The two sides give $4\int_0^\infty r e^{-c_0r/2}dr=16/c_0^2$.
This proves the assertions by subsequences.

**The trim matters.** Even with $z$ central, equality for the
untrimmed scan is false uniformly. Let both positive endpoint
heights be $o(L^{-1/2})$. Near each endpoint the reversed scaled
bridge now also converges to BES(3) from zero. Each such one-sided
compact contributes another half of the central constant as
$H\to\infty$. Intersections among the three compact exceedance
events cost $O_H(\rho^2)$ by disjoint scan increments conditional
on $W$ and the uniform bound at zero height. On the remainder
the same unit estimate costs $O(\rho H^{-1/2})$ since both $j$
and $T-j$ are at least $H-1$ and the terminal vectors are $o(1)$.
Thus the untrimmed coefficient here is $32c_*/c^2$.

## What carries over to the candidate tests

For either sign of a fixed tolerance $\eta>0$, replacing $x$ by
$x\pm\eta$ multiplies the leading term by $e^{\mp\eta/2}$. Thus
the necessary mark test in [Section 4](critical-curve.md#4-conditional-mark-probabilities)
has probability at most $\rho(16c_*e^{\eta/2}/c^2+o(1))$.
The necessary empty-cut test has probability at most
$1-\rho(16c_*e^{-\eta/2}/c^2-o(1))$. For $z\in I_1$ this follows
from the full-scan lower bound. Otherwise the empty-cut test
requires a trimmed radial height at most $\eta/c$, whose probability
is $O_\eta((Lb)^{-1/2})$ by summing the bounds on
$\mathbb E e^{-\kappa m_j}$ above.

For $z\in I_3$ the expected positive excess
$\mathbb E(V(I_2)-x)_+$ is $\rho(32c_*/c^2+o(1))$.
Indeed for thresholds $x+t$, $t\ge0$, the unit scan estimates
retain a factor $(1+t/L)^{3/2}e^{-t/2}\le C e^{-t/4}$, using
zero height on the central four units. This gives integrable
domination after division by $\rho$, and (1) with equality gives
the pointwise factor $e^{-t/2}$.

## Selection after the local scan

At the proposed scale a block of $\lceil(\log L)^2\rceil$ candidate
cuts has probability $O((\log L)^2/L)$ of even one trimmed
exceedance by (1). Its typical realised fraction is zero.
Consequently the [fixed-offset concentration step](critical-curve.md#5-return-to-the-selected-histogram)
cannot give relative precision block by block. Even the loss of one
mark per block exceeds the target on aggregation. A transfer to
[expected histogram loss](critical-optimum.md) needs separate
control of selection, exceptional cuts and score errors at this scale.

The [exterior comparison](rare-exterior.md) proposes two shifts
to make this transfer on single tiles. The
[geometry and aggregation proof](critical-geometry.md) treats
exceptional bins and converts the mark probabilities to expected loss.
