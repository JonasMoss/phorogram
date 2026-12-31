# A local shift with the whole exterior optimised

Paper argument for the short contribution in
[the optimum problem](critical-optimum.md). Use the hypotheses there,
$x=\lambda-B_L\to\infty$, $x\le 2\log L+O(1)$, $\rho=e^{-x/2}$.
In particular $\rho\gtrsim L^{-1}$. We use
[regular slope geometry](critical-geometry.md) and the
[conditional rare scan](critical-rare.md). No independence between
tiles is required.

## Tile inequalities

Use minimum width $q=w/h$ in units $h=1/d$ on a deterministic slope tile $T=[0,\tau]$,
$0<\tau<\min r/10$ fixed, far enough from piece boundaries for the
geometry estimate at fixed small tolerance $\epsilon$. Write
$f_0,f'_0,r_0$ for values at its left end, $a=|f'_0|/\sqrt{f_0}$,
$\kappa=r_0/(3\sqrt{2\pi})$. Pack full cells $C$ of length
$p=L^{-9/10}$ from the left in $T$. Shave $b=p/(100\lceil(\log L)^2\rceil)$
at each end to give a closed core $K$. Write $K_j$ for a further
trim by $jb$ and $D=\bigcup_C K_3$.

Collapse shorts to their left ends. On the sample geometry event let
$N(A),M(A)$ indicate a collapsed cut, respectively a marked cut, in
$A\subset T$. Set both to zero off that event. We need the following
geometry with unconditional failure $O(L^{-6})$. In and just around
$T$ any short has a long on each side, each interface has adjacent
long widths within $\epsilon$ of $r_0$, and at most one collapsed
cut lies in $T$. Include any short straddling either end.
An immaterial enlargement of $\epsilon$ covers local variation of $r$.

For each fixed small $\eta>0$, uniformly in these tiles,
$$
\begin{split}
 \mathbb E M(D)&\le
 \rho[(\kappa+O(\epsilon))e^{\eta/2}\mathbb E N(T)+o(1)]
 +\Pr(F_T),\\
 \mathbb E M(T)&\ge
 \rho[(\kappa-O(\epsilon))e^{-\eta/2}\mathbb E N(D)-o(1)]
 -\Pr(F_T).                                                     \tag{1}
\end{split}
$$
Here $F_T$ means on regular geometry a replacement at a selected
collapsed cut in $T$, within its two adjacent longs and possible
short, can improve the empirical score by more than $\eta f_0^\alpha/2$.
For disjoint tiles assigning endpoints once,
$\sum_T1_{F_T}=O(1/\eta)$ deterministically. Choose one improvement
per counted interface and keep a nonadjacent subfamily of at least
half in order along the skeleton. The gains add and sum to at most
one. We use completed laws. For example strict superlevel sets of
the exterior supremum below are projections of Borel sets over
finite partitions and anchors. The same applies directly to the
joint supremum over those partitions, anchors and the cut location
in a given Borel region. Thus comparisons of these values are
universally measurable. A completed-measurable selector can first
be replaced by a Borel version almost surely.

## Condition outside once

Condition on all observations outside $T$ and the total $m$ inside.
Let $Y_e(t)$ be the oriented count from 0 to $t$ less $nh f_0 t$,
multiplied by $\sigma/\sqrt{nh f_0}$ with $\sigma=\operatorname{sign} f'_0$.
This is known outside the open tile. Put
$$
 \xi=\sigma(m-nP(T))/\sqrt{nh f_0},\qquad
 Y(t)=a\sqrt L\,t^2/2+W(t)+t(\xi-W(\tau))/\tau\quad(0<t<\tau),
$$
and $Y=Y_e$ elsewhere. Here $P(T)$ is the physical tile mass.
We can use independent standard motions $W,U$ on $T$, jointly
independent of the conditioning data, with the following simultaneous
approximations of unconditional failure $O(L^{-6})$.

Write $l=\log L$. On a fixed enlargement containing all regular
neighbours, $Y_e(t)-a\sqrt L\,t^2/2=O(\sqrt l)$ uniformly.
Also $|\xi|+\|W\|_\infty=O(\sqrt l)$ and increments of $W$ over
distances at most $s$ are bounded by $C\sqrt{s l}$ at
$s=b,p,L^{-6}$. These follow by binomial concentration, the
conditional empirical CDF bound on the enlargement and reflection,
with trend error $O(\sqrt L h^\beta)$ for density derivative Hölder
exponent $\beta$. On $T$ we have $\sup|Y_e-Y|=o(1/\sqrt L)$.
On shorts contained in $T$ standardised increments of $Y_e$ differ
from those of $U$ by $o(1/\sqrt L)$. Errors are deterministic on
the good event.

Indeed apply uniform empirical KMT to the $m$ conditional points
transformed by their CDF $J$ in tile coordinates. Before splitting
the motion the bridge term in $Y_e$ is
$$
 \sqrt{m/(nh f_0)}\left(\int_0^t\sqrt{J'}\,dW
                 -J(t)\int_0^\tau\sqrt{J'}\,dW\right),
$$
absorbing the sign into $W$. The drift correction is $\xi J(t)$.
KMT at a sufficiently large multiple of $\log n$ costs $O(n^{-10})$
in failure and $O(\log n/\sqrt{nw})=o(L^{-1/2})$ in standardised
error for widths at least $q$. Here $J'=1/\tau+O(h)$ and
$m/(nh f_0)=\tau+O(h+\sqrt{l/(nh)})$. Freezing these costs
$O((h+\sqrt{l/(nh)})\sqrt L)$ in standardised increments of widths
at least $q$ by reflection on dyadic covers of $O(1/q)$ intervals
in total, and the same in unstandardised supremum norm. On shorts
the smooth drift and linear correction cost
$O(L^{-3}(\sqrt L+\sqrt l))$ after standardising.
Apply the [bridge exchange](critical-global.md#41-separate-the-two-sources-of-randomness)
on a mesh comparable to $L^{-3}$. The long motion retains its endpoint
and the substitutions cost $O(L^{-3/2}\sqrt l)$ in long path norm
and standardised short increments by Gaussian tails and reflection
over the mesh.

Use also a cap $L+C l$ on squared standardised short increments of
$U$ and $Y_e$ wherever applicable in the fixed enlargement, including
straddling shorts. For $Y_e$ use the ordinary
[empirical coupling](critical-extremes.md#5-empirical-transfer)
on the enlargement with the same tail choices, and for both the
[scan bound](critical-extremes.md#1-continuous-scan-estimates).
Likewise changing an endpoint of a regular long by at most $L^{-6}$
costs $o(1)$ in its squared standardised increment by the ordinary
coupling and modulus. These sample conditions are marginal,
requiring no compatibility of couplings.

## A proxy for all exterior choices

Divide scores by $f_0^\alpha$. Allow anchors $A<0<\tau<B$ with
both distances to $T$ at least $r_0/2$ and $|A|,|B|\le 3r_0$.
Let $D_{A,B}$ be the supremal exterior score among feasible partitions
outside $[A,B]$ plus the affine Taylor terms at $f_0$ for the count
and length of $[A,B]$, all in these units, minus $2\lambda$.
This is known conditionally. Define
$$
 H_{A,B}(t)=D_{A,B}+\frac{(Y(t)-Y_e(A))^2}{t-A}
                    +\frac{(Y_e(B)-Y(t))^2}{B-t},\qquad
 H(t)=\sup_{A,B}H_{A,B}(t),\quad t\in T.
$$
Use $H_\varnothing$ for the exact supremum of partitions with no
knot in the open tile, also known conditionally. Exterior scores
can include any number of marks.

Uniformly $H_{A,B}(t)$ represents insertion of the empty cut up to
$o(1)$ after optimising the exterior. A short of width $u$ adds
$Z_U(t,t+u)^2-\lambda+o(1)$ if contained in $T$, and at most
$C l$ in any case. This follows by the
[local expansion](critical-global.md#2-local-experiments-that-hold-for-selected-blocks).
Height differences from $f_0$ are $O(h+\sqrt{L/(nw)})=o(1/L)$,
sufficient for cubic and penalty errors. Affine terms telescope.
If a short starts left of $T$ and straddles 0, deleting it into
its right long costs at most $C l$ by the same calculation and
produces a partition without a knot in the open tile. On good
geometry and approximation, for $H_*=\max(H_\varnothing,\sup_T H)$,
$$
 N(T)=0\implies H_\varnothing\ge H_*-C l,\qquad
 t\text{ selected in }T\implies H_{A,B}(t)\ge H_*-C l             \tag{2}
$$
for the actual anchors. Each empty competitor is available globally,
and the actual exterior is bounded by its supremum. Constants absorb
one unit of slack.

For selected $t$, $|2t-A-B|=O((l/L)^{1/4})$ by comparing with the
empty midpoint, whose two longs remain regular. The deterministic
loss is proportional to $L(B-A)(2t-A-B)^2$ by the cubic identity
and noise costs $O(\sqrt{Ll})$. Thus for selected $t\in K$ and
every $v\in K$,
$$
 H_{A,B}(v)-H_{A,B}(t)
 =-c\sqrt L(W(v)-W(t))+o(1),\qquad c=a(B-A)=2ar_0+O(\epsilon)+o(1).
                                                                    \tag{3}
$$
The deterministic variation is $O(Lp((l/L)^{1/4}+p))$, coefficient
and linear bridge variations cost $O(\sqrt{Ll}\,p)$ and pure noise
variation costs $O(l\sqrt p)$. The same formula holds for actual
fixed exterior differences of empty empirical scores. We need (3)
only for the selected anchors.

### Tilted fits on an interior window

**Lean.** For the [mixed-width events](response-profile.md#geometry-with-both-short-and-long-bins)
take the fixed cap $K$, price $p$ with $p/L\to1$ and
$p-L-\tfrac53\log L\to+\infty$, and tile $[x,x+hL^4]$ from that result.
Here $q$ denotes the surcharge. Let $[y,y+h\tau]$ be a window in the
tile with a buffer of at least $3Rh$ at each end. Write $r_0=r(y)$
and $f_0=f(y)$. For positive fixed $\tau,\eta$ require
$10\max(\eta,\tau)\le r_0$. Use the retained events of
[SlopeSumRunKeep.prepare](../lean/Penalised/FastSlopeSumRunKeep.lean),
including the height and pair bounds.

[SlopeSumOuterJoint.uniform](../lean/Penalised/FastSlopeSumOuterJoint.lean)
proves a version of (2) for **all** $|v|\le1$, $0\le q\le cU^\alpha\log L$
and one-unit fits of $W_v(q)$.
Fix $0<r_-\le r_0/2$ and $r_+\ge3r_0$. Assume
[ScanActual.Smooth](../lean/Penalised/FastScanActual.lean) with these
model density bounds, outer range $r_+$, derivative bound $m\ge0$
and variation at most $mh^\beta$ for fixed $\beta>0$. This includes
a differentiable window with its orientation sign and an almost
everywhere derivative bound in the larger window.

Eventually each such window admits the conditional scan experiment
and one measurable exceptional set of original samples of probability
at most $J/L^6$, with $J$ uniform in the window. On each coupled label
slice and for each tilt and surcharge, the exterior table is a
function of the exterior data. Almost surely on the retained event,
outside the window exception and the coupling failure, both conclusions
hold on the same pair of motions.

* The marked and empty score approximations of
  [ScanActual.Tests](../lean/Penalised/FastScanActual.lean) have a
  common error tending to zero, for all admissible local positions
  and anchors in the stated range.
* If there is no collapsed cut in the open window, the skip value
  is within $C\log L$ of the best table value. Every selected cut
  in the closed window has a row within $C\log L$ of that best value.
  The constant is uniform in all fits, tilts and surcharges.

The [table](../lean/Penalised/FastSlopeSumOuterTable.lean) indexes
feasible exteriors separately. Its [skip value](../lean/Penalised/FastSlopeSumOuterSkip.lean)
uses the supremum over patches with a bin covering the window.
[SlopeSumOuterLaw.modification](../lean/Penalised/FastSlopeSumOuterLaw.lean)
allows the observations in the window to be replaced by dummy values
before sampling the interior. This avoids conditioning on selected
anchors. [Deleting a short](../lean/Penalised/FastSlopeSumOuterDelete.lean)
into the next bin costs at most $C_0\log L+2K-q$ in the original score
units. This also treats [a short crossing the left edge](../lean/Penalised/FastSlopeSumOuterNoCut.lean).
[SlopeSumOuterReady.uniform](../lean/Penalised/FastSlopeSumOuterReady.lean)
uses uniform spacing and continuity of the radius along each slope
to make this comparison simultaneous across windows, given their
empty-score approximations.

**Lean.** At a selected interface with trial slack $\Delta$, freeze
the anchors and use a core for which all tested replacements are
feasible with long neighbours. The remaining conditions are positive
minimum width $w=h\,\mathrm{width}(L)$, $f_0>0$, and the parameter
bounds above. For a selected mark,
[SlopeSumOuterShift.upper](../lean/Penalised/FastSlopeSumOuterShift.lean)
gives a near-maximum test after subtracting $q/U^\alpha$ from the
marked scores, with tolerance $(\Delta+4K)/f_0^\alpha$.
For either selection, [SlopeSumOuterShift.fine](../lean/Penalised/FastSlopeSumOuterShift.lean)
uses the actual shift $q/f_0^\alpha$ and tolerance
$(\Delta+2\epsilon)/f_0^\alpha$ if each neighbouring reward changes by
at most $\epsilon$. [SlopeSumOuterTilt.interior](../lean/Penalised/FastSlopeSumOuterTilt.lean)
and its moves bound ensure this on the retained events for neighbours
of widths in $[\delta h,Rh]$ and sufficiently small core diameter
including the short allowance, in units of $h$.

**Lean.** [SlopeSumScanRow.row](../lean/Penalised/FastSlopeSumScanRow.lean)
keeps the selected anchors when passing to the midpoint comparison.
[SlopeSumScanBridge.bridge](../lean/Penalised/FastSlopeSumScanBridge.lean)
runs the two shifts below on the same coupled experiment. The exterior
table can depend on the data outside the window. There is no conditioning
on the selected row.

Here is the resulting [uniform window estimate](../lean/Penalised/FastSlopeSumScanSite.lean)
for the [two interior count tests](response-profile.md#two-tests-on-interior-short-counts).
Use their hypotheses, including $X=p-L-\tfrac53\log L\to\infty$.
Choose common bounds $0<r_{\min}\le r(y)\le r_{\max}$ on slopes,
$\tau\le1$, $10\max(\tau,\eta)\le r_{\min}$ and a buffer
$(3R+3r_{\max})h$ at both ends of the tile. Take $e>0$ and
$\zeta>\mathrm{tol}+3e$, where $\mathrm{tol}$ bounds the local
[score tolerance](../lean/Penalised/FastSlopeSumScanWitness.lean).
For $0\le q\le cU^\alpha\log L$ and lower density bound $\ell>0$ use
$$
 X\le z\le X+c(U/\ell)^\alpha\log L,\qquad
 |X+q/f_0^\alpha-z|\le e/2 .
$$
On the restricted sample measure of the retained event, let $M(I)$
and $N(I)$ denote probabilities of a selected mark and a collapsed
cut in $y+hI$. Put $T=(0,\tau)$, let $G$ be the retained grid
interior, and set $\kappa_\pm=r_0/(3\sqrt{2\pi})\pm6c_*\eta$.
[SlopeSumScanPoolSharp.uniform](../lean/Penalised/FastSlopeSumScanPoolSharp.lean)
gives the following [bounds](../lean/Penalised/FastSlopeSumScanWindow.lean)
with $a_L=\mathrm{shift}(L)\to1$ and $u_L=C/L^6$,
$$
 \begin{aligned}
 M(G)&\le \kappa_+e^{-(z-\zeta)/2}a_L^{-1}(N(T)+u_L)+u_L,\\
 \kappa_-e^{-(z+\zeta)/2}a_L(N(G)-u_L)&\le M(T)+u_L.
 \end{aligned}
$$
The error constant is uniform over deterministic buffered windows.
The count proof integrates these inequalities over $y$. No human has
read these proofs.

## Two shifts

For each $K$ reveal the conditioning data, $W$ outside the open core,
and its minimum and minimising time $z$ on $K$. In particular $H(z)$
is revealed. Require both endpoint heights above the minimum to be
at most $C_1\sqrt{p l}$. Define two revealed events including this
requirement, with $C^\circ,K^\circ$ denoting interiors,
$$
\begin{split}
 E_C^+ &: H(z)\ge \max(H_\varnothing,\sup_{T\setminus C^\circ} H)-l^2,\\
 E_C^- &: z\in K_1,\quad
 H(z)>\max(H_\varnothing,\sup_{T\setminus K^\circ} H)+l^2.
\end{split}
$$
In $E_C^+$ additionally require increments across the two margins
$C\setminus K$ bounded in magnitude by $C_0\sqrt{b l}$.
All constants in these requirements are chosen sufficiently large.
By (2)–(3) a selected cut in $K_3$ implies $E_C^+$ on good data.
The minus events are disjoint, and by (2) on good data they force
a selected cut in $K^\circ$. We claim
$$
 \sum_C\Pr(E_C^+)\le\mathbb E N(T)+o(1),\qquad
 \sum_C\Pr(E_C^-)\ge\mathbb E N(D)-o(1).                          \tag{4}
$$

For the first inequality translate $W$ down by $\delta=l^4/\sqrt L$
on $K$, ramp linearly through the two margins and vanish outside
$C$. At $z$ the increase in each proxy score is
$$
 \delta\left[a\sqrt L(B-A)+O(\sqrt l)\right]
       +\delta^2[(z-A)^{-1}+(B-z)^{-1}].
$$
Indeed, changing $Y(z)$ by $-\delta$ adds the linear term
$$
 2\delta\left(\frac{Y_e(B)-Y(z)}{B-z}-\frac{Y(z)-Y_e(A)}{z-A}\right)
$$
besides the displayed quadratic term. The trend bounds give the
claimed estimate since the anchors are separated from $T$.
Restrict the source events first to the good path
and exterior trend bounds, losing $O(L^{-6}/p)=o(1)$ in the sum.
The increase is uniformly at least a positive constant times $l^4$.
The scores outside $C^\circ$ and $H_\varnothing$ do not change.
Hence the translated events are disjoint, each requiring a point
inside its own cell beating every outside score by more than $l^2$.
On good data in the target law, (2) implies $N(T)=1$ for their union.

For each translation the image probability is at least $1-o(1)$
times source probability, uniformly. Indeed only two independent
Brownian ramp increments of variance $b$ change, by $\pm\delta$,
with all residual bridges fixed. The density ratio on the original
increments is at least
$\exp[-O(\delta\sqrt{l/b}+\delta^2/b)]=1-o(1)$.
We translate only the marginal space of exterior data and motion.
In particular no coupling success or geometry is assumed under
conditioning. In the target law lift the union to the original
coupling and add unconditional failure once. This proves the upper
bound in (4).

For the other direction start with good data and a selected cut
$t\in K_3$. Use a ramp of length $b$ on each side **inside** $K_1$,
with plateau $K_2$, translating by the same amount. By (2)–(3),
$W(t)-W(z)=O(l/\sqrt L)$, so the translated minimum $z'$ belongs
to $K_1$ since outside $K_1$ there is no displacement. The endpoint
height condition holds with a larger constant since
$\delta=o(\sqrt{p l})$. The proxy at $t$ for the original anchors
gains at least a constant times $l^4$, and that at $z'$ is at least
the new score at $t$ minus $o(1)$ by the same expansion (3).
Indeed the original anchor imbalance is unchanged and the translated
path satisfies the needed modulus bounds since $\delta=o(\sqrt{b l})$.
All scores outside $K^\circ$ remain fixed. Thus the image satisfies
$E_C^-$. Formally take the inverse image of $E_C^-$ under this
translation intersected with the original ramp increment bounds.
It contains the projection of the good selected event up to null
sets. The same density comparison and summation prove the lower
bound in (4). This argument only uses the selector in the original joint law.
Changing the exterior choices as the path changes causes no loss,
because the gain estimate holds for every allowed anchor pair.

## Test for marks after accounting for the exterior

Use fixed $c_\pm=2ar_0\pm C\epsilon$ bracketing (3) for large $L$,
both positive. With the minimum $z$ on $K$, write
$$
 V_c(J)=\sup_{v\in J,\ q\le u\le L^{-6}}
 \{Z_U(v,v+u)^2-B_L-c\sqrt L(W(v)-W(z))\}.
$$
Even the full core has room for all such scans. On good data off
$F_T$, a selected mark in $K_3$ requires $V_{c_-}(K_2)\ge x-\eta$
by comparison with the empty cut at $z$ using (3).
On $E_C^-$ the selected cut is in $K$ on good data. If empty, it
requires $V_{c_+}(K)\le x+\eta$ off $F_T$, by comparison with every
marked replacement there. In the latter comparison the selected
empty cut has score at most the empty score at $z$ plus $o(1)$.

For each cell separately the revealed information gives the two
radial bridges of [the rare calculation](critical-rare.md) and leaves
$U$ independent. Its trimmed upper bound and full lower bound for
$z\in K_1$ therefore give
$$
\begin{split}
 \Pr(E_C^+, V_{c_-}(K_2)\ge x-\eta)
 &\le\Pr(E_C^+)\rho(16c_*e^{\eta/2}/c_-^2+o(1)),\\
 \Pr(E_C^-, V_{c_+}(K)>x+\eta)
 &\ge\Pr(E_C^-)\rho(16c_*e^{-\eta/2}/c_+^2-o(1)).
\end{split}
$$
No geometry or coupling success is included in this conditioning.
Use a union bound for the first line and disjointness for the second.
Pay the failure probability $O(L^{-6})=o(\rho)$ and $\Pr(F_T)$
only once per tile in either direction. Now (4) and
$16c_* /(2ar_0)^2=\kappa$ give (1).

For aggregation one can translate the whole $\tau$-grid uniformly
over a period. On the full line the fraction retained in $D$ is
$\lfloor\tau/p\rfloor(p-8b)/\tau=1-o(1)$ for every fixed cut,
including a marked one. This averaging must apply to the actual
marks for the upper bound, since discarding an additive $o(d)$
count could exceed $d\rho$. Boundary strips, geometry failures in
untruncated counts, flats and loss tails need separate bounds.

See [§4 of the geometry draft](critical-geometry.md#4-from-the-tile-inequalities-to-the-expected-short-loss)
for this aggregation and [the Lean tile bounds](../lean/Penalised/FastRareTile.lean)
for the finite probability inequalities under explicit scan, shift and
covering hypotheses.

## Lean implementation of the local coupling

For a fixed positive count $m$ the [coupling theorem](../lean/Penalised/FastScanHungarian.lean)
uses the following order of construction.

1. Start with a Wiener path. For a continuously differentiable weight
   $g$, [integration by parts](../lean/Penalised/FastScanClock.lean)
   constructs $Z$ with the path law of Wiener motion run at
   $J(t)=\int_0^t g^2$. The proof uses independent Gaussian increments
   of approximations and identifies the law on the entire compact interval.
   The orientation sign can be included in $g$.
2. When $J(\tau)=1$, the process $Z(t)-J(t)Z(\tau)$ has the required
   bridge law. [Disintegrate](../lean/Penalised/FastScanTransport.lean)
   the KMT sample and its count envelope given the bridge. This preserves
   the original motion. Rational-time bounds transfer to strict-left
   counts at every physical time, even for a non-strict clock.
3. Add an independent path. [Exchange](../lean/Penalised/FastScanExchange.lean)
   the bridges on a [regular mesh](../lean/Penalised/FastScanMeshSwap.lean).
   The final cell can extend past $\tau$. We use the exchanged value at
   $\tau$ in the linear correction and pay for its change in the error bound.
   The mesh failure probability is at most $8(\tau+1)L^{-6}$.
4. [Freezing](../lean/Penalised/FastScanFreeze.lean) and
   [the transfer bounds](../lean/Penalised/FastScanTransfer.lean) give
   pathwise errors for levels on the tile and standardised increments
   of lengths $q$ to $L^{-6}$. The latter include a count term at most
   $2D/(\sqrt{nhf_0}\sqrt q)$ for envelope $D$.
   [FastScanPower](../lean/Penalised/FastScanPower.lean) and
   [FastScanObserved](../lean/Penalised/FastScanObserved.lean) derive
   the score tests from simultaneous count, height and coupling bounds,
   including the cost of moving the right long's start.

[FastScanSlice](../lean/Penalised/FastScanSlice.lean) and
[FastScanQuant](../lean/Penalised/FastScanQuant.lean) give the labelled
sample split and the conditional quantile map for a physical tile.
The sample geometry, the simultaneous good-event estimates and the
application to the global optimiser are separate proof obligations.

### Physical sample and failure probabilities

For each nonempty set of interior labels,
[ScanWindowLaw.couple](../lean/Penalised/FastScanWindowLaw.lean)
constructs the experiment on a smooth positive tile of the density.
Its sample law is the restriction of the original iid law to that
configuration. Its motion law, with the exterior variables, is a product.
Every exterior CDF value agrees with the value obtained by setting
the interior uniforms to zero. These identities hold simultaneously
for all thresholds. [FastScanCount](../lean/Penalised/FastScanCount.lean)
also checks that the slice laws sum to the original law.

* [FastScanDensityClock](../lean/Penalised/FastScanDensityClock.lean)
  constructs the signed weight from the density on the tile and bounds
  the drift error by the oscillation of its derivative.
* [FastScanBinomial](../lean/Penalised/FastScanBinomial.lean)
  bounds the probability of a count farther than
  $8\sqrt{nP(T)\log L}$ from its mean by $2/L^6$ when
  $nP(T)\ge 256\log L$.
* [ScanGood.failure_poly](../lean/Penalised/FastScanGood.lean)
  bounds the joint cost of the KMT envelope, the exchange and the
  motion bounds by $(C+10\tau+12)/L^6$. This includes the
  [uniform scan cap](../lean/Penalised/FastScanUniform.lean)
  $L+24\log L$ on squared standardised increments of both the raw
  and the short motion at every width at least $q$.
* [ScanControl.control](../lean/Penalised/FastScanControl.lean)
  gives the replacement-test bounds on each good outcome under
  explicit numerical inequalities and a long-window count envelope.
  [FastScanSampleRate](../lean/Penalised/FastScanSampleRate.lean)
  verifies the basic rate limits along arbitrary subsequences, and
  [FastScanAggregate](../lean/Penalised/FastScanAggregate.lean)
  handles error accounting across slices.

This is a local approximation. It does not establish that every global
near maximiser has the required neighbours or that the loss comparison
holds at the proposed deterministic price.

### Uniform score approximation

[ScanActual.uniform](../lean/Penalised/FastScanActual.lean) combines
the physical sample construction with the numerical error bounds.
Take $L=nh^3$, $w=h\exp(-L/2)L^{-1/3}$, $L\to\infty$ and
$nw/(\log n)^3\to\infty$, along any subsequence of sample sizes tending
to infinity. Fix positive tile length, density floor, regular anchor
distance and derivative exponent. Assume the upper, lower and local
derivative bounds in `ScanActual.Smooth`, including derivative
oscillation at most $M h^\beta$ on the tile. For each fixed fitting
power $\alpha\ge0$ and price $B_L+x$ with $x=o(L)$ there is a
deterministic $e_n\to0$ with the following property.

For each eligible tile there is a measurable event on the original
observations of probability at most $J/L^6$. On every good label
slice, outside this event and the coupling failure, almost surely
the same $e_n$ bounds the two [score errors](../lean/Penalised/FastScanTest.lean)
for **every** admissible interior cell, pair of regular anchors and
exterior score offset. This includes the movement of the right long
when a short bin is inserted. The score error is absolute in local
reference units. The constants need no lower bound on the probability
of a particular slice. See the
[enlargement bound](../lean/Penalised/FastScanLongEnvelope.lean),
[rate calculation](../lean/Penalised/FastScanSpeed.lean) and
[score limit](../lean/Penalised/FastScanScoreRate.lean).
[FastScanPooled](../lean/Penalised/FastScanPooled.lean) states the
transfer of slice inequalities with these exceptional probabilities.

[FastScanMidpoint](../lean/Penalised/FastScanMidpoint.lean)
proves the fourth-root imbalance estimate and the local proxy variation
from the comparison with the midpoint. The midpoint need not belong to
the tile. [ShapeSpacing.uniform](critical-geometry.md#length-isolation-and-spacing)
proves the fixed-tolerance spacing estimate and isolation for the
empirical fit. [ShapeCore](critical-geometry.md#length-isolation-and-spacing)
connects empirical midpoint replacement to the proxy variation,
bounds failures of local optimality and gives the two scan implications
for a selected interface.

[OuterJoint.uniform](critical-geometry.md#the-exterior-and-the-tile-inequalities) proves (2) on the
conditional experiment for a buffered smooth tile, with the same
sample and motions as the core score tests. It compares all feasible
exteriors directly, including a measurable version of the best no-cut
score.
[EventTile.uniform](critical-geometry.md#the-exterior-and-the-tile-inequalities) proves the two
probability inequalities for actual selected cuts and marks with
explicit coefficient brackets. [EventSharp.uniform](../lean/Penalised/FastEventSharp.lean)
allows the tile-dependent coefficient $r/(3\sqrt{2\pi})$ with
error at most $6c_*\eta$ for spacing tolerance $\eta$.
[EventSum](../lean/Penalised/FastEventSum.lean)
charges local failures over disjoint tiles. [MarkedRisk](../lean/Penalised/FastMarkedRisk.lean)
gives the [expected short loss](critical-geometry.md#expected-short-bin-loss).
