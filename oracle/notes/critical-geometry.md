# Geometry and expected short-bin loss at the rare-event scale

Research proof draft. Sections 1–3 supply estimates to the
[exterior comparison](rare-exterior.md). Section 4 uses that comparison.
Use the assumptions of the [global model](critical-global.md) with a
measurable choice of one-unit near maximiser. Put
$$
 h=(L/n)^{1/3},\quad d=1/h,\quad l=\log L,\quad
 \lambda=L+\tfrac53 l+x,\quad x\to\infty,\quad x\le 2l+O(1),
 \quad \rho=e^{-x/2}.
$$
Thus $\rho\gtrsim1/L$. Shorts have length at most $u=h L^{-6}$.
On slopes put $a=|f'|/\sqrt f$ and $r=(6/a^2)^{1/3}$.

[Lean](#length-isolation-and-spacing) covers the simultaneous noise
bounds, the count and noise estimates for arbitrary subcollections of
tiles, and the length, isolation and fixed-tolerance spacing conclusions
in Section 3. The [expected short-loss transfer](#expected-short-bin-loss)
also covers the finite union of pieces.

## 1. Simultaneous bounds and exceptional cost

Use probability time $F(t)=\int_0^t f$ and $Z_I=(N_I-nP(I))/\sqrt{nP(I)}$.
Outside an event of probability $O(n^{-D})$ for arbitrarily large
fixed $D$, the [interval KMT coupling](../lean/Penalised/FastKmtInterval.lean)
gives, after Gaussian completion,
$$
 |Z_I-Z_W(F(I))|\le C_D(\log n/\sqrt{nw}+\sqrt{P(I)\log n})
$$
for every admissible interval, where $Z_W$ is a standardised motion
increment. Add an independent Gaussian endpoint to the bridge and
use a normal tail bound. The motion scan above minimum length
$(\min f)w$ on the unit interval is $O_D(\sqrt{\log n})$ at this
confidence by the [scan bound](critical-extremes.md#1-continuous-scan-estimates).
Consequently all heights differ from their population averages by
$O_D(\sqrt{\log n/(nw)})=o(1/L)$ since $L=O(\log n)$ and
$nw/(\log n)^3\to\infty$. For lengths at most $hL^3$ the
standardised error is $o(1/\sqrt{\log n})$, so squared scores
change by $o(1)$ uniformly. Call this the global good event.

For any fixed $A>0$ there is a random $R\ge0$ of expectation
$O(dL^{-A})$ such that on this event for every disjoint collection
of singles and touching pairs of widths in $[w,hL^3]$,
$$
 \sum_G\left(\sum_{I\in G} Z_I^2-L-C_A l\right)_+\le R.          \tag{1}
$$
The threshold is per group, including a pair.

In probability time group lengths dyadically from $w_0=(\min f)w$
through $(\max f)h L^3$. There are $O(L)$ bands. For a band $[s,2s]$
round each endpoint inwards on the grid of step $s/K$,
$K=\lceil L^6\rceil$. There are $O(K^2/s)$ possible inner intervals.
For a pair at scales $s,t$ the two grid points bracketing the common
endpoint have $O(K/s+K/t)$ joint positions by overlaying the grids
(including equality cases). Their other endpoints have $O(K)$ choices
each. Thus the full catalogue has at most $d e^{L/2} L^C$ entries
for an absolute $C$, since $1/w=d e^{L/2}L^{1/3}$.
Core increments for a given group are independent standard normals
after normalisation. The squared core sum has tail at most $e^{-v/2}$
by comparison to two degrees of freedom. The outer strips have
standardised increment suprema on the original length scale with
tails bounded by $C e^{-cK z^2}$ by reflection. No independence
of strips is required.

The original squared norm is bounded by $(1+1/L)$ times the squared
core sum plus $(1+L)$ times the squared norm of the strip errors,
using the smaller core denominators for the core terms. Allocate
one unit of threshold to the strip term and one to the empirical
coupling. Integrating the excess gives at most
$C e^{-L/2}L^{-C_A/2}+C e^{-cK/L}$ per entry. Sum over the catalogue
with $C_A$ large. Disjoint groups cannot reuse a positive-length core
tuple. This proves (1).

In a deterministic enlarged tile of length $Bh$ for fixed $B$,
with failure probability $O(L^{-D})$ for arbitrary fixed $D$,
all singles and touching pairs there satisfy (1) individually
with no remainder and suitably large $C_D$. Indeed the restricted
catalogue has size at most $e^{L/2}L^{C'}$ up to a fixed prefactor.
Also on long intervals there $|Z_I|\le C_D\sqrt l$ by the motion
scan bound with length ratio $O_B(L^6)$.

## 2. No concentration on bad tiles

Tile each slope with intervals of length $h$ and each flat with
intervals of length $hL^3$, allowing a shorter final interval.
The same bounds hold for a fixed multiple of $h$ on slopes.
For any chosen subcollection of $J$ tiles, potentially sample-dependent,
on the global good event,
$$
 \#\{\text{bins wholly inside a single chosen tile}\}
 + L^{-1}\!\!\sum_{\text{such bins}} Z_I^2
 \le C(J+R/L).                                                  \tag{2}
$$
Merge all $m\ge1$ complete consecutive bins inside each tile
into one. Subtract the affine Taylor terms at a reference density
$f_0$ in that tile. The merged residual is nonnegative by convexity.
Divide the score by $f_0^\alpha$. Individual penalties are
$(1+o(1))L$ uniformly and the merged penalty is $O(L)$.
The pre-merge residual is at most
$$
 (1+o(1))\sum_I
 \left[\sqrt{\bar f_I/f_0}\, Z_I+
       \sqrt{n|I|/f_0}(\bar f_I-f_0)\right]^2
 \le 1.2\sum_I Z_I^2+C L .
$$
The deterministic square sum is zero on a flat and $O(nh^3)=O(L)$
on a slope. Near optimality yields $0.9Lm\le1.2\sum Z_I^2+CL$.
Group adjacent bins into pairs and a possible singleton. By (1)
the total noise is at most $(\sum m+J)(L+C_A l)/2+R$.
Absorption proves (2). Bins meeting an edge without being contained
cost at most two per tile for counts. For short-bin noise add
their single-bin bounds in (1) once more.

For these short bins, including edge shorts, the contribution to
scaled loss is at most
$$
 C d^{-1}(J+R/L)+O(L^{-12}+d^2/n^2).
$$
On the compact positive height range the loss is bounded by a
constant times squared error. Scaled projection error on all shorts
is $O(d^2u^2)$ by global Lipschitz continuity, and uniform mixing
with mass $1/n$ costs at most $O(d^2/n^2)$ in this upper bound.
Outside the global good event counts, normalised scores and scaled
losses are polynomially bounded in $n$ by $w^{-1}\le n$ eventually,
fixed powers and the KL smoothing floor. Take $D$ large enough.
Thus all flat tiles together, a fixed number of slope tiles at each
piece boundary, and any collection of slope tiles of expected size
$O(dL^{-D})$ with $D>1$ cost $o(1/L)$ in expected scaled short loss and
$o(d/L)$ in expected short count. This does not assert that
long-bin loss on flats has the same bound.

## 3. Local shape on a slope

Work in units $h$ inside a fixed enlarged tile away from piece
boundaries and assume the good estimates from Section 1. Successive
arguments shrink the usable tile by fixed buffers. For any prescribed
accuracy take a large enough fixed enlargement first.

**Upper length bound.** No bin meeting the inner tile can have
length greater than $C_0h$, for large fixed $C_0$. Otherwise
on one side of the meeting point it contains two consecutive
chunks of length $Bh$ well inside it, with room for admissible
remainders. Split off the chunks and retain the remainders.
Their empirical averages differ by at least $c Bh$ for fixed
large $B$ and large $L$ by the slope lower bound and the long
noise estimate. Strong convexity gives a gain at least
$c' B^3 L$ from separating the chunks, even if the original bin
extends outside the enlargement. Jensen gives nonnegative gain
for the remaining splits. All new penalties cost $O(L)$ with
constant independent of $B$ by the global good event. Choose
$B$ large first and $C_0>6B$.

**Lower length bound and isolation.** Fix a small constant
$\delta>0$. Call bins shorter than $\delta h$ small. There cannot
be four consecutive small bins. Merging them saves
$(3+o(1))L$ in local weight units, whereas by the calculation of
(2) their residual is at most $1.2(2L+O(l))+C\delta^3 L$.
Here the reference is inside their union and (1) is used locally
with no remainder. Take $\delta$ small.

Each nonempty run of small bins now has at most three members.
Absorb it into an adjacent nonsmall bin using the empirical height
of that neighbour as the reference for affine subtraction. The
neighbour's old residual is zero, the new merged residual is
nonnegative, and each small-bin deterministic height difference
from the reference is $O(h)$ by the upper length bound and the
long noise bound on the neighbour. The constant is independent
of $\delta$ for all sufficiently large $L$ at each fixed $\delta$,
since $\sqrt{l/(\delta L)}\to0$. A small long bin therefore costs
at most $C l+C\delta L$ in old residual. For a short the
standardised deterministic shift is $O(L^{-5/2})$ and the residual
is $Z_I^2+o(1)$ in reference weight units. The latter precision
uses the uniform $o(1/L)$ height error and $Lh=o(1)$.
Penalties per bin are $\lambda+o(1)$ in these units.
When the run contains a long bin, the single thresholds on its
shorts leave at least one full $L$ of savings up to
$O(l)+O(\delta L)$. When it contains only shorts and at least
two members, the pair threshold saves at least one $L$ up to
$O(l)$. Both contradict near optimality. Only isolated shorts
remain, each satisfying $Z_I^2\ge\lambda-O(1)$ by the same merge.
Thus every long spacing lies in $[\delta,C_0]$ in local units.

**Local spacing.** Collapse each short to its start. Replacing
any fixed number $m$ of consecutive longs and their internal
shorts by $m$ equally spaced longs between the same exterior
endpoints is feasible. In local weight units the deterministic
long score after subtracting common affine terms is
$$
 a^2 L\left(\int t^2dt-\sum_j s_j^3/12\right)
$$
up to $o(1)$, where $s_j$ are collapsed spacings and $a$ is
frozen at the tile reference point. This follows by Taylor
expansion of $f$ with remainder $O_m(h^{1+\eta})$ and integration
of the squared linear trend. The empirical cross terms cost
$O_m(\sqrt{L l})$ by the long noise bound. Collapsing lengths
at most $L^{-6}$ changes the deterministic expression by $o(1)$.
Each short adds at most $O(l)$ net, since its full residual is
$Z_I^2+o(1)$. Strong convexity of the cube thus bounds deviations
from the block mean by $O_m((l/L)^{1/4})$. In particular adjacent
spacings differ by this order.

To locate the mean $s$, also compare with equally spaced partitions
of the same length $ms$ with $m+1$ and $m-1$ longs, for fixed
$m\ge2$. After division by $L$ their costs, excluding common
terms, are $j\lambda/L+a^2(ms)^3/(12j^2)$ for $j=m\pm1$.
The current cost is at least the expression at $j=m$ up to
$o(1)$. Hence
$$
 \frac{12(m+1)^2}{m(2m+1)}\ge a^2s^3-o(1),\qquad
 \frac{12(m-1)^2}{m(2m-1)}\le a^2s^3+o(1).
$$
Take $m$ sufficiently large for the desired fixed tolerance,
then $L$ large. Every long meeting the inner tile has spacing
within that tolerance of $r=(6/a^2)^{1/3}$. All these conclusions
hold for every one-unit near maximiser on the local event, whose
failure probability is $O(L^{-D})$ for arbitrary fixed $D$.

## 4. From the tile inequalities to the expected short loss

**Proof status.** The [Lean tile inequalities](#the-exterior-and-the-tile-inequalities)
now include the exterior and scan arguments. [RawLaw.uniform](#expected-counts-on-a-slope)
also proves the comparison of expected weighted counts on a slope
piece, including the translated grid and the cost of exceptional
tiles. It brackets the weights before summing. [EndpointLimit.uniform and EndpointShort.mean](#expected-counts-on-a-slope)
evaluate the interface and short counts for one closed slope, including
the larger-offset range $x=o(L)$ with $x\to\infty$. [MarkedRisk.mean](../lean/Penalised/FastMarkedRisk.lean)
combines the pieces for density-power loss, using half-open assignments
at junctions, including flats and controlling exceptional samples.

**Claim.**
For bounded nonnegative $v$ continuous on each closed slope piece
(with separate one-sided values), writing $t_I$ for a left endpoint,
$$
 \frac1d\mathbb E\sum_{I\ {\rm short},\ t_I\ {\rm on\ slopes}}v(t_I)
 =\rho\left(\int_{\rm slopes}\frac{v}{3\sqrt{2\pi}}+o(1)\right).
$$
Assign junctions once in any fixed way. In particular the scaled
expected short loss satisfies
$$
 S_n(\lambda)=\rho(A+o(1)),\qquad
 A=\int_{\rm slopes}\frac{f^\gamma}{3\sqrt{2\pi}}.
$$

Use the $\tau h$ grid and notation of
[the tile inequalities (1)](rare-exterior.md) at fixed small
$\epsilon,\eta$. Assign tile endpoints once. Omit tiles meeting the
fixed geometry buffers of size $O_\epsilon(h)$ at piece ends.
For raw counts use every short start as a mark and count interfaces
at right ends of longs except the domain endpoint, agreeing with
the collapsed convention on good tiles. Uniformly in the phase,
restoring omitted and failed tiles costs $o(d/L)$ in expected raw
counts by §2, since the expected number of failed tiles is
$O_\epsilon(d L^{-6})$. This estimate also handles ends of bins
crossing tile boundaries by charging at most two per discarded tile.

For a fixed bounded piecewise continuous weight $q$ as above, the
expected weighted raw interface count divided by $d$ is
$$
 \int_{\rm slopes}q/r+O_q(\epsilon)+o(1).
$$
Indeed charge each good interface the integral over its preceding
long. Its length is $h(r+O(\epsilon))$, so by uniform continuity
the error per charge is $h(O_q(\epsilon)+o(1))$. There are $O(d)$
good charges. Short lengths on good tiles cover $O(L^{-6})$ in
total, allowing for straddlers. Every long meeting a good tile has
length at most a fixed multiple of $h$, so uncovered longs lie
in discarded tiles and their $O(h)$ enlargements or the end buffers,
of expected length $o(1)$.


Average the restored raw counts over a uniform phase in one period.
By Fubini each fixed point survives trimming with fraction
$\theta=\lfloor\tau/p\rfloor(p-8b)/\tau\to1$. Only raw counts
need phase integration since the preceding errors are uniform.
First sum the upper inequality with unit weights. The left side
after restoration and averaging is $\theta$ times the expected
raw mark count, up to $o(d/L)$. Thus the expected mark count is
$O(d\rho)$ since $1/\eta=o(d\rho)$. Now sum both inequalities
weighted by the tile value of $v$. Replacing it by the actual
mark value costs $o(d\rho)$ by this bound. On the interface side
use $q=v\kappa$, with the same freezing error after multiplication
by $\rho$. Denote the expected weighted raw mark count by $m$ and
put $J=\int_{\rm slopes}v\kappa/r$. The two bounds become
$$
 \theta m/(d\rho)\le e^{\eta/2}(J+O_v(\epsilon))+o(1),\qquad
 m/(d\rho)\ge e^{-\eta/2}\theta(J-O_v(\epsilon))-o(1).
$$
Send $n$ to infinity first and then $\epsilon,\eta$ to zero.
A mere additive $o(d)$ bound on discarded marks would not suffice.

On a good marked bin the integrated pointwise loss multiplied by
$d^2$ is uniformly
$$
 \frac{f(t_I)^\gamma}{d}\left(\frac{Z_I^2}{L}+o(1)\right)
 =\frac{f(t_I)^\gamma}{d}(1+o(1)).
$$
Indeed the Taylor coefficient is $f(t_I)^{\gamma-1}(1+o(1))$,
the centred height error has squared integral $P(I)Z_I^2/(n|I|)$,
and the within-bin variation contributes $O(nu^3)=o(1)$ in units
of $1/n$ by orthogonality. Mixing by $1/n$ changes the standardised
height by $O(\sqrt{n|I|}/n)$. Use $d^3=n/L$, §3 and the exceptional
loss estimate of §2, including flats. This proves the second claim.
At $x=2\log L+s$ for $s$ bounded above this supplies the short estimate of condition 2 in the
[conditional argmin theorem](critical-optimum.md), since
$e^{-s/2}/|s|\to\infty$ as $s\to-\infty$. It gives no estimate
of the long-bin increment in condition 2.

## Expected short bin loss

### The strict gap

Fix any real ceiling $M$. [LocateGap.uniform](../lean/Penalised/FastLocateGap.lean)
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
[AttainedUniform.gap](../lean/Penalised/FastAttainedUniform.lean)
now removes the ratio restriction for nonnegative prices and also
gives a strict gap outside every fixed neighbourhood of ratio one.
The [first-order criterion](price-localisation.md#first-order-risk) is an equivalence.
It leaves open how fast the offset must grow for optimality at order $1/L$.

### Model and notation

Use iid samples from a positive $H^1[0,1]$ density bounded above and
bounded away from zero. [Conditions](../lean/Penalised/FastMarkedPieces.lean)
specifies a finite partition into flats and slopes. On each slope the
interior derivative extends to a Hölder continuous function bounded
away from zero in absolute value. The extensions can disagree at a
junction. Assume at least one slope for the strict gap and the price
conclusions.

Use the [fast-width regime](../lean/Penalised/FastScanSampleRate.lean)
$L=2\log(n^{-1/3}/w)\to\infty$, $nw/(\log n)^3\to\infty$ and
$h=(L/n)^{1/3}$. Sample sizes may follow any subsequence tending to
infinity. At a deterministic price $\lambda$, the fit is an observable
almost sure one-unit near maximiser of the empirical criterion at power
$\alpha\ge0$. Fix the evaluation power $\gamma\ge0$ independently.
Use truth-first density-power loss with raw heights at positive powers
and a $1/n$ mixture with the uniform density for twice forward KL.

Write $R_\gamma=h^{-2}\mathbb E D_\gamma(f,\widehat f)$.
[MarkedSplit.split](../lean/Penalised/FastMarkedSplit.lean) gives the exact
eventual decomposition $R_\gamma=S_\gamma+H_\gamma$ according to
whether a bin has width at most $h/L^6$ or greater than $h/L^6$.
With integrals over the slopes, put
$$
 r=(6f/f'^2)^{1/3},\qquad T_j=\int f^j/r,\qquad
 A_j=\int f^j/(3\sqrt{2\pi}),\qquad B=L+\tfrac53\log L.
$$

### The short contribution

[MarkedRisk.mean, price and fixed](../lean/Penalised/FastMarkedRisk.lean)
give the following results for the actual selected bins.

* If $x=\lambda-B\to+\infty$ and $x=o(L)$, then
  $$S_\gamma=A_\gamma e^{-x/2}+o(e^{-x/2}+1/L).$$
* Equivalently, at $\lambda=L+\tfrac{11}3\log L+s$ with
  $s=o(L)$ and $2\log L+s\to+\infty$,
  $$L S_\gamma=A_\gamma e^{-s/2}+o(1+e^{-s/2}).$$
  In particular $L S_\gamma\to A_\gamma e^{-s/2}$ for fixed $s$.

[MarkedCell.uniform](../lean/Penalised/FastMarkedCell.lean) compares the
realised cell loss to the squared standardised count.
[MarkedTransfer.transfer](../lean/Penalised/FastMarkedTransfer.lean)
controls exceptional tiles and the global exceptional event.
[MarkedLimit.mean](../lean/Penalised/FastMarkedLimit.lean) uses the
[endpoint count limits](#expected-counts-on-a-slope) on each slope.
The proof assigns left endpoints to half-open pieces and bounds
[flat contributions](../lean/Penalised/FastMarkedFlat.lean) by $o(1/L)$.

### What holds throughout the ratio-one regime

Suppose only $\lambda/L\to1$ for the price, as in
[LocateBudget.Row](../lean/Penalised/FastLocateBudget.lean).
Let $W=h\mathbb E\sum_I g_I^\alpha(1-N_I/n)$, with $g_I$ the empirical
height. The [population weight comparison](../lean/Penalised/FastLocateWeight.lean)
gives $W-S_\alpha\to T_\alpha$. It includes the empirical mass discount
and the terminal bin. For every fixed $\gamma\ge0$,
[LocateOffset.paid_iff](../lean/Penalised/FastLocateOffset.lean) and
[LocatePower.iff_offset](../lean/Penalised/FastLocatePower.lean) prove
$$
 W\to T_\alpha
 \quad\Longleftrightarrow\quad S_\gamma\to0
 \quad\Longleftrightarrow\quad \lambda-B\to+\infty .
$$
The comparison uses [observable alternative fits](../lean/Penalised/FastLocateMenu.lean)
and a [slowly diverging offset](../lean/Penalised/FastLossProbe.lean).
Qualitative convergence of the long weights suffices. Bounded positive
density makes the short population weights comparable across powers.

[LocateFloor.long_floor and attainment](../lean/Penalised/FastLocateFloor.lean)
give $\liminf H_\gamma\ge T_\gamma/2$. Hence
$\limsup R_\gamma\le T_\gamma/2$ forces $S_\gamma\to0$,
$R_\gamma,H_\gamma\to T_\gamma/2$ and $\lambda-B\to+\infty$.
Applying this implication along a sequence of putative counterexamples
gives the uniform gap above.

The lower bound uses the [profile identity](../lean/Penalised/FastLocateProfile.lean)
and [inverse modulus](../lean/Penalised/FastLocateVariation.lean) derived
from the finite pieces. For fixed $v$ arbitrarily close to one from below,
the [projection tangent](../lean/Penalised/FastLocateTangent.lean) and
[expected count bound](../lean/Penalised/FastLocateExpected.lean) yield
$\tfrac32 v^2 T_\gamma\le H_\gamma+T_\gamma+o(1)$.
No packaged first-order model or rate of convergence for long counts
is assumed here.

### The short-loss threshold

At ratio one, [AttainedShort](../lean/Penalised/FastAttainedShort.lean)
identifies $P=L+(11/3)\log L$ by the size of the short contribution.
For each fixed $t$, $L S_\gamma\to A_\gamma e^{-t/2}$ if and only
if $\lambda-P\to t$. The two endpoint cases also hold in both
directions. $L S_\gamma$ vanishes exactly when $\lambda-P\to+\infty$
and diverges to infinity exactly when $\lambda-P\to-\infty$.

### From short loss to the optimal price

**Lean.** The [global first-order theorem](price-localisation.md#first-order-risk)
proves $H_\gamma\to T_\gamma/2$ at ratio one and excludes every
other limiting price ratio from first-order optimality.
[SlopeSumPriceProfile.responses](../lean/Penalised/FastSlopeSumPriceProfile.lean)
controls the increments of $H_\gamma$ on the finer scale.
[SlopeSumOptimal.sharp](../lean/Penalised/FastSlopeSumOptimal.lean)
gives the [sharp price for total loss](critical-optimum.md).
No human has read these proofs.

### Verification of expected short bin loss

From the repository root run

    lake build Penalised
    lake env lean oracle/lean/PenalisedMarkedAudit.lean
    lake env lean oracle/lean/PenalisedLocateAudit.lean

The audits cover 49 marked-loss results and 69 localisation results.
All 118 reported only propext, Classical.choice and Quot.sound.

## The estimates in Lean

What Lean proves for the empirical fit, from a single bin to the expected counts. The names are in `OracleCount.Penalised.Extreme.Fast`.
Build with `lake build Penalised`. The axiom checks are `Penalised*Audit.lean` in `oracle/lean`, where `*` is `Shape`, `Scan`, `Outer`, `Event`, `Raw` or `Endpoint`.

**Common setting.** $L=2\log(n^{-1/3}/w)\to\infty$, $nw/(\log n)^3\to\infty$, $nh^3=L$, and a fixed fitting power $\alpha\ge0$. The density has
average heights in $[b,U]$, $b>0$. "Every fit" means every one-unit near maximiser at the stated prices, at once. A bin is short if its width is at most
$h/L^6$, and long otherwise. The results hold along subsequences. From the exterior on, $f$ is an $H^1$ density. In the tile inequalities and the counts the fit is assumed observable: whether a bin belongs to it
is jointly measurable in the sample and the two endpoints of the bin ([EventMeas](../lean/Penalised/FastEventMeas.lean)).

### Length, isolation and spacing

* [ShapeIsolate.uniform](../lean/Penalised/FastShapeIsolate.lean). Fix $s>0$. There is $B\ge1$ such that for all $J,R$ there are $\delta,C>0$ with this
  property for large samples. Take a window $[p,q]$ of length at most $Jh$ on which $f$ is $R$-Lipschitz and $|f'|\ge s$. Outside an event of probability at most $C/L^6$,
  for every fit with $0.98L\le\lambda\le2L$, each bin $I$ that meets $[p+32Bh,q-32Bh]$ has $\delta h\le|I|<8Bh$, or it is short, its two neighbours have width at least
  $\delta h$ and lie in the window, and $Z_I^2\ge\lambda-7-(b/2)^{-\alpha}$.
* [ShapeSpacing.uniform](../lean/Penalised/FastShapeSpacing.lean). Let $|\lambda-L|\le|Z_n|$ for a deterministic $Z_n=o(L)$, and let $f'$ also be Hölder continuous. For every
  $\eta>0$ there is a buffer $P$, chosen before $J$, such that on the same event every long bin that meets $[p+Ph,q-Ph]$ has $\bigl||I|/h-(6f(y)/f'(y)^2)^{1/3}\bigr|<\eta$, for every
  point $y$ of the window where this target is below a fixed bound. The proof compares blocks of $m$ long bins with $m-1$, $m$ and $m+1$ equal bins.
* [ShapeSparse.uniform](../lean/Penalised/FastShapeSparse.lean). Take disjoint tiles of length at most $hL^3$, each of them flat, or of length at most $Ah$ with oscillation of $f$ at most $Mh$. For all $k,j$ there are an exception of
  probability at most $C/n^k$ and $R_n\ge0$ with $\mathbb ER_n\le C/(hL^{j+1})$. Off the exception, for every fit and every $m$ of the tiles, the number of bins inside them plus $L^{-1}$ times their squared noise is at most
  $12(4+44M^2A/b)(m+R_n/L)$. The same bound holds for the number of bins that meet the tiles plus $L^{-1}$ times the squared noise of the short ones.
* [ShapeCore](../lean/Penalised/FastShapeCore.lean). A cut is two consecutive long bins $[A,t)$ and $[u,B)$ with at most one short bin between them. Then $|2t-A-B|/h\le K(\log L/L)^{1/4}$ ([ShapeBalance](../lean/Penalised/FastShapeBalance.lean)).
  At most $2/\delta$ cuts of a fit can be improved locally by more than $\delta$ (`count_failures`). A selected short bin forces a hit of the scan at offset $x-\xi$, and a selected empty cut excludes one at $x+\xi$ (`tests`).

### The scan

Let $W$ be a Wiener process. The proofs are in [scan-squares.md](scan-squares.md).

* `wiener_scan` ([FastScanWiener](../lean/Penalised/FastScanWiener.lean)). For $u\ge2$, $H>0$ and $q\ge1$ the probability that some increment of duration at least $q$ in a window of length $H$ exceeds $u$ standard deviations is at most
  $1024e^{32}(H/q)u^3e^{-u^2/2}/\sqrt{2\pi}$.
* `compact_scan` ([FastScanCompact](../lean/Penalised/FastScanCompact.lean)). For starts in $[0,M^2]$ and durations in $[1,M]$, the probability that some squared standardised increment exceeds $v$, divided by $v^{3/2}e^{-v/2}$, tends to $M^2(1-1/M)/(2\sqrt{2\pi})$.
* `ScanCompact.growing_window`. Let $x\to\infty$, $x=o(L)$ and $v=L+\frac53\log L+x+y$. For least duration one and a horizon of $J/L$ in units of $h$, the probability of an exceedance divided by $e^{-x/2}$ tends to $Je^{-y/2}/(2\sqrt{2\pi})$.
* [ScanConditional.conditional](../lean/Penalised/FastScanConditional.lean) is the law of the path given its minimum. [ScanCellLimit.price](../lean/Penalised/FastScanCellLimit.lean) is the chance of a mark in one cell at the proposed price.

### The exterior and the tile inequalities

From here on $\lambda=L+\frac53\log L+x$ with $x=o(L)$, and the tile lies on a slope with a buffer.

* [OuterJoint.uniform](../lean/Penalised/FastOuterJoint.lean), $x\ge0$ eventually. For a tile $[y,y+h\tau]$, outside an event of probability at most $(C+J)/L^6$ and the failure of the coupling, every fit scores within $R_n\le K\log L$ of every competitor, with any exterior, any cut in the closed tile, or none.
  This is (2) of [rare-exterior.md](rare-exterior.md#a-proxy-for-all-exterior-choices).
* [EventTile.uniform](../lean/Penalised/FastEventTile.lean) and [EventSharp.uniform](../lean/Penalised/FastEventSharp.lean), $x\to\infty$. Let $T$ be the open tile and $S\subset T$ the union of the trimmed cells. Let $N(I)$ be the probability of a cut in $I$, $M(I)$ that of a cut with a short bin,
  and $F$ that of a cut in $T$ that can be improved locally by more than $\delta$. With $r=(6f/f'^2)^{1/3}$ and $A_\pm=\frac r{3\sqrt{2\pi}}\pm6c_*\eta$, $c_*=1/(2\sqrt{2\pi})$,
  $$M(S)\le A_+e^{-(x-\gamma)/2}q_L^{-1}\bigl[N(T)+D/L^6\bigr]+F+D/L^6,\qquad M(T)\ge A_-e^{-(x+\gamma)/2}q_L\bigl[N(S)-D/L^6\bigr]-F-D/L^6 .$$
  Here $q_L\to1$, $\gamma>0$ is a tolerance of the scan, and $D$ is chosen before the tile and the fit.
* [EventSum](../lean/Penalised/FastEventSum.lean). Over disjoint tiles the probabilities $F$ add up to at most $2/\delta$.
  [EventPhase](../lean/Penalised/FastEventPhase.lean) averages over translated grids, so that every point is kept with the same probability, which tends to one.

### Expected counts on a slope

Let $J=[p,q]$ be a closed slope on which $f'$ extends to a Hölder continuous function bounded away from zero, and $v\ge0$ continuous on $J$. Put
$$N_n(v)=\sum_{I\text{ long},\ t_I\in J,\ t_I<1}v(t_I),\qquad P_n(v)=\sum_{I\text{ short},\ \ell_I\in J}v(\ell_I),\qquad A_J(v)=\int_J\frac v{3\sqrt{2\pi}},$$
where $\ell_I$ is the left and $t_I$ the right endpoint.

* [EndpointLimit](../lean/Penalised/FastEndpointLimit.lean). If $\lambda/L\to1$, then $\mathbb E\bigl|hN_n(v)-\int_Jv/r\bigr|\to0$.
* [RawLaw.uniform](../lean/Penalised/FastRawLaw.lean). For $x\to\infty$, $x=o(L)$ and all $\varepsilon\in(0,1]$, $\gamma>0$, with $\kappa=r/(3\sqrt{2\pi})$,
  $$e^{-x/2}l_n\,\mathbb EN_n\bigl((v\kappa-\varepsilon)_+\bigr)-E_{1,n}\le\mathbb EP_n(v)\le e^{-x/2}u_n\,\mathbb EN_n(v\kappa+\varepsilon)+E_{2,n},$$
  where $l_n\to e^{-\gamma/2}$, $u_n\to e^{\gamma/2}$, and $hL$ times each error tends to zero.
* [EndpointShort.mean](../lean/Penalised/FastEndpointShort.lean). Hence $h\,\mathbb EP_n(v)=e^{-x/2}A_J(v)+o(e^{-x/2}+1/L)$.
* [EndpointPrice.weighted](../lean/Penalised/FastEndpointPrice.lean), and `EndpointPrice.fixed` for $v=f^\gamma$. At $\lambda=L+\frac{11}3\log L+t$ with $t\to t_0$, $hL\,\mathbb EP_n(v)\to e^{-t_0/2}A_J(v)$.

### The first-order theorems

These are the steps behind [Theorem 2](../entries/width-and-price.md#2-the-jump-at-the-critical-price) and [section 3](../entries/width-and-price.md#3-inside-the-window) of the entry. Write $\Lambda$ for the $L$ above, and $B$ and $N$ for bias and noise. A bound for all bins at once shows that $N$ is at most $\Lambda$ for each
short bin and for each touching pair, up to a small error
([`Dense.uniform_rate`](../lean/Penalised/FastRate.lean), [`simultaneous_noise`](../lean/Penalised/FastGroup.lean)).
A convexity inequality bounds the bias from below by the number of long bins, and a deterministic partition attains it,
with noise bins added next to its cuts when $\lambda<\Lambda$ ([`Model.matching_shorts`](../lean/Penalised/FastMatchingShorts.lean)).
Comparing scores then forces both the bias and the counts to their limits. Above $\Lambda$, a short bin at price $q\Lambda$ loses at least $(q-1)\Lambda$,
so the comparison also bounds the noise. The mean needs a bound for the loss that can be integrated. A fit at a higher price is nearly best
at the price $\Lambda$, up to a multiple of the size of one fixed good partition, so the bound at the price $\Lambda$ is enough.

| Step | Files |
|:--|:--|
| Theorem 2: noise of single bins, touching pairs and all short bins | [FastShort](../lean/Penalised/FastShort.lean), [FastPair](../lean/Penalised/FastPair.lean), [FastRate](../lean/Penalised/FastRate.lean) |
| Theorem 2: long bins, the price term and the expansion of the score | [FastLong](../lean/Penalised/FastLong.lean), [FastPenalty](../lean/Penalised/FastPenalty.lean), [FastExpansion](../lean/Penalised/FastExpansion.lean) |
| Theorem 2: bias from below, and a partition that attains it | [FastProfile](../lean/Penalised/FastProfile.lean), [FastMatch](../lean/Penalised/FastMatch.lean) |
| Theorem 2: stability above $\Lambda$, and prices between $\frac12\Lambda$ and $\Lambda$ | [FastPrice](../lean/Penalised/FastPrice.lean), [FastSubMean](../lean/Penalised/FastSubMean.lean), [FastMoving](../lean/Penalised/FastMoving.lean) |
| Section 3, below the jump | [a short bin is found with probability tending to 1](../lean/PriceSides/BelowScan.lean), [selection](../lean/PriceSides/BelowSelect.lean), [tiles](../lean/PriceSides/BelowTile.lean), [one slope](../lean/PriceSides/BelowLaw.lean), [short bins start at long ones](../lean/PriceSides/BelowOwn.lean), [all pieces](../lean/PriceSides/BelowMass.lean), [theorem](../lean/PriceSides/BelowMain.lean) |
| Section 2, prices $q\Lambda$ with $q>1$ | [limit in probability](../lean/PriceSides/Above.lean), [mean](../lean/PriceSides/AboveMean.lean), [theorem](../lean/PriceSides/AboveMain.lean), [local model](../lean/PriceSides/AboveLocal.lean) |
| Theorem 2: other powers $\gamma$, expectations and mixing | [FastTransfer](../lean/Penalised/FastTransfer.lean), [FastPowerMean](../lean/Penalised/FastPowerMean.lean), [FastSmoothKL](../lean/Penalised/FastSmoothKL.lean) |
| Theorem 2: prices up to $\frac12\Lambda$, and the bound for all prices | [FastEscape](../lean/Penalised/FastEscape.lean), [FastUniversal](../lean/Penalised/FastUniversal.lean), [FastOptimum](../lean/Penalised/FastOptimum.lean) |
| Section 3, sharp price and supporting estimates | [theorem](../lean/Penalised/FastSlopeSumOptimal.lean), [from single bins to expected counts](#the-estimates-in-lean) |

The loss of short bins, on which the best price rests, is [`AttainedShort.profile`](../lean/Penalised/FastAttainedShort.lean). The other estimates are in [response-profile.md](response-profile.md) (counts, spacing and flat pieces),
[rare-exterior.md](rare-exterior.md#tilted-fits-on-an-interior-window) (windows) and [response-tubes.md](response-tubes.md) (Gaussian grids).
