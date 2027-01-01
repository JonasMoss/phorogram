# Can penalised best-fit bins beat 0.82548 on a straight line?

[The global statistical comparison](global-risk.md) combines the focus experiment, seven additional meshes and the elementary exterior bounds.

[The 60-triangle risk test](tessellation.md) addresses the entire low-penalty focus region in one statistical comparison.

See [the two-triangle test](knot-triangle.md) for a simultaneous statistical lower bound in the low-penalty interior.

**Lean**, [`best_attained`](../lean/BestWidth/Attained.lean) and [`hindsight_limit`](../lean/BestWidth/HindsightMain.lean). The [best fixed pair exists](knot-noise.md#hindsight-over-all-widths-and-prices)
and has the same limiting loss as hindsight choice over all widths
and prices in this Brownian experiment. Hence a strict comparison
at each pair suffices.

**Paper.** A [local alternative](knot-noise.md#finite-windows-with-unknown-endpoints)
allows the outer cuts of a short window to be chosen against us.
Its lower bounds converge to the risk, with a
[finite test on compact parameter boxes](knot-noise.md#a-finite-test-with-a-converse).
The test has not been certified above $r_*$ on the remaining region.
This argument awaits independent AI review. No human has read this.

**Computer-assisted.** At all widths and prices the [lower bound
on risk](#a-lower-bound-inside-the-unresolved-region) gives
$K_*>0.58871$. In particular even hindsight tuning costs over $2.47$
times the risk of placing the cuts by true loss.
The [dilation test](#price-and-width-exclusions)
and [jump plateau bound](bin-response.md#8-averaging-on-the-jump-plateaux)
confine any failure of pointwise strictness to
$$
 1.02<\delta<2.537,\qquad 0\le\lambda<1.48 .
$$
The tables in [§7](#7-a-convex-minorant-bound-and-feasible-cuts) and
[§11](#price-and-width-exclusions) cut away more of this rectangle.
At zero price the [isotonic comparison](#isotonic-comparison-at-low-prices)
leaves $1.17<\delta<2.537$ for a pointwise failure. The
[split test](bin-response.md#using-the-score-of-a-split) gives
$R>0.65363$ from $\delta=1.9$ at every price. At that reference width
the scalar test before pairing the halves of a plateau cannot exceed $0.6781$
by changing its filters alone. The [ordered-cut test](#ordered-cuts-and-little-spare-length)
places a further restriction on the bin count throughout the rectangle.
An independent AI agent checked the exterior and interior tests.
No human has read this.

The [independent refit](knot-noise.md#a-uniform-gap-for-independent-refitting)
has a uniform strict gap. This leaves the effect of reusing the data
to fit the heights on the selected bins. The [width variation
bound](#how-unequal-the-widths-must-be) quantifies how much
the noise would have to fall in any counterexample. The
[resampling comparison](#resampling-the-bin-heights-at-an-area-maximiser)
gives a sharp finite-horizon restriction for cuts selected by
the area objective. The correction has strict slack on long
intervals at [positive prices in the remaining region](#a-price-correction-that-survives-long-horizons)
and at [zero price](#strictness-at-zero-price-on-long-horizons).
For the original score, [pooling downward jumps](knot-stein.md#the-cost-of-pooling-downward-jumps)
reduces the noise comparison to the part retained by an increasing
fit, with a sharp lower bound on the cost of the deleted cuts.
For menus of tree prunings,
a [joint bound on width cost and noise](knot-stein.md#how-much-width-cost-must-remain)
is cubic in the width cost for small costs, and this power is sharp.
A [fitting-score bound](knot-stein.md#why-preassigned-trees-miss-the-free-optimum)
explains why an approximation by preassigned trees cannot transfer
this argument directly to free knots.

See [the fractional sweep](gap-sweep.md) for improved exterior bounds, the two-edge correction and holdout results.

See [A shorter secant](fractional-gap.md) for a fractional-tilt refinement,
a paired pilot and a [limit on one-cell linear programs](fractional-gap.md#a-limitation-of-one-cell-linear-programs).

See [Universal heterogeneity](universal-heterogeneity.md) for the exact
reduction, matching logarithmic bounds and improved exterior ranges.

**Status.** Research draft. This gives analytic exclusions and a reduction
to finite-dimensional expectation inequalities. The Monte Carlo estimates
in §6 are not certified integrals. Sections 7–11 use separate deterministic
bounds. The strict comparison for all parameters
remains open unless those inequalities or a substitute are proved.
This argument works directly with finite-horizon optima. It does not
need differentiability of a limiting value.

## The experiment

Imagine zooming in on a short, sloping stretch of a smooth density.
In the local experiment the signal is a straight line and the noise
level stays the same along it. The data on $[0,L]$ are increments of
$$
 Y(x)=x^2/2+W(x),
$$
where $W$ is standard Brownian motion. On $[a,b]$ the estimated height
is $(Y(b)-Y(a))/(b-a)$. Thus the true bin average is the midpoint and
the error in the average has variance $1/(b-a)$ for predetermined cuts.
The line is a local signal, not a probability density on the half line.

A fixed length $l$ costs $l^2/12+1/l$ per unit length in mean integrated
squared error. Differentiating gives
$$
 l_*=6^{1/3},\qquad r_*=3/(2\sqrt[3]6)=0.8254818122\ldots .
$$
We compare this with the partition maximising
$\sum Y(I)^2/|I|-\lambda m$ over all bins of widths at least
$\delta>0$, for nonnegative price $\lambda$ and count $m$.
A separate oracle that sees the true loss while placing the cuts is
outside the comparison. In the [sample problem](regular-comparison.md)
the homogeneous case corresponds to constant $|f'|/\sqrt f$ almost
everywhere and nonzero slope. For instance $f=3(1+x)^2/7$ on $[0,1]$.
A uniform density has zero slope and a different benchmark.

For a trial partition write $B=\sum |I|^3/12$, $N=\sum W(I)^2/|I|$,
$X=\sum\int_I(x-\mathrm{mid}_I)dW$. Its realised loss is $B+N$.
The score up to a common term is $N-B-2X-\lambda m$. All interval
stochastic integrals here can be read by integration by parts.

## Theorem (finite reduction of the homogeneous comparison)

Let $Y(x)=x^2/2+W(x)$ with standard Brownian motion $W$. For each
fixed $\delta>0$, $\lambda\ge0$ and $L\ge\delta$, choose any measurable
maximiser
$$
 \widehat\pi_L\in\arg\max_{\pi:\,\min_{I\in\pi}|I|\ge\delta}
 \left\{\sum_{I\in\pi}\frac{Y(I)^2}{|I|}-\lambda\,\#\pi\right\},
$$
where $\pi$ ranges over interval partitions of $[0,L]$, and
$Y([a,b])=Y(b)-Y(a)$. Put $\widehat g_L(x)=Y(I)/|I|$ on its bins and
$$
 R(\delta,\lambda)=\liminf_{L\to\infty}\frac1L
 E\int_0^L(\widehat g_L(x)-x)^2\,dx .
$$

1. **Analytic bound.** $R(\delta,\lambda)\ge0.83$ if
   $\delta\le10^{-11}$, $\delta\ge3.16$, or $\lambda\ge40$.
2. **Finite reduction.** Let $D_j$ be the minimum of the quadratic
   in (2) on the barycentric simplex of cell $j$ in §4, computed
   using the exact expectations of §§3–4. Write
   $D=\min_{1\le j\le462}D_j$. If $D>0$, then
   $$
   \inf_{\delta>0,\,\lambda\ge0} R(\delta,\lambda)
   \ \ge\ r_*+\min\{0.83-r_*,D\}\ >\ r_*,
   \qquad r_*=\frac{3}{2\sqrt[3]6}.
   $$

*Proof roadmap.* Sections 1 and 5 prove the first assertion. For the
remaining parameters, §2 bounds loss by a difference of optimal scores.
Sections 3 and 4 bound the excess above $r_*$ from below by
$t^{1/3}D_j$ on each cell, with $t\ge1$ throughout the cover.
Taking the smaller of the exterior and interior margins proves the
implication. The finite reduction takes the infimum over fixed
tuning pairs after the long-interval limit inferior. The separate
[hindsight theorem](knot-noise.md#hindsight-over-all-widths-and-prices)
identifies this constant with the limit of the pathwise infimum.

**Conjecture (strict regular-bin advantage).** The strict inequality
$\inf_{\delta>0,\lambda\ge0}R(\delta,\lambda)>r_*$ holds without
any numerical hypothesis. Positivity of $D$ is sufficient and remains
unproved. The estimates in §6 do not replace that hypothesis.

## 1. Two analytic exclusions

The expected loss per length has liminf at least **0.83** whenever
$\delta\ge3.16$ or $\lambda\ge40$. For the first range use
$B/L\ge\delta^2/12$. For the second assume $\delta<3.16$.

For any $s>0$ and any partition, integration by parts gives
$$
 -2X=\sum_{[a,b]}\int_a^b[2W(x)-W(a)-W(b)]dx
 \le s\sum |I|^2+U_s.
$$
Here $U_s$ integrates the sum of the two suprema, to the left and
right of $x$, of $W(x)-W(y)-s|x-y|$. The mean of each supremum is
at most $1/(2s)$ by the Brownian drift hitting formula. Hence
$E U_s\le L/s$. Also $\sum |I|^2/L\le\sqrt{12B/L}$ and
$m/L\ge1/\sqrt{12B/L}$ by Cauchy–Schwarz and Jensen.

Suppose the expected loss per length were at most $0.83+o(1)$ along
a subsequence. With $v=E B/L$, the expected optimal score per length
would be at most
$$
 0.83+1/s+s\sqrt{12v}-2v-\lambda/\sqrt{12v}+o(1).
$$
All uses of Jensen here have the upper-bound direction. Take $s=0.56$.
For $\lambda\ge40$ the expression is increasing up to $v=0.83$
and a neighbourhood thereof. At $v=0.83,\lambda=40$ it is below
$-9.9$. Equal lengths approaching 6 give $-3+(1-\lambda)/6$,
which is $-9.5$ at 40 and decreases more slowly thereafter.
Contradiction. The same reasoning covers $o(L)$ expected fitting gaps.

## 2. Cancel the squared noise

For minimum width one and slope $t>0$, use $Y(x)=tx^2/2+W(x)$.
Divide all scores by $t$ and put $s=\lambda/t$ (unrelated to the
drift in §1). Here $B,X$ retain the unit-slope definitions.
For each partition define
$$
 F=N/t-tB-2X-sm,\qquad G=-2tB-2X-sm .
$$
**For an $F$-maximiser the true loss divided by $t$ is at least
$\max F-\max G$**, since $F-G=N/t+tB$. This pathwise inequality
also holds with the fitting gap subtracted for an approximate maximum.

Brownian scaling from the original slope one sends a floor $\delta$
to one with $t=\delta^{3/2}$. Loss **per length** in original units
is the scaled experiment's loss per length divided by $t^{2/3}$.
Thus it suffices to prove a gap per length above $r_*t^{-1/3}$.
For $1\le\delta\le3.16$ cover $1\le t\le5.65$. For **every**
$0<\delta\le1$ instead keep $t=1$, restrict the $F$ comparator
to lengths at least one, and relax the floor for $G$ entirely. This
last comparison costs some slack but handles arbitrarily fine bins
without a limiting argument in $\delta$.

### Resampling the bin heights at an area maximiser

**Proposition (Paper).** The area comparison can use the same
noise to select cuts and estimate bin heights. For the increasing
fits below, introducing independent noise can only lower the
expected score bound. The sharp noise inequality here allows
negative expected excess even with just two bins.

Return to slope one, using $t$ only to parameterise the area
objective. In the Brownian histogram experiment on
$[0,L]$ with floor $d>0$, price $\lambda\ge0$ and $L\ge d$ write
$q_\pi=P_\pi x$ for the bin midpoints, $P_\pi$ for bin averaging,
and $m_\pi$ for the bin count. Write $W(f)$ for white noise applied
to $f$, so $P_\pi W$ consists of Brownian increments divided by
bin widths. Use
$$
 B_\pi=\|x-q_\pi\|^2,\quad N_\pi=\|P_\pi W\|^2,\quad
 C_\pi=2W(q_\pi-x),\quad
 F_\pi=N_\pi-B_\pi+C_\pi-\lambda m_\pi .
$$
Let $\pi_t$ maximise $G_{t,\pi}=C_\pi-2tB_\pi-\lambda m_\pi$ for
$t>0$. All evaluations at random cuts use a single Brownian path,
with integration by parts for $W(x)$.

At $t=1$ the pathwise comparison in this section has the extra
lower bound
$$
 \max F-\max G_1\ge F_{\pi_1}-G_{1,\pi_1}=N_{\pi_1}+B_{\pi_1}.
$$

For $a\in\mathbb R$ and a second noise $Z$ define
$$
 H_{\pi,a}(Z)=\sup_{g\in\mathcal I_\pi}
   \{2Z(g-a x)-\|g-a q_\pi\|^2\},
$$
where $\mathcal I_\pi$ consists of all nondecreasing step functions
constant on the bins of $\pi$. Set $W_r=rW+\sqrt{1-r^2}\,W'$ for an
independent copy $W'$. The function $r\mapsto E H_{\pi_t,a}(W_r)$ is
nondecreasing on $[-1,1]$. In particular, throughout $0\le r\le1$,
$$
 E\max_\pi F_\pi
 \ge E F_{\pi_t}
 \ge E[(1-a)C_{\pi_t}-B_{\pi_t}-\lambda m_{\pi_t}+H_{\pi_t,a}(W_r)] .
 \tag{RC}
$$
There is equality in the second comparison at $r=1$ if $a\ge t-8\lambda/L^3$.
The rightmost bound includes the comparison with independent noise
and isotonic regression on the selected bins. Thus within this
family refitting on the original path always does at least as well.
There is also a lower bound for the selected noise,
$$
 E N_{\pi_t}\ge E m_{\pi_t}-\tfrac12(t-8\lambda/L^3) E C_{\pi_t}. \tag{RN}
$$
AI agents independently checked the interpolation, price correction
and sharpness arguments. No human has read this.

**Interpolation.**

For any two partitions and $g\in\mathcal I_\pi$, $h\in\mathcal I_\sigma$,
$$
 \langle q_\pi-q_\sigma,g-h\rangle\ge0 .
$$
Indeed $\int_0^y(q_\sigma-x)$ equals $(y-b)(c-y)/2$ on each
$\sigma$-bin $[b,c]$. Integrating by parts against $g$ gives
$\langle x-q_\sigma,g\rangle\ge0$. Use $\langle q_\pi-x,g\rangle=0$
and exchange roles for $h$.

First take a finite menu of partitions. Average $H_{\pi,a}(W_r)$
with weights $p_\pi(W)$ proportional to $\exp(\beta G_{t,\pi})$,
$\beta>0$. Only finitely many Gaussian coordinates enter.
Use orthonormal coordinates spanning the bin spaces and $x$.
For $|r|<1$ the derivative of this expectation equals
$$
 \begin{aligned}
 \sum_\pi E\langle\nabla p_\pi(W),\nabla H_{\pi,a}(W_r)\rangle
 &=2\beta E\sum_{\pi,\sigma}p_\pi p_\sigma
 \langle q_\pi-q_\sigma,g_\pi(W_r)-g_\sigma(W_r)\rangle\ge0 .
 \end{aligned}
$$
Here $g_\pi(Z)$ maximises $H_{\pi,a}(Z)$. The formula
$\nabla H_{\pi,a}(Z)=2(g_\pi(Z)-a x)$ follows from the two
maximising inequalities and continuity of projection on a closed
convex cone. Differentiating the joint Gaussian density in $r$
gives the sum of its mixed coordinate derivatives. Integrate
once in each variable. The weights and their first derivatives
are bounded for fixed $\beta$, and $H$ and its gradient have at
most quadratic growth.

Let $\beta\to\infty$ and then take increasing finite menus with
dense union in the compact union of all feasible cut simplices.
The area maximiser is almost surely unique. Indeed, along any fixed
white-noise coordinate the maximum is a convex Lipschitz function of
that coordinate conditional on all the others. A standard normal
avoids its countably many points of nondifferentiability. Apply this
to a countable orthonormal basis, so all maximisers have the same
coordinates of $q_\pi-x$ and hence the same cuts. To justify the
conditioning with all cuts, subtract the one coordinate times its
deterministic primitive from the Brownian path. The remaining
continuous process is independent of the coordinate.

By continuity of $G$ every sequence of finite maximisers now converges
to $\pi_t$. The function $H$ is continuous in the cuts, since its
optimiser is weighted isotonic regression on the bin means of
$a x+Z$, with all weights at least $d$. In detail, those means vary
continuously and the fitted values lie between their extremes by
clipping, so compactness and uniqueness give continuity. For fixed
$L,d,a$, the Brownian suprema of both paths bound the absolute
values of all the objectives by a common integrable quadratic,
uniformly in $r$. This proves monotonicity including the endpoints.

**The endpoint.**

Put $\pi=\pi_t$. The slopes $tq_\pi+P_\pi W$ are nondecreasing.
Merging two neighbouring bins of lengths $b,c$ and slopes $u,v$
changes $G_t$ by $bc(u-v)+\lambda$, so $u>v$ is impossible.
Completing the square gives
$$
 E H_{\pi,a}(W_r)
 =ra\,E C_\pi+r^2 E N_\pi+(1-r^2)E m_\pi
 -E\operatorname{dist}^2(aq_\pi+P_\pi W_r,\mathcal I_\pi).
$$
Using monotonicity to replace $r$ by one, then dropping
the distance penalty, gives (RC). When $r=1$ the distance
vanishes for $a\ge t-8\lambda/L^3$. Indeed the merge test forces
$v-u\ge\lambda/(bc)$, and the jump in $q_\pi$ is $(b+c)/2$,
with $bc(b+c)\le L^3/4$.

**A stronger price correction.** Write $D_\pi$ for the step
function starting at zero with successive jumps $\lambda/(bc)$
at the cuts between bins of lengths $b,c$. Then
$$
 E N_\pi \ge E m_\pi-\tfrac t2 E C_\pi+E W(D_\pi),
 \qquad
 E W(D_\pi)\ge (4\lambda/L^3)E C_\pi\ge0 .
$$
This implies (RN). The calculation also explains why the sign of
the noise correction cannot just be inferred from the fact that
$G_t$ is affine in the path.

First use finite menus closed under merging adjacent bins.
The event that $\pi$ wins is a polyhedron in the standard Gaussian
coordinates above. On each facet its outward normal is a positive
multiple of $q_\sigma-q_\pi$ for a competitor $\sigma$. For an
affine vector field $h_\pi(W)$ that lies in $\mathcal I_\pi$ on
the winning region, Gaussian integration by parts gives
$$
 E[1_{\{\pi\ {\rm wins}\}}
   (\langle W,h_\pi(W)\rangle-\operatorname{div}h_\pi(W))]\ge0 .
$$
Indeed the boundary flux of the field times the Gaussian density
is nonpositive by the midpoint inequality in the interpolation
proof, with the other step function zero. Truncating to balls
gives vanishing flux at infinity. Regions of Gaussian measure
zero can be ignored.

Use $h_\pi=P_\pi W+tq_\pi-D_\pi$, nondecreasing by the merge
test and with divergence $m_\pi$. Next use the two constant fields
$D_\pi-(8\lambda/L^3)q_\pi$ and $q_\pi$, both nondecreasing.
Sum each inequality over the menu and use $E W(x)=0$. The same
dense-menu limit applies after adding the finitely many coarsenings
at each stage. In particular $D_\pi$ varies continuously at fixed
count and is uniformly bounded for fixed $d,L,\lambda$.

**Sharpness.** Take $L=2d$. A single cut at $d$ competes with no
cut. Write $Z$ for the noise mean on the right minus that on
the left, multiplied by $\sqrt{d/2}$. This is a standard normal,
and the split wins exactly when $Z\ge-c$ up to ties, with
$$
 c=(t-\lambda/d^3)d^{3/2}/\sqrt2 .
$$
On splitting, $N$ increases by $Z^2$ and $C$ by $\sqrt{2d^3}Z$.
Writing $\varphi$ for the standard normal density gives
$$
 E(N_\pi-m_\pi)=-c\varphi(c),\qquad
 E C_\pi=\sqrt{2d^3}\,\varphi(c).
$$
Thus (RN) is exact. At zero price the excess is strictly negative,
also for $L$ slightly above $2d$. Indeed as $L\downarrow2d$ every
permitted split tends to the midpoint, the limiting scores have
no tie almost surely and common Brownian suprema give domination.
This example concerns the area maximiser on a short horizon. The
sign for the [original penalised fit](knot-tilt.md#what-to-measure)
at large horizons is a separate question.

### A price correction that survives long horizons

**Proposition (Paper).** In the notation of (RN), if $t^{2/3}d\le8/3$
and $0<t\lambda\le3/2$, then
$$
 \liminf_{L\to\infty}\frac{E[N_{\pi_t}-m_{\pi_t}+t C_{\pi_t}/2]}{L}
 \ \ge\ \liminf_{L\to\infty}\frac{E W(D_{\pi_t})}{L}
 \ >\ \frac{t^{5/3}\lambda}{2000}.
$$
An independent AI agent checked the argument and constants.
No human has read this.

The first inequality is the finite-horizon price correction above.
For the second, change coordinates to $y=t^{2/3}x$ and Brownian
motion $t^{1/3}W(x)$. This sends $tG_t$ to $G_1$ with price
$t\lambda$ and preserves $W(D_{\pi_t})$ since the jumps of the
new $D$ are $t^{-1/3}$ times the old jumps. It suffices to take $t=1$.

**Localising the correction.** Write $\pi=\pi_1$, $\alpha=\lambda/512$,
and $K_\sigma(x)=(x-a)(b-x)$ on each bin $[a,b]$ of a trial partition
$\sigma$. Write $f_\sigma=1_{\{K_\sigma>16\}}$. Define
$$
 A_\sigma(x)=\tfrac12\int_a^b f_\sigma-\int_a^x f_\sigma,
 \qquad h_\sigma=D_\sigma+3\alpha A_\sigma-\alpha q_\sigma .
$$
The jumps of $h_\sigma$ are nonnegative. Indeed a bin of length $u$
contributes $\sqrt{(u^2-64)_+}\ge(u-8)_+$ to $\int f_\sigma$.
At neighbouring widths $u,v$ set $z=(u+v)/2$. The required bound is
$$
 z-512/(uv)\le z-512/z^2\le3(z-8)_+
 \le\tfrac32[(u-8)_++(v-8)_+] .
$$
The middle inequality follows by concavity and the tangent at $8$.

Inside bins $h_\sigma$ has derivative $-3\alpha f_\sigma$.
For any two partitions $\sigma,\rho$, integrating by parts gives
$$
 2\langle q_\sigma-q_\rho,h_\sigma-h_\rho\rangle
 \ge 3\alpha\int_0^L(K_\sigma-K_\rho)(f_\sigma-f_\rho)\,dx\ge0 .
$$
Indeed $K_\sigma'=2(q_\sigma-x)$ and the omitted terms are the
jumps of each $h$ times the other partition's $K$. As in (RC),
use finite menus and weights $p_\sigma$ proportional to
$\exp(\beta G_{1,\sigma})$. Gaussian integration by parts gives
$$
 E\sum_\sigma p_\sigma W(h_\sigma)
 =\beta E\sum_{\sigma,\rho}p_\sigma p_\rho
   \langle q_\sigma-q_\rho,h_\sigma-h_\rho\rangle\ge0 .
$$
Take $\beta\to\infty$, then the dense-menu limit. All terms are
continuous in the cuts at fixed count and dominated as before.
For $A_\sigma$ this follows also from the next display. Consequently
$$
 E W(D_\pi)\ge\alpha(E C_\pi/2-3 E W(A_\pi)).
$$

**A tail bound for long bins.** On a bin $[a,b]$, write $U(x)$
for $W(x)$ minus its chord from $a$ to $b$. Since the support of
$f_\pi$ in each bin is symmetric, integration by parts gives
$$
 W(A_\pi)=\int_0^L f_\pi(x) U(x)\,dx .
$$
We show $E W(A_\pi)/L<0.0005$. Extend $W$ to a two-sided Brownian
motion. First consider a point $x$ of the support with distances
$u=x-a$, $v=b-x$ both at least $d$. Splitting at $x$ cannot improve
$G_1$, so
$$
 U(x)\ge uv/2-\lambda/(u+v).
$$
For fixed $x$ let $B_-(p)=p[W(x)-W(x-1/p)]$ and
$B_+(q)=q[W(x)-W(x+1/q)]$ for positive arguments. These are
independent Brownian motions by time inversion. Put
$$
 S_x=\sup_{p>0}[B_-(p)-4p]+\sup_{q>0}[B_+(q)-4q].
$$
The two suprema are independent exponentials of rate $8$ by
Brownian hitting probabilities. At $p=1/u,q=1/v$, put $y=p+q$.
Since $pq<1/16$ and $pq\le y^2/4$,
$$
 S_x\ge yU(x)-4y\ge\max(8y,2/y)-0.1-4y\ge1.9 .
$$
For $y\le1/2$ this gives $2/y\le S_x+2.1$, and the latter holds
also for $y\ge1/2$ since $S_x\ge1.9$. Hence on the points in question,
$$
 U(x)\le Q(S_x),\qquad Q(s)=4+s(s+2.1)/2 .
$$

If $u<d$, reflect $x$ to $z=a+2d-u$. The bin length exceeds
$8\ge3d$, so both distances at $z$ are at least $d$ and
$K_\pi(z)\ge K_\pi(x)$. By subtracting the chord from $a$ to $z$,
$$
 U(x)\le \frac{u}{2d-u}U(z)+R_-(z)\le Q(S_z)+R_-(z),
$$
where $R_-(z)$ is the Brownian range on $[z-2d,z]$.
Use $R_+(z)$ on $[z,z+2d]$ at the opposite end. Each reflection
preserves length and is injective on its side, so
$$
 W(A_\pi)\le\int_0^L 1_{\{S_x\ge1.9\}}
        [3Q(S_x)+R_-(x)+R_+(x)]\,dx .
$$
At each fixed $x$ the gamma density $64s e^{-8s}$ gives
$P(S_x\ge1.9)<0.000005$ and
$E[Q(S_x)1_{\{S_x\ge1.9\}}]<0.00005$ by integration by parts.
Reflection and the bound by twice the largest absolute displacement
give $P(R_\pm(x)>r)\le2e^{-r^2/(16d)}$. Truncate at $24$ and integrate
the upper tail. The expected contribution of either range is below
$$
 24(0.000005)+(16d/24)e^{-36/d}<0.00015 .
$$
These numerical bounds use only $d\le8/3$ and, for example, the
degree $40$ lower Taylor sum for the exponential at positive arguments.
This proves the asserted tail estimate.

**A lower bound for the selected linear term.** Set
$b=\max(d,(3\lambda)^{1/3})\le8/3$, $w=1/2$ and $D=b+w$.
Every partition pays at least $b^2/6+\lambda/b$ per unit length
in $2B+\lambda m$, by minimising the cost per length of a single
bin. To compare area scores, put one knot $s_i=iD+\tau_i$ at the
Brownian minimum of each $[iD,iD+w]$, for
$1\le i\le\lfloor L/D\rfloor-1$. Gaps are at least $b$,
including the gaps to the two endpoints. The $\tau_i$ are independent
and identically distributed. Since $E(\tau_{i+1}-\tau_i)^2\le w^2/2$
and odd moments of the difference vanish, the limiting upper cost
of $2B+\lambda m$ per unit length is at most
$D^2/6+w^2/4+\lambda/D$.

By integration by parts an interior knot contributes
$-(s_{i+1}-s_{i-1})W(s_i)$ to $C$, apart from the common integral
of mean zero. Reflection gives $E W(s_i)=-\sqrt{2w/\pi}$.
The covariance of $\tau_{i+1}$ with $W(s_i)$ vanishes and that
of $\tau_{i-1}$ with $W(s_i)$ equals its covariance with the increment
on the preceding search window, at least $-w^{3/2}/2$ by Cauchy.
Boundary contributions are $O(\sqrt L)$ in mean absolute value.
By optimality and the cost lower bound,
$$
 \liminf_{L\to\infty}E C_\pi/L
 \ge 2\sqrt{2w/\pi}-w^{3/2}/(2D)-(D^2-b^2)/6-w^2/4>0.52 .
$$
Here $\pi$ in the square root is the circle constant. For the last
inequality use $2/\sqrt\pi>1.128$, $1/(4\sqrt2)<0.177$ and
concavity of the lower bound in $b$ on $[0,8/3]$. Finally
$(0.26-3(0.0005))/512>1/2000$, as required.

### Strictness at zero price on long horizons

**Proposition (Paper).** At any fixed $d,t>0$ and $\lambda=0$,
$$
 \liminf_{L\to\infty}
 \frac{E[N_{\pi_t}-m_{\pi_t}+tC_{\pi_t}/2]}{L}>0 .
$$
Thus (RN), sharp at $L=2d$, has a strictly positive asymptotic
margin per unit length. The sign of $E(N_{\pi_t}-m_{\pi_t})$ remains
open here. An independent AI agent checked this proof.
No human has read this.

Rescale to floor one by $x=du$ and Brownian motion $W(du)/\sqrt d$.
Then $N,m$ are unchanged, the new slope is $td^{3/2}$, and the
product of the slope and $C$ is preserved. Rename the new slope
$t$. Write $Y(x)=tx^2/2+W(x)$ and $g_\pi=tq_\pi+P_\pi W$ for its
bin slopes. By the merge test these are nondecreasing at every
area maximiser.

**The variance from moving a cut.** Start with a finite set of
permitted cut positions, using all feasible partitions with these
cuts. In Gaussian coordinates spanning the bin spaces, two winning
regions separated by a facet carry partitions $\pi,\sigma$.
Write $n=q_\pi-q_\sigma$ and $d\gamma$ for the standard Gaussian
density times surface measure there. As in (RN), integration by
parts gives
$$
 E[N_{\pi_t}-m_{\pi_t}+tC_{\pi_t}/2]
 =\sum_{\rm facets}\int
 \frac{\langle n,g_\pi-g_\sigma\rangle}{\|n\|}\,d\gamma .
$$
On the left $\pi_t$ temporarily denotes the finite-menu winner.
Each integrand is nonnegative, since
$$
 2\langle n,g_\pi-g_\sigma\rangle
 =\sum_{s\in\pi}\Delta g_\pi(s) K_\sigma(s)
  +\sum_{s\in\sigma}\Delta g_\sigma(s) K_\pi(s),
$$
where the sums are over interior cuts, and
$K_\sigma(x)=(x-a)(b-x)$ on each $\sigma$-bin $[a,b]$.

We exhibit a local event on which three cuts of *every* maximiser
are pinned to short intervals, their slope jumps are large and
varying one normal coordinate moves the middle cut. We use disjoint
blocks of length $16$, writing $x$ relative to the centre of each
block. For the next construction subtract the value of $Y$ and
the deterministic linear term at the centre. The resulting process
is $tx^2/2$ plus Brownian increments from that centre. Extend the
Brownian path to the whole line.

**A positive-probability event.** Fix $a=0.01$, $\epsilon=10^{-5}$,
$\eta=10^{-4}$. Define $P$ as the even convex polygonal function
with $P(0)=0$, flat on $[-a,a]$, whose slope jumps by $1/2$ at
$\pm a$, by one at $\pm1.5,\pm3,\pm4.5$, and by $\eta$ at
$\pm7$. It is affine beyond these kinks. Take the normal coordinate
$Z=W(v)$ with $v=1_{[-a,a]}/\sqrt{2a}$ and write
$V(x)=\int_0^x v(s)\,ds$. The event
$$
 \mathcal E=\{Y-ZV\ge P-\epsilon\text{ everywhere},
 \quad |Y-ZV-P|\le\epsilon\text{ on }[-8,8]\}
$$
is independent of $Z$ and has a probability $p_t>0$ independent of
the block location. Indeed the target $P-tx^2/2$ on any compact
interval is continuous, vanishes at zero and has zero increment
on $[-a,a]$. The Brownian uniform support property, followed by
subtracting the coordinate times $V$, gives positive probability
of approximation within $\epsilon/2$ on that interval. Take the
interval large enough that $P-tx^2/2$ decreases outwards at slope
at least one beyond both ends. Conditional on the compact interval,
independent exterior increments stay above a line of slope minus
one starting $\epsilon/2$ below their starting value with strictly
positive probability, by Brownian hitting probabilities.

For $|Z|\le z_0=\sqrt{2a}/2$, the function $P_Z=P+ZV$ is convex.
Its jumps at $-a,a$ are nonnegative and sum to one, and at the two
extremes of $Z$ only one such jump is present. Include all the
displayed kink positions and zero among the permitted cuts in
each block. Assume $\mathcal E$ and $|Z|\le z_0$ below.

**Pinning the cuts.** There is a cut within distance one of each
of $\pm7$. Otherwise at that kink the spanning bin could be split.
Its chord exceeds $Y$ there by at least $\eta/2-2\epsilon>0$,
since both distances to the ends are at least one and the convex
polygon's slope jump contributes at least $\eta/2$. Call the two
cuts $u\in[-8,-6]$ and $w\in[6,8]$. Keep them fixed and replace
all intervening cuts by $\pm1.5,\pm3,\pm4.5$ and zero. At
$Z=\pm z_0$ use the sole central kink instead of zero. These
replacements, denoted by $\rho$, are feasible.

Area maximisation minimises the integral of the chord interpolant
of $Y$. On $[u,w]$ replacing $Y$ by $P_Z$ changes each such integral
by at most $(w-u)\epsilon$. Twice the polygonal interpolation
error is the sum of each slope jump times $K$ there, by integrating
a single kink. Consequently for any winner $\pi$,
$$
 \sum_{u<s<w}\Delta P_Z'(s)K_\pi(s)
 \le\sum_{u<s<w}\Delta P_Z'(s)K_\rho(s)+64\epsilon
 \le 5\eta+1.5a+64\epsilon .
$$
The two outer kinks, when present, each have one distance at most
one and the other $2.5$. At $Z=\pm z_0$ omit the $1.5a$ term.
If a point has no cut within distance $r\le1/2$ then its $K$
is at least $r(1-r)$ by the floor. Thus each kink of unit mass and
one central kink of mass at least $1/2$ has a cut within $0.04$,
since twice the bound is below $0.04(1-0.04)$. At $Z=\pm z_0$,
all these cuts are within $0.0025$ of their kinks. These seven
cuts are consecutive by the floor.

In particular the three cuts $s_{-1},s_0,s_1$ near $-1.5,0,1.5$
have slope jumps at least $0.75$. Indeed each intervening bin
between the seven cuts has length at least $1.4$. Its slope differs
from the corresponding constant slope of $P_Z$ between the kink
regions by at most $(0.04+0.06+2\epsilon)/1.4$. The possible
overruns past an ordinary kink have length $0.04$, and that across
the central region has length at most $0.06$, with a total slope
change there of one.

**Integrating the motion.** For two winners write $r_i$ for the
displacement between their matched cuts with indices $i=-1,0,1$.
Each $r_i\le0.1$ and $K_\sigma(s_i)\ge0.9 r_i$ at the corresponding
$\pi$-cut. Also
$$
 \langle n,v\rangle^2\le\int_{-a}^a n^2\le 5\sum_{i=-1}^1 r_i .
$$
Indeed between the two middle cuts the midpoint difference is
below two in absolute value. Elsewhere in $[-a,a]$ it is at most
the average of two matched displacements. Thus the three terms
at the $\pi$-cuts contribute at least
$\langle n,v\rangle^2/20$ to $\langle n,g_\pi-g_\sigma\rangle$.
These contributions add over disjoint blocks.

For each block, integrate the resulting lower bound on its event
$\mathcal E$ and $|Z|\le z_0$. Conditional on all coordinates
orthogonal to $v$, the map $z\mapsto\langle q_{\pi_t(z)},v\rangle$
is a nondecreasing step function, by maximising affine functions
of $z$. The facet integral of
$\langle n,v\rangle^2/\|n\|$ over this event is exactly the
expectation over the orthogonal coordinates on $\mathcal E$ of
the sum of its jumps in $[-z_0,z_0]$, each times the standard
normal density there. To see this, project the facet along $v$.
The surface Jacobian is $|\langle n,v\rangle|/\|n\|$, leaving the
jump magnitude $|\langle n,v\rangle|$. Facets parallel to $v$
contribute zero. Unused Brownian coordinates may be integrated
independently, and intersections of facets project to null sets.

At $z_0$ the middle cut is within $0.0025$ of $-a$ and at $-z_0$
within $0.0025$ of $a$. At the former endpoint the midpoint is
at least $0.7425$ on $[-a+0.0025,a]$ and at least $-0.7575$
on the remaining interval of length $0.0025$. Use reflected bounds
at the latter endpoint. Hence the total increase is at least
$2(0.0175\cdot0.7425-0.0025\cdot0.7575)/\sqrt{0.02}>0.15$.
The comparison holds for any ties at either endpoint and is
unaffected by the block centre added back to the midpoints.

The expected lower bound is therefore at least
$\lfloor L/16\rfloor p_t\,0.15\varphi(z_0)/20$, with $\varphi$
the standard normal density. Let the finite menus increase to a
dense union as in (RC), retaining the specified cut positions.
The left side converges by the same uniqueness and domination
argument. Divide by $L$ and let $L$ tend to infinity.

## 3. A finite Brownian integral sufficient for a lower bound

Take $h=1/64$, $T=128$, $K=14$, $n=T/h$. In a block sample Brownian
values $w_i$ at $ih$ and cell minima $v_i$ in $[ih,(i+1)h]$ with
their actual locations $x_i$, for $0\le i\le n$. Use one extra cell
at the right. The code uses the Brownian minimum decomposition:
independently in each cell, its relative minimum time $U$ is
arcsine, and conditionally the drop and rise are independent
Rayleigh variables with scales $\sqrt{hU}$ and $\sqrt{h(1-U)}$.
This follows from the two Brownian meanders about the minimum.

**Lower comparison.** Let $A$ be the maximum of $F/T$ on the block
using the true end points and candidate nodes $(x_i,v_i)$ inside
it, with lengths in $[1,10]$. In the common term $2\int W$ of
$-2X$ substitute twice the trapezoid area on the regular mesh.
This changes the expectation by zero. Concatenating blocks proves
that $E A$ is a lower bound for the asymptotic expected optimal
$F$ per length. A terminal remainder of length in $[1,T+1]$ costs
$O(1)$ in expectation.

**Upper comparison.** On the lattice define
$$
 e_{ij}=h\sum_{k=i}^{j-1}(w_k+w_{k+1})-l(v_i+v_j)-t l^3/6-s,
 \qquad l=(j-i)h .
$$
Then the upper bound on the limiting expected maximum of $G$ per
length is the expected optimal lattice score per length plus
$t h^2/6$. The regular case uses lattice lengths at least 1. The
relaxed case allows all positive lattice lengths.

To see this, shift the mesh by a uniform phase independent of the
path and round each cut to its cell's left endpoint. Each new length
$l'$ is unbiased over the phase and takes the neighbouring multiples
of $h$. A floor of 1 is preserved exactly. Zero edges in the relaxed
case can be deleted at no cost since $s\ge0$. Replace endpoint values
by cell minima: their coefficients are negative. Averaging over the
phase therefore bounds the original endpoint contribution from above,
even for data-selected cuts. Also $E_{\rm phase}(l')^3-l^3\le lh^2$:
for $l<h$ this is immediate, otherwise use variance at most $h^2/4$
and absolute deviation at most $h$. Sum over bins. The common integral
and the common trapezoid have expectation zero. For horizons an integer
multiple of $h$ the first and last rounded indices have deterministic
separation. Extend Brownian motion on either side when needed and
recenter at the first grid point. This gives exactly the stationary
lattice comparison. For other horizons the rounded length differs
by at most $h$ and the same expectation bounds apply conditional on
the phase. In the relaxed case apply the argument to any fixed
positive original floor, then take the same bound for all floors.

**Truncating long lattice edges.** Recursively split any length $l>K$
at its nearest lattice midpoint into lengths $a,b$. The old score
minus the two new ones is bounded by
$$
 Z+bD_i+aD_j-t abl/2+s,\qquad
 Z=b(w_{\rm mid}-w_i)-a(w_j-w_{\rm mid}),\quad D_i=w_i-v_i.
$$
Here $V=\operatorname{Var}(Z)=abl$, and each $D$ is half-normal
with variance parameter $h$. Discard the negative middle-minimum
correction. The two endpoint drops are independent of each other,
though independence from $Z$ is not needed. For the positive part
use $x_+\le4e^{x/4}$, Cauchy–Schwarz and Gaussian moments to get
$$
 8\exp\{s/4-tV/8+V/16+h(a^2+b^2)/16\}
 \le 8\exp\{10-l^3/70\}.
$$
The last inequality uses $s\le40,t\ge1$, $ab\ge(l^2-h^2)/4$.
Each original or descendant edge is used at most once, so sum over
all possible lattice starts and lengths. The cost per length is at most
$$
 \epsilon_K=\frac{8}{h}\frac{\exp(10-K^3/70)}
 {1-\exp(-3K^2h/70)}<10^{-7}.
$$

**A sliding block upper bound.** For any scalar $z$ add $zl$ to each
edge score. In a block of length $T$, let $U$ be the maximum, divided
by $T$, of the sum of
$$
 \frac{T}{T-l+h}(e_{ij}+zl)
$$
over connected paths starting in the first $K$ units and ending in the
last $K$, with lengths at most $K$ and minimum as above. For a long
lattice partition after splitting, each mesh window of length $T$
contains just such a path of complete edges. An interior edge belongs
to exactly $(T-l+h)/h$ windows. Summing the inequalities and dividing
by the number of mesh starts per unit length therefore gives the upper
bound $E U-z$ on the truncated score per length. The end strips of
length $T+K$ contribute $o(1)$ after normalisation: for fixed $T,h$
their total absolute edge weights are dominated by an integrable
finite sum over all local edges. Stationarity of the edge scores follows
by cancellation of the Brownian level. The shift improves the estimate
when leaving end gaps would otherwise avoid substantial price costs.
We use $z=(\lambda t)^{2/3}/t$.

Combining all steps, a sufficient inequality at a point is
$$
 E[A+z-U]-t h^2/6-10^{-7}> r_* t^{-1/3}.
 \tag{1}
$$
The normalisation in (1) is score per length divided by $t$ in
the unit-floor coordinates. Multiply a positive margin by $t^{1/3}$
to express it on the original loss scale.

## 4. Covering the parameters between nodes

Let $x=(t,s)$ with $s=\lambda/t$. The unrestricted optimal tilted
score per length is convex in $x$ because each competitor is affine.
In the relaxed case use the same fact for **each original floor**
and the common upper estimates at $t=1$. The target $r_*t^{-1/3}$
is also convex. The bounded-block lower comparator $A$ is convex:
each path has a nonnegative coefficient of $1/t$. Take a subgradient
$g_i$ at vertex $x_i$ from any active lower path:
$$
 g_i=T^{-1}(-N/t_i^2-B,-m).
$$
The substituted area term is independent of $x$. Write $d_i$ for the
left minus the right side of (1), $G_i=E g_i$. For any convex weights
$w_i$ on a triangle (or an interval for the relaxed case), the margin
at $x=\sum w_i x_i$ is bounded below by
$$
 \sum_i w_i d_i -
 \sum_{i<j}w_i w_j (G_i-G_j)\cdot(x_i-x_j).
 \tag{2}
$$
Indeed average the tangent lower bounds for $A$ with weights $w_i$,
and apply the chord upper bound to the true optimum of $G$ and
the target. The shift and all discretisation corrections need only
be valid at the vertices. The minimum of (2) is a finite quadratic
calculation on the simplex, including all its faces.

Use the slope and price lists in [cover.cpp](../sim/homogeneous/cover.cpp).
The rectangles drawn in $(t,\lambda)$ correspond to trapezoids with
straight sides between the mapped vertices in $(t,s)$. Together the
trapezoids cover $1\le t\le5.65$, $0\le s\le40/t$ since $40/t$ is
convex. Divide each along a diagonal. This gives 448 triangles and
14 relaxed intervals. Positivity in all 462 tests **with exact means**
would give a uniform strict gap, since there are finitely many tests
and the exterior exclusions have slack. This numerical integration
problem is the remaining proof obligation. No simulation of an
infinite path or arbitrarily fine mesh is needed in the reduction.

## 5. Additional analytic exclusions for narrow floors

In §1 take $s=0.7$. Maximising $-2v+0.7\sqrt{12v}$ and bounding
the price term separately shows that a candidate with expected loss
per length at most $0.83+o(1)$ must have expected optimal score per
length at most
$$
 2.994-\lambda/3.16+o(1).
$$
Consequently the same loss is impossible whenever
$(1-\lambda)/\delta-\delta^2/12>2.994-\lambda/3.16$, by the
deterministic equal-length comparator at width approaching $\delta$.
For example at zero price this excludes $\delta\le0.33$.

There is also an explicit, very conservative exclusion for **all**
prices when $\delta\le10^{-11}$. It suffices to consider prices up
to 40. At sites six units apart place a window of length one. In each
window choose the largest absolute Brownian increment among $10^{11}$
disjoint intervals of length $10^{-11}$. Use these chosen intervals
and the gaps between them as bins. Boundary repairs affect $O(1)$
expected score. The expected cross term is zero by sign symmetry.
The expected squared standardised increment of each chosen bin exceeds
42: for threshold $\sqrt{44}$ the two-sided normal tail exceeds
$3.28\cdot10^{-11}$ by the lower Mills bound, and
$44(1-e^{-3.28})>42$. The gap lengths are six minus the tiny width
plus a symmetric difference of two independent uniform grid positions
with variance at most $1/6$ for the difference. Hence expected total
bias per length is below $3.05$ by expanding the cube. The achieved
score per length exceeds $7-3.05-\lambda/3$, larger than the required
upper bound for $0\le\lambda\le40$.

## 6. Reproduction and limitations

In [the simulation directory](../sim/homogeneous/) run

```sh
g++ -O3 -march=native -fopenmp -std=c++17 -DREPS=80 cover.cpp -o /tmp/cover
OMP_NUM_THREADS=4 /tmp/cover > /tmp/cover.csv
python3 chord.py < /tmp/cover.csv > cells.csv
g++ -O3 -march=native -fopenmp -std=c++17 -DFOCUS -DSEED=218171 -DREPS=512 cover.cpp -o /tmp/focus
OMP_NUM_THREADS=4 /tmp/focus > /tmp/focus.csv
python3 chord.py < /tmp/focus.csv > focus.csv
```

[The script](../sim/homogeneous/chord.py) uses NumPy. The two runs share
paths across settings within a run and use separate seeds across runs.
The focused run tests a smaller region rather than replacing the full
cover. The file columns report the estimated minimum of (2) and the
pointwise Monte Carlo standard error at the selected location. These
errors do not adjust for minimisation, multiple testing, pseudo-random
generation or floating-point error. Even if every estimate is positive,
this does not prove that the exact expectations pass the tests.

### Results

| Region | Paths | Tests | Smallest estimated margin in (2) | Pointwise SE there |
|---|---:|---:|---:|---:|
| All floors up to 1, relaxed comparison | 80 | 14 | 0.15129 | 0.00929 |
| Remaining trapezoids | 80 | 448 | 0.01015 | 0.00576 |
| Fresh run, $1.6\le t\le2.5$, $0\le\lambda\le1$ | 512 | 60 | 0.01738 | 0.00246 |

The smallest margin in the [focused run](../sim/homogeneous/focus.csv)
occurs near $t=1.990$, hence $\delta=1.582$, and $\lambda=0.240$.
This is where the **comparison bound** came closest to failing on
that run. It does not locate the optimal estimator. The corresponding
estimated lower bound on the loss at that point is about
$0.82548+1.990^{1/3}(0.01738)=0.8473$. The [full run](../sim/homogeneous/cells.csv)
uses an independent seed and a different price mesh. The exact
inequalities still need verification over the full cover, including
the regions outside the focused run.

Run `python3 verify.py` after the commands above to check the analytic
constants, re-evaluate the reported minima directly from the vertex
samples and cross-check them against a barycentric lattice. The pilot
`envelope.cpp` and `bounds16.csv`, `bounds64.csv` use a different
truncation and omit the chord calculation. They are not inputs to
the reported results.

## 7. A convex minorant bound and feasible cuts

For the strict comparison with $r_*$, combine this section with the
[price and width exclusions](#price-and-width-exclusions) in §11.

**Theorem (computer-assisted).** In the experiment above, $R\ge0.83$ in
each of the following regions, allowing an expected score deficit $o(L)$
at each fixed tuning.

* $\delta\le0.00174$ or $\delta\ge2.56$, at every price.
* $\lambda\ge8.35$ at every floor. The [price table](#large-prices-from-the-same-windows)
  gives the lower cutoffs for larger floors, down to $7.78$ at $\delta\ge2.55$.
* In each column of the next three tables the parameters may be
  anywhere from their lower limits ($\delta>0$, $\lambda\ge0$)
  up to the listed bounds.

| Largest floor | 1.16 | 1.14 | 1.12 | 1.09 | 1.05 | 1.02 | 0.95 | 0.90 | 0.85 | 0.80 | 0.75 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Largest price | 0.01 | 0.025 | 0.065 | 0.095 | 0.14 | 0.30 | 0.32 | 0.58 | 0.79 | 0.96 | 1.12 |

| Largest floor | 0.70 | 0.60 | 0.50 | 0.40 | 0.30 | 0.20 | 0.10 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| Largest price | 1.27 | 1.54 | 1.78 | 1.97 | 2.16 | 2.32 | 2.45 |

| Largest floor | 0.039 | 0.036 | 0.031 | 0.024 | 0.018 | 0.0139 | 0.0105 | 0.0061 | 0.0035 | 0.00209 | 0.00174 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Largest price | 2.6 | 2.75 | 3 | 3.5 | 4 | 4.5 | 5 | 6 | 7 | 8 | 8.35 |

The [bridge comparison in §10](#10-choosing-the-tilt-after-seeing-the-window-increment)
and [choice of sign on the bridge](#choosing-the-sign-after-observing-the-bridge)
give the first two tables through floor $1.05$. The first four
columns use the [isotonic comparison](#isotonic-comparison-at-low-prices).
The [window scan](#narrow-floors-at-every-price)
gives the third. The bridge also gives [positive excess noise at the selected
count](knot-tilt.md#positive-excess-at-the-penalised-count) on a separate
set of parameters.

For the strict comparison with $r_*$, the [wide-bin bound](bin-response.md#8-averaging-on-the-jump-plateaux)
gives $R>0.8256$ from $\delta=2.537$ at every price. At price zero the
[isotonic comparison and score derivative](#isotonic-comparison-at-low-prices)
give $R>0.828$ through $\delta=1.17$.
The argument bounds the loss directly. A separate
[noise comparison](knot-tilt.md#many-movable-knots-near-the-largest-count)
handles counts near the largest feasible one, leaving the sign of
$E(N-m)$ open for a general penalised count.
An independent AI agent refereed the
area and cut calculations. No human has read this. The bounds use
[rational arithmetic](../sim/homogeneous/check-bin-response.py) and the
[earlier response check](../sim/homogeneous/check-response.py).

### The area left after cancelling the noise

Work in the original units. The centred fitting score is
$F=N-B-2X-\lambda m$. Subtracting the realised loss $B+N$ leaves
$-2X-2B-\lambda m$. Without the price this is twice the signed area
obtained by integrating $Y$ minus its piecewise linear interpolant.
Indeed the Brownian term follows by integration by parts and the area
of the chord above $x^2/2$ is $l^3/12$ on an interval of length $l$.
Every chord lies above the greatest convex minorant. This gives a bound
even for cuts chosen after seeing the entire path.

Specifically, for **any** random partition with the given floor and $u>0$,
$$
 L^{-1} E[-2X-(2/u^3)B]\ \le\ \tfrac43 u\,E M_{1/2}<1.329u,
 \qquad M_c=\sup_{x\in\mathbb R}(-W(x)-cx^2).
 \tag{3}
$$
Extend $W$ to a two-sided Brownian motion. Write $H(x)=W(x)+cx^2$
and let $S$ be its greatest convex minorant on the whole line.
Subtracting the level and tangent of the deterministic parabola after
translating, and recentering the noise, shows that $H-S$ is stationary.
For $c=1/(2u^3)$ twice the signed area is the expression inside the
expectation on the left of (3), and $M_c$ has the law of $u M_{1/2}$.
It remains to show that $E[H(0)-S(0)]=\tfrac23 E M_c$.

Put $D(y)=\sup_x\{2cyx-H(x)\}$ and let $Z_y$ be the rightmost maximiser.
Brownian motion is subquadratic at infinity almost surely, so $D$ is
finite, convex and coercive, with maximisers locally bounded in $y$.
Taking right differences gives $D'_+(y)=2cZ_y$. Also $Z_y-y$ has
the law of $Z_0$ by stationary increments. The highest affine minorant
of slope $2cy$ has intercept $-D(y)$, giving $H(0)-S(0)=\min D$.
Integrate the negative part of the derivative on the right of zero
and the positive part on the left. By Tonelli,
$$
 E[M_c-\min D]
 =2c E\left[\int_0^\infty(-y-Z_0)_+\,dy+
             \int_{-\infty}^0(y+Z_0)_+\,dy\right]=c E Z_0^2.
$$
Finally $E M_c$ is finite and proportional to $c^{-1/3}$ by scaling
(finiteness also follows by bounding the parabola below by a multiple
of $|x|$ minus a constant). Testing $Z_0$ in $M_{c+h}$ gives
$M_{c+h}\ge M_c-hZ_0^2$. First take $-c<h<0$ for integrability.
Then both signs and differentiation of the mean give
$c E Z_0^2=E M_c/3$, proving the identity.

**Sharpness without a fixed floor (Paper).** For each $u$ the first
bound in (3) is sharp if we maximise the expression on its left and
let the floor tend to zero *after* the long-horizon liminf. To see
this, fix a block length $T$. On a dyadic grid of that block take
the chords of the lower convex hull of the sampled values of $H$.
They form a feasible partition for every floor at most the mesh.
As the grid is refined the interpolated path converges uniformly to
$H$, so its convex minorant converges uniformly to the block minorant
(the operation is a contraction in the uniform norm). The areas
converge in mean by domination by $2T\sup_{[0,T]}|H|$. Concatenate
such blocks, keeping a terminal piece of length between $T$ and $2T$.
The expected areas add by stationary increments and affine invariance.

Finally the expected area per length on a block tends to the
whole-line mean gap as $T$ grows. At points at least $A$ from the
ends the mean gap is bounded below by the mean gap at zero for
$[-A,A]$, and above by its whole-line counterpart. The lower bound
increases to the upper one as $A$ grows. Indeed the minorants on
expanding intervals decrease on every common subinterval and their
limit is a convex minorant on the line. Apply monotone convergence,
first letting $T$ grow for fixed $A$. Thus no coefficient smaller than
$\tfrac43 E M_{1/2}$ works in (3) uniformly over all positive floors.

### Checking the Brownian constant

By [Janson, Louchard and Martin-Löf, (1.7) and Theorem 2.1](https://www2.math.uu.se/~svantejs/papers/sj243.pdf),
with $A=\operatorname{Ai}(x)$ and $C=\operatorname{Bi}(x)$,
$$
 E M_{1/2}=2^{2/3}\int_0^\infty\frac{A^2+\sqrt3 AC}{A^2+C^2}\,dx
 =2^{-1/3}\int_0^\infty f(a(x))\,dx,\qquad f(v)=\frac3{1+v+v^2}-1 .
$$
Indeed, take the solutions $P,Q$ of $y''=xy$ with initial data
$(1,0),(0,1)$ respectively. With $k=-A'(0)/A(0)$ the Airy initial
values give $A=A(0)(P-kQ)$ and $C=\sqrt3 A(0)(P+kQ)$. Set $a=kQ/P$.
Then $0\le a<1$ on the positive half-line and $a'=k/P^2$ by the
Wronskian. Hence $a$ is concave and increasing, so $f(a)$ is convex
since $f$ is decreasing and convex there.

For reproducibility, $A$ is positive and decreasing, so
$k>P'(5)/Q'(5)>0.72901$. For $P,Q$ start with $1,x$ respectively.
To get the term of degree $n$ multiply the preceding term by
$x^3/[n(n-1)]$. Through degree $42$ for $P$ and $43$ for $Q$, an
extra copy of the last term bounds the whole tail on $[0,5]$, also
for the differentiated series, by the geometric ratio bound $1/2$.
These rational bounds give the displayed estimate for $k$ and lower
bounds for $a$ at multiples of $1/32$ through $4$. Upper trapezoids
suffice there. For $v\ge0$,
$$
 f(a(4+v))\le 2(1-a(4+v))\le\frac{2(1-a(4))}{1+2v^2}
$$
by monotonicity of $A$ and $P''(4+v)\ge4P(4)$. Splitting at $v=1$
bounds the integral of this tail by $3(1-a(4))$. With
$2^{-1/3}<0.793701$ the checker gives (3).

### What a low loss would force

Suppose along a subsequence $E(B+N)/L\le0.83+o(1)$.
Pass to a further subsequence with $Em/L\to\mu$ and $EB/L\to v$.
By [the bin count bound](bin-response.md#5-a-bound-on-the-number-of-bins),
$\mu\ge\mu_0=0.352$,
and Jensen gives $v\ge1/(12\mu^2)$. From (3), for $u\ge1$,
$$
 \limsup EF/L\le 0.83+1.329u-(2-2/u^3)/(12\mu^2)-\lambda\mu.
$$
This also bounds the expected optimum per length since the mean
fitting gap is $o(L)$. With $u=1$ the upper bound is
$2.159-\mu_0\lambda$. For $\lambda\ge5$ use $u=1.32$ instead.
The right side decreases for $\mu\ge\mu_0$ since
$(2-2/u^3)/(6\mu_0^3)<5$. It is then at most $1.824-\mu_0\lambda$.

### A moving window for high prices

Take $d\ge\delta$. After each cut skip distance $d$, then cut at the
minimum of $W$ over the next $d$ units. In this construction
the limiting expected centred score per length is
$$
 \frac{n+\tfrac52 d\sqrt{2d/\pi}-\lambda}{3d/2}
 -\frac{7d^2}{32},\qquad
 n=2-\frac1{2\sqrt2}-\frac{2\sqrt2}{\pi}
                       \operatorname{arctanh}(1/\sqrt2).
 \tag{4}
$$

To see this, use the construction and end convention of §9 with
$b=d$, no core, and $s_i=1$. The next window starts after the
current one ends, so the same stopping-time proof applies. Write
$U$ for the time of the minimum from the window start. The mean
bin length is $3d/2$, with variance $d^2/8$ and symmetric fluctuations.
This gives the bias in (4). The calculation of the cross term in §9
uses only the arcsine moments and gives $(2d+b/2)\sqrt{2b/\pi}$ per
step, here with $b=d$.

In units of $\sqrt d$, the increment $Y_i$ from the previous cut to
the start of the window is the preceding rise plus fresh noise on
the padding. It has the law of $R\cos\theta+G\sin\theta$ in §9 after
the first step, with mean $\sqrt{2/\pi}$ and second moment $3/2$.
More precisely these are the conditional moments of $Y_{i+1}$ given
the past at the start of step $i$. In a stopped sum use these moments
by shifting one index, at bounded expected cost. For $u=U/d$,
averaging the squared bin increment divided by length at state $Y_i$
gives
$$
 \frac{Y_i^2}{\sqrt2}+2(1-1/\sqrt2)
 -2\sqrt{\pi/2}\,Y_i E\left[\frac{\sqrt u}{1+u}\right].
$$
In particular the preceding rise partly cancels the drop to the
next minimum. Substituting $u=\sin^2\theta$ gives the expectation
$\sqrt2\,\operatorname{arctanh}(1/\sqrt2)/\pi$, hence the value $n$.

Use $d=2.73$. The checker obtains $n>0.8529$ by summing
$\sqrt2\,\operatorname{arctanh}(1/\sqrt2)=\sum_{j\ge0}2^{-j}/(2j+1)$
through $j=17$ with a geometric upper tail. At $\lambda=9.75$ the
score in (4) exceeds $1.824-\mu_0\lambda$, and $2/(3d)<\mu_0$, so
the contradiction persists for all higher prices. The
[within-bin bound](bin-response.md#6-inverting-the-unit-average)
already covers $\delta\ge2.57$. Section 8 lowers the price threshold
further for some floors.

### Narrow floors at every price

**Computer-assisted.** The [narrow-floor checker](../sim/homogeneous/check-narrow-scan.py)
proves the additional rectangles in §7. An independent AI agent checked
the proof and reproduced the bounds. No human has read this.

Use the [window scan and gap argument](bin-response.md#3-small-floors-via-a-scan-at-two-lengths)
with $M+1$ blocks per window of length $D$. In each of the first
$M$ blocks use all starts of a $k$-cell interval within $b$ cells.
Keep the interval of largest absolute standardised increment and fill
the gaps with single bins. The last block gives clearance, so the
construction works for $\delta\le kD/[b(M+1)]$. Write $H$ for the
mean square of the winning standardised increment.

**A sharper joint tail.** For correlation $r$ between two standard
normals $X,Y$ put
$$
 c=\sqrt{2z/(1+r)},\quad h=\sqrt{(1-r)/(1+r)},\quad
 a=ch/\sqrt{1+h^2},\qquad R(x)=\bar\Phi(x)/\varphi(x).
$$
Using the independent standardised sum and difference,
$$
 P(X>\sqrt z,Y>\sqrt z)
 =2\int_0^\infty \varphi(v)\bar\Phi(c+hv)\,dv
 \le\frac{e^{-c^2/2}R(c)R(a)}{\pi\sqrt{1+h^2}} .
$$
Indeed replace the decreasing $R(c+hv)$ by $R(c)$, then complete the
square. Pairing opposite quadrants gives the bound in the linked
scan multiplied by $cR(c)aR(a)$ for each signed correlation.

For $I_j=\int_0^\infty t^j e^{-xt-t^2/2}\,dt$ and $x>0$, integration
by parts gives $R(x)=I_0=1/(x+I_1/I_0)$ and
$I_j/I_{j-1}=j/(x+I_{j+1}/I_j)$ for $j\ge1$. Truncate after numerator
5 for a lower bound on the single tail and 6 for upper bounds on
the pair factors. The directions follow by setting the next positive
ratio to zero and reversing the inequality at each reciprocal.
The checker takes a Bonferroni lower bound within a block, uses
independence across blocks and sums the survival bound on
$z=j/16$, $1\le j\le768$, taking the maximum over higher thresholds
first.

**Gap noise.** The mean maximum of the $M$ squared standardised
whole-block increments is at most $2\log M+2$, by integrating
$\min(1,M e^{-z/2})$. By exchangeability the mean square in a losing
block, given the winning index, is at least
$1-(2\log M+2)/(M-1)$. For winning indices $i,j$ in successive windows,
the upper bound on gap length that includes both winning blocks is
$M+2+j-i$ blocks. All but two are complete losing or clearance blocks.
The two indices are independent uniform, and
$$
 E\frac{2}{M+2+j-i}
 =\frac{2}{M^2}\sum_{|s|<M}\frac{M-|s|}{M+2+s}
 \le\frac4{M+2}.
$$
Each fraction is at most $M/(M+2)$. Independent whole-block sign flips
cancel cross terms as in the linked proof. This gives a mean gap noise
of at least $G=(1-(2\log M+2)/(M-1))(1-4/(M+2))$.

The cross term has mean zero by symmetry. The cube calculation gives
bias at most $D^2/8$ per length in the limit, hence a limiting lower
mean score $(H+G-2\lambda)/D-D^2/8$. For top prices $p\le5$ use the
[linear stretch interpolation](#covering-the-low-prices) with the
stretch in the checker at $p$ and one at zero. For higher top prices
use the two score bounds $2.159-0.352\lambda$ through 5 and
$1.824-0.352\lambda$ from 5 to $p$. Since $2/D>0.352$ in these rows,
checking the right endpoint of each interval suffices. The last
rectangle reaches $8.35$, where the [large-price comparison](#large-prices-from-the-same-windows)
takes over.

## 8. What a fixed floor costs in the area bound

**Proposition (Paper).** For $H(x)=W(x)+x^2/2$ on the line, let $T_s$
be the rightmost minimiser of $H(x)-sx$. For $h>0$ put
$$
 Z=T_h-T_0,\qquad \mathcal D_h(d)=\tfrac12 E[Z(d-Z)_+].
$$
For every $u,\delta>0$ and any sequence of partitions of $[0,L]$
with floor $\delta$, even chosen from the path,
$$
 \limsup_{L\to\infty} L^{-1} E[-2X-(2/u^3)B]
 \le u\left(\tfrac43 E M_{1/2}-\mathcal D_h(\delta/u^2)\right).
 \tag{5}
$$
For every $d>0$ the saving is positive for some $h$. Thus the exact
constant in (3), sharp as the floor goes to zero, has slack at
**every fixed positive floor**. An independent AI agent refereed the
argument. No human has read this.

### Two nearby contacts

First take $u=1$, $d=\delta$. Let $S$ be the whole-line convex minorant
of $H$ and $\nu=S''$ its nonnegative curvature measure. Define
$K(t)=(t-a)(b-t)$ on each bin $[a,b]$ and zero outside $[0,L]$.
Twice the integrated height of the interpolant of $H$ above $S$ is
at least $\int K\,d\nu$. Indeed replace the endpoint heights by those
of $S$ and integrate by parts twice on each bin. The measure $\nu$
is the image of Lebesgue measure under $s\mapsto T_s$. The convex
conjugates of $H$ and $S$ agree, and their common right derivative is
$T_s$ by the argument in §7. Thus $T_s$ is also the rightmost point
of support of $S$ at slope $s$. Up to equality of slopes,
$T_s\le x$ iff $s\le S'_+(x)$, giving the claim on each interval.

For $0\le x\le y\le L$, put $z=y-x$. Then
$$
 K(x)+K(y)\ \ge\ z(d-z)_+ .
$$
Only $z<d$ matters. In a common bin let $p=x-a$, $q=b-y$.
The sum is $z(p+q)+2pq$ with $p+q\ge d-z$. Otherwise a single cut
separates them. With distances $p,q$ to that cut the sum is at least
$p(d-p)+q(d-q)$ and $p+q=z$.

Integrate this inequality over pairs $(T_s,T_{s+h})$ inside the
horizon. Each term on the left integrates to at most $\int K\,d\nu$.
The translated pair $(T_s-s,T_{s+h}-s)$ has the law of $(T_0,T_h)$
by stationary increments. Hence Tonelli gives
$$
 E\int K\,d\nu \ \ge\ \tfrac12 E[(L-Z)_+ Z(d-Z)_+].
$$
Divide by $L$ and let $L$ grow. This proves (5) at $u=1$ by subtracting
the cost from (3). For general $u$ rescale $x=u^2 y$. Brownian scaling
multiplies heights by $u$ and changes the floor to $\delta/u^2$,
giving (5).

### A lower bound for the displacement law

Write $\varphi_t$ for the centred Gaussian density of variance $t$.
For any finite nonempty list of positive times $T$ set
$$
 j(v)=\max_T j_T(v),\qquad
 j_T(v)=\int_0^\infty \frac{2r}T\varphi_T(r-Tv)
          (1-e^{-2(v+2T)r})_+\,dr .
$$
On $z>0$ the law of $Z$ dominates the measure of density
$$
 \begin{aligned}
 p_h(z)&=\frac{h}{2\sqrt{2\pi z}}\,
 e^{-\sqrt{\pi/8}\sqrt z(z-h)-z(z-h)^2/24-zh^2/12}\\
 &\quad{}\times\int_{\mathbb R}
 j((z-h)/2-x)\,j((z-h)/2+x)\,e^{-zx^2/2}\,dx .
 \end{aligned}
 \tag{6}
$$
We need no description of the atom at zero. Since $j_T(v)>0$ for
$v>-2T$, the integral is strictly positive near $z=h$ by considering
$x$ close to zero. Taking $h=d/2$ proves strictness in (5).

Here is a derivation. For a Brownian motion started at $y>0$ with
added drift $vt+t^2/2$, the probability of staying positive forever
is at least $y(j(v)+o(1))$ as $y\downarrow0$. Replace $t^2/2$ by
$\max(0,2T(t-T))$, the maximum of its tangents at $0,2T$. By reflection,
the density at $r>0$ after surviving to $T$ for this smaller process is
$\varphi_T(r-y-Tv)(1-e^{-2yr/T})$. The chance of surviving thereafter
is $(1-e^{-2(v+2T)r})_+$. Divide by $y$ and use dominated convergence.
This also shows $j_T$ is nondecreasing in $v$ by pathwise comparison.

Fix $a<b$ and write $z=b-a$. Inspect the independent increments on two
short cells $[a-\epsilon,a]$ and $[b,b+\epsilon]$. Fit a horizontal line
under $H$ touching it in the first cell, and a line of slope $h$ under
$H$ touching it in the second. The clearances of $H$ above the respective
lines at $a,b$ are $l,r$, and at the two outer ends $l',r'$. These four
numbers depend only on the cell increments. The relative height of the
two lines still depends on the intervening increment.

Require the lines to cross at $a+w$, $0<w<z$, and $H$ to stay above
both outside the cells. Then $T_0,T_h$ lie in the respective cells.
For each fixed slope the minimiser is almost surely unique, since minima
on any two compact intervals with rational endpoints separated by a
positive gap have a difference containing an independent Gaussian
increment across the gap. The exterior paths, read outwards, have
initial drift coefficients $-a+\epsilon$ and $b+\epsilon-h$. They are
independent of each other and of all intervening increments. Their
survival probabilities are bounded below using $-a,b-h$ above.

For the middle interval the crossing condition is
$H(b)-H(a)=r-l+h(z-w)$, with absolute Jacobian $h\,dw$. At a given $w$
the clearance over the higher line goes from $l$ to $r$ with drift rate
$m(t)=a+t-h\,1_{\{t>w\}}$. The density for this transition while staying
positive, to be integrated against $h\,dw$, is
$$
 \varphi_z(r-l)(1-e^{-2lr/z})
 E_+\exp\left((b-h)r-al-\int_0^z B_t\,dt+hB_w
                 -\tfrac12\int_0^z m(t)^2dt\right).
$$
Here $B$ under $E_+$ is an ordinary bridge from $l$ to $r$ conditioned
positive. This is reflection and the Cameron–Martin formula, integrating
$\int m\,dB$ by parts. More explicitly, one first disintegrates the
middle increment by its endpoint, which fixes $w$. For that deterministic
$w$ the drift changes the Gaussian endpoint density and the independent
centred bridge. Their two likelihood factors multiply to the exponential
displayed above, by splitting $m$ into its mean and its zero-integral
part. This gives the formula at each endpoint, with the endpoint density
included once.

Apply Jensen jointly to the positive bridge and a uniform $w$ on
$(0,z)$. The mean squared drift integral is
$$
 z(a+(z-h)/2)^2+z(z-h)^2/12+zh^2/6 .
$$
The two random bridge terms average to
$-(1-h/z) E_+\int_0^z B_t\,dt$. As $l,r\downarrow0$ the mean area
tends to $\sqrt{\pi/8}\,z^{3/2}$. Indeed, the positive bridge is the
radius of a three-dimensional Brownian bridge between points of norms
$l,r$, mixing over the terminal direction. Integrating a three-dimensional
normal density over a sphere gives the radial transition density from
$x$ to $y$ as $y/x$ times the killed Brownian density. Those ratios
cancel in a bridge. Removing the linear interpolation of the endpoint
vectors changes the expected area by at most $z(l+r)/2$. The centred
radius has mean $2\sqrt{2/\pi}\sqrt{t(z-t)/z}$, giving the stated limit.

Couple the increments on each shrinking cell, divided by $\sqrt\epsilon$,
to a fixed standard Brownian path on the unit interval. The deterministic
drifts after scaling vanish uniformly. Thus $ll'/\epsilon$ and
$rr'/\epsilon$ converge to independent copies of the product of the
endpoint heights above the unit Brownian minimum. Each product has mean
$1/2$, since the two heights and their difference each have second
moment one by reflection and reversal. The killed density above is
asymptotic to $2lr/(\sqrt{2\pi}z^{3/2})$. Multiplying by $hz$ for the
crossing integral and applying Fatou over the cells gives
$$
 \begin{aligned}
 &\liminf_{\epsilon\downarrow0}\epsilon^{-2}
 P(T_0\in[a-\epsilon,a],\ T_h\in[b,b+\epsilon])\\
 &\quad\ge\frac{h\, j(-a) j(b-h)}{2\sqrt{2\pi z}}
 e^{-\sqrt{\pi/8}\sqrt z(z-h)-z(z-h)^2/24-zh^2/12
     -z(a+(z-h)/2)^2/2}.
 \end{aligned}
$$
Multiply by a continuous nonnegative test function compactly supported
in $a<b$ and integrate in $a,b$. Before taking the limit, the integral
on the left is the expected average of the test function over a shrinking
rectangle at $(T_0,T_h)$, by Fubini. Bounded convergence on that side
and Fatou on the other prove joint measure domination. Project to $z$
and put $x=a+(z-h)/2$ to obtain (6).

### Numerical consequences

**Computer-assisted.** At $h=0.8$ the [rational checker](../sim/homogeneous/check-bin-response.py)
gives the following lower bounds on $\mathcal D_h(d)$.

| $d$ | 0.74 | 1.58 | 1.90 | 2.61 |
|---|---:|---:|---:|---:|
| Saving greater than | 0.005 | 0.052 | 0.089 | 0.20 |

Here are details of the enclosure. With $\varphi=\varphi_1$ and
$\Phi$ its distribution function, completing the square gives, when
$v+2T>0$,
$$
 j_T(v)=2\left[v\Phi(v\sqrt T)+(v+4T)\varphi(v\sqrt T)
                      \frac{\Phi(-q)}{\varphi(q)}\right],
 \qquad q=(v+4T)\sqrt T .
$$
For $q>0$ the last ratio is at least $m=q(q^2+5)/(q^4+6q^2+3)$,
as follows by integrating $m'-qm+1=24/(q^4+6q^2+3)^2$ against
$\varphi$ up to infinity. Use
$$
 v\Phi(v\sqrt T)=v/2+\varphi(0)v^2\sqrt T
                 \int_0^1 e^{-v^2T t^2/2}\,dt .
$$
Integrate the degree 11 Taylor lower bound in the exponent, skipping
a candidate if this integral bound is negative. Use $\sqrt T$ in
$\{0.6,0.8,1,1.2\}$.

Integrate $\tfrac12 z(d-z)p_h(z)$ over full cells of side $1/32$ in
$0\le z\le d$, $0\le x\le50/32$, doubling for symmetry. Use the smaller
argument of each $j$ on the cell. Bound $\sqrt z$ from below in the
prefactor and use the upper endpoint for $z-h$ in the area exponent,
choosing the bound on $\sqrt{\pi/8}\sqrt z$ according to the sign.
The remaining negative terms use upper bounds on each nonnegative
factor. Round square roots outwards on the grid $10^{-20}$, use
$0.6266<\sqrt{\pi/8}<0.6267$ and $\varphi(0)>0.39894$. Bound exponentials
below by repeated squaring from $1-y/2^{30}$ for $e^{-y}$, or by
$1+y+y^2/2$ for $e^y$, $y\ge0$ in the ranges used.

For the additional price bounds in §7 take $u=1.32$ and $h=0.8$.
At $(a,\lambda)=(1.5,9.65),(2,9.50),(2.5,9.27)$ the checker verifies
that (4) at $d=2.73$ exceeds
$$
 1.824-\mu_0\lambda-u\mathcal D_{0.8}(a/u^2)
$$
even using only the lower sum for the saving. Since $\mathcal D_h$
is nondecreasing, (5) makes this an upper bound under the low-loss
hypothesis for $\delta\ge a$. The same slope and width comparisons
as in §7 finish the proof.

### Both costs at zero price

**Proposition (Paper).** At zero price, for $0<a\le\delta\le b$,
the exact selected partition satisfies
$$
 \limsup_{L\to\infty}\frac1L E[-2X-2B]
 \le \tfrac43 E M_{1/2}-D(a)-2a\,U(b).
$$
Here $D$ uses the spacing of contacts of the convex minorant, and
$U$ uses the positive height of the selected cuts above that minorant.
Only $U$ requires a bound on the largest bin. For a stretch $w>0$,
the same rescaling as for (5) gives
$$
 P(\delta,0)\le R(\delta,0)-(2-2/w^3)v+
 w\left(\tfrac43 E M_{1/2}-D(a/w^2)-\tfrac{2a}{w^2}U(b/w^2)\right),
$$
where $v$ is the limiting mean bias per length. Indeed the argument
uses only that the rescaled bins have widths in
$[a/w^2,2b/w^2]$. An independent AI agent checked this proposition
and the survival calculation below. No human has read this.

Use (6) with any lower survival coefficient $j$ from §8 or below.
For $n=0,1,2$ let $p_{h,n}$ be its right side with **both** arguments
of $j$ decreased by $nh$. Write $p_0(z)$ for the same right side
with the initial factor $h$ removed, then $h$ set to zero. Take
$$
 \begin{aligned}
 D(a)&=\tfrac12\sum_{n=0}^2\int_0^a z(a-z)p_{h,n}(z)\,dz,\\
 U(b)&=\int_{2b}^\infty p_0(z)
   \int_0^\infty \exp\left(-r^2/u-
     \left[z-u+4\sqrt{2/\pi}\sqrt{(z-u)/(zu)}\right]r\right)\,dr\,dz,
 \qquad u=z/2-b .
 \end{aligned}
$$
One may use any fixed $h>0$ in $D$. The limit $h\downarrow0$ used
for $U$ is independent of this choice.

Indeed twice the integrated height of the interpolant above $S$ equals
$$
 \int K\,d\nu+\sum_{[l,r]\in\pi}(r-l)
 \big[(H-S)(l)+(H-S)(r)\big].
$$
We estimate the two terms separately.

**Reusing flat stretches of the contact map.** For $n=0,1,2$
and each $s$ with
$$
 0\le T_{s-nh}=T_s<T_{s+h}=T_{s+(n+1)h}\le L
$$
charge $\tfrac12 z(a-z)_+$ to the two outer contacts, where
$z=T_{s+h}-T_s$. By the pair inequality in §8 this is covered by
half of $K$ at each outer contact. Integrate in $s$ and sum over
$n$. Each slope $t=s-nh$ is used at most once on the left, since
$n$ specifies the first strict increase along $T_t,T_{t+h},\ldots$.
The same argument backwards applies on the right. Thus all charges
are paid by $\int K\,d\nu$.

The law of $T_h-T_0$ restricted to $T_{-nh}=T_0<T_h=T_{(n+1)h}$
dominates the density $p_{h,n}$ on positive displacements. Repeat
the two-cell argument for (6). Require the two extra support lines
at slopes $-nh,(n+1)h$ to touch in the left and right cell respectively.
The left extra line lies below the original left line to the right
of the left cell. At the outer end its height above the old line
is at most $nh\epsilon$. Thus it suffices on the exterior to reduce
the initial clearance to $(l'-nh\epsilon)_+$ and the initial
outward drift to $-a_0-nh$, where $a_0$ is the inner end of the
left cell. Use the reflected change on the right. The clearance
reduction disappears after division by $\sqrt\epsilon$, so Fatou
gives precisely the two shifted factors. When integrating the test
function over cell locations, require both minimisers on each side
to belong to their common cell. For unequal minimisers the shrinking
cell eventually misses at least one. For equal minimisers the
normalised integral has the same limit as for (6). Translation
and integration over $s$ now give the lower bound $D(a)$ per length.

**A cut on a long interval between contacts.** At zero price every
bin has width at most $2\delta$ almost surely by
[free splitting](noise-response.md#which-bins-can-attain-the-floor).
For $y-x>2b$ let $m_b(x,y)$ be the positive part of the minimum
of $H$ minus its chord on $[x,y]$, taken over the central closed
interval of length $2b$. Set $m_b=0$ otherwise. When
$0\le x=T_s<T_{s+h}=y\le L$ with $y-x>2b$, the central interval
contains an interior cut. Its height above $S$ is at least $m_b$,
since $S$ lies below the chord. Every cut $t$ is strictly between
$T_s$ and $T_{s+h}$ for a set of $s$ of length at most $h$, by
monotonicity. Each interior cut has weight at least $2a$ in the
endpoint sum. Consequently the expected endpoint sum divided by
$L$ is at least
$$
 \frac{2a}{h}\,E[(1-(T_h-T_0)/L)_+ m_b(T_0,T_h)] .
$$
Here we used translation invariance of the recentered path. Let $L$
grow and then let $h$ decrease to zero.

To lower bound $E m_b(T_0,T_h)$, take a layer $r>0$ and use the
same two cells as in (6), of inner separation $z>2b$. Fix
$0<u'<u=z/2-b$ and let $q$ on $[0,z]$ rise linearly from zero to
one in time $u'$, stay at one and fall linearly to zero on the last
$u'$. In the middle bridge calculation require the clearance over
the higher support line to exceed $r q$ throughout the open middle
interval. The central interval for the actual two contacts then
lies on the plateau for sufficiently small $\epsilon$. The actual
chord between the contacts exceeds the higher line by at most
$h(z+2\epsilon)$, since the two supporting slopes differ by $h$.
This event therefore gives $m_b\ge r-h(z+2\epsilon)$ if we integrate
layers directly. Equivalently, for the event $m_b>r$ apply the
calculation with lift $R=r+h(z+2\epsilon)$ in place of $r$.

In the transition density proof of (6) substitute $B+R q$ for
the clearance path, with $B$ the positive bridge from $l$ to $r_0$
(where $r_0$ denotes the right clearance). The endpoints are fixed.
The extra log factor from the undrifted bridge density is
$$
 -R[B(u')+B(z-u')-l-r_0]/u'-R^2/u'.
$$
This follows by translating just the two intermediate ordinates
in their Gaussian transition densities, since the shift interpolates
linearly between them. The drift exponent in §8 adds
$-R(z-u')+hR q(w)\ge -R(z-u')$. Apply the same joint Jensen bound,
now also using the limiting positive-bridge mean
$2\sqrt{2/\pi}\sqrt{u'(z-u')/z}$ at both intermediate times.
For precision in the limiting argument one may take
$u'=(1-\eta)(z/2-b)$ for fixed $0<\eta<1$. Test against continuous
nonnegative functions supported on compact subsets of $z>2b$,
including the indicator $1_{\{m_b>r\}}$ on the actual contact pair
in the cell integral. The same bounded convergence and Fatou steps
as in §8 apply. Let $\eta\downarrow0$. We obtain the density lower
bound $p_{h,0}(z)$ times the exponential in $U$, with $r+hz$ in
place of $r$. Integrate over $r>0$, divide by $h$ and apply Fatou
as $h\downarrow0$. For the $j$ used below, which chooses among
different polynomials, use continuity almost everywhere and Fatou
also in the inner integral. This proves the endpoint bound.

### A survival estimate from several tangents

**Lemma (Paper).** Here is a sharper lower survival coefficient for
the preceding proposition. Write $\tau=1/4$. Replace $t^2/2$ in
the exterior survival calculation by the maximum of its tangents at
$0,\tau,\ldots,k\tau$ for an integer $k\ge2$. With initial drift
$v$, write $x_i>0$ for the heights at $(i+1/2)\tau$, $0\le i<k$.
When $v+k\tau>0$, the following integral over these $k$ positive
variables is a valid lower coefficient.
$$
 \begin{aligned}
 &\frac{32}{\sqrt\pi}\left(\frac2\pi\right)^{(k-1)/2}
 \exp\left[-\frac18\left(v^2/2+\sum_{i=1}^{k-1}(v+i\tau)^2\right)\right]\\
 &\quad{}\times\int
 x_0\exp\left(-\sum_{i=0}^{k-1}(q_i x_i^2+\tau x_i)\right)
 \left(\prod_{i=1}^{k-1} 2\sinh(4x_{i-1}x_i)\right)
 2\sinh((v+k\tau)x_{k-1})\,dx,
 \end{aligned}
$$
where $q_0=6$, $q_{k-1}=2$ and all other $q_i=4$.
No human has read this.

Indeed, on the first interval of length $1/8$ the killed density
divided by the initial height tends to
$16x_0\varphi_{1/8}(x_0-v/8)$. On each subsequent interval of
length $\tau$ the density from $x$ to $y$ at drift $w$ is
$\varphi_\tau(y-x-w\tau)(1-e^{-2xy/\tau})$ by reflection. Finally
multiply by $1-e^{-2(v+k\tau)x_{k-1}}$ to survive forever. Fatou
and collecting factors give the formula. We can also take the
larger of this lower bound and $2v_+$ by using the initial tangent
alone. If the choice of $k$ depends on $v$, call the resulting
bound $j_{\rm raw}(v)$. Use $j(v)=\sup_{w\le v}j_{\rm raw}(w)$.
This remains valid since survival is nondecreasing in the drift.
It gives a monotone coefficient, continuous almost everywhere as
used in the limit for $U$.

### Numerical details of the two costs

**Computer-assisted.** The [checker](../sim/homogeneous/check-area.py)
takes $h=3/4$ and clips $k$ to $[2,16]$ after rounding $7-3v$ to
the nearest integer. Keep odd powers through degree 119 in each
$2\sinh$ and integrate out one variable at a time. The resulting
one-dimensional moments have integrands $x^{2m}e^{-q x^2-x/4}$.
Replace $e^{-x/4}$ by its degree 15 Taylor minorant and round
negative lower bounds up to zero. For the remaining Gaussian
integrals $I_j=\int_0^\infty x^j e^{-qx^2}\,dx$ use
$I_0=\sqrt{\pi/q}/2$, $I_1=1/(2q)$ and
$I_{j+2}=(j+1)I_j/(2q)$. Only even moments enter with a positive
sign, so rounding $I_0$ down works throughout.

Use full cells of side $1/128$ in $z$ and in $0\le x\le3$,
doubling for symmetry. For $U$ stop at $z=5$. At each survival
factor use the smaller argument on the cell by monotonicity of
the true survival probability. Bound the area exponent as for (6).
The inner $r$ integral equals $\sqrt{u/2}\,\bar\Phi(q)/\varphi(q)$
at $q=(z-u)\sqrt{u/2}+4\sqrt{(1-u/z)/\pi}$. Use the upper argument
by monotonicity and the lower Mills bound from §8. Arithmetic
rounds down at scale $10^{18}$ or finer for positive factors.
For $e^{-x}$ take $(1-x/2^{24})^{2^{24}}$ by repeated squaring
with downward rounding and positive base. The bounds
$3.14159265<\pi<3.14159266$ suffice.

On each subinterval $[a,b]$ of the subdivision in the checker,
$D(a)+2aU(b)>0.0412$ between $1.09$ and $1.30$. This improves
to $0.0422$ from $1.11$ and $0.0433$ from $1.13$. An independent
AI agent checked the bounds. No human has read this.

### Paying for height above the convex minorant

**Lemma (Paper).** In the notation of §8 set $e=H-S$ and write
$\Pi$ for projection onto the constants on each selected bin.
Suppose the bin lengths are at least $d>0$.
Define
$$
 V_L=\|S'-\Pi S'\|_2^2,\qquad
 A_L=\int K\,d\nu,\qquad
 E_L=\sum_{[l,r]\in\pi}(r-l)(e(l)+e(r)).
$$
For any cutoff $k>0$ and cap $0\le h\le k$, suppose $B_k$ satisfies
$$
 \limsup_{L\to\infty}\frac2L E\sum_{t\in\partial\pi}
         e(t)(e(t)-k)_+\le B_k ,
$$
counting each knot once. For the mean centred score per length
$P_L=E(N-B-2X)/L$ and risk $R_L=E(N+B)/L$ we have
$$
 R_L\ge P_L-\tfrac43 E M_{1/2}+\frac{E A_L}L
 +\frac{d^2}{k+h}\left(P_L-2 E M_{1/2}+\frac{E V_L}L-\frac{B_k}{d}\right)
 +\frac{k}{k+h}\frac{E E_{L,h}}{L}-o(1),
$$
where $E_{L,h}$ replaces $e$ by $\min(e,h)$ in $E_L$.
An independent AI agent checked the proof. No human has read this.

Indeed the area identity gives
$R_L=P_L-\tfrac43 E M_{1/2}+E(A_L+E_L)/L$.
A large score forces part of $E_L$ to remain. Put $g_I=\Delta_I S/|I|$,
the values of $\Pi S'$. The uncentred chord energy equals
$$
 \|S'\|_2^2-V_L+2\sum_I g_I\Delta_I e+\sum_I(\Delta_I e)^2/|I|.
$$
The $g_I$ are nondecreasing. Summing by parts, the third term is
at most $2g_{\rm last}e(L)-2g_{\rm first}e(0)$.
Centring the energy subtracts $2\int x\,dH-\int x^2\,dx$.
The first term after this subtraction becomes
$\|S'-x\|^2+2\int e-2Le(L)$, by integration by parts.
The remaining boundary terms are bounded above by
$2(S'_+(L)-L)_+e(L)+2(-S'_-(0))_+e(0)$ by monotonicity.
This is bounded in mean independently of $L$ by Cauchy–Schwarz.
Indeed $S'_+(0)$ has the law of $-T_0$ since
$S'_+(0)\ge s$ iff $T_s\le0$, up to equality, and
$T_s-s$ has the law of $T_0$. It suffices to use continuity
points, or integrate in $s$. Thus $E(S'_+(x)-x)^2=\tfrac23 E M_{1/2}$
by §7. Reflection gives the same second moment for the left
derivative. The heights $e$ are stationary, have mean $\tfrac23 E M_{1/2}$
and have finite second moment by comparison to the supremum over
a parabola tangent at the location in question. The latter has
exponential tails by bounding the parabola below by $|x|$ minus
a constant in local coordinates.

Finally, $x^2\le(k+h)x-k\min(x,h)+x(x-k)_+$ for every $x\ge0$,
by testing $x\le h$, $h\le x\le k$ and $x\ge k$ separately. Thus
$$
 \sum_I(\Delta_I e)^2/|I|
 \le ((k+h)E_L-k E_{L,h})/d^2 + (2/d)\sum_{t\in\partial\pi} e(t)(e(t)-k)_+ .
$$
Taking expectations bounds $P_L$ above by
$2 E M_{1/2}-E V_L/L+E[(k+h)E_L-kE_{L,h}]/(d^2L)+B_k/d+o(1)$.
Substitute in the area identity.

If the widths are at most $2b$, the same layer argument as §8 gives
$\liminf E E_{L,h}/L\ge2d U_h(b)$, where $U_h$ truncates the inner
$r$ integral of $U$ at $h$. For its arithmetic lower bound use the same
upper argument $q$ in the Mills ratio but truncate the integral
$\int_0^t e^{-qy-y^2/2}\,dy$ at $t=h/\sqrt{u/2}$, rounded down.
The omitted tail is at most
$1/((q+t)\sum_{j=0}^{12}(qt+t^2/2)^j/j!)$ by integrating the tangent
exponential and using the positive Taylor sum.

### A two-sided tail bound for the heights

**Lemma (Paper).** Choose a cell length $0<\tau<d$ and a number
$q>0$. Write $U=3q/2$, $a=4q$, $c=2q/3-16\tau/9$ and
$b=(k-U\tau)/(4\tau)$. Assume $c,b>0$ and $k>q^2/2$. Put
$$
 I(p)=k/p+2/p^2,\qquad J(p)=k I(p)+k/p^2+4/p^3.
$$
One can take
$$
 \begin{aligned}
 B_k=\frac4\tau\bigg[&
 4 e^{-2\tau b^2} I(b)+2e^{-ak+q^3/2+\tau a^2/2}I(a)\\
 &+(1+1.6q\sqrt\tau)^2e^{-ak+2q^3+4\tau q^2}
 \left(\frac23\sqrt{\pi/c}\,J(a)+\frac q{3c}I(a)\right)\bigg].
 \end{aligned}
$$
An independent AI agent checked the proof. No human has read this.

At most one knot lies in each half-open cell of length $\tau$.
For $r\ge k$, to bound $P(\sup_{[0,\tau]} e>r)$ take a point $t$
of the cell with $e(t)>r$. There is no affine minorant through
$(t,H(t)-r)$. Subtract the tangent of the deterministic parabola at
$t$. It follows that for some $s,s'>0$,
$$
 \frac{W(t)-W(t-s)-s^2/2-r}{s}
 +\frac{W(t)-W(t+s')-(s')^2/2-r}{s'}>0.
$$
Indeed the suprema of the two quotients are the lower and the
negated upper constraint on the slope of a minorant. Unless
the oscillation in the cell exceeds $r-U\tau$, a quotient ending
inside the cell is at most $-U$. The probability of that exceptional
oscillation is at most $4e^{-(r-U\tau)^2/(8\tau)}$ by applying the
reflection principle to $\sup_{[0,\tau]}|W(t)-W(0)|$ at half the
threshold.

Let $F,G$ be the suprema of the left and right quotients over
all $t$ in the cell and opposite endpoints exterior to the cell
on the appropriate side. Outside the exceptional event, it
suffices by reflection to bound twice the probability that $F>U$
or $0<F\le U$ and $G>-F$. These variables are conditionally
independent given the cell increments. Write
$X=\sup_t(W(t)-W(0))$ and $Y=\sup_t(W(t)-W(\tau))$ in the cell.

For $-U<u\le U$ put $p=q+2u/3$. Conditionally on the cell
$$
 P(F>u\mid\text{cell})\le
 f(u,X):=\min\{1,\exp[-2p(r-X-(q-u/3)^2/2)]\}.
$$
Indeed use $s^2/2+us\ge ps-(p-u)^2/2$ and replace $ps$ by
$p$ times the distance exterior to the cell. The supremum of
Brownian motion minus linear drift $p$ has tail $e^{-2px}$ for
$x\ge0$. The analogous bound for $G$ uses $Y$. At $u=-U$ use the trivial bound one.

On $[0,U]$ the bound $f(u,X)$ is nonincreasing. Its negative
derivative where unclipped is
$$
 f(u,X)\left[4(r-X)/3+2u(q-u/3)/3\right].
$$
The corresponding bound for $G>-u$ is nondecreasing as $u$
increases. Indeed on the unclipped part,
$4(r-Y)/3-2u(q+u/3)/3\ge 2(q+u/3)(q-2u/3)/3\ge0$.
Thus conditional stochastic domination on $F>0$ bounds
the one-sided probability by
$$
 f(U,X)+\int_0^U(-\partial_u f(u,X))f(-u,Y)\,du.
$$
For example, compare expectations of the increasing function
zero on the nonpositive half-line, $P(G>-u\mid\text{cell})$ on $(0,U]$, and one
above $U$, under the actual law and a law with survival $f(u,X)$
on $[0,U]$.

The first term in expectation is at most
$2e^{-ar+q^3/2+\tau a^2/2}$ by the half-normal law of $X$.
In the integral replace $r-X$ in the derivative factor by $r$ and
drop clipping of the exponentials. Their product is
$$
 \exp[-ar+2q^3-2qu^2/3+(2q+4u/3)X+(2q-4u/3)Y].
$$
As functions of the increments in the cell, $X$ is increasing and
$Y$ decreasing. By the association argument of §10 on increasingly
fine grids, the expectation of the product of the last two
exponentials is at most the product of their expectations.
For $z\ge0$, $E e^{zX}=2\Phi(z\sqrt\tau)e^{z^2\tau/2}$
and similarly for $Y$. Use $2\Phi(x)\le1+0.8x$ and AM–GM on
these prefactors. This bounds the expected integrand by
$$
 (4r/3+2uq/3)(1+1.6q\sqrt\tau)^2 e^{-ar+2q^3+4\tau q^2-cu^2}.
$$
Integrate over $0\le u<\infty$ for an upper bound. Finally integrate
the tail estimates with weight $2r-k$ for $r\ge k$, doubling for
reflection and allowing the exceptional term twice.
For the latter use $(r-U\tau)^2/(8\tau)\ge 2\tau b^2+b(r-k)$.
The two elementary integrals with weight $(2r-k)e^{-p(r-k)}$
and factors $1,r$ are $I(p),J(p)$. Multiply by $2/\tau$ for the
number of cells and the factor two in $B_k$.

### The cost of projecting the convex minorant

**Lemma (Paper).** Fix a floor $d>0$ and a slope step $h>0$.
Write $w(z)=z(d-z)_+$ and
$$
 g(x,z)=\frac{h}{\sqrt{2\pi z}}
 \exp\left[-\sqrt{\pi/8}\sqrt z(z-h)-z(z-h)^2/24-zh^2/12
             -z(x+(z-h)/2)^2/2\right].
$$
For $r\ge0$ define the following measures and cost
$$
 \begin{aligned}
 F_x(du)&=j(-x-h)\delta_0(du)+g(-x,u)j(u-h-x)\,du,\\
 G_{x,r}(dv)&=g(x-r,v)j(v-h+x-2r)\,dv,\\
 C_r(d)&=\tfrac12\int_{\mathbb R}\iint
       (w(v)-w(u))_+\,F_x(du)G_{x,r}(dv)\,dx ,
 \end{aligned}
$$
where the densities are on the positive half-line. For an integer $m\ge1$ and
$\rho>0$, the costs in the height lemma satisfy
$$
 \liminf_{L\to\infty} E A_L/L\ge C_0(d),\qquad
 \liminf_{L\to\infty} E V_L/L\ge
 \frac{2\rho}{d}\sum_{i=1}^m C_{i\rho}(d).
$$
An independent AI agent checked the proof and arithmetic. No human has read this.

**Charging the contacts.** The key is to charge the full cost of a
pair when the preceding pair has zero cost. In general we charge only
the positive part of the increase over the preceding cost. Indeed for $a,b,c,e\ge0$
with $a+b\ge c$,
$$
 (c-e)_+\le (a-e)_++\min(b,c).
$$
If $b\ge c$ this is immediate, and otherwise use $c\le a+b$.

Fix $r\ge0$ and write $H_0=h+r$. A slope $s$ is eligible if
$T_s=T_{s+r}\in[0,L]$. Set $X_s=K(T_s)$ on eligible slopes and
zero elsewhere. Set $Y_s=w(T_{s+H_0}-T_s)$ if $s,s+H_0$ are both
eligible and zero otherwise. The pair inequality gives
$X_s+X_{s+H_0}\ge Y_s$. Apply the preceding inequality with
$c=Y_s$, $e=Y_{s-H_0}$ and integrate over $s$. Translating the
minimum term yields
$$
 \int X_s\,ds\ge\int (Y_s-Y_{s-H_0})_+\,ds .
$$
Whenever $s$ and $s+H_0$ are eligible, the preceding cost is at most
$w(T_s-T_{s-h})$, with equality if $s-H_0$ is eligible. Thus the
right side pays $(w(v)-w(u))_+$ with
$u=T_s-T_{s-h}$ and $v=T_{s+H_0}-T_s$.

At $r=0$ the left side is $A_L$. For the projection use instead
$X_s=dK(T_s)/l(T_s)$ on eligible slopes, with $l$ the containing
bin length and zero ratio at cuts. The same pair inequality holds.
Indeed for $z\le d$ in a common bin of length $l$ use
$K(x)+K(y)\ge z(l-z)$ and $l\ge d$. In separate bins use
$p(1-p/l)\ge p(1-p/d)$ for each distance $p$ to the intervening
cut and sum.

On a bin $[a,b]$ of length $l$, expanding the variance of $S'$
in terms of its increments gives the double integral against
$\nu(dx)\nu(dy)$ of
$(\min(x,y)-a)(b-\max(x,y))/l$ within that bin. Indeed this is
$l$ times the covariance of the two step functions jumping at
$x,y$ under the uniform law on the bin. Keeping the diagonal yields
$$
 V_L\ge\int \frac{K(x)}{l(x)}\nu(\{x\})\,d\nu(x).
$$
For a plateau of $s\mapsto T_s$ of length $a_0$, the diagonal
contribution is its ratio times $a_0^2$. Each $r=i\rho$ counts
a length $(a_0-i\rho)_+$ in the integral of $X_s$ for that plateau.
Since $2\rho\sum_{i=1}^m(a_0-i\rho)_+\le a_0^2$ by right rectangles,
we can sum the bounds with factor $2\rho/d$.

**Three contacts.** By translation, at $s=0$ the relevant event is
$$
 T_{-h}=x-u\ \le\ T_0=T_r=x\ <\ T_{r+h}=T_{2r+h}=x+v.
$$
On it the joint measure in $x,u,v$ dominates
$\tfrac12\,dx\,F_x(du)G_{x,r}(dv)$. Here are details extending
the two-cell calculation for (6). For $u,v>0$ take three disjoint
shrinking cells at $x-u,x,x+v$. End the left cell at $x-u$
and start the right cell at $x+v$, so the exterior outward
drifts are at least their limiting values. Use this convention
also for $u=0$. Fit the supporting lines of slopes
$-h,0,r,r+h,2r+h$ in their prescribed cells. When $u>0$, on the first gap
require the first two lines to cross there and the path to stay
above both. On the second gap do the same for the lines of slopes
$r,r+h$. Within each contact cell the maximum of its own lines
lies above all lines from the other cells. Indeed lines touching in the same
cell are ordered by slope to its right and in the reverse order
to its left. Thus these requirements and the outer survival
conditions suffice.

Condition on the three cell increments. The two crossing calculations
and exterior survivals use independent increments. Each gap of length
$z$ contributes the lower bound $2g(y,z)$ times the two facing
clearances in the limit, where $y$ is the location of the left
contact minus its supporting slope for that gap. This is exactly
the killed bridge and Jensen calculation of (6), including the
Jacobian $h$. For the right gap $y=x-r$, and for the left gap
$y=x-u+h$, giving $g(-x,u)$ by reflection. The exterior survival
coefficients are $j(u-h-x)$ and $j(v-h+x-2r)$. At each cell
the product of the two clearances divided by the cell length
has limiting mean $1/2$ under the coupling in (6), even if the
two slopes differ, since both deterministic drifts vanish on
the rescaled cell. This gives the factor $2^2/2^3=1/2$.
For $u=0$ combine the first two cells and use the outer left
slope $-h$, giving $j(-x-h)$ and the same net factor $2/2^2$.

As in (6), integrate against continuous nonnegative test functions
compactly supported on ordered distinct cell positions. Each
prescribed coincidence follows in the limit because two distinct
minimisers eventually cannot belong to the same cell. The change
from ordered positions to $x,u,v$ has absolute Jacobian one, and
likewise to $x,v$ for the atom. Bounded convergence on the event
side and Fatou on the density side give the asserted domination.
When integrating in $s$ the two eligible contacts must be in
$[0,L]$, which gives the factor $(L-v)_+$ by translation. Divide
by $L$ and take the limit to obtain $C_r(d)$.

**Computer-assisted.** The [checker](../sim/homogeneous/check-isotonic.py)
uses $h=3/4$, $\rho=1/32$ and $m=32$. Use full cells of side
$1/128$ in $-3\le x\le3$, $0<u\le5$, $0<v\le d$, together with
the atom at zero. Bound each $j$ at the lower argument on its cell
and the exponential as for (6), using the several-tangent survival
calculation above. Integrate $z^{-1/2}$ exactly up to outward
rounding of the two square roots. For $w(v)$ use the smaller
endpoint value, and for $w(u)$ use the larger endpoint value or
$d^2/4$ if the cell contains $d/2$. Round those costs down and up
respectively at scale $10^{12}$, all other positive factors down
at scale $10^{18}$ or finer. For each $x$ cell and lower cost
$t$ for $w(v)$, sum $(t-w(u))_+$ by accumulating the mass and
weighted mass of all left cells with upper cost below $t$.

## 9. Moving the search window with the cut

**Proposition (Paper).** Fix $d\ge\delta>0$. Write
$$
 \begin{aligned}
 Q&=\sqrt{2/3},& n_0&=2-3Q/4,& D&=5d/4,\\
 K&=\frac4{\sqrt{3\pi}}\operatorname{arctanh}(1/\sqrt3),&
 a&=K/\sqrt2,& B_0&=\frac2{\sqrt{3\pi}},&
 C&=\frac{9d^{3/2}}{4\sqrt\pi}.
 \end{aligned}
$$
Let $Z,G$ be standard normals, $R$ standard Rayleigh and $\theta$ uniform
on $[0,\pi/2]$, all independent. Put $M=R\cos\theta+G\sin\theta$.
For a Lipschitz function $V$ define
$$
 (\mathcal T V)(y)=E_Z\max_{s=\pm1}
 \{s(C+B_0 Z-y)+E_M V(a(Z+sM))\}.
$$
If $\mathcal T V\ge V+v$ on the real line then the optimal expected
centred score satisfies
$$
 \liminf_{L\to\infty}\frac{E\max F}{L}
 \ \ge\ \frac{n_0+v-\lambda}{D}-\frac{D^2}{12}-\frac{d^2}{128}.
 \tag{7}
$$
Here $F$ is the unit-slope score in §7. An independent AI agent
refereed this argument. No human has read this.

The idea is to start each search exactly $d$ after the last **cut**.
An early cut lets us start the next search early. We may also look
ahead at a Gaussian increment to decide whether to cut at a minimum
or a maximum. The inequality for $\mathcal T$ accounts for how this
decision changes the next bin's noise.

### Where fresh increments start

Put $b=d/2$. Starting from a cut $T_{i-1}$ (initially zero), let
$A_i=T_{i-1}+d$. At $A_i$ we know
$Y_i=(W(A_i)-W(T_{i-1}))/\sqrt d$. Inspect the standardised increment
$Z_i$ on the second half of $[A_i,A_i+d]$, called the core. Choose
$s_i=\pm1$ as a measurable function of $y_i=K Y_i$ and $Z_i$.
On the first half, the window, take the minimiser $U_i$ of
$s_i(W(A_i+u)-W(A_i))$ for $0\le u\le b$. Put $T_i=A_i+U_i$.

Although $T_i$ can use future information, $A_{i+1}=A_i+d+U_i$ is
a stopping time by induction. The delay $U_i$ is already known at
$A_i+d$. Conditional on the past at $A_i$ and the core increment,
the signed window is a standard Brownian motion. As in §3,
$U_i=b\sin^2\theta_i$, and given the time, the drop and rise are
$\sqrt{U_i}R_i^-$ and $\sqrt{b-U_i}R_i$ with independent Rayleigh
factors. The signed increment on the padding $[A_i+d,A_{i+1}]$ is
$\sqrt{U_i}G_i$ with a fresh standard normal $G_i$. Consequently
$$
 Y_{i+1}=(Z_i+s_i M_i)/\sqrt2
$$
with exactly the independent inputs in the proposition. In particular
the times $U_i$ are independent and identically distributed even when
the signs use the state.

Include step $i$ precisely while $A_i+b+d\le L$, a decision made at
$A_i$. If $n$ steps are taken, the terminal bin has length in
$[d,2d+b)$ for large $L$. Thus $D E n=E T_n=L+O(1)$ by conditioning
at each $A_i$. The initial $Y_1$ and terminal $Y_{n+1}$ have uniformly
bounded second moments by the Brownian supremum bound on deterministic
end strips of length $2d+b$. The terminal bin costs $O(1)$ in expected
absolute centred score by the same argument and integration by parts.
All identities below may therefore be summed with the inclusion
indicators. We may continue the construction on an extended path when
one more window is needed.

### Deriving the reward

The bin length $h=d+U_i$ is symmetric about $D$ with variance $b^2/8$.
Hence $E h^3/(12D)=D^2/12+d^2/128$. For the noise, average
$(\sqrt d Y_i-s_i\sqrt{U_i}R_i^-)^2/h$ conditionally on the past
and $Z_i$. This gives
$$
 QY_i^2+2(1-Q)-K s_iY_i .
$$
Indeed $E[d/h]=Q$ and $2\sqrt{\pi/2}\,E[\sqrt{dU_i}/h]=K$ by the
substitution $U_i=b\sin^2\theta_i$. Also $E M_i=\sqrt{2/\pi}$ and
$E M_i^2=3/2$. Conditional on the past at $A_i$,
$$
 E[Y_{i+1}^2\mid\mathcal F_{A_i}]
 =5/4+\sqrt{2/\pi}\,E[s_i Z_i\mid\mathcal F_{A_i}].
$$
In the sum replace $Y_i^2$ by $Y_{i+1}^2$ at a bounded expected
boundary cost. This yields the noise reward $n_0+s_i(B_0Z_i-y_i)$
in expectation.

For the cross term $-2X$ the coefficient of $dW$ at distance $x$
from the left cut of a bin of length $h$ is $h-2x$. Group contributions
by $[A_i,A_{i+1}]$. The initial and final discrepancies with the union
of the first $n$ bins cost $O(1)$ on the end strips. On the window,
in coordinates $u$ from its start, remove the mean-zero integral of
$-2u\,dW$. The two remaining pieces give
$$
 (U_i-d)(-s_i\sqrt{U_i}R_i^-)
 +(d+U_{i+1}+2U_i)s_i\sqrt{b-U_i}R_i .
$$
The next time $U_{i+1}$ has conditional mean $b/2$ given the past
at $A_{i+1}$. The terms with $U_i$ cancel in mean since
$E U_i^{3/2}=2E[U_i\sqrt{b-U_i}]$ by the arcsine law. This leaves
$s_i(2d+b/2)\sqrt{2b/\pi}=s_i C$ in conditional mean given the past
at $A_i$ and $Z_i$. On the core and padding the coefficient is
$d+U_{i+1}+2U_i-2u$. Replace $U_{i+1}$ by its mean first.
The core contribution then averages to zero since $U_i$ is independent
of the core path given the past at $A_i$. The padding contribution
averages to zero conditional on the path through the core.

Now choose the maximising sign in $\mathcal T V$ at each step, breaking
ties in favour of $+1$. Summing the conditional inequalities gives
expected sign reward at least $v E n + E[V(y_1)-V(y_{n+1})]$.
The last difference is bounded since $V$ is Lipschitz. Dividing by
$L$ proves (7).

### A finite lower bound valid at every state

**Computer-assisted.** Here is the [rational calculation](../sim/homogeneous/check-bin-response.py)
for the half-window bound (7). The test functions are nonnegative and convex.
Discretise $Z,G,R$ by cells of width $1/8$ out to $17/4$ in absolute
value, and $\theta$ by 16 equal cells. On each cell replace the variable
by its conditional mean, using the pair of conditional means of
$(\cos\theta,\sin\theta)$ on the same cell. This gives a **lower**
bound on $\mathcal T V$. Indeed for either sign the continuation value
is separately convex in the independent inputs $R,G,(\cos\theta,\sin\theta)$.
After averaging them, the maximum of the two returns is convex in $Z$.
Apply conditional Jensen successively. Discard the tails and round
cell probabilities down to multiples of $10^{-12}$. This is safe for
the inner expectations since $V\ge0$, and for the outer expectation
since at least one sign gives nonnegative immediate reward.

Let $z_j,p_j$ be the retained normal means and weights. For any vector
$t$ take $V(y)=\sum_j p_j|t_j-y|$, which is 1-Lipschitz. Let
$m_j^\pm$ be the two discretised continuations at $z_j$, and put
$$
 t'_j=C+B_0 z_j+(m_j^+-m_j^-)/2,\qquad
 v(t)=\sum_j p_j\left((m_j^++m_j^-)/2-|t'_j-t_j|\right).
$$
The discrete Bellman value is the weighted sum of
$(m_j^++m_j^-)/2+|t'_j-y|$. The triangle inequality therefore gives
$\mathcal T V\ge V+v(t)$ **uniformly in $y$**. Start at $t_j=C+B_0z_j$
and repeat this test ten times, using $t'$ as the next vector.
Take the best certified bound, also allowing $v=0$ from $V=0$.
No convergence of the iteration or stationary distribution is required.

For reproducibility the checker uses the following enclosures.

* Put $e(x)=\exp(-x^2/2)$, $I(x)=\int_0^x e(w)\,dw$. On $[l,r]$
  the unnormalised Gaussian mass and first moment are $I(r)-I(l)$
  and $e(l)-e(r)$. The Rayleigh mass and first moment are $e(l)-e(r)$
  and $le(l)-re(r)+I(r)-I(l)$. Use Taylor sums of degrees 69 and 70
  in $x^2/2$, also integrated termwise. For the angular means use
  sine differences with Taylor sums through powers 23 and 25.
  Use $3.141592653589793238<\pi<3.141592653589793239$ and allow the
  argument error in sine by its Lipschitz bound. For $a$ sum
  $4/(3\sqrt{2\pi})$ times the series $\sum_{j\ge0}3^{-j}/(2j+1)$
  through $j=19$ with a geometric tail.
* Each cell mean and each of $a,B_0,C$ is enclosed within
  $\eta=10^{-8}$ of the representative. With input magnitudes at most
  5 and angular means at most 1, the argument $a(Z+sM)$ changes by
  less than $40\eta$, including the two products rounded down after
  scaling. For example each angular product costs at most $6\eta$,
  and changing $a$ costs at most $15\eta$. The immediate term changes
  by at most $8\eta$. The continuation sums are computed with integer
  weights and locations, splitting absolute deviations at the argument
  by cumulative masses and first moments. Rounding the two continuations
  and their half-sum and half-difference costs at most another $4\eta$.
  The checker subtracts $10^{-6}$ from the bound. Previous rounding of
  the input vector $t$ costs nothing since the test accepts any vector.

### Covering the low prices

For comparison with §10, the checker also verifies the half-window
bound alone. In decreasing order of the test widths $d$ in the
last loop of the half-window calculation, at price zero take $u=1$
in the score upper bound of §7. At the largest price take, in order,
$$
 u=1.002,\ 1.027,\ 1.073,\ 1.102,\ 1.123,\ 1.139,\
 1.164,\ 1.183,\ 1.197,\ 1.209,\ 1.219,\ 1.228 .
$$
For the first test we only need $\delta\ge0.90$ since the second
covers smaller floors. Throughout that comparison (5) saves at least
$0.009$ since $\mathcal D_{0.8}(0.90/1.002^2)>0.009$ and
$1\le u\le1.002$. Use zero saving in the remaining tests.
Splitting the price in half and using AM–GM gives
$$
 \frac{2-2/u^3}{12\mu^2}+\lambda\mu\ \ge\
 \left(\frac9{16}(2-2/u^3)\lambda^2\right)^{1/3}.
$$
At both endpoint prices the checker verifies by cubing that (7)
exceeds $0.83+1.329u$ minus this lower bound and the applicable
saving. For example when $d=0.92$ at zero price, (7) exceeds
$2.15394$ against an upper bound of $2.150$ under the low-loss
hypothesis. Interpolate $u$ linearly between the two endpoints.
For each fixed $\mu>0$ the upper bound before AM–GM, with the same
constant saving, is convex in $(u,\lambda)$ while (7) is affine in
price. Thus the contradictions extend to every intermediate price.

## 10. Choosing the tilt after seeing the window increment

**Computer-assisted.** An independent AI agent refereed the proof
and checked the arithmetic. No human has read this.
This gives low-price bounds in §7 and supplies
the score bounds used to [test the sign of excess noise](knot-tilt.md#positive-excess-at-the-penalised-count).
Each decision can use the total increment in the upcoming window to
choose both the sign and the slope of a line. We subtract the line
before finding the extremum. This changes the distribution of the
time of the cut. Accounting for that time lets us use the full window.

Work with floor one, slope $t\ge0$, horizon $D$, price $p$ and score
$A_p=N-t^2 B-2tX-pm$. A bound at $t=d^{3/2}$ in these units gives a
feasible comparison for any original floor $\delta\le d$. Scores are
unchanged and the original horizon is $dD$.

### A sufficient inequality on the real line

At a cut $T$ put $A=T+1$, $y=W(A)-W(T)$,
$B_0(u)=W(A+u)-W(A)$ for $0\le u\le1$, and $z=B_0(1)$. After observing
$y,z$, choose a sign $s=\pm1$ and a real $b$ from a finite list. Take
the next cut at $A+U$, where
$$
 U=\arg\max_{0\le u\le1}\{s(B_0(u)-uz)+bu\},
 \qquad X_0=B_0(U),\qquad H=1+U .
$$
The centred bridge is independent of the state and the endpoint.
Write $G$ for a fresh independent standard normal. For a
target score $\alpha$ per length put
$$
 R(y,z)=\frac{(y+X_0)^2}H
       +t[H(y-X_0)+2Uz]-t^2H^3/12-p-\alpha H .
$$
For any continuous $V$ of at most quadratic growth, it suffices that
$$
 E_z\max_{s,b} E_{\rm bridge,G}
 \big[R(y,z)+V(z-X_0+\sqrt U G)\big]\ \ge V(y)
 \qquad (y\in\mathbb R). \tag{8}
$$
Then $\liminf_{D\to\infty} E\max A_p/D\ge\alpha$. The actual
competitor has widths in $[1,2]$ except for its terminal bin in $[1,3)$.

**Proof.** Include a step when $A+2\le D$. By induction $A$ is a
stopping time. The next window begins at $A+1+U$, also a stopping
time since $U$ is known by $A+1$. The new state is the rise $z-X_0$
plus the increment on the fresh padding of length $U$. The maximum
in (8) is taken before observing the bridge. A measurable maximiser
exists by finite comparison.

For the cross term write $J(T)=2\int_T^{T+1}(x-T)\,dW(x)$. Extend
$B_0$ through the padding. Splitting integrals gives exactly
$$
 \begin{aligned}
 -2X_{[T,A+U]}={}&H(y-X_0)+2Uz+J(A+U)-J(T)\\
 &-2\int_0^1 u\,dB_0(u)-2\int_1^{1+U}(u-U)\,dB_0(u).
 \end{aligned}
$$
The first integral has zero mean given the past at $A$, before
observing $z$. The padding integral has zero mean given the full
window. Both can therefore be dropped in the expected stopped sum.
The $J$ terms telescope, as do the continuation values in (8).
The first and last states, boundary integrals and terminal bin cost
$O(1)$ in expectation by integration by parts and the Brownian
maximum bound on fixed end strips. The included lengths sum to
$D-O(1)$, proving the claim.

### The joint law needed for the decision

The path inside the maximum is a standard Brownian bridge from zero
to $b$. Let its maximum be $M$, put $c=2M-b$, and write
$e(x)=\exp(-x^2/2)$, $J(x)=\int_x^\infty e(v)\,dv$ in this calculation.
We have
$$
 X_0=sM+(z-sb)U,\qquad
 P(c\in dx)=x e(x)\,dx/e(b)\quad (x>|b|).
$$
The density follows from bridge reflection. Conditional on $c$,
with $a=M$, $r=M-b$, $q=a/c$, the first two moments are
$$
 E(U\mid c)=q,\qquad E(U^2\mid c)=q-q(1-q)c\,J(c)/e(c).
$$
Indeed write $f_a(v)=a(2\pi v^3)^{-1/2}\exp(-a^2/(2v))$ for the
Brownian hitting-time density. The conditional time density is
$f_a(u)f_r(1-u)/f_c(1)$. This follows also by changing variables in
the arcsine time and two independent Rayleigh heights of §9. Before
conditioning on the endpoint, the joint density of time, maximum
and drop from the maximum is $2f_a(u)f_r(1-u)$.

For clarity, disintegration gives the law initially for almost every
$b$. It holds for each specified $b$. Couple the paths by adding $bu$
to the same centred bridge. At each fixed $b$ the maximum is unique
almost surely. Indeed reflection gives a continuous maximum law above
both endpoints, and on every compact initial interval short of one the
bridge law is absolutely continuous with respect to Brownian motion.
Thus both the height and time converge almost surely as the endpoint
approaches $b$. The proposed joint densities in $(M,U)$ also converge
in $L^1$ by Scheffé's lemma. They converge pointwise off the support
boundary and integrate to one for each $b$ by first-passage convolution
and the displayed density of $c$.

For the moments, take Laplace transforms in total time, writing
$k=\sqrt{2s'}$ for transform parameter $s'>0$. The transforms of
$f_a$ and $v f_a(v)$ are $\exp(-ak)$ and $(a/k)\exp(-ak)$.
Thus the convolution of $v f_a(v)$ with $f_r$ is $(a/c)v f_c(v)$.
For $U(1-U)$ the product of transforms is $ar\exp(-ck)/k^2$,
whose inverse at time one is $(ar/2)\int_0^1 f_c(v)\,dv$.
Divide by $f_c(1)$ and use reflection.

For direct integration the following table gives
$e(b)E[Z\,1_{\{c\ge x\}}]$ for $x\ge|b|$, with $E_0=e(x)$,
$E_1=xe(x)+J(x)$ and $E_2=(x^2+2)e(x)$.

| $Z$ | Unnormalised tail |
|---|---|
| $1,c,c^2$ | $E_0,E_1,E_2$ respectively |
| $U$ | $(E_0+bJ(x))/2$ |
| $cU$ | $(E_1+bE_0)/2$ |
| $U^2$ | $(E_0+bJ(x))/2-[E_2/3-b^2E_0-(x^3/3-b^2x)J(x)]/4$ |

The last row integrates $(c^2-b^2)J(c)/4$ by parts for the difference
between the first two time moments.

### Certifying every state

Run [the checker](../sim/homogeneous/check-bin-response.py) with
`python3 oracle/sim/homogeneous/check-bin-response.py` from the repository
root. It uses $V(y)=y^2/2+P(y)$ with $P$ nonnegative, convex, piecewise linear
and 20-Lipschitz. For a fixed action and bridge, $U,M$ stay fixed
as $z$ varies. The expression in (8) is then convex in $z$ since
$X_0$ is affine in $z$. This persists under expectation and maximum.
Both standard normals $z,G$ may therefore be contracted separately
in convex order. Use the conditional means on cells of width $1/4$
out to 5 in absolute value. Round positive means and masses down,
reflect, and put all remaining mass at zero. Jensen and symmetry
justify each step.

For fixed action and $z$, subdivide $c$ into cells of width $1/8$
from $|b|$ to $6.5$ and a single cell for the whole tail. In each
cell write $x=EX_0$, $p_0=EU$, $h=1+p_0$, $v=\operatorname{Var}U$,
with expectations conditional on the cell. The table supplies every
joint moment of $X_0,U$ of degree at most two. Put $k=(y+x)/h$.
Then
$$
 \begin{aligned}
 E[(y+X_0)^2/H]&\ge (y+x)^2/h+\tfrac12\operatorname{Var}(X_0-kU),\\
 EH^3&\le h^3+(4+2p_0)v,\\
 E\sqrt U&\ge \sigma=\sqrt{p_0^3/EU^2}.
 \end{aligned}
$$
For the first bound subtract $kH$ before squaring and use $H\le2$
on the residual. The second uses $(U-p_0)^3\le(1-p_0)(U-p_0)^2$.
The third is Hölder interpolation. The mean quadratic part of the
continuation is exactly $[(z-x)^2+\operatorname{Var}X_0+p_0]/2$
using the **original** normal $G$. For the other part, Jensen at each
fixed $G$ and then symmetry give
$$
 E P(z-X_0+\sqrt U G)\ge E_G P(z-x+\sigma G).
$$
Only here do we use the contracted $G$. This gives a quadratic
lower bound in $y$ for each action.

Use both signs and take $4b$ from
$\{-16,-12,-10,-8,-7,\ldots,4,6,8,12\}$. Store $P$ at multiples of
$1/8$ on $[-5,5]$ and extend the two outside segments linearly.
Start with constant 50. Ten iterations of the lower bound in (8)
minus $y^2/2$, recentered to 50 at zero, supply candidate values.
Only the final test is used. Verify shape, nonnegativity and slopes.
On each segment and for each endpoint atom choose one action by
testing at the segment midpoint. Keep this action on the whole
segment, including its extension if present. After averaging
quadratics over the atoms and subtracting $V$, minimise exactly
on the segment, including the two infinite tails. All these
minima must be positive. This proves (8) on the real line without
any convergence hypothesis on the iteration.

Arithmetic uses fractions and outward integer intervals at scale
$10^{22}$. The bounds on $\pi$ are as in §9. For $e(x)$ and its
integral from zero, use the Taylor sums through degrees 179 and
180 in $x^2/2$, integrating termwise. The alternating tails decrease
in the range used. The checker rounds $\sigma$ down by symmetry
and charges 20 times the interval width of $z-x$ plus 20 rounding
units for the argument of $P$. The nonnegative interpolated values
can be weighted by lower cell probabilities. For a quadratic with
linear coefficient in an interval of width $w$, take the lower
endpoint and subtract $w(1+y^2)$ to allow either sign of $y$.
All interpolation weights and final minima use integer or rational
arithmetic, including for extrapolation.

### From score to risk

For the following maximum floors $d$ and top prices $p$ use (8) with
$t=d^{3/2}$. The score per original length for price $\lambda\le p$
is at least $[\alpha+(p-\lambda)/2]/d$ in the limiting lower mean,
since there are at least $(D-3)/2$ nonterminal bins. The following
are the targets and the top-price stretches for the upper bound.

| $d$ | $\alpha$ | $u$ |
|---:|---:|---:|
| 1.02 | 2.1867 | 1.001 |
| 1.00 | 2.1051 | 1.019 |
| 0.95 | 1.8912 | 1.059 |
| 0.90 | 1.6532 | 1.093 |
| 0.85 | 1.4718 | 1.117 |
| 0.80 | 1.3200 | 1.133 |
| 0.75 | 1.1803 | 1.148 |
| 0.70 | 1.0533 | 1.160 |
| 0.60 | 0.8304 | 1.181 |
| 0.50 | 0.6400 | 1.198 |
| 0.40 | 0.4798 | 1.210 |
| 0.30 | 0.3362 | 1.221 |
| 0.20 | 0.2112 | 1.230 |
| 0.10 | 0.1004 | 1.237 |

For $d=1.02$ it suffices to check floors at least 1. For $d=1$
it suffices to check floors at least $0.95$. Smaller floors are
covered by the next row. In these two comparisons take a saving
$S=0.0128,0.009$ respectively, and elsewhere $S=0$. The checker
bounds $\mathcal D_{0.8}$ in (5) at the smallest required floor
divided by $u^2$. Thus the saving applies throughout the stretch
interval $[1,u]$.

Under the low-loss hypothesis of §7 the two sufficient contradictions are
$$
 \frac{\alpha+p/2}{d}>2.159-S,\qquad
 \frac{\alpha}{d}>0.83+1.329u-S-
 \left(\frac9{16}(2-2/u^3)p^2\right)^{1/3}.
$$
The checker verifies both, cubing for the second. Interpolate the
stretch linearly from 1 at price zero to $u$ at $p$ as in §9. This
establishes the full rectangles in §7.

### Large prices from the same windows

**Computer-assisted.** For any fixed width floor $\delta>0$ at least
the listed floor and fixed price $\lambda$ at least the listed price,
the risk is at least $0.83$, allowing expected score deficit $o(L)$.
The [rational certificate](../sim/homogeneous/check-bridge-prices.py)
tests (8) with $d=2.78$, $t=d^{3/2}$ and these values of $(p,\alpha)$.
An independent AI agent verified the proof and arithmetic. No human has read this.

| Least floor $a$ | Price $p$ | Score $\alpha$ |
|---:|---:|---:|
| 0 | 8.35 | −3.10025 |
| 1 | 8.32 | −3.07962 |
| 1.5 | 8.24 | −3.02271 |
| 1.8 | 8.16 | −2.96694 |
| 2 | 8.08 | −2.90872 |
| 2.2 | 7.99 | −2.84519 |
| 2.3 | 7.94 | −2.81031 |
| 2.5 | 7.82 | −2.72476 |
| 2.55 | 7.78 | −2.69441 |

The price comparison needs an **upper** bound on the count of the
competitor. Conditional on the past and $z$, the signed centred bridge
is standard. Its maximising time after adding $bu$ increases weakly
with $b$ by comparing the two maximisation inequalities on the same
bridge. Every allowed drift satisfies $b\ge-4$. At $b=-4$ the time
moment above gives $EU=(1-4J(4)/e(4))/2>0.0266$. Each included step
therefore consumes at least $1.0266$ units in conditional mean.
Inclusion is decided before the bridge is observed and the total
consumed is at most $D=L/d$. Counting the terminal bin as well,
the limiting upper expected count per original length is at most
$1/(1.0266d)<\mu_0=0.352$.

Floors above $2.57$ are already covered by the
[wide-bin bound](bin-response.md#6-inverting-the-unit-average).
Otherwise the competitor is feasible. Keeping its policy fixed when
$\lambda\ge p$ gives a limiting lower mean score per original length
of at least $\alpha/d-\mu_0(\lambda-p)$. For a subsequence with
expected loss per length at most $0.83+o(1)$, §§7–8 with $u=1.32$
bound the limiting upper score by
$$
 0.83+1.329u-\frac{2-2/u^3}{12\mu_0^2}
       -\lambda\mu_0-u\mathcal D_{0.8}(a/u^2).
$$
Indeed the upper bound decreases with the bin density above $\mu_0$
for $\lambda\ge5$. Take zero saving at $a=0$. The checker verifies
that this upper bound is strictly smaller at $\lambda=p$ in every
row, using the same lower sum for $\mathcal D$ as in §8. Both bounds
have the same slope in $\lambda$, proving the result.

### Choosing the sign after observing the bridge

**Computer-assisted.** In the setting of §10, the following tests give
the additional low-price rectangles in §7. An independent AI agent
refereed the proof and checked the arithmetic. No human has read this.
The [signed bridge checker](../sim/homogeneous/check-signed-bridge.py)
uses rational arithmetic and the bounds from §§8 and 10.

| $d$ | Top price $p$ | $\alpha$ | Start floor | Stretch $u$ | Risk lower bound |
|---:|---:|---:|---:|---:|---:|
| 1.02 | 0.30 | 2.046 | 0.95 | 1.058 | 0.83 |
| 1.05 | 0.14 | 2.190 | 1.02 | 1.027 | 0.83 |
| 1.08 | 0.01 | 2.3136 | 1.05 | 1.002 | 0.83 |
| 1.09 | 0 | 2.331 | 1.08 | 1 | 0.8257 |

In (8) allow the cut to depend on the **whole** bridge. Write
$D(v,x)$ for the reward including the expected continuation and
subtracting $\theta y^2$, with $U=v$, $X_0=x$ and all other parameters
fixed. The checker keeps the common price outside the lower polynomials.
The continuation uses $V(q)=\theta q^2+P(q)$ for $0<\theta\le1$
and convex, piecewise linear, 20-Lipschitz $P$. Here $P$ denotes
the piecewise linear part only. Adding any constant to it leaves
the comparison unchanged. The four rows above use $\theta=1/2$.
For the centred bridge $B$ the value is now
$$
 Z=\max_{0\le v\le1}D(v,vz+B(v)).
$$
This is convex in $z$ for each bridge, so the same contraction in $z$
works. A measurable maximiser exists since the function of $v$
is continuous (take the leftmost maximiser by comparing suprema on
initial intervals). The next window still starts at a stopping time.

**Decoupling the signs.** For each $s=\pm1$ put
$$
 D_s(v,x)=\inf_{h\ge0}D(v,x+sh),\qquad
 Z_s(B)=\max\{D(0,0),D(1,z),\sup_v D_s(v,vz+B(v))\}.
$$
The infimum is continuous in $(v,x)$ by continuity and local uniform
coercivity. The two $Z_s$ are monotone in opposite directions in
the bridge and both are at most $Z$. A bridge is associated. Indeed
its values at any finite set of interior times have the law of
$(1-v)W(v/(1-v))$, increasing functions of independent increments.
Association of increasing functions of independent variables follows
by conditioning one coordinate at a time, using the covariance
identity with an independent copy in one dimension. Take an increasing
sequence of finite grids with dense union. Applying the inequality to
oppositely monotone events and passing to the limit gives
$$
 P(Z\le a)\le P(Z_+\le a,Z_-\le a)
 \le P(Z_+\le a)P(Z_-\le a).
$$
Thus we may lower bound $EZ$ by the expected maximum of the two
directional values on **independent** bridges. These independent
copies are used only for the bound. The fit still uses one path.

**Conditioning on the time.** For each sign choose a tilt $b$ and
use its extremum $(M,U)$ as in §10. In addition to a cell for
$c=2M-b$, condition on a binomial draw with $\ell$ trials and success
probability $U$, independent given $U$. Take $\ell=4$ for the four
rows above. The extra information
sharpens the bounds on the conditional moments. Here is a recursion
for all the required integrals.

Put $a=M$, $r=M-b$ so $a+r=c$. For $k=\sqrt{2q}$ write
$(-\partial_q)^i e^{-ak}=e^{-ak}P_i(a,k^{-1})$. The polynomials
start at one and a monomial $k^{-m}$ in $P_i$ contributes
$ak^{-m-1}+mk^{-m-2}$ to $P_{i+1}$. By the hitting-time convolution
in §10, to obtain the unnormalised density in $c$ weighted by
$U^i(1-U)^j$ expand $P_i(a,k^{-1})P_j(r,k^{-1})$ and replace each
$k^{-m}$ by
$$
 I_0(c)=ce(c),\qquad I_1(c)=e(c),\qquad I_2(c)=J(c),\qquad
 I_m(c)=(I_{m-2}(c)-c I_{m-1}(c))/(m-2)\quad(m\ge3).
$$
Indeed the inverse Laplace transforms of $k^{-m}e^{-ck}$ at time one,
multiplied by $\sqrt{2\pi}$, start with the hitting-time density for
$m=0$. Integrating from $c$ to infinity raises $m$ by one, giving
the formulas by integration by parts. The density is normalised by
$e(b)$. For the cell with binomial draw $i$, take $j=\ell-i$, multiply
by $\binom{\ell}{i}$ and raise the exponent of $U$ for time moments. Expand
$a=(c+b)/2$, $r=(c-b)/2$. Integrals of $c^h I_m(c)$ from $x$ to
infinity equal $x^h I_{m+1}(x)$ plus $h$ times the corresponding
integral for $(h-1,m+1)$.

**Checking the direction.** Use the conditional notations $x=EX_0$,
$p_0=EU$, $h=1+p_0$, $k=(y+x)/h$ and $\sigma$ from §10. Evaluate the
quadratic part of the continuation with the original normal $G$ and
contract $G$ only for the piecewise linear part. Support the
piecewise linear $P$ at $z-x+\sigma G$ for each contracted normal
atom $G$. Write $\beta$ for the average supporting slope. This
gives a pointwise lower bound for the continuation, with linear
coefficient $-\beta$ in $X_0$ in addition to the quadratic part.
Its expectation gives at least $E_G P(z-x+\sigma G)$ for the
piecewise linear part. Indeed the linear terms in $X_0-x$ average
to zero, and $E\sqrt U\ge\sigma$ while the mean of the supporting
slope times $G$ is nonnegative by monotonicity.

Before taking expectations, minorise the fitted square at $H=1+U$
by
$$
 (y+X_0)^2/H\ge
 2k(y+X_0)-k^2H+(y+X_0-kH)^2/2.
$$
Average this bound as in §10, now adding the quadratic continuation
$\theta[(z-x)^2+\operatorname{Var}X_0+p_0]$ and subtracting
$\theta y^2$. To apply it to $D_s$ it suffices that the convex
minorising expression have
derivative of sign $s$ in $X_0$ at the candidate. Substituting
$X_0=sM+(z-sb)U$ gives an affine function of $U$ after multiplying
the derivative by $s$. If $m_0$ is the cell's lower endpoint for
$M$, the two sufficient endpoint tests are
$$
 \begin{aligned}
 (1+2\theta)m_0+s(k+y-2\theta z-t-\beta)&\ge0,\\
 (1+2\theta)(m_0-b)+s(y+z-2t-\beta)&\ge0 .
 \end{aligned}
$$
Both tests must hold on the whole segment of states. Otherwise the
checker uses a deterministic endpoint for this cell.

**Exact check.** The vectors in the checker give $P$ in millionths
on the grid of §10. Their convexity and slope bounds are checked.
The normal cells have width $1/4$ for the first three rows and
$1/6$ for the last. The $c$ cells have width $1/6$ beginning at
$|b|$. Use 23 cells and thin each retained cell to its lower
probability by independent randomisation. On all unused mass choose
a deterministic endpoint. The supporting points for $P$ use the
rounded lower $\sigma$ and rounded locations, paying 20 times the
location error as in §10. The rounded locations are still ordered
in $G$. The bounds on $\beta$ use the slopes at those very points.

For each segment of $y$ and atom of $z$, test both endpoints and
each tilt separately for each sign at the segment midpoint. For
each sign retain the tilt with the largest estimated gain over
the preferred endpoint. For every pair of independent cell draws,
including the unused masses, keep the larger lower polynomial at the
midpoint and use it on the whole segment. Conditional expectations
justify this choice since independent bridges were used in the
bound. The checker sums these polynomials with the product masses
by sorting their midpoint values. Finally subtract $P(y)$ and the
price, and minimise the resulting quadratic exactly on each segment
including both infinite extensions. For a nonpositive leading
coefficient both endpoints suffice on a bounded segment. The two
infinite extensions have positive leading coefficient. Every
minimum is positive.

Use the same score-to-risk test as §10 with the risk in the table
and saving $\mathcal D_{0.8}$ at the start floor divided by $u^2$,
bounded below as in §8. Each row covers its indicated range from
the start floor up to $d$. Smaller floors follow from preceding rows
and the $0.95$ row in §10.

### Zero price and the score derivative

**Theorem (Computer-assisted).** In the unit-slope experiment with
empirical bin heights put $R_0(d)=R(d,0)$, $P_0(d)=P(d,0)$ and write
$v_0(d)$ for the limiting bias per length. Put $\beta=2-2/1.05^3$.
The signed bridge gives
$$
 \begin{aligned}
 R_0(d)&>0.826 &&(0<d\le1.12),\\
 d R_0'(d)&<(3/\beta-1)(R_0(d)-0.826)-0.004
      &&(1.12\le d\le1.125).
 \end{aligned}
$$
The [isotonic comparison below](#isotonic-comparison-at-low-prices)
strengthens the first bound to $0.828$ through $1.17$. As in (A) of
[the local law](knot-noise.md#the-original-fit-with-data-chosen-width-and-price),
the limiting risks include fits with expected score deficit $o(L)$
at each fixed tuning. An independent AI agent checked the argument
and the numerical implications. No human has read this.

The [signed bridge checker](../sim/homogeneous/check-signed-bridge.py)
gives $D P_0(D)\ge\alpha$ for the following additional rows.
All three use normal cells of width $1/6$.

| $D$ | $\alpha$ | Quadratic coefficient $\theta$ | Trials $\ell$ |
|---:|---:|---:|---:|
| 1.12 | 2.3664 | 0.87 | 8 |
| 1.125 | 2.3697 | 0.87 | 8 |
| 1.552 | 2.7055 | 0.805 | 8 |

**Using a score at smaller floors.** For $0<a\le b$ put
$$
 S(a,b)=D(a)+2a U(b)
$$
using the [two area costs](#both-costs-at-zero-price) in §8.
Here $D(a)$ denotes the spacing cost, distinct from the reference
floor $D$ in the table. Thus $P_0(x)-R_0(x)<1.329-S(a,b)$ on
$[a,b]$. The [score identity](knot-noise.md#risk-from-the-width-and-price-derivatives)
turns this bound into a way of using a single certificate at many
floors. If $P_0-R_0<K$ on $[d,D]$, then
$$
 (xP_0(x))'=\tfrac32(P_0(x)-R_0(x)),\qquad
 R_0(d)>\frac{\alpha-\tfrac32 K(D-d)}d-K .
$$
Indeed integrate the derivative backwards and use the bound once
more at $d$.

Through $1.08$ use §7. From $1.08$ to $1.09$ the preceding signed
bridge gives $P_0\ge2.331/1.09$ by feasibility, and
$S(1.08,1.09)>0.0406$. From $1.09$ to $1.12$ use $D=1.12$.
Take $K=1.329-0.0412$ up to $d=1.11$ and $K=1.329-0.0422$
thereafter, by §8. After multiplying by $d$ the desired comparison
is affine on each interval and holds at both endpoints.

**Bounding the derivative.** On $[a,b]=[1.12,1.125]$ we have
$P_0(d)\ge2.3697/b$ by feasibility. Set $w=1.05$,
$\beta=2-2/w^3$ and $C=w(1.329-S(a/w^2,b/w^2))$.
The rescaled area inequality gives $\beta v_0<R_0+C-P_0$. By the
[curvature inequality](knot-noise.md#curvature-along-rays-of-prices),
$$
 d R_0'(d)<3v_0-R_0
 <\frac3\beta\left[(1-\beta/3)R_0+C-2.3697/b\right].
$$
The last expression has slope $3/\beta-1$ in $R_0$ and value
below $-0.004$ at $R_0=0.826$ by the same checker. This proves
the second line. The curvature inequality
also gives strict decrease throughout $0<d\le0.91$ since §7 gives
$R_0(d)\ge0.83>d^2$ there.

### Conditioning on the bridge midpoint

**Computer-assisted.** Two half-windows in (8) give
$dP(d,p)\ge\alpha$ for each row. The rows below supply the low-price,
[exterior](#price-and-width-exclusions), [uniform](#a-lower-bound-inside-the-unresolved-region)
and [ordered-cut](#ordered-cuts-and-little-spare-length) tests.

| Floor $d$ | Price $p$ | Score $\alpha$ | $\theta$ | Normal cell width |
|---:|---:|---:|---:|---:|
| 1.16 | 0 | 2.407 | 0.87 | 1/6 |
| 1.17 | 0 | 2.415 | 0.87 | 1/6 |
| 1.02 | 0.5396 | 1.8893 | 0.5 | 1/6 |
| 1.532 | 0 | 2.705712 | 0.805 | 1/8 |
| 1.9 | 0 | 3.027 | 0.74 | 1/6 |
| 1.9 | 0.2 | 2.868 | 0.74 | 1/6 |
| 2.539 | 1.48 | 2.178 | 0.5 | 1/6 |

Independent AI agents reviewed the argument and the calculations.
No human has read this.

For a further lower bound in (8),
write $z=B_0(1)$ and $a=B_0(1/2)=(z+g)/2$, where $z,g$ are
independent standard normals. Conditional on them, the two half
windows have independent bridges. For each realisation of those
bridges, the full maximum $Z$ with the fresh normal integrated out
is convex in $(z,g)$, since each candidate at fixed time gives
a convex function of both coordinates. Contract $z$ and $g$
independently in convex order before using the conditional bridges.
Use the indicated normal grid, merging the positive atoms at or above
three at their mean rounded towards zero and reflecting. This contraction
also applies to the fresh normal in the piecewise linear part of the
continuation.

In the row at $d=1.532$ keep part of the quadratic term when
contracting $z$. With $g$ and both centred bridges fixed, each
candidate at time $U$ has $X_0=Uz+\text{constant}$. After removing
$0.3535z^2$ its value remains convex in $z$. Indeed the quadratic
coefficient before removing this term is
$$
 \frac{U^2}{1+U}+\theta(1-U)^2
 \ge U-1+2b-b^2(1+U)+\theta(1-U)^2>0.3535
$$
by completing squares with $b=0.62$, $\theta=0.805$. The piecewise
linear continuation remains convex. Hence the same subtraction
works for the maximum. Contract $z$ first, then $g$ as before.
Writing $\widehat z$ for the contracted normal gives an additional
$0.3535(1-E\widehat z^2)>0.0005305$ in (8). The checker uses the
target $2.7054$ and subtracts $2(0.000312)$ from the resulting
margin to certify $2.705712$, since $H\le2$.

On each half use the two independent directional bounds proved
above, applying association conditionally on the endpoints. This
gives four independent draws for a lower bound on the maximum,
because each of the two conditional maxima dominates the maximum
of its two independent directions in stochastic order. Keep all
three deterministic candidates $0,1/2,1$ in every comparison.

On a half beginning at $r=0$ or $1/2$ with starting ordinate $a_0$
and increment $\Delta$, the tilted extremum $(M,u)$ on a standard
unit bridge gives
$$
 U=r+u/2,\qquad
 X_0=a_0+sM/\sqrt2+(\Delta-sb/\sqrt2)u.
$$
Use eight binomial trials conditional on $u$. Compute the conditional
variance and covariance terms by the displayed affine formulas.
With $p_0=EU$ and $h=1+p_0$, use
$$
 EH^3\le h^3+(3+2p_0+r+1/2)\operatorname{Var}(U),\qquad
 E\sqrt U\ge\sqrt{r+\sigma^2/2}.
$$
The first follows by bounding $U-p_0$ from above in its third
central moment. The second follows by Jensen applied to the
Euclidean norm of $(\sqrt r,\sqrt{u/2})$, with $\sigma$ the
lower bound for $E\sqrt u$ on the unit bridge. The two sign
tests now require
$$
 s\left[y+(1-U)k+(1+2\theta)X_0-2\theta z-t(1+U)-\beta\right]\ge0
$$
at $u=0,1$ with $M=m_0$. The expression is increasing in $M$
and affine in $u$, with strictly positive coefficient of $sy$.
This verifies the direction over the entire state segment as before.

The [checker](../sim/homogeneous/check-half-bridge.py) uses the
[fixed-point calculation](../sim/homogeneous/check-half-bridge.cpp)
for the conditional polynomials. For every segment choose the best
of the three deterministic candidates at its midpoint and choose
a tilt separately for each of the four directions by the midpoint
test. Combine two independent draws at a time by retaining the
larger midpoint value, keeping the whole polynomial on that segment.
After each combination round the probabilities of winning down
and return the discarded mass to the chosen deterministic candidate.
This is legitimate by independent thinning on each winning event
because that deterministic candidate was always available. The
checker rounds to multiples of $10^{-11}$, using outward intervals
and charging any uncertainty $e$ in a linear coefficient by
$e(1+y^2)$. The Python driver compiles the C++ code with g++ and enables
undefined behaviour checks, including signed integer overflow.
The largest integer type used in C++ has 128 bits. The final
minimisations over the 80 state segments, including the two tails,
are exact rational tests. The price is common to all decisions
and is subtracted once from the minimum in the Python driver.

### Isotonic comparison at low prices

**Theorem (Computer-assisted).** In the same experiment,
$R(\delta,0)>0.828$ for $0<\delta\le1.17$. More generally
$R(\delta,\lambda)>0.8255>r_*$ whenever the floor and price
are both at most the entries in one column.

| Largest floor | 1.09 | 1.12 | 1.14 | 1.16 | 1.17 |
|:--|--:|--:|--:|--:|--:|
| Largest price | 0.105 | 0.07 | 0.03 | 0.016 | 0 |

The claims allow expected score deficits $o(L)$ at each fixed
tuning by the [local law](knot-noise.md#the-original-fit-with-data-chosen-width-and-price).
Independent AI agents checked the proofs and arithmetic. No
human has read this.

A large score forces some fitted cuts to be high above the
convex minorant, since projection of its increasing slope onto
the bins can only lose energy. The [height lemma](#paying-for-height-above-the-convex-minorant)
makes this quantitative. The [midpoint calculation](#conditioning-on-the-bridge-midpoint)
supplies a large enough score at the right endpoint. The derivative
identity then extends the comparison to the left.

**Proof.** Work with exact fits. Use $D$ for a reference floor,
$\alpha\le D P_0(D)$ for its zero-price certificate, and $x$ for
the actual floor. Suppose $x\in[a,b]\subseteq(0,D]$. If risk is
at most $0.8255$, then the limiting count per length exceeds
$0.358$ by [the count bound](bin-response.md#increasing-the-derivative-cost-on-long-bins).
At price $\lambda\le p$ a zero-price winner at $x$ is a competitor
losing at most $\lambda/x$ per length. Hence the limiting score
**before** the price deduction is at least
$$
 P_0(x)-p(1/x-0.358)\ge
 \frac{\alpha-\tfrac32 K(D-b)-p}{b}+0.358p=:Q.
$$
Here $1/D>0.358$ and we used the [score derivative](#zero-price-and-the-score-derivative)
with $P_0-R_0<K$ from $a$ to $D$. The resulting bound is
decreasing in $x$ since $\alpha-p>3KD/2$. For $p=0$ this
calculation works without the risk hypothesis.

Use four equal subdivisions of each indicated interval.
The first four rows use cap $c=0$. To verify the stronger
$0.83$ bounds in §7 repeat those four rows with respective prices
$0.095,0.065,0.025,0.01$ and replace $0.358$ by $0.352$ throughout the
score calculation, using the [count bound at risk $0.83$](bin-response.md#5-a-bound-on-the-number-of-bins).
In the last row free splitting bounds the widths by $2b$ on each subinterval $[a,b]$,
so the cap can be positive.

| Interval | $D$ | $\alpha$ | $p$ | $K$ | $c$ |
|:--|--:|--:|--:|--:|--:|
| $[1.05,1.09]$ | 1.09 | 2.331 | 0.105 | 1.329 | 0 |
| $[1.09,1.12]$ | 1.12 | 2.3664 | 0.07 | 1.329 | 0 |
| $[1.12,1.14]$ | 1.14 | 2.378 | 0.03 | 1.2868 | 0 |
| $[1.14,1.16]$ | 1.16 | 2.407 | 0.016 | 1.2868 | 0 |
| $[1.16,1.17]$ | 1.17 | 2.415 | 0 | 1.2868 | 0.15 |

The [signed bridge](../sim/homogeneous/check-signed-bridge.py)
uses $\theta=0.84$, eight trials and normal cells of width $1/6$
at $1.14$. The [two half-windows](../sim/homogeneous/check-half-bridge.py)
give the last two scores. For the last three rows §8 gives
$K=1.329-0.0422$ throughout the range in question.

In the notation of §8 write $C_0(a)$ for the spacing cost from
[three contacts](#the-cost-of-projecting-the-convex-minorant),
$V(a)=(2\rho/a)\sum_{i=1}^{32}C_{i\rho}(a)$ for the projection cost
with $\rho=1/32$, and $U_0=0$. The [checker](../sim/homogeneous/check-isotonic.py)
bounds the risk below on each piece by
$$
 Q-1.329+C_0(a)+
 \frac{a^2}{k+c}\left(Q-1.9935+V(a)-B_k/a\right)
 +\frac{k}{k+c}2a U_c(b).
$$
Indeed apply the height lemma with lower width $a$, cutoff $k=3.1$
and cap $c$, using §7 for both multiples of $E M_{1/2}$. Take
slope step $3/4$ for the contacts and $\tau=0.07$,
$q=1.425$ for the tail. The checker uses the lower sums of §8.
For the upper tail bound round square
roots up at scale $10^{18}$ and bound $e^{-x}$ by the reciprocal
of the degree 100 Taylor sum for $e^x$ at positive $x$.

The first four rows give more than the target on each piece,
a contradiction. Combining successive rows and using the signed
bridge through $1.05$ covers all smaller floors. The last row gives
more than $0.828$ on each piece. The stronger $0.83$ bounds
cover the smaller floors.

**Reproduction.** The [full check](knot-noise.md#how-to-recheck-the-calculation)
runs this list. To check individual bounds in the
[simulation directory](../sim/homogeneous/), run `python3 check-signed-bridge.py` and `python3 check-half-bridge.py`
for the score certificates, then `python3 check-isotonic.py` for
the height, projection and risk calculations. The latter checks
the numerical implications of the scores separately. For the
bounds in §11 also run `python3 check-count.py`, `python3 check-lag.py`,
`python3 check-jump-plateau.py` and
`python3 check-dilation.py`. These checks require Python assertions
to be enabled.

## 11. Dilating the selected partition

**Proposition (Paper).** For each fixed floor $\delta>0$ and price
$\lambda\ge0$, put $P=\lim_L E\max F/L$ for the centred fitting score
$F=N-B-2X-\lambda m$. For any partitions whose expected score deficits
are $o(L)$,
$$
 \liminf_{L\to\infty} E[B+N-\lambda m]/L\ \ge\ P/3. \tag{9}
$$
Here the heights are still the empirical bin means. The
[score identity](knot-noise.md#risk-from-the-width-and-price-derivatives)
and [strict floor derivative](knot-noise.md#strict-response-to-the-floor-and-the-price)
even give strictness. The following direct proof of the weak bound
lets us certify the ranges below independently of the stationary law.
An independent AI agent checked the argument. No human has read this.

To see that $P$ exists, concatenate optimisers on adjacent intervals.
Centred scores are additive and translation invariant in law. Their
expected maximum is superadditive and bounded above by $O_\delta(L)$.
For the noise bound, subdivide each bin of length $l$ into
$\lfloor l/\delta\rfloor$ equal pieces. This can only increase $N$.
Charge each piece to the $\delta$-cell in which it starts, with charge
at most the squared Brownian oscillation on that cell and the next
two divided by $\delta$. Starts are at least $\delta$ apart. For
$-2X-B$ use (3) with $u=2^{1/3}$. The limit is thus the supremum
over fixed block lengths $T\ge\delta$, by tiling and leaving one
terminal interval of length between $\delta$ and $T+\delta$.

Along a subsequence realising the liminf in (9) we may assume finite
limits $n,v,c,\mu$ for the expectations of $N,B,-2X,m$ per length.
Indeed $m\le L/\delta$, $N,B\ge0$, and the mean score per length
converges to $P=n-v+c-\lambda\mu$. An infinite liminf is trivial.
On the horizon $hL$, $h\ge1$, use Brownian motion $\sqrt h W(x/h)$
and multiply all cut positions by $h$. This keeps the partition
feasible. Taking expectations and limits gives
$$
 P\ge (n-\lambda\mu)/h-h^2v+\sqrt h\,c .
$$
There is equality at one, so the right derivative there is nonpositive.
Thus $c/2\le n-\lambda\mu+2v$, which gives (9). The derivative is of
the displayed elementary function alone. No regularity of the optimal
score in the floor or price is needed.

### Price and width exclusions

**Theorem (Computer-assisted).** Under the hypotheses of (9), the
limiting lower mean loss per length exceeds $0.8255>r_*$ whenever

* $0<\delta\le1.02$ at any price, or
* $\lambda\ge1.48$ at any floor.

The following table includes additional pairs. Each column allows all
smaller floors and all larger prices. An independent AI agent checked
the proof and the numerical inequalities. No human has read this.

| Largest floor | 0.94 | 1 | 1.05 | 1.09 | 1.2 | 1.3 | 1.7 | 1.8 | 1.9 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Least price | 0.90 | 1.10 | 1.20 | 1.26 | 1.31 | 1.35 | 1.37 | 1.38 | 1.40 |

| Largest floor | 2 | 2.1 | 2.2 | 2.3 | 2.4 | 2.5 | 2.546 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| Least price | 1.42 | 1.44 | 1.46 | 1.49 | 1.53 | 1.56 | 1.58 |

Suppose the limiting lower mean loss is at most $r=0.8255$.
On a subsequence realising it with $Em/L\to\mu$, the
[bin count inequality](bin-response.md#increasing-the-derivative-cost-on-long-bins)
and (9) give
$$
 \mu\ge\mu_0=0.358,\qquad P\le3(r-\lambda\mu).
$$
For a column $(d,p)$ the [checker](../sim/homogeneous/check-dilation.py)
tests (8) at $t=d^{3/2}$ with target $\alpha=3d(r-p\mu_0)$.
This gives a feasible competitor at any $\delta\le d$ with limiting
lower mean score per original length at least $\alpha/d$ at price
$p$. In fact it strictly exceeds this value because the checker gives
a positive uniform margin in (8) and $H\le2$. Its widths are at
least $d$, so at any $\lambda\ge p$ the score loses at most
$(\lambda-p)/d$ per length. Since $1/d<3\mu_0$ this contradicts
the displayed upper bound throughout the column. The
[wide-bin bound](bin-response.md#8-averaging-on-the-jump-plateaux)
covers the larger floors.

For the sharper exterior bounds use
[the three odd derivatives](bin-response.md#a-count-bound-using-three-odd-derivatives),
which give $\mu>0.3647$. At $d=2.539$ the
[half-window score](#conditioning-on-the-bridge-midpoint)
$2.178$ exceeds $3d(r-1.48\cdot0.3647)$. The same calculation
excludes every price from $1.48$ at any floor through $2.539$,
and the jump plateau bound already applies from $2.537$ on.

For $\delta\le0.94$, §7 already covers prices through $0.32$.
Between $0.32$ and $0.90$ use both upper bounds with the *same* bin
density. Give weight $w\in(0,1)$ to the
[area bound](#what-a-low-loss-would-force) with $0.83$ replaced
by $r$ and weight $1-w$ to (9). With $u>1$ and $k=3-2w$, this gives
$$
 \begin{aligned}
 P&\le kr+1.329wu-w(2-2/u^3)/(12\mu^2)-k\lambda\mu\\
  &\le kr+1.329wu-
      \big[9w(2-2/u^3)(k\lambda)^2/16\big]^{1/3}.
 \end{aligned}
$$
The second line follows by minimising the two charges over $\mu>0$.

For each subinterval $[a,b]$ the checker supplies $w,u$, a price
$p\in[a,b]$ and a target $\alpha$ for (8) at $d=0.94$. Except for
one terminal bin all competitor widths lie between $d$ and $2d$.
Hence its limiting lower score per length is at least
$(\alpha+(p-a)/2)/d$ at $a$ and $(\alpha-(b-p))/d$ at $b$.
The checker verifies that each exceeds the second line above by
cubing. The upper bound is convex in price. Using this same policy
throughout each interval, the finite-horizon expected score is affine
in price, so its liminf is at least the chord of the two lower bounds.
This rules out all intermediate prices.

**One competitor for the remaining narrow floors.** Let
$0.94\le\delta\le d=1.02$. Section 7 covers prices through $0.30$.
At $p=0.5396$ the half-window score is $\alpha=1.8893$. Its
partition is feasible throughout the floor interval. The widths
apart from the terminal bin lie in $[d,2d]$, so at any price
$\lambda$ we have
$$
 dP\ge \alpha+\min\{(p-\lambda)/2,p-\lambda\}.
$$
At $\lambda=0.838$ this lower bound exceeds
$3d(r-0.3647\lambda)$, and from there on it decreases more slowly.

On each remaining price interval use the preceding combined upper
bound, allowing $w=1$ and replacing $1.329$ by $1.329-S$.

| Interval | $w$ | $u$ | $x$ | $S$ |
|:--|--:|--:|--:|--:|
| $[0.30,0.5396]$ | 1 | 1.055 | 0.84 | 0.015 |
| $[0.5396,0.838]$ | 0.4622 | 1.2986 | 0.53 | 0.004 |

Indeed $\delta/u^2\ge x$ and the [spacing cost](#both-costs-at-zero-price)
$D(x)>S$ by [the area checker](../sim/homogeneous/check-area.py).
This part of the cost only uses a lower bound on the widths, so it
applies at positive prices as well. The dilation checker compares the
bounds at both endpoints of each row by cubing. The lower bound is
affine on each row and the upper bound convex. This proves the claim
on the full interval, including the meeting price.

### A lower bound inside the unresolved region

**Theorem (Computer-assisted).** In the unit-slope experiment, for
every fixed $\delta>0$ and every price $\lambda\ge p$, the limiting
lower mean loss per length strictly exceeds the corresponding $r$.
Expected score deficits $o(L)$ are allowed.

| Least price $p$ | Risk $r$ | Reference width $d$ |
|---:|---:|---:|
| 0 | 0.58871 | 1.532 |
| 0.25 | 0.608 | 1.7 |
| 0.5 | 0.6512 | 1.9 |
| 0.8 | 0.703 | 2.2 |
| 1 | 0.740 | 2.3 |
| 1.35 | 0.795 | 2.5 |
| 1.6 | 0.834 | 2.568 |
| 1.7 | 0.844 | 2.6 |
| 1.8 | 0.860 | 2.654 |
| 2 | 0.884 | 2.75 |

The [attained minimum](knot-noise.md#hindsight-over-all-widths-and-prices)
therefore satisfies
$$
 K_*>0.58871>\tfrac23 r_*,\qquad K_*>2.47\,C,
$$
where $C<0.238192$ by [recursive hull contacts](brownian-constant.md#3m-following-one-chain-of-hull-contacts).
The [arithmetic check](../sim/constc/bound.py) uses $2.47(0.238192)<0.58871$.
Thus even hindsight choice of both tuning parameters leaves a
strict gap to the oracle placing cuts by true loss. The comparison
with equal bins remains open. An independent AI agent checked the
proof and the numerical implications. No human has read this.

**Proof.** Argue by contradiction at limiting lower risk at most $r$.
For $\delta\le d$ repeat the preceding price test at $(d,p)$ with
$\mu_0=(1.8988121-r)/2.943$, using the
[count bound](bin-response.md#a-count-bound-using-three-odd-derivatives).
The [checker](../sim/homogeneous/check-dilation.py) verifies
$1/d<3\mu_0$ and, for $p>0$, (8) with positive margin at
$\alpha=3d(r-p\mu_0)$. The row at $p=0$ uses the
[half-window certificate](#conditioning-on-the-bridge-midpoint)
at $d=1.532$ with $\alpha=2.705712>3dr=2.70571116$. As in the price
test, the score drops by at most $(\lambda-p)/d$ per length when
this same competitor is used at price $\lambda$.

For $\delta\ge d$ the [continuous test](bin-response.md#9-a-continuous-test-across-the-cuts)
gives rows two and four. Once those rows are established, apply the
[score of a split](bin-response.md#using-the-score-of-a-split) for
rows one and three respectively.
The [lag test](bin-response.md#7-a-lag-shorter-than-every-bin) gives
the next two, at every price.

**Changing the reference width.** For the last four rows set
$d_0=2.537$ and use the [jump plateau bound](bin-response.md#8-averaging-on-the-jump-plateaux)
in units of $d$ instead of $d_0$. Keep all filter parameters fixed
in those units. Put
$$
 A(d)=d^3/12-(d^{3/2}-4.1036)^2/6 .
$$
For every $d\ge d_0$ and $\delta\ge d$ this yields
$$
 dR(\delta,\lambda)>0.8256d_0+A(d)-A(d_0).
$$
Indeed in the [scalar test over lengths](bin-response.md#checking-all-lengths)
only $A(d)$ and the subtracted charge
$K=E(2.533-d^{3/2}-\sqrt{6V}Z)_+^2/(2h)$ depend on the slope.
The charge decreases with $d$, and the same strict bound at $d_0$
holds for every rescaled bin length $l\ge1$. This is why changes in
the width distribution do not affect the calculation. The checker
verifies that the right side exceeds $dr$ in each row.

### Ordered cuts and little spare length

**Theorem (Computer-assisted).** For every fixed floor $d>0$ and
price $\lambda\ge0$ let $\mu$ be the limiting count per unit length
for empirical heights and expected fitting deficit $o(L)$. Then
$$
 R(d,\lambda)\le0.8255\quad\Longrightarrow\quad
 0.3647<\mu<0.962/d.
$$
Thus any counterexample must leave more than $3.8\%$ of the horizon
after assigning the minimum width to each bin. At $d=1.9$ the
remaining fraction $e=1-d\mu$ must exceed $0.045$ at every price
and $0.046$ at price zero. More precisely at that floor,
$$
 1.9 R(1.9,\lambda) >
 3.027-\lambda e-\min\{0.7153+16.14e,\ 0.9545+12.758e\}.
$$
The lower bound on $\mu$ is the
[count bound](bin-response.md#a-count-bound-using-three-odd-derivatives).
For the upper bound the idea is that tightly packed cuts can only
move in order. We bound how much score they can earn from the noise
and compare with a feasible strategy that leaves more room.

An independent AI agent checked the proof and arithmetic. No human has read this.

**Proof.** We first give a bound at any floor $d>0$. In
floor-one units write $t=d^{3/2}$ and use $L$ for the rescaled
horizon. For $\theta>0$ put
$$
 q=2,\quad K=1.845,\quad b=\theta^2 q(q-1)/2,\qquad
 C=\frac{\theta}{24}+\frac{\log K}{\theta}.
$$
Here $P,R,\mu$ are in the original units and $e=1-d\mu$.
Let $V$ have the law of the sum of an independent $N(0,1/4)$
and a gamma variable of shape two and rate $2(t+1)$. For any real $y$,
$$
 d(P-R+\lambda\mu)
 \le 2t[(1-e)C+e(b/\theta+y)+E(V-y)_+]+3e/8-t^2(1+2e)/6 .
 \tag{10}
$$

**The ramps.** At fixed count $m$ the cuts have positions $i+s_i$
where $0\le s_1\le\dots\le s_{m-1}\le L-m$. Let $U_\pi$ be the
[unit ramp sum](knot-tilt.md#upper-bound-after-removing-the-noise-squares).
For each deterministic partition its variance is $m/12$, and (4)
there bounds the variance of a difference by $\sum_i|s_i-s'_i|$.
We will use this comparison after exponentiation to control the
search on the whole horizon.

For centred Gaussian processes $G,H$ on a finite set, if each
increment variance of $H$ dominates that of $G$, then
$$
 E\max_i e^{G_i-EG_i^2/2}\le E\max_i e^{H_i-EH_i^2/2}.
$$
Indeed approximate the maximum by the $p$-norm $f$ for $p>1$.
Interpolate the Gaussian covariance linearly with derivative
$D=\operatorname{Cov} H-\operatorname{Cov} G$, subtracting half
the current variance in each exponential. Writing $z$ for the
resulting exponential vector, Gaussian integration by parts gives
derivative $\tfrac12 E\sum_{ij}D_{ij}z_i z_j f_{ij}(z)$ for
$E f(z)$. Homogeneity gives $\sum_j z_j f_{ij}=0$ and $f_{ij}\le0$
off the diagonal. Replacing $D_{ij}$ by
$D_{ij}-(D_{ii}+D_{jj})/2$ therefore proves nonnegativity. One can
regularise both covariances by the same positive diagonal and
pass to the limit by Gaussian domination. Send $p$ to infinity.
Continuous processes on compact sets follow by increasing finite nets.

Apply this to $G=\theta U_\pi$ and
$H=\theta\sum_i B_i(s_i)$ for independent standard Brownian motions.
Define
$$
 Y_i(u)=\exp(\theta B_i(u)-\theta^2u/2),\quad M_0(v)=1,\qquad
 M_i(v)=\max_{0\le u\le v}Y_i(u)M_{i-1}(u).
$$
The right side of the comparison is $E M_{m-1}(L-m)$.

**A bound on the ordered maximum.** We prove
$E M_k(v)\le A K^k e^{bv}$ for a constant $A$ independent of
$k,v$. For $k=0$ this holds with $A\ge1$. For $k\ge1$ each
observation time must be at least the preceding one, and the times
may depend on the entire path. To keep track of successive running
maxima put $L_0=0$ and introduce the nonnegative processes
$$
 L_i=\log M_i,\qquad X_i=L_i-L_{i-1}-\log Y_i,\quad 1\le i\le k.
$$
Each $L_i$ is continuous and nondecreasing, with increases supported
on $X_i=0$. In particular
$$
 dX_i=-\theta\,dB_i+\theta^2\,dv/2+dL_i-dL_{i-1}.
$$

We need a smooth function $f\ge1$ on $[0,\infty)^k$ satisfying
$$
 \sum_{i=1}^k(f_{ii}+f_i)\le q(q-1)(f-1),\qquad
 f_i-f_{i+1}\le0\text{ on }X_i=0\ (i<k),\qquad
 f_k+f\le0\text{ on }X_k=0 . \tag{11}
$$
Indeed Itô's formula makes
$$
 e^{-bv} M_k(v)f(X(v))+ b\int_0^v e^{-bu}M_k(u)\,du
$$
a nonnegative local supermartingale. The last two inequalities
in (11) make all the terms in $dL_i$ nonpositive. Thus its
expectation is at most $f(0)$. Drop the integral and use $f\ge1$ to get
$e^{-bv}E M_k(v)\le f(0)$ at each $v$.

For a polynomial $Q(x,y)$ write subscripts for partial derivatives.
The [checker](../sim/homogeneous/check-dilation.py) supplies one with
$Q_x(1,0)-Q(1,0)\ge1$ satisfying on the whole unit square
$$
 \begin{aligned}
 Q&\ge0,\qquad Q_y(x,1)\ge0,\\
 x^2 Q_{xx}+y^2 Q_{yy}+2yQ_y&\le q(q-1)Q,\\
 Q_x(x,y)&\le K[Q_x(1,x)-Q(1,x)-x Q_y(1,x)].
 \end{aligned} \tag{12}
$$
For $z_i=e^{-X_i}$, $z_{k+1}=0$, $P_i=\prod_{j=i+1}^k z_j$, set
$$
 f(X)=1+\sum_{i=1}^k K^{k-i}P_i Q(z_i,z_{i+1}).
$$
It has $f(0)\le A K^k$ with $A=1+Q(1,0)+Q(1,1)/(K-1)$. The operator
$\partial_{X_i}^2+\partial_{X_i}$ becomes
$z_i^2\partial_{z_i}^2$, so the differential bound in (12)
works termwise. The choice $z_{k+1}=0$ makes the terms in the
second variable vanish in the last differential inequality.

On the face $X_i=0$ for $i<k$ the operator
$\partial_{X_i}-\partial_{X_{i+1}}$ cancels on terms before
$i-1$. The term at $i-1$ if present contributes a nonpositive
multiple of $Q_y(z_{i-1},1)$. The terms at $i,i+1$ together give
$K^{k-i-1}P_i$ times
$$
 Q_x(x,y)-K[Q_x(1,x)-Q(1,x)-xQ_y(1,x)]
$$
at $(x,y)=(z_{i+1},z_{i+2})$. This is nonpositive by (12). On
$X_k=0$, $\partial_{X_k}+1$ similarly leaves at most
$1+Q(1,0)-Q_x(1,0)\le0$. This proves (11).
The polynomial has degree at most twelve in each variable.
The checker gives its integer coefficients in the monomial basis
and tests the inequalities in (12) by nonnegative Bernstein
coefficients at degree 26 in each variable. The coefficient
of $x^j$ at index $i$ is $\binom{i}{j}/\binom{26}{j}$.

We have bounded at fixed $m$ the expected supremum of
$\exp(\theta U_\pi-m\theta C-b(L-m))$ by $A$.
Sum over $1\le m\le L$ and use Jensen. Even at a random count,
$$
 E U_\pi\le C E m+(b/\theta) E(L-m)+\log(AL)/\theta .
$$

**Between the ramps.** On each bin $[a,c]$ of length $1+s$
the remainder of $-X$ after removing the unit ramps is
$$
 \int_{a+1/2}^{c-1/2}\big[W(x)-(W(a)+W(c))/2\big]\,dx .
$$
This follows by integration by parts. The bias sum $B$ satisfies
$B=L/12+(L-m)/6+\sum(s^2/4+s^3/12)$. Keep the cubic term.
Since $ts^2/12\ge s/4-3/(16t)$, subtract $(t+1)s/4$
in the integrand and add $3/(16t)$ per unit gap length.
Extend $W$ to the line. After the subtraction the integrand is
at most
$$
 \frac12\sum_{\pm}\sup_{v\ge0}
 \left[W(x)-W(x\pm(1/2+v))-(t+1)v/2\right].
$$
At each fixed $x$ this has the law of $V$, by independence of
the two half lines and the Brownian drift formula. Charge $y$
on the gaps, then pay the positive excess everywhere.
This bounds $E(-X-tB)$ by the ramp estimate plus
$(y+3/(16t))E(L-m)+L E(V-y)_+-t[L/12+E(L-m)/6]$.
The unpriced score minus the loss is $2t(-X-tB)$.
Divide by length and pass to the limit using the
[mean count law](knot-noise.md#the-original-fit-with-data-chosen-width-and-price)
to prove (10).

**The normal and gamma terms.** Use $y=1.19$. Lower $t+1$
to any $0<\tau\le t+1$, which can only increase $V$ in stochastic
order. Conditioning on the normal term gives
$$
 E(V-y)_+\le
 \tfrac12\varphi(2y)+(1/\tau-y)\bar\Phi(2y)
 +e^{-2\tau y+\tau^2/2}[(y-\tau/2+1/\tau)\bar\Phi(\tau-2y)
                      +\tfrac12\varphi(\tau-2y)] .
$$
Indeed the mean excess of the gamma term over $a\ge0$ after
the change of rate is $e^{-2\tau a}(a+1/\tau)$.
For all the choices below $2\tau y-\tau^2/2>0$.
Use the [normal integrals](../sim/homogeneous/check-bin-response.py)
from (8), reflecting negative arguments. For $v>0$ the reciprocal
of the degree 32 Taylor sum for $e^v$ bounds $e^{-v}$ above.
This also gives $\log K<0.61248$.

**All widths.** Suppose $R\le0.8255$. By the
[width exclusions](#price-and-width-exclusions) it suffices to consider
$1.02\le d\le2.537$. If $0\le e\le0.038$, (10) at $\theta=2.73$
gives
$$
 P(d,\lambda)+\lambda\mu
 \le 0.8255+2\sqrt d[(1-e)C+e(b/\theta+y)+E(V-y)_+]
        +\frac{3e}{8d}-\frac{d^2(1+2e)}6 .
 \tag{13}
$$
In each of the 26 intervals in the [checker](../sim/homogeneous/check-dilation.py)
write $D$ for the right endpoint. Divide the interval into panels
$[a,c]$ of width $0.001$. Use $c$ in $\sqrt d$ and $a$ in the last
two terms. For the gamma rate take $\tau$ equal to $1+a^{3/2}$
rounded down to a multiple of $1/200$ and capped at $4.7$.
The expression is affine in $e$, so test both endpoints.
Let $\alpha$ be $D$ times the largest resulting upper bound in the
interval.

The checker verifies (8) at floor $D$, price zero and target
$\alpha$ with a strictly positive margin, retaining only actions
with $0.962\,E H\ge1$. The expected length $E H$ for a given
action is independent of the state and endpoint. Increasing the
price to $\lambda$ and lowering the target to $\alpha-0.962\lambda$
changes the conditional expectation before maximising by
$\lambda(0.962\,E H-1)\ge0$. The same margin remains, so the
target can even be increased by half the margin since $H\le2$.
Lowering the floor preserves feasibility. Thus
$$
 P(d,\lambda)+\lambda\mu
 \ge P(D,\lambda)+\lambda\mu
 >\alpha/D+\lambda(\mu-0.962/D)\ge\alpha/D,
$$
contradicting (13).

**At width $1.9$.** Use $2.61896<t<2.61897$ and $\tau=3.61896$,
giving $E(V-y)_+<0.010895$. At $\theta=2.6,2$ the checker bounds
the right of (10) strictly by the two affine functions in the theorem,
testing each at zero and one. For each
[midpoint score](#conditioning-on-the-bridge-midpoint) $(p,\alpha)$
at this floor the competitor widths give
$dP(d,\lambda)\ge\alpha+\min\{(p-\lambda)/2,p-\lambda\}$.
Taking $p=0$ proves the displayed risk bound, and at zero price
$e\le0.046$ would give $R>0.8255$.

For $e\le0.045$ and $R\le0.8255$, (10) would give
$dP(d,\lambda)+0.955\lambda<d(0.8255)+0.7153+16.14(0.045)$.
Use $p=0$ on $[0,0.12]$ and $p=0.2$ on $[0.12,0.9]$.
The lower bound for the left side is concave in price on each
interval and already exceeds the right side at both ends.
From $0.9$ on, (9) gives $dP\le3[d(0.8255)-0.955\lambda]$,
which is below the second competitor at $0.9$ and falls faster.

**Data-chosen parameters (Computer-assisted).** Let $s_L\ge0$ be
deterministic with $s_L=o(L)$. With probability tending to one,
simultaneously for all feasible Brownian fits with score deficit
at most $s_L$ and realised loss per length at most $0.8255$, the
same count restrictions hold with $m/L$ in place of $\mu$. Here
the floor and price can be chosen from the whole parameter space
after seeing the path.

Indeed the [compact restriction](knot-noise.md#hindsight-over-all-widths-and-prices)
puts all these fits in one deterministic box with probability tending
to one. In that box the [simultaneous convergence](knot-noise.md#convergence-of-the-realised-averages)
gives errors tending to zero in probability for both loss and count
per length. Violations with errors tending to zero would have a
convergent subsequence of parameters. Continuity of $R,\mu$ and
closedness of the violation conditions would contradict the theorem
at the limit. An independent AI agent checked this deduction from the
computer-assisted bounds. No human has read this.

### How unequal the widths must be

**Theorem (Computer-assisted).** In the unit-slope experiment suppose
$R(d,\lambda)\le0.8255$. Let $l$ be the length of the fitted bin at
zero under the [stationary law](knot-noise.md#looking-from-a-uniform-location)
and $\mu=E(1/l)$. Then
$$
 \min_{A\ge0} E\big|1-A/l\big|>0.027. \tag{14}
$$
This is mean absolute deviation from the best single width, divided
by the mean width, with bins counted equally. In particular, even
using the best width after seeing the fit,
$$
 \Pr\left\{\min_{A\ge0}\sum_I\bigl\lvert |I|-A\bigr\rvert>0.027L\right\}\to1
$$
for fits with empirical heights and expected score deficits $o(L)$.
Also $n=E[(\Delta W_I/l)^2]$, the
stationary noise per length, satisfies
$$
 R\le r_*\quad\Longrightarrow\quad n<\mu-0.00060. \tag{15}
$$
Thus a comparison allowing some negative excess noise would still
suffice. The sign of the excess remains open.

An independent AI agent checked the three lemmas below and the
comparison with (13), including the arithmetic in the
[checker](../sim/homogeneous/check-displacement.py).
An independent AI agent also checked the median argument for (15).
No human has read this.

The idea is to compare the cuts with an arithmetic progression of
any spacing $A$. The displacements can now move both ways, extending the
[ordered comparison](#ordered-cuts-and-little-spare-length). We bound their search by
iterating a Brownian maximum on the line. A single exponential tent
attains the worst ratio for one iteration.

#### A signed displacement bound

**Lemma (Paper).** Fix $b>|u|$, let $c(x)=b|x|+ux$ and define
$$
 \kappa=1+4b,\qquad \nu_z=\tfrac12+\sqrt{\tfrac14+2z},\qquad
 w_z=\frac{\nu_z-1}{\nu_z-1+\kappa}.
$$
With $\nu=\nu_z$ and $w=w_z$ write
$$
 J(z)=\frac{\nu}{\nu-1}\left(1+\frac w{\kappa-1}\right)
 +\frac{\nu}{(\kappa-1)(\nu+\kappa-1)}
 \left(1-\frac{w(\kappa-1)}{2\kappa-1}\right),\qquad
 K=\frac{(b-u)J(b+u)+(b+u)J(b-u)}{2b}.
$$
For independent two-sided Brownian motions $B_i$ put
$Y_i(x)=\exp(B_i(x)-|x|/2)$. With $s_0=0$ and arbitrary fixed $s_m$,
$$
 E\sup_{s_1,\dots,s_{m-1}\in\mathbb R}
 \exp\left(-\sum_{i=1}^m c(s_i-s_{i-1})\right)
 \prod_{i=1}^{m-1}Y_i(s_i)\le K^{m-1}. \tag{16}
$$

**Proof.** Start with $F_0(x)=\exp(-c(x))$, then apply
$$
 T F(x)=\sup_y e^{-c(x-y)}Y(y)F(y)
$$
using the next independent $Y_i$ each time. Every resulting function
has $F(x)\ge e^{-c(x-y)}F(y)$ for all $x,y$. In particular its
integral is at least $F(s_m)\int F_0$.
For each deterministic nonnegative integrable $F$ satisfying this
inequality, we claim $E\int TF\le K\int F$, with equality for $F_0$.

Assume equality for $F_0$ temporarily. It holds for every translated
multiple because tilting the law by $Y(p)$ gives
$Y(p+\cdot)/Y(p)$ the original law of $Y$. Indeed the logarithmic
increments retain their Brownian covariance, and the shift of their
means by the covariance with $B(p)$ leaves drift $-|\cdot|/2$.
Approximate $F$ increasingly by finite maxima of such tents, using
the heights $F(y)$ at a countable dense set of centres. The displayed
inequality gives continuity or $F\equiv0$. For each finite maximum
remove tents dominated by another and process the rest in increasing
order of centre. If $G$ is the previous maximum and $H$ the new
tent then $\min(G,H)$ is a single tent. To the left of the rightmost
old centre, $H$ is below the old tent at that centre, by comparison
of their heights there and the common left slope of the logarithms.
From that centre on, $G$ is a single decreasing exponential that
crosses $H$ between the centres. This proves the assertion.
Now $T$ preserves maxima and $T(\min(G,H))\le\min(TG,TH)$.
Integration and subtraction of the single-tent equality prove the
claim by induction and monotone convergence. Iteration also proves
finiteness and (16).

To calculate the ratio for $F_0$, on $x\ge0$ divide $TF_0(x)$ by
$F_0(x)$. The result is
$$
 \sup_{y\in\mathbb R} Y(y)\exp(-2b\,\mathrm{dist}(y,[0,x])).
$$
Average with $x$ an independent exponential time of rate $z=b+u$.
Before zero and after $x$ the additional log maxima above the two
endpoints are independent exponentials $A_-,A_+$ of rate $\kappa$
by the Brownian drift formula. They are independent of the middle
path. On $[0,x]$ let $M$ be the maximum of $\log Y$ and $D$ its
drop from the maximum to the endpoint. They are independent
exponentials of rates $\nu_z$ and $\nu_z-1$. Indeed at fixed time
$t$ their density on $m,h>0$ is
$$
 e^{-(m-h)/2-t/8}\frac{2(m+h)}{\sqrt{2\pi t^3}}
 e^{-(m+h)^2/(2t)}
$$
by reflection and a drift change. Mixing against $ze^{-zt}$ and
using the Brownian first-passage Laplace transform gives
$2z\exp(-\nu_z m-(\nu_z-1)h)$ as claimed.

The ratio averaged over this half-line is therefore
$E\max(e^{A_-},e^H)$ for $H=M+(A_+-D)_+$.
The positive part is zero with probability $1-w_z$ and otherwise
exponential of rate $\kappa$, independently of $M$. Integrating out
$A_-$ gives $E[e^H+e^{-(\kappa-1)H}/(\kappa-1)]=J(z)$.
The other half-line uses $z=b-u$. The two halves of $F_0$ have
masses proportional to $(b+u)^{-1},(b-u)^{-1}$, giving $K$.

#### Ramps on short and long bins

**Lemma (Paper).** On an interval $I=[p,q]$ of length $h$ define
$f_I(x)=\operatorname{mid}_I-x$ if $h\le1$. Otherwise keep
the ramp $1/2-(x-p)$ on its left half-unit and
$(q-x)-1/2$ on its right half-unit, setting it to zero in the middle.
Concatenate these functions to get $f_\pi$. For any two partitions
of $[0,D]$ with the same count $m$, with respective endpoints
$x_i,x_i'$ in increasing order,
$$
 \|f_\pi\|^2\le m/12,\qquad
 \|f_\pi-f_{\pi'}\|^2\le\sum_{i=1}^{m-1}|x_i-x_i'|. \tag{17}
$$
There is no minimum width in this lemma.

**Proof.** Each bin contributes $\min(h,1)^3/12$ to the norm
squared. For the difference, first charge $1/2$ on each part of
each bin outside its overlap with the bin of equal index in the
other partition. At points of differing index this charges one,
no more than the number of endpoint displacements crossing there.
The squared difference there is at most $2f_\pi^2+2f_{\pi'}^2$.
The unused amounts $1/2-2f_I^2$ pay for all equal-index overlaps
as follows.

For a nonempty overlap $O$, interpolate the two sets of endpoints
linearly in time $t\in[0,1]$. At each point of $O$ the ramp is
continuous and piecewise linear in $t$. While the interpolated
interval is short, the derivative is the average of the two
endpoint velocities. Its square is at most their mean square.
On a long interval each velocity applies only on its corresponding
half-unit. For a given endpoint let $\delta$ be its absolute
displacement. For that endpoint orient time so that the distance
to the overlap is $t\delta$. The length of $O$ in a short interval
is at most $(1-t\delta)_+$, and the part of $O$ in the corresponding
end of a long interval has length at most $(1/2-t\delta)_+$.
By Jensen in time, the contribution of this endpoint to the squared
difference on $O$ is thus at most
$$
 \frac{\delta^2}{2}\int_0^1(1-t\delta)_+\,dt .
$$
Its unmatched tail has length $\delta$. The integral of $1/2-2f_I^2$
there is at least $\delta^2-2\delta^3/3$ for $\delta\le1$.
On a short interval the difference from this lower bound is
$\delta(1-h)(1+h-2\delta)/2\ge0$. On a long interval the absolute
ramp on the first unit from either end is no greater than on a unit
bin. For $\delta\ge1$ the integral is at least $\delta/2-1/6$
by the norm bound. Both bounds cover the displayed contribution,
which equals $\delta^2/2-\delta^3/4$ up through one and
$\delta/4$ thereafter. Tails used at the two ends are disjoint.
This proves (17).

#### Score bound at any reference width

**Lemma (Paper).** For $A>0$ put $e=1-A\mu$, $V=E|1-A/l|$, $t=A^{3/2}$ and
$C=\theta/24+\log(K)/\theta$ with $\theta>0$.
As in (10) let $T(t)=E(Y-y)_+$ where $Y$ is the sum of independent
$N(0,1/4)$ and gamma of shape two and rate $2(t+1)$. Then
$$
 \frac{P-R+\lambda\mu}{2\sqrt A}
 \le (1-e)C+\theta(bV+ue)
  +\frac{V+e}{2}\left(y+\frac{3}{16t}\right)
  +T(t)-\frac{t(1+2e)}{12}. \tag{18}
$$

**Proof.** In units of $A$, let $D=L/A$, write $h_i=x_i-x_{i-1}$
for bin lengths and $s_i=x_i-i$. Apply the
[exponential Gaussian comparison](#ordered-cuts-and-little-spare-length)
to $\theta\int f_\pi\,dW$ for fixed count on the rescaled horizon,
using (17). Compare with $\sum_{i=1}^{m-1}B_i(\theta^2 s_i)$.
Include the deterministic log weight
$-\theta^2\sum_i c(h_i-1)$ on both sides, which does not alter
the interpolation proof. The expected maximum exponential,
after subtracting half the variance from each log, is at most
$K^{m-1}$ by (16) with last argument $\theta^2(D-m)$.
Compact approximation is valid by integration by parts on the
ramps and continuity in the endpoints with widths at least $d/A$.
Subtract $m\log K$ as well and sum over at most $1+L/d$ counts.
Taking logs and using Jensen gives for any selected partition
$$
 E\int f_\pi\,dW
 \le C E m+\theta E\sum_i c(h_i-1)+O_{d,\theta}(\log(2+L)).
$$

Only the bins longer than one leave a remainder in $-X$.
On them apply [the same gap estimate as in (10)](#ordered-cuts-and-little-spare-length).
Indeed $B=D/12+(D-m)/6+\sum(s^2/4+s^3/12)$ where now
$s=h_i-1$ on each bin. For $s\le0$ the summand is nonnegative.
For $s>0$ the remaining Brownian area is the integral of
$W(x)-(W(x_i)+W(x_{i-1}))/2$ on the middle gap of length $s$.
Subtracting $t(s^2/4+s^3/12)$ bounds it by the integral there
of the drift supremum used in (10), plus $3s/(16t)$. Charge $y$
on the gaps, then pay the positive excess over the entire horizon.
The expected total gap length divided by $D$ tends to $(V+e)/2$,
since $\sum(h_i-1)_+=(\sum|h_i-1|+D-m)/2$ and
$E\sum|h_i-1|/D\to V$ by the stationary law applied to the
bounded continuous function $|1-A/l|$ for $l\ge d$.
Converting $-X-tB$ back to score minus risk gives (18).

#### Checking the comparison

Assume $R\le0.8255$. Recall that
$1.02<d<2.537$, $\lambda<1.48$, $\mu>0.3647$, $d\mu<0.962$.
Use
$$
 a=1/\mu,\quad z=a^{3/2},\quad r=0.962,\quad p=1-r,\quad
 \rho=\min(r,2.537/a),\quad D=\rho a.
$$
In particular $0.925<\rho\le r$, $D>d$, and $\rho<r$ implies
$z>4$. Put $y=1.19$ in (18). Use the competitor from
[(13)](#ordered-cuts-and-little-spare-length) at the right endpoint of
the verified interval containing $D$. It gives
$$
 \frac{P+\lambda\mu-0.8255}{2\sqrt a}
 \ge \sqrt\rho\,[H+T(\rho^{3/2}z)]
 +\frac{3p}{16\rho z}
 -\frac{z\rho^2(1+2p)}{12}
 -\frac{0.74}{z}(r/\rho-1), \tag{19}
$$
where
$$
 H=r\left(2.73/24+\log(1.845)/2.73\right)
    +p(2.73+y)>0.4742.
$$
Indeed for each $D$ the verified zero-price target per original
length dominates the right side of (13) there at spare fraction
$p$. With $D'\ge D$ the right endpoint of the verified interval,
the competitor loses at most $r\lambda/D'\le r\lambda/D$
per length at price $\lambda$,
since every retained action had $r E H_{\rm action}\ge1$,
and the same competitor is feasible at $d$. Adding $\lambda\mu$
leaves the displayed price correction. This use of the target
does not assume a count at floor $D$.

Suppose $V\le v=0.027$ for some $A$. Then $|e|\le v$ and
$\gamma=A/a=1-e$. Use (18) with
$$
 b=1.8,\qquad u=-0.013,\qquad \theta=2.5 .
$$
After multiplying its right side by $\sqrt\gamma$, the first
three terms excluding the $3/(16t)$ payment are at most
$$
 \sqrt\gamma(\alpha+\beta e),\qquad
 \alpha=C+\theta b v+yv/2,\qquad
 \beta=y/2+\theta u-C.
$$
Here $\log K$ lies between $0.56089$ and $0.56091$,
so $\alpha<0.466096$, $0.2339<\beta<0.234$ and
$|\beta-\alpha/2|<0.001$.
By $\sqrt\gamma\le1-e/2$ the product is at most
$\alpha+(\beta-\alpha/2)^2/(2\beta)<0.46610$.
For example the logarithm checks follow by enclosing each square
root in $K$ to $10^{-8}$ by squaring, then bounding the exponential
of the stated limits between its degree 12 Taylor sum and that sum
plus twice the next term. The same check gives $H>0.4742$.

To compare the tails let $T_\infty=E(N-y)_+$ for $N\sim N(0,1/4)$.
The lower Mills bound $\bar\Phi(x)\ge x\varphi(x)/(1+x^2)$ gives
$T_\infty\le\varphi(2y)/(2+8y^2)<0.002$.
The function $T(t)$ is convex as a function of $1/(1+t)$ by
scaling a fixed gamma variable. Interpolate it at $\gamma^{3/2}z$
between $\rho^{3/2}z$ and infinity. As
$\sqrt q/(1+q^{3/2}z)$ decreases for $q\ge\rho$,
$$
 \sqrt\gamma\,T(\gamma^{3/2}z)
 \le \sqrt\rho\,T(\rho^{3/2}z)+0.002(\sqrt\gamma-\sqrt\rho).
$$

Thus (19) exceeds the upper bound from (18) unless the following
quantity is nonpositive,
$$
 \sqrt\rho\,(0.4742+0.002)-0.46610-0.002\sqrt\gamma
 +\frac1z\left[\frac{3p}{16\rho}
   -0.74(r/\rho-1)-\frac{3(v+e)}{32\gamma}\right]
 +\frac z{12}[\gamma^2(1+2e)-\rho^2(1+2p)] .
$$
If $\rho<r$ this decreases as $\rho$ increases to $r$, since
the two positive parts of the derivative are at most
$0.4762/(2\sqrt{0.925})$ and $0.74/(4\cdot0.925^2)$,
whereas the negative part has magnitude at least
$4\cdot0.925/6$. At $\rho=r$, use
$\sqrt r>0.9808$, $\sqrt\gamma<1.014$ and
$\gamma^2(1+2e)\ge1-3v^2-2v^3$. The quantity exceeds
$$
 -0.00108+0.00220/z+0.000166z>0
$$
by the arithmetic-geometric mean inequality. This contradiction
establishes (14), since $V$ is continuous in $A$ and at least
$|1-A\mu|$.

The finite-horizon statement follows from the two-uniform-locations
proof of [convergence of the realised averages](knot-noise.md#convergence-of-the-realised-averages),
applied to $|1-A/l|$. On compact sets of $A$ the Lipschitz bound
$1/d$ gives simultaneous convergence in probability. Larger $A$
can be discarded using $|1-Am/L|$ and $m/L\to\mu>0$.
The same extension on compact parameter boxes gives the
[data-chosen version](#ordered-cuts-and-little-spare-length)
for fits of deficit at most a deterministic $o(L)$ and realised
loss at most $0.8255$ per length, by continuity and compactness
as there.

**Width cost.** Weight the law of $l$ by $1/(\mu l)$ to give
equal weight per bin and write $E_b$ for the resulting expectation.
The mean is $a=1/\mu$. Split this law at a median into halves,
splitting any atom there as needed. If the conditional means are
$a-h$ and $a+h$, then $h$ is the mean absolute deviation from
the median. By (14), $h/a>v$. Jensen on each half gives
$$
 E_b l^3\ge a^3+3ah^2>a^3(1+3v^2).
$$
Thus the cost of width and count alone satisfies
$$
 E(l^2/12+1/l)=\mu(1+E_b l^3/12)
 >\mu+\frac{1+3v^2}{12\mu^2}
 \ge r_*(1+3v^2)^{1/3}>0.826083 .
$$
The last two steps minimise in $\mu$ and use $r_*^3=9/16$.
Since $R=E(l^2/12)+n$, this proves (15). It also gives
$n<\mu-0.00058$ under the weaker hypothesis $R\le0.8255$.

**Consequence for the pooled fit (Computer-assisted).** If
$R(d,\lambda)\le r_*$, take the original winner $\pi$ and its
[nondecreasing coarsening](knot-stein.md#the-cost-of-pooling-downward-jumps)
$\nu$. Use $D$ for the number of cuts removed and $c$ from
[the strict pooling bound](knot-stein.md#strictness-of-the-pooling-cost-on-long-intervals).
Then
$$
 \limsup_{L\to\infty} L^{-1}E[N_\nu-m_\nu+cD]<-0.00060.
$$
Indeed the exterior exclusions give $d>1$, so subtract the
pooling cost from (15) using convergence of the original
counts and noise. Thus a possible noise saving must survive
paying for every downward jump. This consequence has had no
independent AI review. No human has read this.

### Simpler problems where the loss is larger

Choosing the cuts by the fit changes both the bias and the noise, and the [noise can change either way](knot-stein.md#noise-on-three-minimum-widths-with-moving-endpoints). It matters how much the two add to. In simpler problems the loss is proved to be larger than $C_{\rm fix}$:

| Simpler problem | Status |
|:--|:--|
| The fitted cuts with heights refitted on new data. A [uniform gap](knot-noise.md#a-uniform-gap-for-independent-refitting), even for data-chosen prices and widths | Lean, [`Free.Refit.fresh_mean`](../lean/HaarRisk/KnotFresh.lean) |
| [Prunings of one fixed tree](knot-stein.md#selection-from-a-fixed-tree). On a straight line the excess over $C_{\rm fix}$ has a [cubic lower bound](knot-stein.md#how-much-width-cost-must-remain), with the right exponent | Lean, [`SplitTree.tree_cubic`](../lean/HaarRisk/KnotPruning.lean), [`midpoint_sharpness`](../lean/HaarRisk/KnotSandwich.lean) |
| [Subexponentially many trees](knot-stein.md#choosing-a-tree-on-the-same-data) on the same data. The free fit [does better than exponentially many](knot-stein.md#why-preassigned-trees-miss-the-free-optimum) | Lean, [`Many.brownian_many`](../lean/HaarRisk/KnotBrownian.lean), [`ListGap.tree_comparison`](../lean/HaarRisk/KnotListGap.lean) |
| [Three equal bins or two with a free cut](knot-stein.md#three-bins-against-a-free-cut-on-a-fixed-span) on a fixed span | Computer-assisted |

For the free fit itself there are only partial bounds: [a bound from outside the fit](gap-analytic.md#1-a-pathwise-bound-from-adjacent-merges) (Lean, [`Free.exterior_mean`](../lean/HaarRisk/KnotExterior.lean)), and on paper [pooling of downward jumps](knot-stein.md#the-cost-of-pooling-downward-jumps)
and [a given number of bins](knot-tilt.md#many-movable-knots-near-the-largest-count).

### Where to resume

The [entry](../entries/width-and-price.md) summarises the comparison.
Use the [verification commands](knot-noise.md#how-to-recheck-the-calculation)
to recheck the numerical work. Here is how the current argument fits
together.

| Step | What it uses | Status |
|:--|:--|:--|
| Reduce the infimum to a minimum | [Stationary cuts](knot-noise.md#the-original-fit-with-data-chosen-width-and-price) and [attainment](knot-noise.md#hindsight-over-all-widths-and-prices) | **Paper**. A strict comparison at every fixed pair would suffice. |
| Exclude widths and prices outside the remaining rectangle | [Dilation](#price-and-width-exclusions), [count](bin-response.md#a-count-bound-using-three-odd-derivatives) and [jump plateaux](bin-response.md#8-averaging-on-the-jump-plateaux) | **Computer-assisted**. The [isotonic comparison](#isotonic-comparison-at-low-prices) and [ordered cuts](#ordered-cuts-and-little-spare-length) further restrict possible failures. |
| Bound risk inside the rectangle | [Half-window scores](#conditioning-on-the-bridge-midpoint) and dilation for smaller widths, [continuous](bin-response.md#9-a-continuous-test-across-the-cuts), [lag](bin-response.md#7-a-lag-shorter-than-every-bin) and plateau tests for larger widths | **Computer-assisted**. The [price-dependent bounds](#a-lower-bound-inside-the-unresolved-region) fall short of $r_*$ at low prices. |
| Cover every remaining pair above $r_*$ | [Finite windows](knot-noise.md#finite-windows-with-unknown-endpoints) and a [sufficient finite test](knot-noise.md#a-finite-test-with-a-converse) | **Conjecture**. The test has a paper proof. A successful cover is missing. |

The full run checks each input separately. In particular,
[check-dilation.py](../sim/homogeneous/check-dilation.py) uses score
bounds supplied by [check-half-bridge.py](../sim/homogeneous/check-half-bridge.py)
and count bounds from [check-count.py](../sim/homogeneous/check-count.py).
Running the dilation checker alone tests only the implications of those
inputs. The [reproduction list](#isotonic-comparison-at-low-prices)
also includes the separate signed bridge, isotonic, lag and jump plateau
calculations.

The separate [global comparison](global-risk.md) is **Simulation**.
Replaying its scores checks the statistical decision. The deterministic
argument above uses no random samples.

Start with $\delta=1.9$ and $\lambda=0$. The
[split test](bin-response.md#using-the-score-of-a-split)
gives $R>0.65377$ here. Optimising only the filters in the unpaired
[continuous test](bin-response.md#9-a-continuous-test-across-the-cuts)
cannot push its bound above $0.6781$. The [ordered-cut bound](#ordered-cuts-and-little-spare-length)
rules out spare length of at most $4.6\%$. It remains to control the loss
at more widely spaced cuts.

A [cell calculation](knot-noise.md#a-one-sided-test-using-the-minimum-in-each-cell)
at this pair gives a lower test with an explicit time
correction. Its two long-run scores can be bounded separately.
Start with the [sufficient numerical targets](knot-noise.md#what-remains-to-certify)
and the [duration matrices](knot-noise.md#keeping-the-best-split-inside-each-group)
for the upper score. The [direct pressure tests](knot-noise.md#a-lower-confidence-bound-for-the-continuous-score)
clear the comparison at this tuning (**Simulation**) using the
continuous score for the lower bound. Both deterministic
bounds are open. The [one-cell vector comparison](knot-noise.md#bounding-the-mean-with-a-finite-list-of-vectors)
is an alternative with a [sharp size estimate](knot-noise.md#averaging-several-next-vectors)
for the averaged upper bound.

Prioritise the original loss. The [noise excess changes sign with
the span](knot-stein.md#noise-on-three-minimum-widths-with-moving-endpoints),
so a sign argument must use how the fit chooses its outer cuts.
The [local pooling inequality](knot-stein.md#a-local-test-using-the-lowest-selected-cut)
can use the same four cuts as the triple comparisons. In the
[comparison with free endpoints](knot-noise.md#trying-the-pooled-loss-against-unknown-endpoints)
(**Simulation**) full pooling loses ground on all four grids.
Start with the [integration task](knot-noise.md#what-remains-to-certify)
before adding a second loss to the calculation.

The [radius-six calculation](knot-noise.md#resuming-the-radius-six-calculation)
has a [map of the local checks](knot-noise.md#proof-dependencies) and
[a list of open tasks](knot-noise.md#what-remains-to-certify). It
has bounds for [small losses](knot-noise.md#paths-close-to-the-minimum-loss)
and [large peaks](knot-noise.md#how-often-a-large-loss-is-forced).
The [four lattices](knot-noise.md#why-moving-the-cuts-alone-cannot-suffice)
show why a common list and fixed-count score comparisons still leave
too much freedom. [Three bins against two at a new cut](knot-noise.md#one-new-cut-in-place-of-two)
strictly improves the bound over a common list with no score test.
The [lattice comparison](knot-noise.md#testing-three-consecutive-bins-against-two-on-the-lattice)
suggests requiring every triple to beat both two-bin and three-bin
replacements. On some paths this [crosses the benchmark](knot-noise.md#when-the-two-tests-require-different-cuts)
even though each test alone allows a cheaper list. The [sum over 32
levels](knot-noise.md#how-much-do-crossings-contribute) also credits
gains on paths that stay on one side of the benchmark. The
[total increment ceiling](knot-noise.md#what-the-total-increment-can-certify)
shows why the heights at the interior cuts matter. [Keeping two
increments](knot-noise.md#two-increments-at-a-common-cut) gives a
mean bound for a common list and probabilities through level 20.
The [combined sum](knot-noise.md#other-disjoint-paths-and-the-combined-sum)
adds score contributions at all 32 levels. The [phase bounds](knot-noise.md#how-high-the-score-tests-must-reach)
show why the two-bin test needs to contribute above level seven.
For [neighbouring triples](knot-noise.md#sharing-two-bins-between-neighbouring-triples),
sharing both bins reverses the decision on a set of positive
probability at each of the 32 levels, even with agreement on the
cut nearest zero. The [first-level probability bound](knot-noise.md#an-explicit-crossing-at-the-first-level)
is very small. The [second triple on each side](knot-noise.md#the-second-triple-can-change-all-32-decisions-at-once)
can change all 32 levels on one path. The [bridge test](knot-noise.md#where-the-two-bin-test-can-still-win) uses these
heights and [excludes almost rigid lists](knot-noise.md#overlapping-triples-in-narrow-strips)
on a positive fraction of paths. At very low central loss, the
[single-cut moves](knot-noise.md#which-very-cheap-lists-pass-both-tests)
force rigidity in the limit even with the full range of outer
widths. For the [stationary fit](knot-noise.md#very-low-loss-for-the-stationary-fit)
those moves and the three-to-two tests give a stronger lower-tail
bound than in a fixed window. Bounding the mean of the
[joint minimum](knot-noise.md#testing-every-triple) remains open.
The [extension comparison](knot-noise.md#a-movable-dip-with-a-choice-of-replies)
covers levels 4 through 32. Its [height conditions](knot-noise.md#how-much-a-dip-can-certify)
exclude too much probability to reach the target. The
[six-level crossing](knot-noise.md#crossing-several-levels-with-one-dip)
gives a [sufficient probability for one expected level](knot-noise.md#what-remains-to-certify).
For adjacent triples sharing the same cuts, account for the
[cost of exact grouping](knot-noise.md#the-number-of-histories-needed-for-exact-grouping)
when integrating the comparison.
The [fixed refinement test](knot-noise.md#refine-only-the-affordable-continuations)
clears the equal-bin benchmark using unrounded loss at $d=1.9$ and
price zero (**Simulation**). Its count endpoint is below eight.
The [paired analysis](knot-noise.md#comparing-the-two-tests-on-each-path)
estimates how often the two-bin test contributes on those paths.
A bound at this pair would still leave the other widths and prices to check.
