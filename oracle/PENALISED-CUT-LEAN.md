# Brownian differentiation by common cuts

The [local model](PENALISED-LOCAL-LEAN.md) defines the tilted minimum $M_n(q)$,
its mean per unit length in the limit $H(q)$, and the perspective $J(q)$.
Fix a slope $\theta$ and price $p$. All the following Lean declarations are in
OracleCount.Penalised.Local. The horizon $n$ is an integer, and cuts are real.

## What is proved

| Result | Hypotheses |
|---|---|
| [finite_deriv](lean/Penalised/Agreement.lean) | For each real slope and price, almost surely simultaneously for all integer horizons, the true and surrogate minima are differentiable at zero. Every active tiling has integrated squared loss equal to their common derivative. |
| [optimal_loss_measurable and mean_deriv](lean/Penalised/CommonCut.lean) | Any almost surely optimal choice has a.e. measurable loss. For $p\ge0$, the derivative at zero of the finite **mean** minimum equals its expected loss. |
| [common_cut_deriv and common_cut_loss](lean/Penalised/CommonCut.lean) | For $p\ge0$, one positive-probability forcing block implies differentiability of both $J$ and $H$ at zero, and convergence of expected exact-fit loss per unit length to $H'(0)$. [mean_loss_limit](lean/Penalised/Loss.lean) then covers measurable losses of sublinear-error fits. |
| [optimal_three_knots and localizes_of_scale](lean/Penalised/Localize.lean) | The deterministic tube estimate holds for every optimal tiling under the explicit bounds below. |
| [deriv_of_peak_mass](lean/Penalised/Localize.lean) | At a sufficient scale, positive probability of the closed tent event implies the limiting derivative exists. |
| [brownian_peak, brownian_deriv and brownian_loss_limit](lean/Penalised/BrownianPeak.lean) | Positive peak probability, limiting differentiability and expected-loss convergence for every real slope and nonnegative price. |

**Limiting theorem.** Fix $\theta\in\mathbb R$, $p\ge0$. Let $L_n$ denote
the integrated loss of any almost surely optimal tiling at zero tilt. Then
$$
\lim_{n\to\infty}\frac{\mathbb E L_n}{n}
=\lim_{n\to\infty}\frac1n\left.\frac{d}{dq}\mathbb E M_n(q)\right|_{q=0}
=H'(0)=J'(0).
$$
The equalities are proved by **brownian_loss_limit**, **mean_derivative_limit**
and **brownian_deriv**. The same mean-loss limit holds for a.e. measurable
losses with deterministic optimisation error $o(n)$ by **brownian_near_loss_limit**.
These are Brownian local results. The empirical histogram limit requires
a separate localisation argument.

## Finite intervals and ties

For $r>0$ let $h_r(x)=\min(\max(x,0),r)$. The [bridge decomposition](lean/Penalised/Bridge.lean)
splits $W$ into $Xh_r$ and an independent residual, where $X=W(r)/r$ has a density.
For fixed residual the [best fitted score](lean/Penalised/Probe.lean) is convex in $X$.
[Sections](lean/Penalised/Sections.lean) proves almost everywhere differentiability
by local Lipschitz continuity and Rademacher's theorem, then uses Fubini.
At a differentiability point, all active scores have the same derivative.
Intersect the full-measure events for positive rational $r$.

On the finite union of two tilings' endpoints, differences of two rational
hinges in the last gap isolate the rightmost point. [Direction](lean/Penalised/Direction.lean)
removes one endpoint at a time. The active linear responses agree on every
direction vanishing at zero. Testing with $W(x)-W(0)-\theta x^2/2$ now gives
equal losses. [Active](lean/Penalised/Active.lean) uses compactness to transfer this
agreement to the derivative of the minimum. No unique list of knots is needed.

## Why four intervals suffice

For each window use the surrogate minimum
$S_n(q)=(1-q)M_n(\theta/(1-q),p/(1-q),0)$.
The surrogate has the same derivative at zero as the tilted minimum, and
its cuts maximise an ordinary rescaled fitted score. Take the four intervals

$$
[0,n+2],\quad [0,n+1],\quad [1,n+2],\quad [1,n+1].
$$

If each admits an optimum through the same physical cut, exchanging the two
sides gives $S_{02}-S_{01}-S_{12}+S_{11}=0$, with subscripts in the order
above. [Cut](lean/Penalised/Cut.lean) proves this identity. A common cut for all
$|q|\le1/4$ cancels the same combination of difference quotients. Taking
expectations turns it into a second difference in horizon by stationarity.

Write $u_n(q)=\mathbb E[(S_n(q)-S_n(0))/q]$. Then for $0<|q|\le1/4$,

$$
\frac{J(q)-J(0)}q=u_1(q)-u_0(q)+
\sum_{n\ge0}\big(u_{n+2}(q)-2u_{n+1}(q)+u_n(q)\big).
$$

[Increment](lean/Penalised/Increment.lean) telescopes and takes Cesàro averages.
[Series](lean/Penalised/Series.lean) passes through the series by dominated convergence.
Here the domination comes from [independent Brownian blocks](lean/Penalised/Blocks.lean),
[geometric failure probabilities](lean/Penalised/Marks.lean), a
[fourth moment](lean/Penalised/Fourth.lean) and the [rare-event estimate](lean/Penalised/Rare.lean).
A cubic polynomial times a geometric factor is summable. This avoids
selecting successive random cuts or differentiating at random horizons.

## Deterministic three-knot localisation

Write $P(x)=\max(3/2-|x-6|,0)$. Let $p\ge0$, $0<r\le1/32$, $0<\varepsilon\le1/64$
and $M>0$ satisfy
$$
 |\theta|\le M\varepsilon/144,\qquad
 224\varepsilon+\frac{8p}{M^2}<\frac r2 .
$$
Suppose $-1\le u$, $u+12\le n$, and for some $K\in\mathbb R$ a continuous path $W$
satisfies
$$
 \left|\frac{W(u+t)-K}{M}-P(t)\right|\le\varepsilon
 \quad(1\le t\le11).
$$

**[optimal_three_knots](lean/Penalised/Localize.lean).** For every $|q|\le1/4$,
every optimum of the untilted cost at slope $\theta/(1-q)$ and price $p/(1-q)$
has three consecutive knots $a,x,b$ with
$$
 |a-(u+4.5)|\le r,\qquad |x-(u+6)|\le r,\qquad |b-(u+7.5)|\le r .
$$
This is the rescaled fit used in the surrogate comparison. The knots may depend
on the tilt and the optimiser. The tube alone gives localisation. The additional
cone condition pins the middle knot exactly.

**Proof in Lean.**

1. [Rescale](lean/Penalised/Rescale.lean) removes an affine term from the
   observation and divides by $M$. In local coordinates the new path is
   $y(u+t)=(W(u+t)-K)/M+\theta t^2/(2M(1-q))$. The tilt and drift bounds
   give a tube of radius $\delta=2\varepsilon$ around $P$. Maximising the
   score amounts to maximising the sum of $(\Delta y)^2/h$ over bins of width
   $h$, less $P_* = p/((1-q)M^2)$ per bin.
2. [Clip](lean/Penalised/Clip.lean) cuts near $u+2,u+10$, moving each
   boundary by at most one to respect minimum width. [Splitting](lean/Penalised/Energy.lean)
   cannot decrease raw energy. Every strictly interior cut comes from the
   original fit, even when one long bin spans the whole block.
3. [ThreeKnots](lean/Penalised/ThreeKnots.lean) keeps the exterior pieces
   and inserts a four-bin trial through the three corners. The comparison
   charges at most six extra prices, two for clipping and four for the trial.
   [Tube](lean/Penalised/Tube.lean) bounds the change of each bin's energy by
   $8\delta$. The clipped interior has length at most ten, so the two fits
   together cost at most $112\delta$ in energy error.
4. The exact trial earns 3. [Kink](lean/Penalised/Kink.lean) proves that
   missing any corner loses at least $r/2$ by isolating a radius-$r$ interval
   inside the bin that crosses it. This contradicts
   $112\delta+6P_*\le224\varepsilon+8p/M^2<r/2$.
   [Consecutive](lean/Penalised/Consecutive.lean) uses $1.5+2r<2$ and the
   minimum width to exclude intervening knots.

**[localizes_of_scale](lean/Penalised/Localize.lean)** supplies a convenient
sufficient choice for every slope and nonnegative price,
$$
 0<\varepsilon\le r/1024,\qquad
 M\ge\max\{1,144|\theta|/\varepsilon,\sqrt{64p/r}\}.
$$
These constants are conservative. The proof does not optimise them.

## Positive probability of the Brownian peak

**[brownian_peak](lean/Penalised/BrownianPeak.lean).** Fix any $\varepsilon>0$
and $0<r\le1/4$. For every sufficiently large $M$, a Brownian increment
path $b$ on $[0,12]$ has positive probability to satisfy both
$$
\sup_{0\le x\le12}|b(x)/M-P(x)|\le\varepsilon,\qquad
\exists\,|\tau-6|\le r,\quad
(b(\tau)-b(x))/M\ge|\tau-x|/2\quad (|x-6|\le r).
$$
Here $P(x)=\max(3/2-|x-6|,0)$. The probability bound may depend on $M$.

### From one-sided survival to separated candidates

[Survival](lean/Penalised/Survival.lean) proves for $0<\delta\le1$ that
$$
\Pr\{W(s)<0\text{ for every }\delta\le s\le1\}^2\ge c\delta
$$
for a constant $c>0$. Require $W(\delta)<-\sqrt\delta$ and the subsequent
unit-time maximum increment to be less than $\sqrt\delta$. The two events
are independent. Scaling gives the first a constant probability, and
reflection and a normal density lower bound give the second probability
at least a constant times $\sqrt\delta$.

For a deterministic $t\in[5,7]$ let $E_t$ be the event that $W(t)>W(x)$
whenever $\delta\le |t-x|\le1$. [Outward](lean/Penalised/Outward.lean) proves
that the increments going left and right from $t$ are independent unit
Brownian paths. Thus $\Pr(E_t)\ge c\delta$.

Set $\eta=\min(\varepsilon,r)/4$. At level $n$ take $\delta=\eta/(n+1)$ and
$t_i=6+2i\delta$ for $0\le i\le n$. The candidate events are disjoint,
since each would require its point to be strictly higher than the other.
Their probabilities sum to at least $c\eta$.

### Truncate once, then translate

[Candidates](lean/Penalised/Candidates.lean) chooses one $A\ge0$ with
$\Pr\{\sup_{[0,12]}|W|>A\}<c\eta/2$, using continuity on a compact interval.
Truncating the **union** leaves total mass at least $c\eta/2$ at every level.
No independence of this band event from the candidate events is needed.

At candidate $t$ add $M P_t$ to the path, where $P_t(x)=\max(3/2-|x-t|,0)$.
With $h_s(x)=\min(\max(x,0),s)$ one has, for $x\ge0$,
$$
M P_t(x)=-M h_{t-3/2}(x)+2M h_t(x)-M h_{t+3/2}(x).
$$
[Translate](lean/Penalised/Translate.lean) disintegrates along the independent
Gaussian endpoint and bridge residual. Translating by $m h_s$ for $4\le s\le8$,
$|m|\le B$, retains a probability factor at least $\exp(-AB-4B^2)$ on
events with $|W(s)|\le A$. [Raise](lean/Penalised/Raise.lean) applies this
three times, enlarging the band for intermediate paths. The resulting
factor $d>0$ is uniform over candidate times and grid levels for fixed $A,M$.

[The translated path](lean/Penalised/Cone.lean), recentered at zero and divided
by $M$, lies within $2A/M+2\eta$ of $P$, hence within $\varepsilon$ once
$M\ge4A/\varepsilon$. Outside the hole $|x-t|\le\delta$ the original path
already favours $t$ in the relevant window. The added tent supplies the cone.

### Remove the hole

[peak_grid_sum](lean/Penalised/PeakGrid.lean) needs only the aggregate
candidate lower bound $dc\eta/2$. The punctured cone events remain disjoint
at each level. Allowing their witness to vary over the compact clock gives
a decreasing family of closed events. Continuity of probability from above
and compactness of the possible witnesses give a single point satisfying
the full cone. This last step does not condition on a random maximum.

[Peak](lean/Penalised/Peak.lean) controls the drift for all $|q|\le1/4$.
[Pin](lean/Penalised/Pin.lean) gives a normalised score gain of at least
$|\tau-x|/3$ if the localised middle knot $x$ differs from the cone point.
[Template](lean/Penalised/Template.lean) handles the affine recentering for
all four windows. Taking $r=1/32$ and $\varepsilon=1/32768$ and then a
sufficiently large $M$ supplies the forcing event for every fixed slope
and nonnegative price.

## Check

    lake build Penalised
    lake env lean oracle/lean/PenalisedPeakCheck.lean
    lake env lean oracle/lean/PenalisedKnotsCheck.lean
    lake env lean oracle/lean/PenalisedCutCheck.lean
    lake env lean oracle/lean/PenalisedLocalCheck.lean
    lake env lean oracle/lean/PenalisedCheck.lean

The [peak audit](lean/PenalisedPeakCheck.lean) prints the final theorems and checks the flat, free special case.
The [localisation audit](lean/PenalisedKnotsCheck.lean) checks two concrete examples.
The [common-cut audit](lean/PenalisedCutCheck.lean) prints definitions and hypotheses
alongside the transitive axiom dependencies.
