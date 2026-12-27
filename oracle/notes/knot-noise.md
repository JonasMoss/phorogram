# How much noise comes from moving the knots?

In the [unit-slope Brownian model](homogeneous-gap.md), the troublesome
point $(\delta,\lambda)=(1.58,0.24)$ is a difficulty for a proof
bound. It need not minimise actual risk. Here is a way to measure
what is going on there, with separate results for finite lattices,
single splits and the unrestricted continuous problem.

[Hindsight over widths and prices](#hindsight-over-all-widths-and-prices)
gives the same long-interval risk as the best fixed pair. This minimum
is attained. A strict comparison with equal bins at every fixed pair
would therefore give a uniform gap. The [score derivatives](#risk-from-the-width-and-price-derivatives)
give a strict lower bound for risk. The [curvature inequality](#curvature-along-rays-of-prices)
forces the bias to exceed a third of the risk at any minimiser.

The [independent refit](#a-uniform-gap-for-independent-refitting) has a strict
gap at all floors and prices. Reusing the data increases the mean noise
[over a range of floors and prices](knot-tilt.md#positive-excess-at-the-penalised-count).
Its effect at the target tuning is still open.

A [longer-block statistical test](knot-test.md) now gives a finite-sample one-sided confidence bound at this point, conditional on the sampling and arithmetic assumptions there.

## The comparison

Observe $dY=x\,dx+dW$ on $[0,L]$. Maximise
$\sum_I(\Delta Y_I)^2/l_I-\lambda m$ over partitions with $m$ bins of
lengths $l_I\ge\delta$. Write $B=\sum l_I^3/12$ and
$N=\sum (\Delta W_I)^2/l_I$. Integrated squared error is exactly $B+N$.
Freeze the fitted knots and refit heights with independent noise.
Conditional on the knots, expected loss becomes $B+m$. So define
$K_L=E[(N-m)/L]$. The [comparison proof](knot-tilt.md) also shows that
using equal bins **on the original data at the selected count** instead
of the baseline $m$ changes the expected noise per length by at most
$O_\delta(\sqrt{\log L/L})$.

With $x=m/L$ and $r_*=3/(2\sqrt[3]6)$, the following identity separates
three contributions to the observed gap.
$$
 \frac{B+N}{L}-r_*=
 \underbrace{x+1/(12x^2)-r_*}_{\text{count}}+
 \underbrace{B/L-1/(12x^2)}_{\text{unequal widths}}+
 \underbrace{(N-m)/L}_{\text{reuse of noise}} .
$$
Only the first two terms have an automatic nonnegative sign.

## A uniform gap for independent refitting

**Theorem (Lean).** In the unit-slope experiment with continuous
Brownian paths and measurable evaluations, there are absolute $c,A>0$
such that for $L\ge A$, on one measurable event of probability at
least $1-A/L$,
$$
 B+m+e_L\ \ge\ (r_*+c)L
$$
simultaneously for **every** feasible partition, $0<\delta\le L$
and $\lambda\ge0$. Here $e_L$ is the global penalised score deficit.
For any such choice, even with floor and price chosen from the data,
$$
 E(B+m)+E e_L\ \ge\ (r_*+c)(L-A).
$$
The expectation bound allows infinite expectations and requires $B+m$
to be measurable. [`Free.Refit.independent` and `Free.Refit.independent_mean`](../lean/HaarRisk/KnotRefit.lean)
prove these statements for the conditional cost $B+m$.
For a second Brownian path $V$ on a separate probability space,
[`Free.Refit.fresh` and `Free.Refit.fresh_mean`](../lean/HaarRisk/KnotFresh.lean)
identify $B+m$ with the expected loss of fitting the heights using
$V$ at the frozen cuts and prove the bound for the iterated expectation.
Each bin contributes one unit of noise because the variance of its
increment equals its length. No human has read this.

For the original fit, assume integrability of the loss, $N-m$ and
the fitting deficit. [`Free.Refit.reuse_mean`](../lean/HaarRisk/KnotFresh.lean)
gives the finite bound
$$
 E(B+N)+E e_L\ \ge\ (r_*+c)(L-A)+E(N-m).
$$

**Corollary (Paper).** Independent refitting has a strict asymptotic
gap in expectation if $Ee_L=o(L)$. For $e_L=o_P(L)$, the conditional
risk $(B+m)/L$ exceeds $r_*+c'$ with probability tending to one for
every $0<c'<c$. For the original fit at fixed parameters and
$Ee_L=o(L)$,
$$
 R(\delta,\lambda)\ge r_*+c+\liminf_L K_L.
$$
To approach $r_*$, some fits would have to save a strictly positive
amount of noise per unit length by reusing the data. No human has read this corollary.

**Proof.** For reference width $d>0$ use the [three peaks](knot-stein.md#three-peaks-force-a-movable-cut)
with block length $26d$ and peak height 12. Here $d$ is independent
of the actual floor. The success tests use only the path in their
own block and are independent, with a common lower probability
$p_d>0$. Call a width good if it lies in $[0.96d,1.04d]$.

Suppose every bin meeting the interior of a successful block in
positive length is good. Its first two windows cannot both contain
cuts. Such cuts would be between $7.375d$ and $7.625d$ apart.
Seven good widths are too short and eight are too long.

In the coordinates of the block let $x$ be a missed centre. Take the
left endpoint of the bin containing $x-1.1d$ and the right endpoint
of the bin containing $x+1.1d$. Each retained endpoint is between
$1.1d$ and $2.14d$ from $x$. All cut ordinates between them, including
the endpoints, have magnitude at most one in the centred path.
At most six bins contribute, giving fitted energy at most
$24/(0.96d)=25/d$. Replace all intermediate cuts by $x$. Both new
widths exceed the floor, and there were at least two bins before the
change. The price cannot increase. The new energy is at least
$2(12-2)^2/(3d)$, so the score improves by at least $1/d$
([`Free.Refit.improve`](../lean/HaarRisk/KnotRefitBlock.lean)).

The changes preserve all cuts in the other blocks. A bad bin of
length $l$ can meet at most $2+l/(26d)$ blocks. For the number
$S_L$ of successes [`Free.Refit.count`](../lean/HaarRisk/KnotRefitCount.lean)
therefore gives
$$
 26d S_L\le 26d^2 e_L+\sum_{l_I\ \mathrm{bad}}(l_I+52d).
$$
Set $g_z(l)=(l-z)^2(l+2z)/12$ and $G_z=\sum_I g_z(l_I)$.
For $0.98d<z<1.02d$ every bad width satisfies
$g_z(l)\ge d^2(l+2z)/30000$. Consequently
$$
 26d S_L\le M_d(e_L+G_z),\qquad
 M_d=\max(26d^2,2400000/d^2,3000).
$$
With $n=\lfloor L/(26d)\rfloor\ge1$, Chebyshev gives
$S_L\ge p_dn/2$ except with probability at most $4/(p_d^2n)$.
Since $L\le52dn$, this gives $e_L+G_z\ge p_d L/(4M_d)$.
At $z=d=6^{1/3}$ the [width identity](knot-tilt.md#what-to-measure)
is $G_z=B+m-r_*L$. Enlarge $A$ to absorb the exception probability
and integrate the bound on the good event.

### Unequal widths and spare length

**Theorem (Lean).** In the same setting, fix any compact
$K\subset(0,\infty)$. There are $c_K,A_K>0$ such that for $L\ge A_K$
the following inequalities hold simultaneously for every positive floor,
nonnegative price and feasible partition outside an exceptional set
of outer probability at most $A_K/L$.
$$
 \begin{aligned}
 G_z/L &\ge c_K-e_L/L &&\text{for all }z\in K,\\
 B/L-(L/m)^2/12 &\ge c_K-e_L/L &&\text{if }L/m\in K,\\
 1-m\delta/L &\ge c_K-e_L/L &&\text{if }\delta\in K .
 \end{aligned}
$$
See [`Free.Refit.compact`](../lean/HaarRisk/KnotRefitProb.lean) and
[`Free.Refit.holds_band` and `Free.Refit.jensen_eq`](../lean/HaarRisk/KnotRefitWidth.lean).
No human has read this.

**Proof.** Use a finite cover by intervals $(0.98d,1.02d)$ and take
a union bound. The first inequality follows from the preceding count.
At $z=L/m$, $G_z=B-Lz^2/12$. When $\delta$ is in the interval,
a bad feasible width has $l>1.04d$ and $l+52d\le3000(l-\delta)$.
Summing $l-\delta$ gives the spare length $L-m\delta$.

The last bound matters when applying the [many-cut noise
comparison](knot-tilt.md#many-movable-knots-near-the-largest-count).
That result concerns small positive spare length per bin. Neither
argument locates its threshold relative to the typical penalised count.

## The original fit with data-chosen width and price

**Theorem (Paper).** In the unit-slope Brownian experiment let
$K=[a,b]\times[0,p]$ with $0<a\le b<\infty$, $0\le p<\infty$.
There are continuous functions $b_0,n_0,m_0$ of the two parameters,
with $R=b_0+n_0$. For every measurable choice of $(d,\lambda)\in K$
and feasible partition on the observed path with expected score
deficit $Ee_L=o(L)$,
$$
 E\left\|(B,N,m)/L-(b_0,n_0,m_0)(d,\lambda)\right\|\to0 .
 \tag{A}
$$
In particular the expected realised loss per length differs from
$E R(d,\lambda)$ by $o(1)$. The infimum of realised loss per length
over all exact fits in this box converges in $L^1$ to
$\min_K R$. This concerns the Brownian model. The passage to
sample histograms with adaptive tuning is a separate question.

For fixed parameters, the limiting law at a uniform location is
that of a stationary partition of a two-sided Brownian path, locally
optimal between any two of its cuts. If $I$ is its bin containing
zero, $l=|I|$ and $V=\Delta W_I/l$, then
$$
 (b_0,n_0,m_0)=E(l^2/12,V^2,1/l).
 \tag{L}
$$
Every finite consecutive vector of cuts and intervening noise
increments has a joint density. In particular for any $\eta_L\downarrow0$
the expected length fraction in bins with width at most $d+\eta_L$,
or with an absolute jump of fitted height at the right cut at most
$\eta_L$, tends to zero under the hypotheses of (A). Ignore the
terminal bin in the jump test. At zero price the same holds for
widths at least $2d-\eta_L$.

An independent AI agent checked the argument. No human has read this.

### Looking from a uniform location

Independently choose $U$ uniformly on $[0,L]$. Translate the cuts,
including both endpoints, by $-U$. Use the noise $W(U+x)-W(U)$,
extending $W$ by independent increments outside the horizon.
Subtracting the extra linear term $Ux$ from the translated cumulative
data does not change score differences with fixed outer endpoints.
At $U$ record the vector in (L) for the finite fit. Its average over
$U$ is exactly $(B,N,m)/L$.

**Tail bound.** The recorded vectors are asymptotically uniformly
integrable. To see this, take dyadic $j$ large enough that $j\ge2b$
and $j^3\ge128p$. For $j\le l<2j$ write $M_j$ for the maximum
absolute translated noise within distance $2j$ of zero. When
$M_j\le j^2/32$, the empirical right and left half-bin heights
differ by at least $l/2-8M_j/l\ge l/4$. Splitting gains at least
$l^3/64-p\ge l^3/128$ after pricing. All profitable midpoint splits
can be made together, so the contribution to $E l^2$ over all
these good cases is at most $128 Ee_L/L$. The other cases cost
at most $\sum 4j^2 P(M_j>j^2/32)$ over the dyadic tail, which tends
to zero exponentially by reflection. For $V^2$ one can use simply
$4M_j^2/j^2$ on this scale, of expectation $O(1/j)$ before restriction
to the scale. On bounded lengths use $l\ge a$ and a fixed Brownian
maximum. The same estimates show tightness of the distance to the
nearest cuts on either side of any fixed translated point, since
shifting a uniform location by $x$ changes its law by at most $|x|/L$
in total variation.

**Subsequential laws.** Take any joint subsequential weak limit of
the parameters, the translated path in local uniform topology and
the translated cuts as a locally finite point measure in vague topology.
Such limits exist along subsequences by compactness of $K$, the fixed
Brownian law and separation by $a$ (a uniform bound on the number
of points on every compact set). The limit has spacings at least $d$
and cuts unbounded in both directions by the tail bound. It is
stationary under translation of cuts and recentering of increments,
by the same shift estimate. In particular zero is almost surely
not a cut.

The limiting Brownian path is independent of the limiting parameter
pair. Indeed the spatial average of a bounded continuous function
of the increments within a fixed distance $H$ has variance $O(H/L)$,
since evaluations more than $2H$ apart are independent. Thus it can
be replaced by its Brownian mean even when multiplied by any bounded
continuous function of the chosen parameters. With two independent
uniform locations use the product of the spatial averages. The two
limiting Brownian paths are independent of each other and of the pair.

**Local optimality.** Between two retained cuts strictly inside
$(-H,H)$ test any replacement of the intervening bins with all
new widths strictly greater than $d$. Let $G_H$ be the supremum
of the positive penalised score gains, zero if there is no test.
It is lower semicontinuous on separated configurations, since any
strictly feasible improvement persists when the two retained cuts,
the other old cuts, path and parameters move slightly. For windows
at spacing $2H$ all replacements can be made together, even at
the horizon ends since the retained cuts must be present. Sum and
average over the shift to get
$$
 E G_H\le 2H Ee_L/L.
$$
Consequently all these tests have zero gain in the limit, using
integer $H$ and lower semicontinuity.

Condition on the limiting parameters. By independence we still have
ordinary two-sided Brownian noise. No infinite run of bins of length
$d$ is possible. The [successful blocks](#a-uniform-gap-for-independent-refitting)
occur arbitrarily far in both directions by independence. Inside such
a run a successful block would give a strict improvement with two new
widths at least $1.1d$. No finite run is possible either, by the
[two-record proof](noise-response.md#which-bins-can-attain-the-floor).
Indeed an outward move of either end of a maximal tight run makes both
changed lengths strictly feasible for a sufficiently small displacement.
The same one-sided supports therefore hold here.

All cuts now have two-sided support and unequal adjacent heights.
They are strict local extrema of the translated noise by the same
[sharp contact lemma](greedy-risk.md#3-continuity-on-a-fixed-brownian-interval).
For any finite list choose disjoint rational windows with positive
gaps in which these cuts are the unique extrema of their respective
signs. For each deterministic choice of windows and signs the times
have independent arcsine densities. Given the within-window increment
paths, the intervening noise increments are translations of the
independent normal increments across the gaps. Thus the vector of
times and intervening increments has a density by Fubini. Taking a
countable union shows that no chosen list can belong to a prescribed
null set, still conditionally on the parameter pair.

In particular no two cuts are separated by an integer multiple of
$d$. Between two cuts each feasible replacement can therefore be
approximated at its own count by strict replacements, by mixing
its widths with equal widths. The limiting partition is locally
optimal against **all** replacements, including changes of count.
At zero price splitting now rules out lengths above $2d$, and the
density rules out equality.

### Why the local law is unique

Fix the limiting parameters. The common-cut argument for Brownian
motion supplies independent successful blocks of length $12d$,
each with positive probability and each forcing a particular cut in
every optimum spanning the block. Here are details for real endpoints.
Use $d$ as unit and divide the cumulative observations by $\sqrt d$,
removing an affine function on the block. The noise is standard
Brownian motion, the slope is $\theta=d^{3/2}$ and the price stays
$\lambda$. Put $\rho=1/32$, $\epsilon=1/32768$. For sufficiently
large $M$, [the Brownian peak lemma](../lean/Penalised/BrownianPeak.lean)
gives positive probability that on $[0,12]$ the rescaled noise
divided by $M$ is within $\epsilon$ of $(3/2-|t-6|)_+$ and has
a peak $\tau$ within $\rho$ of 6 dominating the other values within
this window by $|t-\tau|/2$. Adding $\theta t^2/(2M)$ leaves
error at most $2\epsilon$ and dominance $|t-\tau|/3$
by [the drift estimate](../lean/Penalised/Peak.lean).

Take $224\epsilon+6\lambda/M^2<\rho/2$ and
$\theta\le M\epsilon/144$. The [three-knot comparison](../lean/Penalised/ThreeKnots.lean)
then requires visits within $\rho$ of $4.5,6,7.5$. Indeed putting
in two outer anchors if necessary and trying the four bins through
the three kinks costs at most six prices. Missing a kink loses at
least $\rho/2$ in the normalised tent energy, and the errors for
both partitions total at most $224\epsilon$. The visits are
[consecutive](../lean/Penalised/Consecutive.lean) by the floor.
The [pinning inequality](../lean/Penalised/Pin.lean) strictly improves
the two-bin fit by moving the middle cut to $\tau$ unless it is
already there. All these comparisons work between arbitrary retained
cuts enclosing the block.

Almost surely any two locally optimal partitions arising above must
therefore agree at forced cuts arbitrarily far in both directions.
Between two such cuts their fitted heights coincide. To see why
the random endpoints cause no problem, take any rational test
interval strictly between them. Realise the endpoints as extrema
of the noise on disjoint rational windows bracketing the test
interval. Condition on the white noise orthogonal to its indicator.
Varying the remaining Gaussian coordinate preserves the two extremum
times since it only adds constants on those windows. For these fixed
endpoints, the chord-score maximum is finite convex in that coordinate
by maximisation over heights and partitions. At differentiability,
every optimal step function has the same integral over the test
interval. Apply this on a countable intersection over test intervals,
windows and signs **before** restricting to successful blocks.
Equality of all these integrals and the nonzero jumps identify the cuts.

It follows that given the parameters and the Brownian path the
limiting partition is determined almost surely. More explicitly,
draw twice from the regular conditional law of the cuts with these
data fixed. The two draws coincide almost surely, so this law is
a point mass. The same argument comparing two candidate laws gives
uniqueness. Existence for each fixed parameter pair follows from
the subsequential construction using exact finite fits.

### Convergence of the realised averages

The vector at the origin is continuous under local convergence at
any configuration with cuts on both sides and none at zero. Hence
for deterministic parameters tending to a fixed pair the expected
vectors converge to (L), by uniqueness and the tail bound. This
identifies $R$ as an actual limit and proves continuity. Indeed,
for a convergent sequence of parameters approximate the limiting
mean at the $j$th pair to within $1/j$ by a finite fit with horizon
at least $j$, and apply this same convergence. The argument also
proves continuity for the mean of each bounded truncation.

For random parameters let $X$ be one coordinate truncated at a
fixed level and $g(d,\lambda)$ its limiting mean. Take two
independent uniform locations in the same fit. In every joint limit,
conditional on the parameter pair, the two records $X_1,X_2$ are
independent with mean $g(d,\lambda)$, by the independence of the two
noise paths and the uniqueness just proved. Consequently
$$
 E[(X_1-g(d,\lambda))(X_2-g(d,\lambda))]\longrightarrow0 .
$$
This is the mean squared error of the spatial average of $X$.
Remove the truncation using the tail bound, also uniform in the
limiting laws by the same estimates, to get (A). The statements on
small slack and small jumps follow from convergence at a uniform
location and the conditional densities. In particular, given the
widths, a zero height jump would require a linear equality between
two consecutive increments, a conditional null event. The endpoints of the horizon
escape every bounded neighbourhood of that location.

In fact for deterministic $s_L\ge0$, $s_L=o(L)$, (A) holds with
the supremum of the norm **inside** the expectation over all the
parameters in $K$ and all partitions of deficit at most $s_L$.
To see measurability and select a near worst case, stratify the
floor by the finite number of feasible counts $\lfloor L/d\rfloor$
and exhaust each resulting interval by countably many compact
subintervals, including singletons as needed. On each piece the
optimal score is continuous in path and parameters by the simplex
description of the widths at each count. With that count and
compact piece fixed the constraint is closed in compact parameter
and simplex coordinates. The measurable maximum theorem gives a
measurable maximum and selector on the nonempty sections (equivalently
project closed sets along the compact coordinates). Take the first
section within $1/L$ of the countable supremum and apply (A).
This also proves the assertion about the infimum on the whole box.

### Boundary errors for exact fits

**Corollary (Paper).** With a deterministic pair in $K$ and an exact
fit, the expectation of $(B,N,m)/L$ differs from (L) by $O_K(1/L)$,
and its covariance matrix is $O_K(1/L)$ entrywise. The constants
from this argument may be very large. An independent AI agent checked
the argument. No human has read this.

Couple the finite fit and the stationary one on the same two-sided
noise path. At a deterministic location $x$ a distance $s$ or more
from either end, the chance of different bins is at most $C e^{-cs}$.
Indeed it suffices that a successful block lie entirely on each
side inside the horizon. The fits agree between the two forced cuts
by the uniqueness proof above. Use disjoint trials of length $12d$.
The same $M$ works throughout $K$ after rescaling, giving a common
positive success probability for each fixed pair.

At $x$ all moments of the three local quantities in (L) are bounded
uniformly for these two fits. The midpoint argument now rules out
large good bins entirely, so on each large dyadic scale one can
use the exponentially small Brownian tail and Cauchy–Schwarz on
moments of the local maximum. Thus the $L^2$ norm of the discrepancy
at $x$ is exponentially small in $s$ by the fourth moment bound.
Minkowski's integral inequality gives an $O_K(1/L)$ bound on the
$L^2$ norm of the difference of the two averages. At two locations
a large distance $H$ apart, approximate each stationary record by
the finite fit on the window of radius $H/3$ about it. Choose these
fits measurably from their own increments. They are independent by
disjoint increments and affine invariance, so the stationary
covariances decay exponentially by the same $L^2$ estimate.
Integration over pairs of locations proves the variance bound.
These rates apply to each deterministic pair, with no claimed rate
for the supremum in (A).

**Corollary (Paper).** For exact fits even with data-chosen parameters
in $K$, offer the true Brownian minimum and maximum times in each
mesh cell, together with both horizon endpoints. As $L\to\infty$
and the maximum step tends to zero, the expected length fraction of
bins missing either endpoint from this list tends to zero. This is
a statement about the candidates. It gives no mesh rate or guarantee
that a restricted search selects those same bins. An independent AI
agent checked this argument. No human has read this.

Indeed at a uniform location, with arbitrarily high probability the
covering bin and both its neighbours lie in a fixed bounded translated
window and have slack above some fixed positive radius. This follows
by the subsequential limit and strict slack, since the consecutive
cuts converge locally. With arbitrarily high probability the maximum
of the translated noise there is also bounded in absolute value.
The two covering endpoints then satisfy the two-sided cone test of
the [strict-slack proof](noise-response.md#which-bins-can-attain-the-floor)
with a common fixed radius and slope bound, by the bounds on widths
and recentered heights. For ordinary two-sided Brownian noise on a
fixed compact window there are almost surely only finitely many such
cone points. Otherwise a sequence of one sign has a limit with the
same cone, contradicting sharp contact there by testing the sequence
of cones at its limit. Each point is a strict extremum on some
neighbourhood, so every sufficiently fine mesh captures them all,
uniformly in the mesh phase. The translated noise has this same law
for each $L$, which proves the claim.

### Hindsight over all widths and prices

**Corollary (Paper).** The risk is continuous and tends to infinity
as the parameter pair leaves every compact subset of
$(0,\infty)\times[0,\infty)$. Thus the infimum $K_*$ is attained.
Let $s_L\ge0$ be deterministic with $s_L=o(L)$. Even if an oracle
uses the true loss to choose the parameters and break ties,
$$
 \inf_{\substack{0<d\le L,\ \lambda\ge0\\
      \pi\ \mathrm{feasible},\ e_L(\pi;d,\lambda)\le s_L}}
 \frac{B(\pi)+N(\pi)}{L}
 \ \longrightarrow\ K_*=\min_{d>0,\,\lambda\ge0} R(d,\lambda)
 \qquad\text{in }L^1 .
 \tag{H}
$$
In particular pointwise strictness $R(d,\lambda)>r_*$ at every pair
would suffice for a uniform gap. The partitions in (H) must still
fit the data by the penalised score. Choosing arbitrary partitions
by their loss is a different oracle. An independent AI agent checked
the argument. No human has read this.

**Proof.** Fix any finite target $M>0$. We show that with probability
tending to one, all feasible fits with loss at most $ML$ and
deficit at most $L$ have parameters in a fixed compact box.
Choose $D$ with $D^2/12>M+1$. For $d\ge D$ or $\lambda\ge D^3/2$
the [pathwise merge inequality](gap-analytic.md#1-a-pathwise-bound-from-adjacent-merges)
bounds the loss below by
$D^2 L/12-2e_L/9-D^3/18$, enough for large $L$.

For the other end use the [Brownian drift bound](homogeneous-gap.md#1-two-analytic-exclusions)
at unit drift on both $W$ and $-W$. With probability tending to one,
simultaneously for all partitions,
$$
 |2X|/L\le\sqrt{12B/L}+2.
$$
Indeed extend the noise to the line. For either sign the two one-sided
drifted suprema have sum of mean one. Its spatial average converges
to one by ergodicity of Brownian increments (or truncate the suprema
to a fixed radius, use the variance bound for spatial averages and
remove the integrable tails). Thus the centred fitting score
$F=N-B-2X-\lambda m$ per length of any fit with loss at most $ML$
is at most $M+\sqrt{12M}+2$.

For $d\le 1/n$, in each complete block of length three select the
largest absolute standardised noise increment among $n$ equal
intervals in the middle unit. Use that interval as one bin and a
single bin to either side. Extend the last bin by the terminal
remainder. All widths are at most six, so $B/L\le3$, and $m/L\le1$.
The selected squares are iid across blocks with mean
$H_n=E\max_{j\le n} Z_j^2$ for independent standard normals.
Keeping only these squares gives, for every $\lambda\le D^3/2$,
$$
 F/L\ge H_n/3-3-8-D^3/2-o_P(1).
$$
Take $n$ fixed so large that this beats the low-loss upper bound
by more than one. This proves the compact restriction with the
claimed tolerance.

For fixed parameters outside the box, apply the restriction to exact
fits and take expectations, giving $R\ge M$. This proves coercivity.
Now take $M$ greater than the risk at a single fixed test pair.
With high probability the infimum in (H) reduces to the compact box,
where the simultaneous version of (A) applies. Measurability follows
by a countable exhaustion by boxes. The infimum lies between zero
and the loss per length of the fixed test fit, which converges in
$L^1$, giving uniform integrability. For any data-chosen parameters
with $Ee_L=o(L)$ the same argument gives limiting lower mean loss
per length at least $K_*$, using Markov's inequality and nonnegativity.

## Risk from the width and price derivatives

**Theorem (Paper).** In the unit-slope Brownian experiment put
$$
 P(d,\lambda)=\lim_{L\to\infty}\frac1L E\max_\pi
     (N-B-2X-\lambda m),\qquad \mu(d,\lambda)=m_0(d,\lambda).
$$
The maximum is over all partitions of minimum width $d>0$, at price
$\lambda\ge0$. The limit exists, $P$ is continuously differentiable
(with right derivative at price zero), and
$$
 P_\lambda=-\mu,\qquad
 3R=P-2dP_d+3\lambda\mu. \tag{D}
$$
In particular $P+3\lambda\mu\le 3R$, since increasing the floor
can only decrease the score. This gives a lower bound for risk
from **one** feasible fitting score and a lower bound on the selected
count. An independent AI agent checked the argument. No human has read this.

**Proof.** The expected maximum is superadditive in the horizon by
concatenation and stationarity of the centred bin scores. Its ratio
to length is bounded above for large lengths by (A) and the
[area inequality](homogeneous-gap.md#the-area-left-after-cancelling-the-noise),
since subtracting the loss leaves $-2B-2X-\lambda m$. The limit is
the supremum of the ratios. Indeed, repeat blocks of any fixed length
$T\ge d$, leaving a last block of length in $[d,T+d)$ where even
one bin gives a bounded lower mean score.

Write $n=n_0$, $v=b_0$ and $c=P-n+v+\lambda\mu$ at $(d,\lambda)$.
By (A) these are the limits of the mean $N,B,-2X$ per length for
an exact fit. For $h>0$ use the path $\sqrt h\,W(x/h)$ and multiply
all the fitted cut locations by $h$. This preserves the Brownian
law, multiplies $B$ by $h^3$ and $X$ by $h^{3/2}$, and preserves
$N,m$. Testing at any price $p\ge0$ gives
$$
 P(hd,p)\ge (n-p\mu)/h-h^2v+\sqrt h\,c. \tag{T}
$$
The reverse test uses the means at $(hd,p)$ and scale $1/h$.
The functions $n,v,\mu$ are continuous by (A). Substituting the
definition of $c$ into the reverse test and isolating $P(hd,p)$
first proves continuity of $P$ and hence of $c$. The matching
linear terms of the two tests give $P_\lambda=-\mu$ and
$dP_d=-n+\lambda\mu-2v+c/2$. Eliminating $c$ proves (D).
The same limiting comparisons hold for expected score deficits
$o(L)$ by (A). This uses the [dilation argument for long bins](response-dilation.md#dilation-and-the-observable)
with a variable lower width constraint.

### Smoothness in the floor

**Theorem (Paper).** $n,v,\mu,R,P$ have continuous derivatives of
every order in $d$, jointly continuous in $(d,\lambda)$. On each
compact parameter box $K$ as in (A), the order-$k$ derivatives are
bounded by $C_K^{k+1}(k!)^2$ for all $k\ge0$ (Gevrey order two).
An independent AI agent checked the argument. No human has read this.

Use floor one and slope $t=d^{3/2}$. For an integer $H\ge1$ take
the bin $[a,b]$ covering zero in an exact fit on $[-H,H]$, using the
bin on the right at a cut. Given the observed cumulative path
$Y(x)=W(x)+tx^2/2$, take a measurable maximiser using $Y$ and
$\lambda$ alone. For $l=b-a$ the local variables to average are
$$
 l^2/12,\qquad
 \left(\frac{Y(b)-Y(a)}{l}-t\,\frac{a+b}2\right)^2,\qquad 1/l.
$$
Their limiting means multiplied respectively by $d^2,1/d,1/d$
give $v,n,\mu$ by (L) and the [boundary estimate](#boundary-errors-for-exact-fits).
At a fixed path these variables are polynomials in $t$ of degree
at most two. The chosen cuts do not depend on the trial value of
$t$ once $Y$ and $\lambda$ are fixed.

Take differences of these variables for radii $H+1$ and $H$ on
the same path. Except on an event of probability $O_K(e^{-c_K H})$
the polynomials coincide, since successful blocks on both sides
force the same cuts enclosing zero. This is the coupling in the
boundary estimate. The variables and their first two polynomial
derivatives have fourth moments bounded by a fixed polynomial in
$H$ by $1\le l\le2(H+1)$ and the Brownian maximum bound. Thus
the differences and their polynomial derivatives have $L^2$ norm
at most $C e^{-c H}$ uniformly on the box, reducing $c>0$ if necessary.

To differentiate their expectations in $t$, change the path law
on $[-H-1,H+1]$ by the density
$$
 \exp\left(u\int x\,dW-\tfrac12 u^2 V_H\right),
 \qquad V_H=\int x^2\,dx=2(H+1)^3/3
$$
for slope $t+u$, and evaluate the polynomials at $t+u$.
The order-$j$ derivative of this density at zero has $L^2$ norm
$\sqrt{j!}\,V_H^{j/2}$ by the Gaussian generating function.
All finite-window differentiations are justified by Gaussian
exponential moments. Their expectations are continuous also in
price. Indeed at a fixed price the finite maximiser is almost
surely unique by the [Gaussian coordinate argument](knot-stein.md#a-bridge-with-all-competitors-present).
With finitely many possible counts, it stays the same for all
sufficiently small price changes on that path. Dominated convergence
applies also with the Gaussian weights, using a fixed reference
slope on each finite window.

The product rule and Cauchy–Schwarz therefore bound the order-$k$
derivative of each mean difference by
$C^{k+1}\sqrt{k!}(H+1)^{3k/2}e^{-c H}$.
Sum the differences starting at $H=1$, whose local expectations
satisfy the same bound with a larger constant. For each $k$ the sum
converges uniformly. Bounding $(H+1)^{3k/2}e^{-c H/2}$ by its
maximum gives at most $C_1^{k+1}(k!)^{3/2}$, using $k!\ge(k/e)^k$
for $k\ge1$. This proves the stated bound in $t$. Analytic
substitution and multiplication on compact subintervals of
$(0,\infty)$ preserve it. Indeed the order-$k$ Taylor coefficient
of a composition uses products of $j\le k$ positive-order inner
coefficients bounded by $C^{k+j}$, in $\binom{k-1}{j-1}$ ways,
times an outer coefficient bounded by $C^{j+1}j!$. The product
rule gives the same conclusion for multiplication. Finally
$(P/\sqrt d)_d=3(\lambda\mu-R)/(2d^{3/2})$ by (D), giving the
claim for $P$ as well.

### Strict response to the floor and the price

**Theorem (Paper).** For the limiting centred score per length
$P(d,\lambda)$ and bin count per length $\mu=-P_\lambda$,
$$
 -d P_d(d,\lambda)>0
 \quad(d>0,\ \lambda\ge0).
$$
The lower bound is uniform on compact parameter sets. For each $d$,
$\mu(d,\lambda)$ is strictly decreasing in $\lambda$. On any compact
rectangle in $d>0,\lambda>0$ there is a $c>0$ such that
$$
 \mu(d,\lambda)-\mu(d,\lambda+h)\ge ch
$$
whenever both prices lie in that rectangle and $h>0$.
An independent AI agent checked the proof. No human has read this.

In particular the score identity gives the pointwise test
$P+3\lambda\mu\ge 3r_*\implies R>r_*$. Strictness of the floor
derivative by itself gives no numerical lower bound of the size needed
when the test fails.

**Two cuts common to all the comparisons.**
Fix a compact floor range in $(0,\infty)$ and a price bound $K$.
Use blocks of physical length $60s$. Subtract the tangent of the
deterministic drift at the start and the starting ordinate, use $s$
as unit of time and divide the ordinates by $\sqrt s$. Score
differences between partitions with the same endpoints are unchanged.
The resulting observation $y$ on $[0,60]$ has Wiener law translated
by $s^{3/2}x^2/2$. For $s$ in a compact subinterval of $(0,\infty)$,
its density relative to Wiener law is bounded below by a positive
constant on each sup-norm ball. This follows from the Cameron–Martin
formula since $\int_0^{60} x\,dy=60y(60)-\int_0^{60}y$.

Set $\alpha=10^{-6}$, $\eta=10^{-12}$. Put tents
$(3/2-|x-z|)_+$ at $z=6,54$ on the two end intervals of length 12.
There is a positive Wiener probability event on each such interval
where the increment path divided by $M$ is within $\eta$ of the
tent, with a peak $\tau_z$ within $1/16$ of $z$ dominating the other
values in that window by $|x-\tau_z|/2$. Here $M$ may be taken
arbitrarily large by
[`brownian_peak`](../lean/Penalised/BrownianPeak.lean).
In particular $|\tau_z-z|\le2\eta$.

Both peak times are forced cuts for every rescaled floor
$u\in[1-\alpha,1+\alpha]$ and price at most $K$. On each end interval
measure heights relative to $y(z-6)$, which leaves increments unchanged.
In coordinates
$x=z+uv$ the normalised tent differs from $(3/2-|v|)_+$ by at most
$5\alpha+\eta$ including the path error on $|v|\le5$.
The price in these coordinates for ordinates of the cumulative path
divided by $M$ is $u\lambda/M^2$. Take $M$ so large that
$112(5\alpha+\eta)+6(1+\alpha)K/M^2<1/64$.
The [three-knot and pinning argument](#why-the-local-law-is-unique)
applies with radius $1/32$, since the cone has slope $u/2>1/3$
throughout this smaller window. These conclusions hold for arbitrary
data outside the two end intervals. Write $V(y,u,\lambda)$ for the
maximum penalised chord energy between the two forced cuts.

**Averaging changes of scale.**
In $[12,48]$ put a third tent $(1-|x-30|)_+$ and require its
increment path divided by $M$ to be within $\eta$ of that tent.
Together with the two peak events this has positive Wiener probability
by independent increments and full support. Uniformly on this
event and for $0\le\lambda\le K$,
$$
 V(y,1,\lambda)-V(y,1+\alpha/2,\lambda)\ge M^2\alpha/16. \tag{1}
$$
Here are the details. Let $p$ be the sum of the three tents. Then
$\|y/M-p\|_\infty\le3\eta$. For either floor there are at most 49
bins between the peaks. Since $p$ is 1-Lipschitz, each chord energy
changes by at most $12\eta+36\eta^2$ when replacing $p$ by $y/M$.
On $p$ the loss of unpenalised energy relative to $\int (p')^2$
between the peaks is exactly the squared error of averaging $p'$
over the bins. At floor one cut at $7.5,29,30,31,52.5$.
The error is at most $16\eta$ by testing the intended slopes,
wrong only on the two peak displacements. At the higher floor at
least one of $29,30$ has no cut within $\alpha/5$. On this
neighbourhood alone the squared error is at least $\alpha/10$
since the slope changes by at least one. This proves (1) on taking
$6K/M^2<\alpha/100$.

Take $0<h<\alpha/4$. For each $u$ in
$[1-\alpha,1+\alpha/2]$ tile the horizon with complete blocks at
$s=d/u$, ignoring the remainder. In the fit at floor $(1+h)d$,
replace the segment between the two peaks on every successful block
by the local optimum at floor $d$. All changes can be made together.
The normalised gain on a successful block is
$V(y,u,\lambda)-V(y,(1+h)u,\lambda)\ge0$, in the same score units
as the original fit. Divide by physical length and take expectations
and the long-horizon limit. The resulting lower bound on
$P(d,\lambda)-P((1+h)d,\lambda)$ is at least a fixed positive
constant times the Wiener integral of this gain on the event, using
the density bound above and the block density $1/(60s)$.
Now integrate in $du/u$. For each path the integral of the
difference telescopes to the first and last log intervals of length
$\log(1+h)$. On the first, $u\le1$, and on the last,
$u\ge1+\alpha/2$. Monotonicity in the floor and (1) give at least
$M^2\alpha\log(1+h)/16$. Divide by the fixed log length of the
integration interval and by $h$, then let $h$ decrease to zero. Thus $-dP_d$ has a strictly positive
uniform lower bound. No pathwise derivative in the floor is used.

**Averaging changes of amplitude.**
Take $s=d$, so $u=1$, and fix $0<\lambda_0<K$. Keep the two peak
events but require the increment path on $[12,48]$ to have
supremum norm below $b$, where $0<b<1$ and $8b^2<\lambda_0$.
Call the joint event $E$. On $E$ every optimum between the peaks
at prices in $[\lambda_0,K]$ has at most 17 bins. In fact three
cuts in $[12,48]$ would allow merging two adjacent bins at energy
cost at most $8b^2$. Each outer portion has length less than 7,
so has at most seven cuts even counting the forced endpoint.

Let $q$ be zero off $[13,47]$, piecewise linear with values
alternating between zero and one on the integers there, starting
at zero. For $y_a=y+aq$, $0\le a\le A$, the forced cuts stay fixed.
At sufficiently large fixed $A$ every optimum on $y_A$ at these
prices uses more than 17 bins. Indeed cutting at all integers
$13,\ldots,47$ is feasible and attains $\int(q')^2$ on $q$.
With at most 17 bins at least one of the interior kinks has no cut
within $1/4$, losing at least $1/2$ of this energy. After division
by $A^2$ all objective values converge uniformly to those for $q$
since $y$ is uniformly bounded on $E$, bins have length at least
one, counts are bounded and $K$ is fixed.

For each feasible count $j$, let $F_j(a)$ denote the best unpenalised
energy between the peaks. These functions have a common finite
Lipschitz constant $C>0$ on $[0,A]$, uniformly over $E$, by the
same bounds. The threshold
$$
 H(a)=\max_{j>17}\min_{i\le17}
 \frac{F_j(a)-F_i(a)}{j-i}
$$
over feasible counts is $2C$-Lipschitz. Above this price every
optimum has at most 17 bins and below it every optimum has more.
Since $H(0)<\lambda_0$ and $H(A)>K$, for
$\lambda_0\le\lambda<\lambda+h\le K$ the set of amplitudes
with $\lambda<H(a)<\lambda+h$ has length at least $h/(2C)$
by continuity and the Lipschitz bound.

The Wiener probability that the two peak events occur and the
threshold at the observed path lies in this price interval is
therefore at least a constant times $h$. Indeed integrate the last
length bound over $E$, exchange integrals, and translate by $aq$.
The translated Wiener densities are uniformly bounded above on
the bounded set of resulting paths since $q'$ is a finite step
function and $a\le A$. The observation law also has a uniform
positive lower density there. All tests are measurable by compact
maximisation at fixed count and uniqueness of each peak in its
window.

Finally split both global fits at every pair of such forced peaks.
On every segment the count is nonincreasing with the price by
adding the two optimality inequalities. On each marked segment it
drops by at least one. Taking expected counts per length and
passing to the limit gives the stated lower bound. Monotonicity
then extends strict decrease to comparisons starting at zero.

### Curvature along rays of prices

**Theorem (Paper).** Fix $s\ge0$. Put $t=d^{3/2}$ and follow the
price $\lambda=st$ as $d$ varies. Write $R_s(d)=R(d,st)$ and
$n_s(d),v_s(d)$ for the corresponding noise and bias per length.
For $0<d<D$,
$$
 \frac{R_s(d)}{d^2}>
 \frac{R_s(D)}{D^2}+3\int_d^D\frac{n_s(x)}{x^3}\,dx. \tag{C}
$$
One may take $D=\infty$, replacing the first term on the right by
$1/12$. At zero price
$$
 d R'_0(d)<2v_0(d)-n_0(d)=3v_0(d)-R_0(d).
$$
Every local minimum
along a ray, hence also every global minimum over all parameters,
satisfies $n<2v$, or equivalently $v>R/3$. An independent AI
agent refereed this proof. No human has read this.

The ratio $\min_{\lambda\ge0} R(d,\lambda)/d^2$ is also strictly
decreasing. Take an attaining price at $d$ by (H), follow its ray
to $D$, and minimise there. At zero price
[free splitting](noise-response.md#which-bins-can-attain-the-floor)
gives $v_0(d)\le d^2/3$. Thus the risk decreases strictly wherever
$R_0(d)\ge d^2$.

**The second difference.** Set $A_s(t)=dP(d,st)$. Then (D) gives
$dR_s(d)=A_s(t)-tA'_s(t)$. In floor-one units the finite maximum
has centred scores $N-t^2 B-2tX-stm$. Keep the winner at slope $t$
as a trial at each of $t\pm h$ on the same Brownian path and
change the price to $s(t\pm h)$ too. Call the sum of its two deficits
$D_h$. The second difference of its own score is exactly $-2h^2B$.
Thus on horizons $L$ in floor units,
$$
 \lim_{L\to\infty} ED_h/L
 = A_s(t+h)+A_s(t-h)-2A_s(t)+2h^2 v_s(d)/d^2.
$$
Here $d^2$ converts unit-floor bias per length to the original units.
We prove below that on compact intervals in $t>0$ the left side is
at least $c h^2$ for some $c>0$ and all sufficiently small $h>0$.
This is a strict lower bound on the gain from adapting the cuts.

Consequently $A_s''+2v_s/d^2\ge c$ in the distributional sense.
Indeed integrate the inequality divided by $h^2$ against a smooth
nonnegative test function supported in the interval's interior and
move the second difference onto that function. Since $A_s$ is $C^1$,
differentiating $dR_s=A_s-tA_s'$ in distributions gives
$$
 (dR_s(d))'\le 3v_s(d)-3c d^2/2 .
$$
Equivalently one can first smooth $A_s$ in $t$ by a nonnegative
mollifier and pass to the limit locally using continuity of $v_s$.
At $s=0$ this holds pointwise by smoothness. In general it means
$R_s'(d)\le (2v_s-n_s)/d-3cd/2$ in distributions. Thus $R_s$
strictly decreases near any point with $2v_s\le n_s$, by continuity
of the right side and of $R_s$. Dividing by $d^2$ and accounting
for its derivative gives (C) by integration. Use $R_s(D)\ge D^2/12$
for the infinite endpoint, keeping strictness on a finite initial
interval.

**A block with two competing cuts.** In disjoint blocks of length 60
subtract the starting ordinate and the deterministic tangent there.
The block data have the law of Brownian motion plus $tq$,
where $q(x)=x^2/2$ in block coordinates. In energy differences for
partitions with the same endpoints, adding an affine function to
the cumulative data has no effect. In particular the slope changes
above amount to adding $\pm hq$ on a block.

Under Wiener law take the two end peak events in the
[strict response proof](#strict-response-to-the-floor-and-the-price),
at floor one. Choose $M$ so large that the same two peak times are
forced global cuts also for $y+u q$, $|u|\le2$, at every price up
to a fixed bound $K$ on $st$ in the compact interval. Indeed the
additional normalised error is at most $3600/M$ on each end interval
after subtracting its starting value. The cone slope is still at
least $1/2-120/M$. Require $1/2-120/M\ge1/3$ and
$112(\eta+3600/M)+6K/M^2<1/64$ as in the pinning tests.
Only the two cuts for the baseline fit need to be forced. Trials
at the changed prices can simply retain those cuts.

On $[12,48]$ require $y-y(12)$ to be within $\epsilon=1/100$
in supremum norm of two triangular pulses of heights $J,-J$
centred at $30,30.5$ respectively, each vanishing at distance
$1/10$ and beyond. Denote the joint event by $E$. It has positive
Wiener probability by full support and independent increments for
each finite $J$. For $y\in E$ keep the two peak times fixed.
Let $V(u)$ be the optimal **uncentred** chord score between them
for $y+u q$, keeping price $st$ fixed for the moment. This is
convex in $u$. For sufficiently large $J$ uniformly on $E$,
$V$ has a derivative jump at least $J$ somewhere on $(-1,1)$.

Indeed at most one cut can lie in the pulse supports. At all
$|u|\le1$ cutting at either pulse centre and one unit to either
side, filling the two outer gaps by one bin each, gives score
$2J^2+O_{M,K}(J)$ by the two unit edges. All ordinates outside
the supports are $O_M(1)$ relative to $y(12)$. Hence every optimum
must use a pulse at an ordinate of absolute value at least $J/2$
relative to $y(12)$, and both adjacent bins must have length below
two. Otherwise even the two incident edges contribute at most
$3(J+O_M(1))^2/2$ and the others $O_M(1)$ in total.

For any such optimum its score polynomial in $u$ has derivative
$2\sum_I \mathrm{mid}_I\Delta_I(y+u q)$. The exceptional ordinate
enters with coefficient minus the sum of the two adjacent lengths,
so the derivative has the opposite sign from the pulse and magnitude
at least $J-O_M(1)$ throughout $[-1,1]$. At zero the same partition
has score at most $2(J+2\epsilon)^2+O_M(1)$ since the neighbours
are in the middle interval. At $u=\pm1$ the optimum must choose
the pulse of height $-uJ$. Indeed the wrong sign gives at most
$2(J+2\epsilon)^2-J+O_M(1)$ by the derivative bound. The trial at
the correct centre gives at least
$2J^2+(2-8\epsilon)J-O_{M,K}(1)$ since the right increment of $q$
exceeds the left by one. Compactness at finitely many counts makes
each set of $u$ admitting an optimum using a given closed pulse
support closed. They cover $[-1,1]$ and must intersect in its
interior. The two derivatives there differ by at least $J$,
proving the jump.

**Integrate the gain.** For block data $w$ test that on the two end
intervals the increment paths divided by $M$ are within
$\eta+3600/M$ of the tents and have peaks in the pinning windows
of radius $1/32$ with cone slope at least $1/3$. These tests are
measurable by compactness, and the peaks there are unique.
If successful let $V_w(b)$ denote the optimal chord score on the
segment between those peaks for data $w+bq$ at price $st$,
and set $C=\int_0^{60}x^2\,dx$. Define
$$
 G_h(w)=\big[V_w(h)+V_w(-h)-2V_w(0)-2Ch^2-120s h\big]_+ ,
$$
using zero on failure. These maxima are measurable by compact
optimisation at each feasible count. The actual $D_h$ dominates
the sum of $G_h$ over complete blocks. Indeed within each certified
pair we may reoptimise independently. The old partition has local
second difference of uncentred energy at most $2Ch^2$ by
Cauchy–Schwarz on the increments of $q$. Changing price by $\pm sh$
costs at most $60sh$ each time, since counts are bounded by 60.
The two local gains are nonnegative, giving the positive part bound.

For $w=y+u q$ with $y\in E$, $|u|\le2$, both tests pass and
$V_w(b)=V(u+b)$. The second difference of a convex function at
distance at most $h/2$ from a derivative jump of size $J$ is at
least $hJ/2$, by subtracting a hinge of slope $J$ at that jump.
Choose $J$ also so large that $J/2-120s>2$. For all sufficiently
small $h$, the interval of length $h$ around the jump lies in
$[-2,2]$ and $G_h\ge h$ on it. Therefore
$$
 \int_{-2}^2 G_h(y+u q)\,du\ge h^2 .
$$
Integrate over $E$ under Wiener law and translate by $u q$.
All translated paths lie in a fixed bounded set in supremum norm.
On it the translated Wiener densities are uniformly bounded above,
and the density for $tq$ is bounded below by a positive constant
on the parameter interval, as in the strict response proof.
Consequently the expected block gain is at least a positive
constant times $h^2$, proving the required bound.

### A test at a possible minimiser

**Corollary (Paper).** Let $(d,\lambda)$ attain the
[minimum risk](#hindsight-over-all-widths-and-prices). Then
$$
 P_d+2dP_{dd}=3\lambda\mu_d,\qquad
 \partial_d(d\mu)\ge0 .
$$
The second inequality is strict if $\lambda>0$. Consequently to
prove $K_*>r_*$ it suffices to prove $P-2dP_d+3\lambda\mu>3r_*$
on the pairs satisfying these conditions, $n<2v$ and $P+3\lambda\mu<3r_*$.
An independent AI agent checked the argument. No human has read this.

Differentiate (D) in the floor at the minimum for the first equality.
For the second, integrate $P_\lambda=-\mu$ in price, then
differentiate in $d$ using the joint continuity just proved.
For $b>a\ge0$ we obtain at fixed $d$
$$
 R(d,b)-R(d,a)=\frac23\int_a^b \partial_d(d\mu(d,p))\,dp
                 +\int_a^b p\,d_p\mu(d,p).
$$
This is integration by parts for the continuous decreasing count.
At $a=\lambda$ the left side is nonnegative and the last integral
is at most $-\lambda(\mu(d,\lambda)-\mu(d,b))$. Divide by
$b-\lambda$ and let $b$ decrease to $\lambda$, using the linear
lower bound on the count drop when $\lambda>0$.
This needs no price derivative of the count.

## Fix the count before seeing any data

At $L=50.56$, lattice step $1.58/128$, we ran both fits on each of
512 independent paths. The prescribed count is 24, close to the
usual selected count. The fixed-count fit is independent of price.

| Fit | Mean excess noise per length | Monte Carlo SE | Mean risk per length |
|---|---:|---:|---:|
| Optimise locations only | 0.27854 | 0.01136 | 1.19137 |
| Also select count at price 0.24 | 0.30008 | 0.01195 | 1.19782 |
| Paired change | 0.02154 | 0.00310 | 0.00645 |

Thus about 93% of the free fit's estimated excess persists at this
one prescribed count. The paired change depends on which fixed count
we choose. It includes changes in the locations as well as the count.

## Longer intervals and nearby settings

On 256 paths of length 202.24, with the same paths at each resolution,
the free-count estimates are

| Steps per minimum width | Excess | SE | Risk |
|---:|---:|---:|---:|
| 16 | 0.18445 | 0.00724 | 1.09620 |
| 32 | 0.23649 | 0.00763 | 1.14233 |
| 64 | 0.28372 | 0.00815 | 1.18408 |
| 128 | 0.31876 | 0.00843 | 1.21628 |
| 256 | 0.34075 | 0.00856 | 1.23744 |

At the finest mesh, mean $N/L=0.82440$ against $Em/L=0.48365$.
The gap of 0.41196 consists of 0.01495 from count, 0.05626 from
spacing and 0.34075 from reuse (83%). At resolution 128, quadrupling
the horizon to 808.96 gives 0.31785 (SE 0.00619, 96 paths).
Mesh effects remain substantial. These numbers do not estimate
the continuum value to the precision of the reported sampling errors.

A separate sweep (160 common standardised paths, $L=128\delta$,
64 steps per floor) gives the following excess per length.
Standard errors range from 0.0082 to 0.0121.

| Floor | Price 0 | Price 0.24 | Price 0.48 |
|---:|---:|---:|---:|
| 1.42 | 0.471 | 0.448 | 0.404 |
| 1.58 | 0.292 | 0.261 | 0.216 |
| 1.74 | 0.165 | 0.135 | 0.097 |

## What can be proved in the continuum?

* [One mandatory free cut](knot-two.md) adds strictly positive expected
  noise whenever it can move. A Gaussian normal-cone calculation gives
  an explicit lower bound, even for general square-integrable signals.
* [Optional split](knot-stein.md) on a deterministic interval of length
  four gives $E(N-m)>0.10276$ at the target and $>0.026$ throughout
  $[1.54,1.62]\times[0,0.25]$. No third bin fits. The proof uses a
  Brownian bridge contrast and allows rejection of the split. These
  bounds add on blocks with forced boundaries. Conditioning on neighbours
  selected by a global fit would change the noise law. The same note
  gives a restricted three-bin menu where expected excess is negative.
* **Lean.** [Selection from a fixed tree](knot-stein.md#selection-from-a-fixed-tree)
  in Gaussian Haar coordinates gives a joint lower bound even when $E(N-m)<0$
  ([`SplitTree.tree_cubic`](../lean/HaarRisk/KnotPruning.lean)). The
  [cubic dependence on the width cost](knot-stein.md#how-much-width-cost-must-remain)
  is sharp for restricted menus ([`midpoint_sharpness`](../lean/HaarRisk/KnotSandwich.lean)).
* **Lean.** The bound extends to selection
  among [subexponentially many trees](knot-stein.md#choosing-a-tree-on-the-same-data)
  ([`Many.brownian_many`](../lean/HaarRisk/KnotBrownian.lean)).
  With a fixed positive minimum width and nonnegative price, even
  exponentially many preassigned trees leave a
  [positive deficit per length in fitting score](knot-stein.md#why-preassigned-trees-miss-the-free-optimum)
  ([`ListGap.tree_comparison`](../lean/HaarRisk/KnotListGap.lean)).
* [Many movable knots](knot-tilt.md#many-movable-knots-near-the-largest-count)
  gives a positive sign for the full search over locations near the
  largest count, with positive slack. The [spare length bound](#unequal-widths-and-spare-length)
  explains the limitation for a free count.
* [Penalised count](knot-tilt.md#positive-excess-at-the-penalised-count)
  gives explicit ranges with positive asymptotic excess, even when both
  locations and count are free. The argument uses the score earned by
  choosing a cut on a tilted Brownian bridge.
* [Unrestricted many-knot comparison](knot-tilt.md) reduces a lower
  bound for $\liminf K_L$ to a finite expectation. For $q>0$, subtract
  $q(N-m)$ from the original fitting objective. The drop in its **maximised**
  value divided by $q$ underestimates the selected excess, since one
  can keep the original optimiser. The comparison uses feasible cuts for
  the original maximum and a two-state Brownian cell bound for the tilted
  maximum. It allows arbitrarily many bins and accounts for off-grid cuts.

### A concrete remaining inequality

At $t=1.58^{3/2}$ use $T=128$, $h=1/128$, $K=14$,
$z=(0.24t)^{2/3}/t$, $q=0.225$. In the notation of the comparison,
take the lower program $A$ on grid points, true cell minima and the
largest of the 32 right subgrid ordinates in each cell. Restrict its
edges to lengths in $[1,10]$. Use the coupled two-state $U_q$. Proving
$$
 E[A+z-U_q]>th^2/12+10^{-7}
$$
would prove strict asymptotic excess at this point. The table reports
**estimates of the lower bound** after subtracting the right side
and multiplying by $t^{1/3}/q$. Each row uses independent paths.
The first three are exploratory. The last used a single tilt chosen
before generating those paths.

| Steps per floor | Extra subgrid peaks | Tilt | Paths | Estimate | SE |
|---:|:---:|---:|---:|---:|---:|
| 64 | no | 0.25 | 128 | −0.01262 | 0.01058 |
| 128 | no | 0.25 | 96 | 0.03339 | 0.01213 |
| 64 | yes | 0.25 | 128 | −0.00129 | 0.01009 |
| 128 | yes | 0.225 | 160 | 0.02789 | 0.01040 |

The independent check is about 2.7 estimated standard errors above
zero. This supports pursuing the inequality. A certified expectation
bound remains open, even at this point. No interpolation over nearby
prices or floors is implicit here.

## Reproduction and checks

From [the experiment directory](../sim/homogeneous/) run
`bash knot-run.sh` with GNU C++17, OpenMP and Python with NumPy.
The script regenerates the CSV files. For analysis alone run
`python3 knot-se.py knot-holdout.csv` and inspect
[the decomposition table](../sim/homogeneous/knot-summary.csv).
Each standard error uses independent paths as units. Grid settings
within one simulation share paths. The fixed-count CSV stores fixed
then free for each replicate. Its price column records the free fit's
price. The report subtracts the fixed row before computing paired SEs.

The free lattice program has no edge cutoff. If a path ending at $j$
beats reaching $j$ directly from $i$ by more than one price, inserting
$j$ dominates that last start $i$ for all future ends at least one floor
beyond $j$, by the sum-of-squares splitting identity. The code checks
against unpruned fits on the first three paths for rates up to 64,
checks traceback scores, and compares paired optima at the same count.
In the summary, `reuse` is the target. The auxiliary `cross` column
is the trapezoid estimate of $-X/L$ in the comparison notation.
`optimism` adds this to reuse, a distinct covariance diagnostic.
The trapezoid integrates the conditional mean given uniform grid values.
For the secant calculation only the unconditional zero mean of the
common integral is needed. All numerical runs use floating point.
