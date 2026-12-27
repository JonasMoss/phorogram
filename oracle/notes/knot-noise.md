# How much noise comes from moving the knots?

In the [unit-slope Brownian model](homogeneous-gap.md), the troublesome
point $(\delta,\lambda)=(1.58,0.24)$ is a difficulty for a proof
bound. It need not minimise actual risk. Here is a way to measure
what is going on there, with separate results for finite lattices,
single splits and the unrestricted continuous problem.

[Hindsight over widths and prices](#hindsight-over-all-widths-and-prices)
gives the same long-interval risk as the best fixed pair. This minimum
is attained. A strict comparison with equal bins at every fixed pair
would therefore give a uniform gap.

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
