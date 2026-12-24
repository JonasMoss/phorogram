# Does an adaptive split dictionary have one AMISE constant?

[Lean model](../lean/HaarRisk/RecursiveModel.lean) ·
[Delay theorem](../lean/HaarRisk/Phase.lean) ·
[Rational splits](../lean/HaarRisk/RationalPhase.lean) ·
[Finite dictionary gap](dictionary-gap.md)

**Status.** Lean verifies the convergence argument for a recursive model
on a random field with measure-preserving child restrictions. This includes uniform convergence to a continuous profile in the lattice case.
The Brownian instance and transfer to empirical histograms below are a
mathematical proof draft for review. The risk is integrated squared
error with empirical heights and exact split fractions. Rounding and fitted
pilots require separate arguments.

## Statement

Fix a nonempty finite $S\subset(0,1)$. Start at $[0,1]$, choose a fraction
from S at each split and allow stopping anywhere. Write $L_n^*$ for the
samplewise infimum over finite trees, with no depth cap. Put $m=n^{1/3}$,
$w=(f|f'|)^{2/3}$, $J=\int_0^1w$, and
$$
 A=\{-\log p,-\log(1-p):p\in S\},\qquad
 H=\operatorname{span}_{\mathbb Z} A .
$$
For each fixed density $f\in H^1[0,1]$ the proposed formula is
$$
 m^2 E L_n^*
 =\int_0^1 w(x)\,
 P_S\!\left(\log m+\tfrac13\log\frac{|f'(x)|^2}{f(x)}\right)dx+o(1).
 \tag{1}
$$
Define the integrand as zero where $w=0$. If H is dense, $P_S$ is constant,
giving $C_S J$. Otherwise $H=h\mathbb Z$ with $h>0$ and $P_S$ is continuous
and h-periodic. A constant function qualifies. Neither nonconstancy of
the Haar profile nor strict improvement on adding a cut follows from this
argument.

One asymmetric rational fraction suffices for the dense case. Thus 40%
alone, 40–60, and 30–50–70 all have the single-limit mechanism. With
midpoints alone $h=\log 2$. In (1) a lattice phase is averaged with a
density-dependent shift. To test for a surviving phase, take
$f(x)=c(a+bx)^2$ with $a,b>0$ and c normalizing the integral. Then
$|f'|^2/f=4cb^2$ everywhere. No averaging over different phases occurs.
This reduces the question of universal convergence for Haar to whether
its Gaussian phase profile is constant.

## 1. One inequality gives the limit

For standard Brownian motion B on $[0,1]$, let
$$
 g(x)=E\inf_T\sum_{I\in T}\left[
 \frac{e^{2x}|I|^3}{12}
 + e^{-x}\frac{B(I)^2}{|I|}
 \right],
 \qquad B([u,v])=B(v)-B(u).
$$
T denotes the terminal intervals of a legal tree. This uses one process
for all choices. The relative child fields are $B(pt)/\sqrt p$ and
$(B(p+(1-p)t)-B(p))/\sqrt{1-p}$, each with the original law by Brownian
scaling. With $Z=B(1)$ these are precisely the inputs to the Lean
**SplitField** recursion. Multiplying a child's cost at $x+\log p$ by p
gives its contribution in parent coordinates. This identifies the two
definitions by induction on finite trees. The infimum is countable and
bounded by the one-bin cost.

By committing to a given first cut and optimizing inside both children,
for **every** $p\in S$ we have
$$
 g(x)\le p g(x+\log p)+(1-p)g(x+\log(1-p)).
 \tag{2}
$$
The inequality avoids exchanging the expectation and the minimum over
orientations. Every fixed tree cost changes by a factor at most
$e^{2|x-y|}$ between x and y. This passes to the infimum and expectation,
giving continuity. By (2) an upper bound on a window of length W equal
to the sum of the two positive delays of any one split persists forever.
In particular g is bounded and uniformly continuous on the positive tail.

[Delay.lean](../lean/HaarRisk/Delay.lean) proves the key propagation step.
Let $L=\limsup_{x\to\infty}g(x)$. A drop to $g(x)\le c<L$ sufficiently
far out implies $g(x+a)\le c_a<L$ for each fixed $a\in A$. Indeed one
child has value at most c, with positive weight, and the other has value
at most $L+\epsilon$. Iterate for any finite sum of delays. If a low
interval of width $s>0$ recurs arbitrarily late, with $s\in H$, write
$s=a-b$ with a and b nonnegative sums of delays. Choose N with $Ns>W$.
The $N+1$ delays
$$
 i a+(N-i)b=Nb+i s,\qquad 0\le i\le N,
$$
move the low interval to consecutive intervals covering a full window.
There are only finitely many drops to consider, so the new bounds still
have maximum strictly below L. Persistence contradicts the limsup.

For dense H any recurrent dip would supply such an interval by uniform
continuity. For $H=h\mathbb Z$ apply the same argument to the staircase
$x\mapsto g(r+h\lfloor x/h\rfloor)$, which satisfies (2) exactly.
Lean proves convergence for each r. The factor bound above gives
equicontinuity of $r\mapsto g(r+kh)$ on $[0,h]$ as $k\to\infty$, hence
uniform convergence. Lean uses a subsequence of phases in the compact interval in **lattice_profile**. The two endpoint limits coincide
by shifting k. Thus in both cases $g(x)-P_S(x)\to0$.

**Rational test.** In a cyclic group the two delays of a rational split
$i/(i+j)$ in lowest terms are commensurate. Hence some positive powers
of $i/(i+j)$ and $j/(i+j)$ coincide. Clearing denominators forces i to
divide a product of powers of j and $i+j$, both coprime to i, hence
$i=1$. Likewise $j=1$. This is **rational_dense** in Lean.

## 2. Empirical counts to Gaussian noise

The rest of this note is on paper. Use the continuous representative of f.
For a signal u and noise coefficient v define the Gaussian objective
$$
 R_m(T;u,v)=m^2\|u-\Pi_T u\|_2^2+
 \frac1m\sum_{I\in T}\frac{W(v1_I)^2}{|I|},
$$
where W is isonormal white noise and $\Pi_T$ averages on each leaf.
Write $V_m(u,v)=\inf_T R_m(T;u,v)$. Throughout u is absolutely continuous
with square integrable derivative and v is bounded measurable. The empirical
scaled loss has exactly this form with $u=f$ and $W(v1_I)$ replaced by
$\sqrt n(P_n-P)(I)$, by orthogonality.

Let $\eta=\min_{p\in S}\min(p,1-p)>0$. Truncate a tree at the first nodes
of length at most $\rho/m$ on each branch. For fixed $\rho>0$ and large m
the resulting leaves have length at least $\eta\rho/m$. The noise term
only decreases by Cauchy–Schwarz for additive increments. The extra bias
is at most $\rho^2\|u'\|_2^2$ by the interval Poincaré bound. This works
simultaneously for every tree, in either model. Imposing this minimum
therefore increases the infimum by at most that amount.

Use the standard Komlós–Major–Tusnády coupling for the uniform empirical
CDF and a Brownian bridge. The fixed-n exponential tail version gives
an $L^2$ bound $O(\log n/\sqrt n)$ on the supremum error for the
$\sqrt n$-scaled empirical process (Komlós, Major and Tusnády, 1975,
*An approximation of partial sums of independent RV's, and the sample DF. I*).
Apply the quantile transform and take left limits for half-open cells.
For a fixed minimum $\delta/m$, the difference between the two square
roots of the restricted infima is bounded by
$$
 \frac{2\sqrt m}{\delta}\sup|\text{coupling error}|,
$$
by the reverse triangle inequality, since there are at most $m/\delta$
cells. This tends to zero in $L^2$. Add an independent normal times the
CDF to the bridge to obtain Brownian motion on probability time. The
square of this additional norm is at most
$Z^2\sum_I P(I)^2/(m|I|)\le Z^2\|f\|_2^2/m$. The increments now have
the joint law of $W(\sqrt f\,1_I)$ on all candidate intervals.

The expected infima are bounded uniformly in m by splitting deterministically
to first width at most $1/m$, giving bias at most $\|f'\|_2^2$ and at
most $m/\eta$ noise terms of bounded mean before division by m. The same
comparison applies to the restricted infima for small $\rho$. Thus the
square-root comparisons also compare means by Cauchy–Schwarz. Send m to
infinity and then $\rho$ to zero. It suffices to evaluate $EV_m(f,\sqrt f)$.

## 3. Uniform approximation by simple coefficients

For any $s\in(0,1]$ the following bound is simultaneous over disjoint
intervals chosen using W:
$$
 E\sup_{\mathcal I}\sum_{I\in\mathcal I}
   \frac{W(v1_I)^2}{|I|}\le C\|v\|_\infty^2/s,
 \qquad s\le |I|\le 2s.
 \tag{3}
$$
Group left endpoints by grid cells of width s. At most one starts in
each half-open cell. Each increment is bounded by twice the largest
absolute increment from the grid cell's left end over the next $3s$,
clipped at 1. The martingale maximal inequality bounds the expected
square by $C s\|v\|_\infty^2$. Summing proves (3). Use the continuous
version of the stochastic primitive, or restrict to the countable endpoints
used here.

Impose the upper width $L/m$ by further splitting any larger leaf with
a fixed fraction until the first width at most $L/m$. Bias decreases.
New intervals have lengths in $[\eta L/m,L/m]$. By (3) summed over
dyadic scales their entire expected noise contribution is at most
$C_\eta\|v\|_\infty^2/L$, uniformly even for the optimizing tree. Combined
with truncation, imposing the band $[\eta\rho/m,L/m]$ increases the mean by
at most $\rho^2\|u'\|_2^2+C_\eta\|v\|_\infty^2/L$ for $L\ge1\ge\rho$.

On that band, compare two coefficient pairs using the same W. The
$L^2$ distance between the square roots of the two restricted infima is
at most
$$
 L\|u'-\tilde u'\|_2+
 C_\eta\rho^{-1/2}\|v-\tilde v\|_\infty .
$$
For bias use Poincaré on every leaf and for noise sum (3) on dyadic scales
starting at $\eta\rho/m$. This proves a uniform approximation principle.
First choose small $\rho$ and large L, then approximate $u'$ by step
functions in $L^2$ and v uniformly by step functions on a common finite
interval partition. Here $v=\sqrt f$ is continuous. Integrate the first
step function to get a continuous piecewise affine signal. The coefficient
pairs need not themselves be densities.

## 4. Localizing without assuming deterministic macro splits

For fixed step coefficients require every branch to continue until its
first node of width at most $\gamma$, with $\gamma>0$ fixed. By the same
refinement estimate (3) this costs $O_\eta(\|v\|_\infty^2/(m\gamma))$ in
mean. There are only finitely many possible first-crossing layouts for
fixed $\gamma$, since widths decay at least geometrically. Each of their
blocks has length in $[\eta\gamma,\gamma]$. Below that frontier allow
arbitrary legal subtrees.

For a fixed layout the square root of its optimum is $\|v\|_\infty/\sqrt m$-Lipschitz
under Cameron–Martin shifts by Bessel's inequality for the normalized
leaf indicators, applied after multiplying the shift by v.
Apply Gaussian Poincaré first
to minima over finitely many trees in their finite Gaussian span, then
pass to the countable infimum by domination by one fixed admissible tree.
The root variance is at most $\|v\|_\infty^2/m$. The expected layout
cost is bounded for large m by continuing each block to size $1/m$.
Cauchy–Schwarz therefore gives $o(1)$ mean absolute deviation of each
layout cost from its mean. For finitely many layouts, taking the minimum
after seeing the data changes the minimum of their means by $o(1)$.
No independence of competing layouts is needed.

On a block of length b with constant slope a and constant noise amplitude
v, Brownian scaling gives the exact mean optimum
$$
 b(|a|v^2)^{2/3} g\!\left(\log\big(mb(a^2/v^2)^{1/3}\big)\right).
$$
For $a=0$ use the one-bin cost $v^2/m$, and for $v=0$ the infimum is
zero by repeated refinement. Every legal b is a product of child
fractions, so $\log b\in H$. Replacing g by its limit profile removes
$\log b$ exactly in the leading term, in both the dense and lattice
cases. The result is additive regardless of which layout was chosen.

Only blocks containing a step discontinuity in their interior are
unaccounted for. Their total length is at most the number of breakpoints
times $\gamma$. The target integral there is bounded by a constant times
that length. For the actual mean cost, refining to width at most $1/m$
bounds it above by the local derivative energy plus a constant times
length, and zero bounds it below. Step slopes are bounded for this fixed
approximation. Send m to infinity first, then $\gamma$ to zero.

Finally choose step approximations converging almost everywhere as well
as in the norms of Section 3. The limiting integrand with parameters
$(a,v)$ is continuous uniformly in the log phase away from the axes
by uniform continuity of the periodic profile. At either axis use the
bound $C |a|^{2/3}|v|^{4/3}$. These bounds are uniformly integrable since
the slopes are bounded in $L^2$ and the amplitudes in $L^\infty$.
Vitali applied to the supremum of the integrand difference over phase
completes (1), including densities with zeros.

## What remains

Formalize the white-noise instance and the empirical transfer. Determine
whether the lattice profile is genuinely nonconstant. Even in the dense
case, identifying $C_S$ and proving strict improvement under enlargement
of S are separate problems. The one-level [40–60 separation](haar-risk-lean.md)
does not compare the two recursive constants.
