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

At width $1.9$ and price zero a deterministic comparison
with equal bins is open. The [cell test](#a-one-sided-test-using-the-minimum-in-each-cell)
bounds the continuous risk using the difference of two expected
scores and an explicit time correction. Both scores can be
[updated one cell at a time](#reading-one-cell-at-a-time).
There are two ways to check the upper score. One uses
[averages of score vectors](#averaging-several-next-vectors)
with [one-cell integrals](#integrating-a-certificate-row).
The other [groups successive bins](#keeping-the-best-split-inside-each-group)
into a matrix indexed by durations. With sixteen cells
per floor, its [first 33 group sizes](#a-window-measured-from-the-preceding-cut)
cannot meet the proposed budget. Comparing
[three neighboring cut positions](#using-two-preceding-cut-positions)
gives $P_G<1.17925$ (**Computer-assisted** for both results).
The [seven-bin test](#a-sharper-statistical-test-at-seven-bins)
gives a one-sided lower endpoint of 1.2365 even with
both parameters free (**Simulation**).
A [direct test](#direct-confidence-bound-for-the-upper-pressure)
gives a statistical upper endpoint of $0.867190$ for
$P_G$ at error level $10^{-12}$ (**Simulation**). Combining
it with a [continuous lower score](#a-lower-confidence-bound-for-the-continuous-score)
clears the equal-bin benchmark at this one tuning
(**Simulation**). [Counting the relevant spans](#the-error-for-a-fixed-bin-count)
explains why grouping by a fixed number of bins costs
an extra factor of $\sqrt{\log k}$ compared with
[grouping by distance](#ending-a-group-at-a-prescribed-distance)
at comparable spans (**Paper**). The
[separate score estimates](#a-matrix-using-only-the-previous-duration)
suggest a margin at sixteen cells per floor (**Simulation**).
The [remaining calculation](#what-remains-to-certify) gives a
sufficient numerical target for each score.

See [the verification commands and proof dependencies](#resuming-the-radius-six-calculation)
for the current calculation at width $1.9$ and price zero.
The [deterministic count](#two-increments-at-a-common-cut) is
still far from the target. The [continuous samples](#using-both-extrema-and-the-unrounded-loss)
give a much closer comparison, with [secondary evidence](#what-the-loss-sample-says-about-equal-bins)
at a larger error rate.

The [window bounds](#finite-windows-with-unknown-endpoints) let the
outer cuts vary and converge to the risk on compact parameter boxes.
An alternative at zero price uses the [first time a cheap stretch
can finish](#first-completion-of-a-cheap-stretch).
A [lattice experiment](#how-large-a-window-at-zero-price) tests this
at floor $1.9$ and price zero. At radius six, [increment boxes](#cost-of-the-direct-calculation-at-radius-six)
can lose the entire improvement over the bias. [Boxes in the mesh heights](#integrating-over-heights-instead-of-increments)
with bridge tubes avoid this obstruction. [Finite linear observations](#what-finite-linear-observations-can-certify)
alone, even exact heights, give only the bias as a pathwise
guarantee. A [comparison of three bins with two](#grouping-paths-by-height-barriers)
gives a common bound on many height boxes and quantifies the gain over
the pointwise minimum without the score constraint. The [tent bound](#a-tent-of-arbitrary-height)
grows quadratically on large peaks. The [tail probabilities](#how-often-a-large-loss-is-forced)
have matching upper and lower bounds up to constants.
At $d=1.9$ the [pointwise benchmark](#how-many-paths-must-the-score-comparison-cover)
has mean below $0.325$. Even using the full score comparison on
any $7.5\%$ of paths and that benchmark elsewhere falls short.
For a common list the [lower tail](#paths-close-to-the-minimum-loss)
has order $\sqrt v$ for excess $v$ near zero. Even allowing
[all competing lists with as many or more bins](#why-moving-the-cuts-alone-cannot-suffice)
leaves the mean too low to prove the comparison.
[Replacing two interior cuts by one](#one-new-cut-in-place-of-two)
strictly raises the mean over the common list minimum. Including
the neighbours of the central bin gives a mean lower bound
above $0.3321705$ at $d=1.9$ and zero price with the two-bin tests.
[Using only the total noise increment](#what-the-total-increment-can-certify)
for a pair leaves too much freedom even if the path determines
which pair to test. [Keeping both increments at the shared cut](#two-increments-at-a-common-cut)
gives a lower mean above $0.3321334$ for a common list and bounds
the first 20 loss levels. The [combined sum](#other-disjoint-paths-and-the-combined-sum)
adds disjoint score contributions at all 32 levels.
The [phase bounds](#how-high-the-score-tests-must-reach) force
three-to-two gains above level seven if the count is to reach eight.
[One split](#a-single-split-can-cross-all-32-levels) can also
reverse all 32 decisions after every three-to-three test passes.
For [two neighbouring triples](#sharing-two-bins-between-neighbouring-triples),
agreement on both bins can reverse the decision at each of the
32 loss levels, even when the nearest cut already agrees.
There is an [explicit probability bound](#an-explicit-crossing-at-the-first-level)
for the first level. [Adding a second triple](#the-second-triple-can-change-all-32-decisions-at-once)
on each side can reverse all 32 decisions on the same path.
At the first level a [dip on one side](#a-first-level-crossing-from-a-dip-between-possible-cuts)
gives a probability bound for this step and adds to the lower count.
After the three-bin tests, the [remaining two-bin challengers](#where-the-two-bin-test-can-still-win)
use disjoint parts of the middle bins. Testing [overlapping triples](#overlapping-triples-in-narrow-strips)
there rules out even a freely translated unit lattice on most paths.
[Conditioning on very low loss](#which-very-cheap-lists-pass-both-tests)
forces the lattice all the way to the outer strips in the limit.
This gives a [small-loss ratio](#a-bound-on-the-small-loss-ratio)
for the joint and separate tests. In the [stationary fit](#very-low-loss-for-the-stationary-fit)
the lower tail decays faster than the square-root law in a fixed window.
[Testing both two and three bins](#testing-three-consecutive-bins-against-two-on-the-lattice)
on every triple clears $r_*$ in sample means on four grids (**Simulation**).
There are [paths crossing the benchmark](#when-the-two-tests-require-different-cuts)
only when both tests use the same list. In the [same samples](#how-much-do-crossings-contribute)
even the full gain on those paths leaves the mean short if one uses
the separate minima elsewhere (**Simulation**). The [gain over the common
list without score tests](#the-gain-from-applying-both-tests) then has
the same upper tail order as with full score optimisation.
On long intervals, [replacing disjoint triples](#replacing-three-bins-near-the-maximum-count)
forces a positive fraction of spare length at every price at $d=1.9$.
At this width and zero price the [fixed unrounded-loss test](#refine-only-the-affordable-continuations)
clears $r_*$ (**Simulation**). A deterministic proof for the full
window mean remains open.
See [how to resume the calculation](#resuming-the-radius-six-calculation).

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

## Replacing three bins near the maximum count

### A count bound using only three bins against two

**Proposition (Computer-assisted).** At floor $d=1.9$, the following
holds with probability at least $1-\exp(-cL)$ for all sufficiently
large $L$, with an absolute $c>0$. Use $L$ for the horizon in
units of $d$. Every list of $m$ bins of widths at least $d$ with
$$
 1-m/L\le1/150
$$
admits more than $10^{-8}\lfloor149L/450\rfloor$ disjoint triples
of consecutive bins on which a replacement by two bins with the same
outer endpoints increases the unpriced score by more than $0.01$.
The two new widths can be taken strictly above the floor. Thus such
lists have score deficit above $3\cdot10^{-11}L$ at every nonnegative
price. This bound uses no assumption on loss. The
[ordered-cut bound](homogeneous-gap.md#ordered-cuts-and-little-spare-length)
gives a stronger count restriction under a loss bound.
An independent AI agent checked this proof and the program. No human has read this.

**A search from left to right.** In floor units the cumulative data
are $Y(x)=W(x)+Tx^2/2$, $T=d^{3/2}$, with standard Brownian $W$
extended to the half line. Scores are unchanged. Starting at $x$,
consider for $0\le h\le0.15$ all four cuts
$$
 x+j+u_j,\qquad j=0,1,2,3,\qquad 0\le u_0\le u_1\le u_2\le u_3\le h.
$$
Call a triple admissible if no two-bin competitor with a single
interior cut in $[x+1+h,x+2]$ improves unpriced score by more
than $0.01$. The whole interval is feasible. A strict improvement
above this threshold persists at an interior point, with both new
widths strict. Let $S(x)$ be the least $h$ admitting any triple,
or $0.15$ if none exists. We will show
$$
 E S(0)>0.0203. \tag{T3}
$$
Existence at one $h$ implies existence at every larger $h$ in the
range. The comparison is continuous in the cuts, $h$ and the path
on compact intervals. By compactness the existence test at $h$ is
closed and uses only the path through $x+3+h$. Thus whenever $x$
is a stopping time so is $x+3+S(x)$. By the strong Markov property
$S(x)$ has the starting law independently of the path up to $x$,
since adding an affine function does not change score differences.

Put $n=\lfloor149L/450\rfloor$. Fix a subset of at most $10^{-8}n$
indices among $0,\ldots,n-1$. Starting at $x_0=0$, advance by three
at these indices and by $3+S(x_i)$ at the others. If a list has at
least $3n$ bins and its disjoint triples beginning at bins $3i+1$
have no improvement above $0.01$ except possibly at the chosen
indices, its cut after bin $3i$ is at least $x_i$ by induction.
Indeed in a tested triple the shifts measured from $x_i$ are
nonnegative and ordered. If the last shift is below $0.15$ then
the triple is admissible there. Thus $x_n\le L$.

But $(L-3n)/n\to3/149<0.02014$. For each fixed subset the $n$
increments beyond three are independent, lie in $[0,0.15]$ and
by (T3) have average expectation above $0.02029$. Hoeffding's
inequality gives $P(x_n\le L)\le\exp(-2\cdot10^{-6}n)$ for large
$L$. There are at most $\exp(2\cdot10^{-7}n)$ subsets, by the
binomial entropy bound $H(p)\le p(1-\log p)$ at $p=10^{-8}$.
This proves the claim from (T3). All the replacements can be made
together, each also saving one price.

**Three gaps and four strips.** Take $x=0$ and fix $0<h\le0.15$.
Write $g=1-h$. The incumbent has three bins, each containing one
whole gap of length $g$ between the strips $[j,j+h]$.
Subtract the common affine slope $T(3+h)/2$ from the data. Also
subtract the average Brownian slope $m_0$ across the three gaps
combined. The remaining slopes across the gaps are
$$
 z_1=-a-w/2,\qquad z_2=w,\qquad z_3=a-w/2.
$$
By taking orthogonal contrasts of the three increments,
$m_0,a,w$ are independent normals with means $0,T,0$ and
variances $1/(3g),1/(2g),2/(3g)$ respectively. Condition on
$a,w$. The middle gap has, in addition to its chord, a standard
Brownian bridge scaled by $\sqrt g$ and the deterministic term
$-Tg^2u(1-u)/2$ at fraction $u$ of the gap. Let $B$ be the
negative of this standard bridge. It is independent of $m_0$ and
the paths of increments on the strips.

Take trial heights $-r,r$ for the challenger, $r>0$ chosen using
$a,w$. For a constant height $f$ on a segment with detrended
increment $X$ and length $l$, use score $2fX-lf^2$. Replacing it
by the empirical height gains $(X-fl)^2/l$. Use trial heights $z_i$
for the incumbent. By direct integration on the gaps the challenger's
trial advantage there is
$$
 4r\sqrt g\left[B(u)+\sqrt g\,w(1/2-u)+Tg^{3/2}u(1-u)/2\right]
 -g[r^2+2(a-r)^2+3w^2/2].
$$
On the strips there are six possible pieces. List the challenger
height $f$, incumbent height $z$ and deterministic slope $b$ at
the strip centre for each piece,
$$
 (-r,z_1,-3T/2),\ (-r,z_1,-T/2),\ (-r,z_2,-T/2),\
 (r,z_2,T/2),\ (r,z_3,T/2),\ (r,z_3,3T/2).
$$
Every piece is a prefix or suffix of its strip. Its adverse trial
score difference is bounded simultaneously over all endpoints
by a nonnegative variable with conditional expectation at most
$$
 h[(f-b)^2-(z-b)^2]_+
 +|f-z|\left[2\sqrt{2h/\pi}+h\sqrt{2/\pi}\,\sigma+Th^2/4\right],
 \qquad \sigma=1/\sqrt{3g}.
$$
Indeed take separate positive maxima for the constant term at
the centre, the signed Brownian increment, the term in $m_0$
and the residual linear drift. Reflection gives the Brownian
mean, $E(m_0)_+=\sigma/\sqrt{2\pi}$ and a prefix or suffix
has absolute first moment about the centre at most $h^2/8$.

For the incumbent's empirical gain write
$\mu_i=(i-2)T$, $i=1,2,3$. Each bin length is at least one
and the gap contributes zero residual at $z_i$. Its two strip
residuals together have absolute supremum with conditional $L^2$
norm at most
$$
 D_i=2\sqrt{h(1+2/\pi)}+Th/2+
                 2h\sqrt{\sigma^2+(z_i-\mu_i)^2}.
$$
For the noise, bound the positive supremum by the sum of two
independent absolute normals of variance parameter $h$, and
likewise for the negative supremum. The square of the larger is
at most the sum of the squares. Relative to $\mu_i$ the deterministic
drift has opposite signs on the strips and integrates in absolute
value to $Th/2$ on each full strip. The last term bounds the
constant offset on length at most $2h$. Apply the triangle
inequality in $L^2$.

Let $v$ be the sum of $0.01$, the gap deduction, the six strip
bounds and $\sum_i D_i^2$, divided by $2r\sqrt g$. The same
expression using the underlying random upper bounds defines a
nonnegative random threshold $V$ independent of $B$ conditionally
on $a,w$, with conditional mean at most $v$. Every triple is
defeated at once if
$$
 2\max_{0\le u\le1}
 \left[B(u)+\sqrt g\,w(1/2-u)+Tg^{3/2}u(1-u)/2\right]> V.
$$

**A crossing probability.** Write $b=\sqrt g\,w$ and
$M=\max_u[B(u)+b(1/2-u)]$. For a fixed threshold $v>0$ put
$D=(v^2-b^2)_+$ and $R(v)=\bar\Phi(v)/\varphi(v)$. For any
$0\le\beta\le 2.05\le Tg^{3/2}$ the crossing probability at $v$
is at least
$$
 \exp\left[-D/2+\beta D R(v)/4-\beta^2/24\right]. \tag{C3}
$$
When $v\le |b|$ the crossing has probability one by reflection.
Otherwise $P(2M>v)=\exp(-D/2)$ and
$$
 E\left[\int_0^1 B(u)\,du\ \middle|\ 2M>v\right]=D R(v)/4.
$$
To see this let $I=\int B$, which has variance $1/12$ and
$\operatorname{Cov}(I,B(u))=u(1-u)/2$. Exponential tilting by
$\exp(\beta I-\beta^2/24)$ adds $\beta u(1-u)/2$ to the
bridge. Differentiating at zero for a smooth bounded function
$F(2M)$ with bounded derivative gives
$$
 E[I F(2M)]=E[F'(2M)U(1-U)],
$$
where $U$ is the unique maximising time. This follows by testing
the two maximisers in each other's path and using uniqueness and
compactness. Approximate the step at $v$ by smooth transitions with
derivatives of mass one on shrinking intervals. By the
[conditional time formula](homogeneous-gap.md#the-joint-law-needed-for-the-decision)
for bridge endpoint $-b$, the conditional mean of $U(1-U)$ at
$2M=v$ is $D R(v)/(4v)$. It is continuous there, and $2M$ has
density $v\exp(-D/2)$. This proves the conditional identity.
Now tilt at $\beta$ and use Jensen conditional on crossing by
the untilted process. Increasing the added parabola can only help,
proving (C3).

**Integer calculation.** The
[checker](../sim/homogeneous/check-local-triples.py) uses a
rectangular grid on $0\le a\le6$, $0\le |w|\le3$ of step $1/20$.
The joint density in these variables is
$$
 \frac{\sqrt3\,g}{\pi}
 \exp[-g(a-T)^2-3g w^2/4].
$$
Use $\sqrt3/\pi>0.55132$ and bound each squared deviation from above
on its cell. Each cell tries $r$ equal to $0.8,0.9,1$ times its
$a$ midpoint, raised to $0.5$ if necessary. Take the smallest upper
bound on $v$. Bound squares of linear combinations by endpoint
bounds, reversing for subtracted squares. In particular use
$\sum|f-z|=4\max(|r-a|,|w|/2)+2\max(r,|w|)$ for the six pieces.
Both this sum and the total deductions are unchanged by reflecting
$w$ and swapping left and right.

To integrate over the random $V$ use affine minorants of (C3).
Round $|b|$ down to a multiple of $0.1$ at the smallest value in
the cell, capped at $2.5$. At $v=i/1000$, $1\le i\le6000$, use
$$
 R_0=\frac{v(v^2+5)}{v^4+6v^2+3}\le R(v)
$$
by integrating $(x-v)^4\varphi(x)$ over $x>v$. Use the rounded
$|b|$ to compute $D$ and round $\min(2.05,3D R_0)$ down at
$10^{-4}$ for $\beta$. Check $\beta R_0\le2$, so rounding
$|b|$ down is safe. For a slope $-j/1000$ with
$j=1,11,\ldots,691$ use as intercept the minimum of $6j/1000$
and all the right-end probability bounds plus $j(i-1)/10^6$.
Monotonicity of the true crossing probability in the threshold
proves the line valid on each interval and it is nonpositive beyond
six. Take expectations first, then maximise over the lines and
zero at the upper bound on $E[V\mid a,w]$ rounded up at $0.001$.

The program uses $2.618969<T<2.618970$,
$\sqrt{2/\pi}<0.798$ and $1+2/\pi<1.637$. In units of $10^{-6}$
it adds two units to the radius $3/80$ for combinations of $a,w$
involving a rounded deterministic slope. Square roots round by
integer square root, adding one unit for upper bounds. Exponentials
$e^{-z}$ are bounded below by $(1-z/2^{32})^{2^{32}}$, rounding
down at $10^{-16}$ at the start and each squaring. Round the final
probability at each $h$ down to millionths.
The right sums at $h=i/400$, $1\le i\le60$, give
$E S(0)\ge0.020316765$. Indeed the events used at each $h$ imply
$S(0)\ge h$, which includes the possible atom at the cap.

### The score recovered at nearly maximal counts

**Proposition (Computer-assisted).** At $d=1.9$ group a list into consecutive
disjoint triples starting at its left end, dropping at most two
bins. In each triple take the positive part of the best unpriced
score gain from keeping the outside cuts and replacing both inside
cuts by one new cut. Write $G_L$ for the sum and use floor units
for the horizon $L$. Almost surely, simultaneously for every
sequence of feasible lists with $L\to\infty$ and $m/L\to1$,
$$
 \liminf G_L/(1.9L)>0.402 .
$$
The denominator is length in original units. The same lower bound
holds for the score deficit at any nonnegative price since all the
replacements can be made together. There is no loss hypothesis.
An independent AI agent checked the proof and arithmetic. No human has read this.

**One triple.** Use three deterministic unit bins, the notation
$a,w,T$ of the preceding calculation at $h=0$, and again centre
the data so the increment over the three bins vanishes. The old
score is $2a^2+3w^2/2$. For the new cut use the maximiser $U$
of the negative middle Brownian bridge and call its height $M$.
The two increments are $-Z,Z$ with
$$
 Z=a+(1/2-U)w+TU(1-U)/2+M.
$$
The new score is $3Z^2/(2+C)$, $C=U(1-U)$, because the widths
are $1+U,2-U$. They are strict almost surely.

For an event $E$ determined by $M$, write
$p=P(E)$, $m_E=E[M;E]$, $c=E[C;E]$ with $p>0$. Conditional on
the bridge, $Z$ has mean $T(1+C/2)+M$ and variance
$1/2+(2/3)(1/4-C)$. Use Cauchy on the conditional mean squared
divided by $2+C$ and use $2+C\le9/4$ for the variance term.
The expected gain counting only $E$ is at least
$$
 \frac{3[T(p+c/2)+m_E]^2}{2p+c}+\frac89(p-c)-(2T^2+2)p.
$$

For $E=\{2M>x\}$ with $x\ge0$ put $P_x=e^{-x^2/2}$,
$J_x=\int_x^\infty e^{-v^2/2}\,dv$. The three inputs are
$$
 (p,m_E,c)=\left(P_x,\frac{xP_x+J_x}2,
                    \frac{(x^2+2)P_x-x^3J_x}{12}\right).
$$
Indeed $2M$ has density $v e^{-v^2/2}$, and the conditional time
formula gives $E[C\mid 2M=v]=v J_v/(4P_v)$. Integrate by parts.
For $1<2M\le2$ and $2M>2$ the triples of inputs in units of
$10^{-5}$ lie between
$(47119,33826,8884)$ and that triple plus two in each coordinate,
and between $(13533,16384,2965)$ and that triple plus two.
Use the degree 15 and 16 Taylor sums for $e^{-z}$ at
$z=v^2/2$ on $[0,2]$, also integrating them to subtract from
$1.25331413<\sqrt{\pi/2}<1.25331415$. Substituting the adverse
endpoints with $T>2.61896$ and $T^2=6.859$ gives lower bounds
$1.228$ and $1.066$. Thus the mean positive gain from the best
new cut exceeds $2.294$. The [same checker](../sim/homogeneous/check-local-triples.py)
verifies these two substitutions.

**Uniformity over lists.** Fix $0<\epsilon<1/2$ and a cap $K>0$.
Let $F(x)$ be the minimum of the positive gain capped at $K$ over
triples with cuts $x+j+u_j$, $j=0,1,2,3$, and
$0\le u_0\le u_1\le u_2\le u_3\le2\epsilon$.
This is a continuous functional of Brownian increments on
$[x,x+3+2\epsilon]$. The interval of feasible new cuts varies
continuously, has length at least one and strict cuts are dense.
Translation of the deterministic signal adds a common affine
term and leaves all gains unchanged.

Write the actual cuts as $i+s_i$ with nondecreasing $s_i$ and
$n=\lfloor m/3\rfloor$. Put $k_j=\lfloor s_{3j}/\epsilon\rfloor$
for $0\le j<n$. Since $s_m=L-m=o(n)$, all but $o(n)$ triples
have $s_{3j+3}-s_{3j}\le\epsilon$. For those triples the actual
positive gain dominates $F(3j+\epsilon k_j)$. For any deterministic
nondecreasing integer labels $0\le k_j\le\eta n$, these variables
have the same expectation as $F(0)$ and are independent on each
parity by disjointness of the intervals of increments. For each
fixed tolerance the probability their mean falls below its
expectation by that tolerance is exponentially small in $n$, by
Hoeffding on each parity. The number of label sequences is
$\binom{n+\lfloor\eta n\rfloor}{n}$, whose exponential rate
tends to zero with $\eta$. Choose $\eta>0$ sufficiently small and
apply a union bound and Borel–Cantelli. Almost surely all the
actual labels are covered eventually, and ignoring $o(n)$ terms
of size at most $K$ costs $o(n)$.

Using countable tolerances gives $\liminf G_L/n\ge E F(0)$.
Now send $\epsilon$ down to zero and $K$ up to infinity along
sequences. Continuity and monotone convergence recover the
fixed-triple mean. Since $n/(1.9L)\to1/5.7$ and
$2.294/5.7>0.402$, the result follows.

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

## Finite windows with unknown endpoints

**Theorem (Paper).** At zero price one can bound the risk from below
by letting an adversary choose both outside cuts of a finite fit. The
bounds increase to the actual risk. There is also a version at every
price, uniform on compact parameter boxes, given below. An independent AI
agent refereed (W) and the restriction argument and found no error. It
only read the parts for positive prices, the lattice and the
certified test. No human has read this.

Fix a floor $d>0$ and let $W$ be two-sided standard Brownian motion.
For a bin $I$ of length $l$ put
$$
 c(I)=l^2/12+(\Delta W_I/l)^2.
$$
Let $C_u$ be the average of these densities on $[-u,u]$, weighting
each bin by its overlap divided by $2u$. At $u=0$ use the density at
zero, taking the cheaper of the incident bins at a cut. For the
stationary partition $\Pi$ in (L), $E C_u(\Pi)=R(d,\lambda)$ for
every fixed $u\ge0$ by stationarity.

For $H>2d+u$ allow endpoints
$$
 a\in[-H,-H+2d],\qquad b\in[H-2d,H].
$$
Take partitions between them with all widths in $[d,2d]$. Let
$Z^{\rm ex}_{H,u}$ be the **infimum** of $C_u$ among these lists
which maximise the score at their endpoints against all partitions
of widths at least $d$. Allow every winning count and every tie.
There is a useful compact relaxation. In defining $Z_{H,u}$ require
only that no alternative partition with every width **strictly
greater** than $d$ has higher score. Then
$$
 E Z_{H,u}\ \le\ E Z^{\rm ex}_{H,u}\ \le\ R(d,0),\qquad
 Z_{H,u},Z^{\rm ex}_{H,u}\ \uparrow\ C_u(\Pi)
 \quad\text{almost surely and in }L^1 .
 \tag{W}
$$
Here $u$ stays fixed. In fact the two statistics eventually equal
the limiting one on almost every path. For any $u>0$ the mean bound
using the interval is at least that using the point at radius $H-u$.
Indeed restrict any candidate to the smaller windows centred at each
$x\in[-u,u]$, integrate the pointwise lower bounds and use stationarity.
Translation adds an affine function to the cumulative signal, leaving
all fixed-endpoint score comparisons unchanged.

**A short proof of the mean bound.** Take any exact fit on $[0,L]$.
Almost surely its widths are at most $2d$, since otherwise a split would
improve it. For $H\le x\le L-H$ restrict it to its cuts in $[x-H,x+H]$
and recentre at $x$. This adds an affine function to the cumulative
signal, which changes all scores with the same endpoints by the same
amount. So the average of $c$ over $[x-u,x+u]$ is at least
$Z^{\rm ex}_{H,u}$ of the shifted path. Integrate over $x$. Each location
has weight at most one, hence
$$
 E\,{\rm loss}\ \ge\ (L-2H)\,E Z^{\rm ex}_{H,u}.
$$
Divide by $L\to\infty$. This uses neither (A), (L) nor uniqueness, and
it holds for every choice among ties. The rest of the proof is needed only
for the convergence in (W).

**Restriction and measurability.** A list passing the strict test
passes it between any two of its cuts. Extend a strictly improving
alternative by the unchanged outside bins. The resulting list has
positive total spare length, so mixing its widths slightly with their
common mean makes every width strict while keeping the improvement.
The same argument shows that an arbitrary feasible replacement cannot
improve the score if some unchanged bin has width greater than $d$.
Both assertions hold with a price, since mixing preserves the new count.
Challengers have no upper limit on their widths. The strict test does not
exclude a list because equal bins of width $d$ do better inside it, when
all the unchanged bins have width $d$ too. This only lowers $Z$, so the
bound stays valid.

Restrict a list from a larger window to the first and last of its cuts
inside $[-H,H]$. The width cap puts them in the required strips, even
when an old endpoint is in a strip. This proves monotonicity for either
test. The stationary list restricts to an exact candidate by local
optimality and free splitting. Thus the statistics are squeezed between
zero and the integrable $C_u(\Pi)$.

There are finitely many possible counts. For each, an improving challenger with
all widths strictly above the floor persists under small changes of the endpoints, the path
in uniform norm, the proposed cuts and the parameters. Keep the
alternative's interior cuts fixed. Thus the relaxed graph is closed
with compact cut variables. The cost is lower semicontinuous, including
at zero by the convention at a cut. The minimum exists and is measurable
by compact projection. For the exact test the only extra alternative
to check is the equal list when $b-a$ is an integer multiple of $d$.
All other alternatives can be approximated by strict ones. This gives
a Borel graph, and the infimum is universally measurable by projection
(or split the spans into the finitely many equality cases and countably
many closed subintervals between them).

**Why the boundary choice disappears.** Call a block successful if it
forces the particular cut in the [uniqueness proof](#why-the-local-law-is-unique)
in every exact optimum spanning the block. Almost surely we have such
blocks arbitrarily far on either side. Two such cuts cannot be separated
by an integer multiple of $d$, since both are in $\Pi$ and its consecutive
cut vectors have densities. Also, between two such cuts all exact fits
agree with $\Pi$. The rational-interval argument in that proof identifies
the fitted heights for all optima there, and the nonzero jumps of $\Pi$
force all its cuts. An extra subdivision with the same height would
require splitting a bin of $\Pi$ without changing its empirical mean.
At zero price its widths are strictly below $2d$, so such a
subdivision is infeasible.

Here is a way to handle the possible missing count in the relaxed test.
Choose two successful blocks bracketing $[-u,u]$, then two more further
right. For all large windows every candidate spans all four blocks and
has a cut $v$ between the two pairs, by leaving a gap longer than $2d$.
The suffix from $v$ cannot consist solely of bins of width $d$.
Otherwise it would be exact there by restriction, since the omitted
equal list would be the suffix itself. The two forced cuts in this
suffix would then be an integer multiple of $d$ apart. So some suffix
bin has spare length. The prefix through $v$ must therefore be exact
against **all** alternatives by the mixing argument. Its two forced
cuts enclose the entire test interval and give the claimed agreement.
This proves (W).

### Lattice interpretation

**Corollary (Paper).** For fixed $d,u$, take zero-price fits on grids
of step $d/m$ with grid endpoints in the two strips and $H$ a multiple
of the step. The minimum central cost of exact grid winners tends to
$C_u(\Pi)$ almost surely and in mean as **both** $H$ and $m$ tend to
infinity, without a rate condition. This gives no lower bound on
continuum risk at a single mesh. No human has read this.

Almost surely the grid winners have widths at most $2d$ by splitting,
simultaneously on this countable family of grids. On a fixed smaller
window restrict to the first and last grid cuts inside it. Along any
sequence we can pass to a subsequence on which the count is fixed and
the cuts converge. Its limit passes the relaxed continuum test since
any strict improvement can be rounded on sufficiently fine grids, with
the same outer endpoints as the grid candidate. Choose the smaller
window large enough for the pathwise agreement above. The limiting
central bins are then those of $\Pi$, with zero almost surely not a
cut. Thus every subsequential limit gives the same cost. For domination
use $d^2/3$ plus the squared oscillation of $W$ on $[-u-2d,u+2d]$
divided by $d^2$.

### Allowing positive prices

**Theorem (Paper).** Fix $K=[a_0,b_0]\times[0,p]$ with $0<a_0\le b_0$
and $p\ge0$. Write $D=b_0$. The following finite-window lower bounds
on $R(d,\lambda)$ increase to it uniformly on $K$. They apply to the
same limiting risk for fits of expected deficit $o(L)$ by (A). No human has read this.

On each side, going outwards from $\pm(u+D)$, take $n$ consecutive
disjoint-interior blocks of length $4D$. Call a block marked if the
empirical heights $h_1,h_2$ on its two middle quarters satisfy
$$
 \frac D2(h_1-h_2)^2>3p .
$$
Every exact or relaxed winner spanning such a block must have a cut
in the closed block. Otherwise insert the three internal quarter
boundaries into the bin containing it. The outer pieces are longer
than $D$, and the increase in unpenalised score is at least the
between-group sum of squares of the two middle pieces displayed
above. This beats three prices. Use mixing if necessary.
The marks are independent with common positive probability, since
the height differences have a common nondegenerate normal law.

When both sides have marks, allow one endpoint anywhere in the
outermost marked block on each side. Minimise $C_u$ over lists
with widths at least $d$, without an upper cap, passing the strict
test at price $\lambda$. Denote the answer by $Z_n(d,\lambda)$.
If a side has no mark use $d^2/12$. Restriction at the old marks
proves monotonicity. The stationary list supplies a candidate
between marks, hence $E Z_n\le R$.

For each fixed pair the outermost marks recede to infinity almost
surely. In the four-block proof above choose a marked block between
the two pairs of successful blocks, to supply $v$ in place of the
zero-price width cap. This is possible almost surely by the infinitely
many occurrences of both kinds of block. At positive price an
additional subdivision preserving all fitted heights is impossible
because merging saves the price. The same argument now gives eventual
agreement and convergence in mean.

For a fixed path the marks are independent of the parameter choice
within $K$. The compact projection argument makes $Z_n$ lower
semicontinuous in that choice, so $E Z_n$ is lower semicontinuous by
Fatou. For each $\epsilon>0$ the sets
$\{E Z_n>R-\epsilon\}$ form an increasing open cover of $K$ by
continuity of $R$. Compactness proves uniform convergence. This step
requires no simultaneous almost sure uniqueness over uncountably many
pairs.

### A finite test with a converse

**Corollary (Paper).** For rational $a_0,b_0,p,u$, strict comparison
$\min_K R>r_*$ holds if and only if some finite set of rational lower
sums in the construction below clears $r_*$ throughout $K$. In
particular one can use $[1.02,2.537]\times[0,1.48]$ with the
[exterior bounds](homogeneous-gap.md) and attainment (H).
This is an existence result for certificates. No such calculation
on the whole box is claimed. No human has read this.

Fix $n$ and use a finite rational mesh of step $h$ on the observed
window, including all quarter boundaries. Divide $K$ into closed
rational rectangles. Enclose the independent Brownian increments
on the mesh in disjoint rational cells up to a finite truncation,
ignoring null boundaries. Start the noise at zero at the left edge,
which does not change increments. In each product cell require the
path to stay within $\eta$ of its linear interpolation on every
mesh interval. Conditional on the increments this has probability
at least
$$
 \big(1-2\exp(-2\eta^2/h)\big)_+^{M}
$$
for $M$ intervals by the bridge reflection bound and independence.
Multiply by the normal cell masses. All weights can be bounded below
to any prescribed rational accuracy by integrating on finite intervals
with Taylor remainders. Use zero on omitted paths.

For each rectangle and product cell proceed as follows.

1. Count only marks certified by the increment intervals. Use the
   outermost certified marks on each side or the baseline at the
   rectangle's smallest floor if either is missing. Restricting a
   stationary fit to these marks is valid even if we missed others.
2. Enumerate lists of mesh cells for the cuts, including both endpoints,
   of feasible count at most the window length divided by $a_0$.
   Retain all lists compatible with the endpoint blocks and width
   inequalities, allowing interval overestimates. Once $2h<a_0/2$,
   every retained length interval has lower endpoint at least $a_0/2$
   if lengths with upper endpoint below $a_0$ are discarded. Enclose
   $W$ on each cell by the two endpoint enclosures enlarged by $\eta$.
   Bound each chord score from above and each loss from below by interval
   arithmetic. For interval averages use lower overlap lengths. For a
   point take the least lower cost of all bins possibly containing it.
3. Discard a list if an alternative with the same two endpoint cells
   and interior cuts at mesh points has widths strictly above the
   largest floor for every endpoint choice and a lower score bound
   exceeding the list's upper score bound. Test all such alternatives.
   For fixed endpoint cells only the largest lower score is needed,
   computable by a longest path on the ordered mesh. Minimise the
   nonnegative cost bounds of all surviving lists.

Each weighted sum is valid throughout its rectangle. To see completeness
take $h\downarrow0$, $\eta\downarrow0$ with $M e^{-2\eta^2/h}\to0$,
increment truncations tending to infinity, increment cell widths
$o(1/M)$, total weight rounding error tending to zero, and rectangle
diameters tending to zero. For example use successive dyadic refinements
with $\eta$ of order $h^{1/4}$. On any fixed continuous Brownian path
the increment boxes eventually certify every actual strict mark.
The enclosures at cut cells shrink to the path values by uniform
continuity and the cumulative rounding bound. This statement about
the limiting enclosures does not require the path to stay inside
every finite bridge tube.

For rectangles converging to a pair in $K$, take a subsequence of
minimising lists with fixed count and converging positions. The
limit is feasible and passes the strict test. Otherwise round a
strictly improving, strictly feasible alternative to the mesh.
Both margins persist throughout the shrinking cells and rectangles,
so step 3 would discard the list. The lower limit of the cell costs
is therefore at least $Z_n$ at the limiting pair. For a missing side
the baseline has the same property. Apply Fatou to the cell costs
under the actual increment law, with zero outside truncation. The
common bridge factor tends to one. For weight rounding one can first
cap the costs at any fixed constant and then let the cap increase.
If $\min_K R>r_*$, choose $n$ giving uniform strict slack by the
preceding theorem. Any sequence of failing rectangles would have a
subsequence converging to a pair in $K$, contradicting this lower
limit. The converse follows directly from validity. The number of
increment boxes can be very large.

At a single rational zero-price setting one can instead use the
endpoint strips of (W), with rational $H,u,d$. Skip the marks and
retain the upper cap $2d$ on candidate widths. Test alternatives
without the cap. The same argument gives lower sums converging to
$E Z_{H,u}$ at this fixed radius, since every relaxed candidate
survives the discards on every enclosing tube.

### First completion of a cheap stretch

**Theorem (Paper).** Fix a floor $d>0$ and price zero. Use original
units. Take an integer $k\ge3$ and nonnegative weights $w_1,\ldots,w_k$
summing to $k$ with $w_1=w_k=0$. For $0<h\le d$, $b>0$ and
$Z$ standard normal, use the bounded stationary field
$$
 J(x)=\min\!\left(b,\frac{(W(x+h)-W(x-h))^2}{2h}\right)
       -E\min(b,Z^2).
$$
For $\kappa,\theta\ge0$ and a stretch of $k$ consecutive bins put
$$
 H=\sum_{j=2}^{k-1}w_j
      \int_{I_j}(\kappa-c(I_j)+\theta J(x))\,dx .
$$
Here $c(I)$ is the [bin loss density](#finite-windows-with-unknown-endpoints).
Allow any stretch starting at or after zero with widths in $[d,2d]$
and no better competitor at its endpoints with all widths strictly
above $d$. On one fresh Brownian path let $T_y$ be the earliest finish
of any such stretch with $H\ge y$, or infinity if none exists. Then
$$
 R(d,0)\ \ge\ \kappa-\int_0^{2dk(\kappa+\theta b)}
                         \frac{dy}{E T_y} . \tag{FP}
$$
Use zero for $1/\infty$. Taking the supremum of the right side over
$k,\kappa$ and the weights gives equality, even with $\theta=0$.
An independent AI agent checked the proof. No human has read this.

**Why a first completion.** The event $T_y\le t$ only needs the path
on $[0,t]$. The first and last bins shield the control integral from
unobserved noise. The stretch conditions form a closed graph by the
[strict-width test](#finite-windows-with-unknown-endpoints) and all
its cut variables are compact up to time $t$. Thus every finite first
completion is attained, and the event is closed in the uniform path
topology, in particular measurable.

The largest number of such stretches with disjoint interiors in
$[0,L]$ equals the number obtained by repeatedly taking the earliest
finish and restarting there. Indeed substituting the earliest finish
for the first member of a disjoint family preserves all later members.
Translations add only an affine function to the cumulative data,
preserving the score comparisons. Strong Markov therefore gives
independent waiting times of the same law, stopping at any infinite
wait. The count divided by $L$ tends in mean to $1/E T_y$. Use the
strong law on truncated waits for the infinite-mean case, and the
bound $1/(kd)$ on the count per length.

In an exact long winner all stretches pass the test. Group their
starting **indices** modulo $k$. Each of the $k$ families is disjoint,
so at every positive threshold its count is bounded by the preceding
packing number. Integrate in $y$, using $H\le2dk(\kappa+\theta b)$.
After summing over all starts and dividing by $k$, the integrand
$\kappa-c(I)+\theta J$ on every bin except at most $k$ bins at
either end has full weight one. The omitted weights are between zero
and one and can increase the upper bound by at most
$4dk(\kappa+\theta b)$ in total, since $c(I)\ge0$. Extend the noise
independently at the ends to define $J$. Its integral over the whole
horizon has mean zero. Take expectations, divide by $L$ and apply
bounded convergence to prove (FP).

**Converse.** For $k\ge3$ give all $k-2$ interior bins weight
$k/(k-2)$ and set $\theta=0$. Fix $0\le\kappa<R(d,0)$. By (W)
take a radius $A$ with $E Z_{A,d}>\kappa$ using the relaxed statistic.
In the interior span $[a,b']$ of any allowed stretch, the integrated
loss is at least the integral over $[a+A,b'-A]$ of the translates of
$Z_{A,d}$. Indeed restrict the stretch to each such window and
integrate, using the nonnegative loss and the unit total weight
in the definition of $C_d$.

Fix $D>0$. Uniformly in $[a,b']\subset[0,Dk]$, the latter integral
for spans at least $(k-2)d$ equals
$(b'-a-2A)E Z_{A,d}+o(k)$ almost surely. The stationary local statistic
is integrable by (W). Apply the ergodic theorem to its integral from
zero, then take differences, since a centred primitive that is $o(t)$
as $t\to\infty$ has supremum in absolute value $o(k)$ up to $Dk$.
Alternatively split unit integrals into finitely many residue classes
with disjoint Brownian windows. Thus eventually no stretch finishing
by $Dk$ has $H\ge0$. Taking integer $D$ gives $T_0/k\to\infty$ almost
surely. Fatou gives $E T_0/k\to\infty$, so the whole charge in
(FP) tends to zero. Now let $\kappa$ increase to the risk.

**Finite tests.** To lower bound $E T_y$ one may integrate
$\Pr(T_y>t)$ over a finite range using right sums. Then use left
sums in $y$ in (FP). These convergent monotone approximations
can certify any strict margin in (FP), taking $t<kd$ for an initial
positive denominator. The survival events are open. Their probabilities
can be approached from below by finite unions of rational open balls
of polygonal paths lying in these events. This is an existence
argument, with no bound on the required number of balls.

**Bounding rare events (Paper).** There is a useful alternative
to evaluating the waits far into their tails. Let $D=kd$.
At every threshold,
$$
 \frac1{E T_y} \le \min\left\{
       \frac1{\int_0^{3D}\Pr(T_y>t)\,dt},\
       \frac{\Pr(T_y\le3D)}D
         \right\}. \tag{FW}
$$
To prove the second bound, mark the first $D$ units of each
member of a disjoint packing. A point $x$ can be marked only if
there is a qualifying stretch in $[x-D,x+2D]$. Extend the noise
to both sides, integrate in $x$, take expectations and pass to
the packing density. An independent AI agent checked this proof.
No human has read this.

Thus even the second term by itself bounds the entire integral
in (FP) by
$$
 D^{-1} E\sup H_+ ,
$$
using one path on $[0,3D]$ and the same admissible stretches
there, with zero for an empty family. This finite-window
alternative keeps the converse above. At fixed $\kappa<R(d,0)$
with $\theta=0$, the supremum is eventually zero almost surely
by that proof, and $H_+/D$ is uniformly bounded.

**Shorter threshold integral (Paper).** In (FP) one may stop
at any $kq$ within the range of integration, deducting one extra
quantity from the resulting bound,
$$
 E(\kappa+\theta J(0)-m(q))_+,\qquad
 m(q)=\min_{d\le l\le2d}\{l^2/12+q/l\}.
$$
Here $q\ge0$, so the minimiser is $(6q)^{1/3}$ clipped to
$[d,2d]$. An independent AI agent checked this argument.
No human has read this.

Indeed apply the packing bound only to the positive part truncated
at $kq$. For the actual fit the excess above $kq$ is at most
$$
 \sum_j w_j\int_{I_j}(\kappa+\theta J(x)-m(q))_+\,dx
$$
by subtracting $w_j q$ in each bin. Summing over all starts as in
(FP) and integrating in expectation proves the claim. With
$D=E\min(b,Z^2)$ the remaining charge for $\theta>0$ is
$\theta E(\min(b,Z^2)-r)_+$ at $r=D+(m(q)-\kappa)/\theta$.
For $0\le r\le b$ this equals $\theta[A(r)-A(b)]$, where
$A(u)=2\sqrt u\,\varphi(\sqrt u)+2(1-u)\overline\Phi(\sqrt u)$.
It is zero for $r\ge b$ and $\theta(D-r)$ for $r\le0$.

**Lattice diagnostic (Simulation).** Use $d=1.9$, $\kappa=1.30$,
$h=5d/8$ and $b=9$. Set
$w_j=\min(2,j-1,k-j)k/(2k-6)$. Compare $\theta=0$ to
$\theta=0.45$ on the same path at each resolution. These settings
were chosen after exploratory runs. The two columns in each pair
are estimates of the right side of (FP) without and with the centred
increment square. At ten bins the control moves the statistic past
$r_*$ on every grid tested. No human has read this.

| Steps per floor | $k=6$ | With control | $k=8$ | With control | $k=10$ | With control | $k=12$ | With control |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 8 | 0.691793 | 0.745781 | 0.768661 | 0.809518 | 0.802828 | 0.847986 | 0.832109 | 0.866506 |
| 16 | 0.677337 | 0.724627 | 0.755213 | 0.798403 | 0.802254 | 0.845224 | 0.841819 | 0.878307 |
| 32 | 0.661331 | 0.725193 | 0.749788 | 0.807864 | 0.801126 | 0.854267 | 0.835498 | 0.881921 |
| 64 | 0.662331 | 0.723503 | 0.749989 | 0.809852 | 0.802102 | 0.853094 | 0.834390 | 0.880978 |

Use one simulated path of length $4096d$ per row with different
seeds. For every pair of outer sites at distance at most $24d$ take
the exact lattice score winner up to floating point error, testing
all counts with widths at least $d$. Compute the integral of $J$
by the trapezoid rule. Replace $1/E T_y$ by the disjoint packing
count divided by the horizon. Integrate the counts on a threshold
mesh of $1/16$, averaging the left and right sums. The grid can
miss continuous stretches, including those allowed by the relaxed
strict-width rule, and the two score maxima can differ. There is
no certified direction of approximation. The experiment gives no
confidence guarantee or estimate of the continuum error.

In the [simulation directory](../sim/homogeneous/) build the
[replay](../sim/homogeneous/local-renewal.cpp) with

~~~sh
g++ -O3 -std=c++17 local-renewal.cpp -o /tmp/local-renewal
/tmp/local-renewal --check
/tmp/local-renewal
~~~

The check uses 120 small paths, enumerates partitions using raw
chord scores including bins wider than $2d$, and checks both
four-bin packing counts against an interval scheduling recursion.

### Exchanging the two outer cuts across fits

**Theorem (Paper).** At zero price the exact endpoint test in (W)
can enforce consistency across any number $k\ge1$ of Brownian
windows. Fix $0<u\le H-2d$ with $H\ge3d$. Draw common Brownian
increments on the two outside strips $[-H,-H+2d]$ and
$[H-2d,H]$ and independent increments in between for each window.
Use the following score per bin $I=[i,j]$ of length $l$,
$$
 f(I)=\frac{(\Delta W_I)^2}l-\frac{l^3}{12}
               -l(W(i)+W(j))+2\int_i^jW(x)\,dx .
$$
This changes the fitting score only by an endpoint term. It is
invariant under translation of the interval and addition of a
constant to the noise. In particular two suffixes with identical
increments have the same score even if their initial values differ.
Write $F_r(a,b)$ for the maximum sum of $f$ in window $r$
from $a$ in the left strip to $b$ in the right, using widths in
$[d,2d]$ throughout.

Choose an endpoint pair $(a_r,b_r)$ and an exact winner at this
pair in each window. Require each winner to have **no other cuts
in the strips**. For every nonnegative array $p_{rij}$ with
all three one-dimensional marginals equal to counting measure,
require
$$
 \sum_r F_r(a_r,b_r)\ \ge\
 \sum_{r,i,j}p_{rij} F_r(a_i,b_j). \tag{E}
$$
In particular the two endpoint lists can be permuted independently.
Let $Z_k$ be the infimum of the average $C_u$ over all such
choices. Then
$$
 E Z^{\rm ex}_{H,u}= E Z_1 \ \le\ E Z_k\ \le\ E Z_{k+1}
                 \ \le\ R(d,0).
$$
An independent AI agent checked the proof. No human has read this.

**Proof.** Keep a common exterior outside each window in a
long finite Brownian fit. Each realised path has the ordinary
Brownian law. Use any unperturbed exact fit of width at most
$2d$ on each one. Choose its last cut in the left strip and
first in the right, possible by the width cap. At every pair
$(a_i,b_j)$ the $r$th fit could instead take the $i$th prefix,
an exact middle list between the two proposed endpoints and
the $j$th suffix, since the increments of the exteriors and
strips are shared. If $P_i,Q_j$ are the prefix and suffix scores
then
$$
 P_r+F_r(a_r,b_r)+Q_r\ge P_i+F_r(a_i,b_j)+Q_j .
$$
Weight and sum. Both exterior contributions cancel by the
marginal conditions, proving (E). Thus the average central loss
density dominates $Z_k$. Integrate the expectation over window
centres and pass to long horizons as in (W). Only the joint law
at each fixed centre is needed, since the expected central loss
in each copy equals that of an ordinary Brownian fit. This
argument also permits any coupling of the interior paths with
their correct conditional marginals.

All maxima exist and are measurable by the fixed-count simplex
argument of (W), splitting at multiples of the floor. The arrays
form a compact polytope, so finitely many vertices suffice.
The graph of allowed choices is Borel and the infimum universally
measurable by projection. At $k=1$ any exact list can be restricted
to its closest strip cuts without changing $C_u$. At $k+1$
every subset of $k$ satisfies the same requirements by extending
any proposed array by the omitted diagonal entry. Average over
the omitted index and take the infimum, then expectations.
Since the bound dominates (W)
it is sharp as $H\to\infty$.

In fact (E) is precisely the condition that some real prefix
and suffix values on the selected labels can satisfy all the
displayed comparisons. For the converse take the linear-programming
dual of maximising the right side over the arrays. The three dual
vectors majorise $F_r(a_i,b_j)$ when added, and equality holds
on the diagonal by optimality. Negating the second and third
vectors gives the desired prefix and suffix values. This statement
does not assert that arbitrary such vectors are realised by actual
Brownian exteriors.

It also suffices for a lower bound to impose (E) only on each
pair of windows. This weaker statistic has the same nesting by
subsets and the same upper bound on its expectation. For any
coupling the resulting pathwise lower bound still dominates the
average of the single-window infima, though monotonicity in $k$
uses exchangeability and consistent coupling.

For two windows the array test has just six possibilities,
the four independent permutation choices and the two uniform
half-weight parity arrays. Indeed the $2\times2$ marginal over
the endpoint indices has diagonal entries $x$ and off-diagonal
entries $1-x$. To choose the first layer assign mass one among
these four capacities. At a vertex of the allocation with fixed
$x$ fill the capacities in some order up to mass one. For each
order this construction is piecewise affine in $x$, with
possible breaks only at $0,1/2,1$. At the middle value two
entries are filled. Unless they form a diagonal or antidiagonal,
the result is the average of two permutation arrays.

**Strict improvement (Paper).** At $H=3d,u=d$ one has
$E Z_2>E Z_1$ for every $d>0$. An independent AI agent checked the proof. No human has read this.

Choose distinct phases $0<p_1,p_2<d$. Take the noise zero on
the shared strips. Inside $[-d,d]$ let each path be nonpositive,
zero only at $-d,p_r-d,p_r,d$ and uniformly small, for instance
a small negative multiple of the distance to those four sites.
At $a_r=p_r-2d$, $b_r=p_r+d$, the three regular bins win
uniquely. Indeed at zero noise they beat all lists with fewer
bins by a strict gap by the cubic width cost, and three bins
of that span are forced. This persists on a neighbourhood of
the chosen paths. Their cost tends to $d^2/12$ as the paths
approach these templates.

These are the only possible limiting lists at that cost.
Indeed every bin with positive overlap must have width $d$
and zero noise increment. If a limiting internal cut is exactly
at a strip edge $\pm d$, the bins covering the central interval
would require a cut at zero with noise zero, impossible.
An endpoint there is ruled out in the same way. Otherwise
the closest-strip rule leaves just three bins of common width
$d$ covering the central interval, so their endpoint and
interior noise values are all zero and their phase is forced.

Exchange both endpoints together between the two windows.
At the exchanged pair the regular three-bin list strictly
increases the score in each window. In the formula for $f$
the baseline cubic terms match, the squared terms are
nonnegative, and both new interior heights of the noise are
strictly negative. The integrals of the noise are unchanged
since both lists cover $[-d,d]$ and the strips have zero noise.
This contradicts (E). The contradiction persists if a sequence
of paths tends uniformly to the templates and both costs tend
to $d^2/12$. Take subsequences of fixed counts with converging
cuts. Each exchanged span is still at least $3d$ since it
comes from a list of three bins, so the competing regular
three-bin lists remain feasible and converge to the displayed
ones. This step avoids relying on continuity of the optimal
score at a count change.

Consequently on a neighbourhood the two-window infimum exceeds
the average of the separate infima by a fixed positive amount.
Such a neighbourhood has positive probability by Brownian full
support on the shared strips and the two independent interior
intervals. Taking expectations gives strictness.

**One path per draw (Simulation).** Use the pairwise
restriction at $d=1.9$, $H=4d$, $u=1.5d$. Split the interior
$[-2d,2d]$ into sixteen equal segments numbered from zero.
For copy $r$ put in segment $j$ the Brownian increments of
segment $(j+5r)\bmod 16$ with sign $(-1)^b$, where $b$ counts
common set bits of $j$ and $r$. Each copy separately has the
correct law and these transformations use no additional path
coordinates. Use copies $0,\dots,k-1$. Compare separate minima
averaged over all copies to the average constrained by every
pairwise exchange. The couplings here need not be exchangeable.

| Steps per floor | Copies | Separate | Joint | Gain |
|--:|--:|--:|--:|--:|
| 4 | 8 | 0.74708 | 0.83321 (0.00805) | 0.08613 (0.00181) |
| 4 | 12 | 0.74833 | 0.85027 (0.00807) | 0.10194 (0.00175) |
| 8 | 8 | 0.72960 | 0.82444 (0.00779) | 0.09483 (0.00178) |
| 8 | 12 | 0.73041 | 0.84456 (0.00787) | 0.11415 (0.00184) |

Use 640 independent draws per row. Parentheses give estimated
standard errors across draws, treating the copies within each
draw as dependent. The settings followed exploratory runs.
The lattice model uses grid endpoints and winners, no competing
count restriction beyond the width bounds. Score comparisons
use floating point with tolerance $10^{-9}$ in the pair test.
These estimates have no certified approximation direction for
the continuum risk. No human has read this.

In the [simulation directory](../sim/homogeneous/), run the
[replay](../sim/homogeneous/local-exchange.cpp) with

~~~sh
g++ -O3 -std=c++17 local-exchange.cpp -o /tmp/local-exchange
/tmp/local-exchange --check
/tmp/local-exchange
~~~

The search keeps a bit mask of compatible endpoints for each
remaining copy. The check compares it to exhaustive search on
three-copy grids, checks shared exterior increments and verifies
a strict improvement on two deterministic windows.

### Eliminating one full Brownian bridge

**Theorem (Paper).** In the [finite-window problem](#finite-windows-with-unknown-endpoints)
at zero price one can condition out a whole interval of length $d$.
Only **one pair of barriers** is needed at each threshold, even with
both outside cuts free. There is no probability factor for guessing
the locations or counts of cuts. An independent AI agent reviewed
this argument. No human has read this.

Use $H\ge6d$, $0<\gamma\le1$, $J=(-d/2,d/2)$ and $D=[-d,d]$.
Write $W$ relative to its value at $-H$, so it starts at zero on
this window. For $I=[i,j]$ of length $l\in[d,2d]$ set
$$
 q_\lambda(i,j)=\frac{(\Delta W_I+(j^2-i^2)/2)^2}{l}
                     -\lambda |I\cap D| c(I),\qquad
 \lambda\in\{0,\gamma\}.
$$
Use all widths in $[d,2d]$ in the maxima below. For each endpoint
pair $(a,b)$ from (W), let $S^\lambda_{ab}$ maximise the sum of
$q_\lambda$, and $V^\lambda_{ab}$ maximise it subject to **no cut
in $J$**. Write $V_{ab}=V^0_{ab}$. The latter lists exist since
one can use both endpoints of $J$ and subdivide the two tails.
Use $P^\lambda_a(i)$ and $Q^\lambda_b(j)$ for the unrestricted
maxima on $[a,i]$ and $[j,b]$ respectively.

For $t\in J$ consider $i,j$ with $t-i,j-t\in[d,2d]$. These
neighbours are outside $J$, and the two remaining tails have
length at least $d$ for every endpoint pair. Define
$$
 \begin{aligned}
 A_{ij}&=\inf_{a,b}(P^0_a(i)+Q^0_b(j)-V_{ab}),\\
 B_{ij}&=\sup_{a,b}(P^\gamma_a(i)+Q^\gamma_b(j)-V_{ab}),\\
 L&=\max\{0,\ \sup_{i,t,j}(A_{ij}+q_0(i,t)+q_0(t,j))\},\\
 U&=\max\{\sup_{a,b}(V^\gamma_{ab}-V_{ab}),\
             \sup_{i,t,j}(B_{ij}+q_\gamma(i,t)+q_\gamma(t,j))\}.
 \end{aligned}
$$
Then for $b_0=d^2/12$,
$$
 R(d,0)\ \ge\ b_0+\frac{E(L-U-2d\gamma b_0)_+}{2d\gamma}. \tag{BB}
$$
The right side tends to $R(d,0)$ as $H\to\infty$ and
$\gamma\downarrow0$ jointly.

**Proof.** There is at most one cut in $J$. If present, fixing it
and its two neighbours leaves independent maximisations of prefix
and suffix scores. Consequently for every $(a,b)$
$$
 L\le S^0_{ab}-V_{ab},\qquad S^\gamma_{ab}-V_{ab}\le U.
$$
The second bound is exact after taking the supremum over endpoints.
For any unperturbed winner at those endpoints the same list is
available for the perturbed score. Thus $L-U\le 2d\gamma C_d$.
Use $C_d\ge b_0$ and the exact statistic $Z^{\rm ex}_{H,d}$ in (W). All extrema are measurable since on
bounded sets the scores are uniformly Lipschitz in the path in
uniform norm, counts are bounded, and feasibility is deterministic.

For convergence choose a successful block on each side, at
distance greater than $2d$ from $D$, as in the proof of (W).
For all sufficiently large windows all four maximisations $S,V$
with either perturbation must use the same two forced cuts. Indeed
a sublist enclosing a block and staying outside $D$ exists by the
width cap. It must be an exact unperturbed winner, since any
improving replacement can be split to respect the cap without
reducing its score. The maxima therefore factor through those
two cuts with identical outside contributions. The upper bound
for $U$ is attained for every endpoint pair. There is a common
unperturbed winning middle list. If it avoids $J$, $L=0$ is
exact, and otherwise the same triple $(i,t,j)$ attains the
unperturbed maximum for every endpoint pair, so $L$ is again
exact. On this fixed middle span the compact family of feasible
lists has a unique unperturbed winner almost surely by (W).
As $\gamma\downarrow0$ any perturbed winners approach it by
compactness. The score difference divided by $2d\gamma$ lies
between their $C_d$ and the unperturbed winner's $C_d$, hence
converges to $C_d(\Pi)$ almost surely. Apply Fatou and (BB).

**Conditioning.** Reveal $W$ off $J$, including both endpoint
values. Inside $J$ the path is the linear interpolation plus a
standard Brownian bridge of duration $d$. All $A,B,V$ are already
known. Each term $q_\lambda(i,t)+q_\lambda(t,j)$ is convex in
the bridge value at $t$, since on each incident bin the quadratic
coefficient is $(1-\lambda |I\cap D|/l)/l\ge0$.
Consequently the events $U\le z$ and $\{U\le z,L\le s\}$ each
give deterministic conditions on the revealed quantities plus
the requirement that the bridge at each $t$ belong to a single
closed interval, possibly empty or unbounded. Intersect all the
quadratic sublevel intervals at that site. Writing $p$ for
conditional probability and $v=2d\gamma b_0$, the conditional
numerator in (BB) is
$$
 \int_{\mathbb R}[p(U\le z)-p(U\le z,L\le z+v)]\,dz .
$$
This follows by measuring the interval $[U,L-v)$ pathwise.
For any disjoint intervals $[z,z+\delta)$ a finite lower sum
uses $\delta[p(U\le z)-p(U\le z,L\le z+\delta+v)]$ per interval.
No tails have to be bounded for this direction.

Each probability is approachable from above by Gaussian rectangles
on finite sets of times. For a fixed revealed path the complement
of each barrier event is a union of open strict violations on the
separable bridge path space, so countably many suffice.
For approximation from below one can test the linearly interpolated
bridge on a refining grid against the entire constraints with a
uniform margin in score. Bound the interpolation error by the union
bound for the intervening bridges. This converges at continuity
thresholds by uniform path convergence and continuity of $L,U$.
Only the **inner** bridge is integrated out. The remaining
expectation over the exterior paths in (BB) still requires control.

**Several hidden intervals (Paper).** There is a transfer rule for
the same conditioning step. Choose finitely many disjoint open gaps
of length $d$ separated by visible intervals of length at least $2d$.
Keep the exterior endpoint strips visible and separated from the
gaps by at least $2d$. In each separating interval choose a closed
strip of length $2d$. Any feasible list must visit every strip.
Thus its maximum score is obtained by taking one cut in each strip,
adding the successive maximum scores between these cuts and the
outer endpoints, and maximising over the selected cuts. Here each
successive maximum crosses only one hidden gap. Use $-\infty$ for
infeasible entries. The same rule holds with a specified gap
forbidden to cuts.

Condition on all visible Brownian values as above. The random
tables of successive maxima for the two scores are independent
**across gaps**. Any joint lower-orthant event in the entries
from a single gap, including simultaneous thresholds for the two
scores and different cut pairs, has the same two-barrier form.
Indeed each list contributing to an entry uses at most one hidden
cut, and its score is convex quadratic in that value with all
other terms known. Intersect all the resulting intervals.
On finite grids this specifies the full law of each transfer
table and permits repeated independent integration. It gives no
small bound on the number of table entries or joint thresholds.
An independent AI agent reviewed this argument. No human has read this.

**A small rectangle error bound (Paper).** On a lattice of $m$
steps per floor, measure the bridge in units $\sqrt{d/m}$.
With $z_0=z_m=0$ its density is
$\sqrt{2\pi m}\prod_{i=1}^m\varphi(z_i-z_{i-1})$.
For $2\le m\le16$, clip every interval to $[-K,K]$ with
$K=3\sqrt m$, then use 12-point Gauss–Legendre quadrature on
panels of length at most four in each coordinate. Positive
weights permit a single forward pass through the Gaussian
transitions. In exact arithmetic the absolute probability error
of a rectangle is below $2\cdot10^{-6}$, uniformly in the
intervals. An independent AI agent checked the proof.
No human has read this.

Clipping loses at most $2\exp(-2K^2/m)=2e^{-18}$ by reflection.
For an order $p$ Gauss–Legendre rule on one panel of length $a$,
the error is bounded by
$$
 \frac{(p!)^4 a^{2p+1}}{(2p+1)((2p)!)^3}
 \sup |f^{(2p)}|.
$$
Indeed interpolate the values and first derivatives at the nodes.
The integral of the squared monic node polynomial is
$a^{2p+1}/((2p+1)\binom{2p}p^2)$ by Legendre orthogonality,
and the interpolant is integrated exactly.
For $f(x)=\exp(-c(x-u)^2)$ the derivative supremum equals
$(2p)!c^p/p!$ by the Gaussian Fourier formula, since the
absolute Fourier integral is attained at $x=u$.

Set $p=12$ and $G=(p!)^3 4^{2p}/((2p+1)((2p)!)^2)$.
On a clipped interval the total error for a single transition is
at most $e_1=2KG2^{-p}/\sqrt{2\pi}$. For a product of two
adjacent transitions it is at most $e_2=2KG/(2\pi)$ by completing
the square. Telescope the tensor product, changing one coordinate
at a time. At that coordinate apply the $e_2$ bound, leaving two
separate chains, each anchored at zero. Integrating or summing
from their free ends costs at most $1+e_1$ per remaining
coordinate. Thus the total error including clipping is at most
$$
 2e^{-18}+\sqrt{2\pi m}(m-1)e_2(1+e_1)^{m-2}
 <2\cdot10^{-6}.
$$
This does not bound floating-point errors, the change to a
lattice model or the outer expectation.

**Lattice diagnostic (Simulation).** Use $d=1.9$, $H=7d$ and
$\gamma=3/4$, with 1,200 pseudorandom path draws per resolution.
In risk units divide all score differences by $2d\gamma$.
Compare the endpoint infimum of $S^0_{ab}-S^\gamma_{ab}$,
the pathwise right side of (BB), and its finite lower sum with
step $1/32$ on $[-4,4]$. Evaluate that sum twice, using the
drawn bridge and then integrating it out on the same exterior
data. The latter uses the rectangle rule above. The idealised
quadrature error for the sum is at most $0.000032$ in risk
units by the two rectangle errors per interval.

| Steps per floor | Secant | (BB) | Sampled sum | Integrated sum | Paired change |
|--:|--:|--:|--:|--:|--:|
| 4 | 0.90047 | 0.88814 | 0.85732 | 0.85934 (0.01015) | 0.00202 (0.00583) |
| 8 | 0.93022 | 0.90810 | 0.87792 | 0.87991 (0.01116) | 0.00200 (0.00586) |
| 16 | 0.93083 | 0.89837 | 0.86740 | 0.85820 (0.01040) | −0.00919 (0.00634) |

Parentheses show estimated standard errors of the integrated
sum and of its difference from the sampled sum. The parameters
were chosen after exploratory runs. Neither grid maxima nor
grid endpoint choices give a certified approximation direction.
The simulation does not bound the outer expectation or
floating-point error. An independent AI agent replayed the
calculation. No human has read this.

In the [simulation directory](../sim/homogeneous/), run the
[replay](../sim/homogeneous/local-bridge.cpp) with

~~~sh
g++ -O3 -std=c++17 local-bridge.cpp -o /tmp/local-bridge
/tmp/local-bridge --check
/tmp/local-bridge
~~~

The checks compare Gaussian marginal and bivariate orthant
probabilities with the quadrature, replace the hidden ordinates
to test exterior dependence, and compare both envelopes with
full path maxima.

### Measuring what one extra interval contributes

**Theorem (Paper).** Fix $d>0$ and price zero. Two optimisations
starting at different points of the **same** path give a finite
lower and a finite upper test for $R(d,0)$. Both tests are sharp
in the limit. The far endpoint only has to range over one strip
of length $2d$. An independent AI agent checked the proof.
No human has read this.

In the original units write $S_\eta(a,b)$ for the maximum sum
over widths in $[d,2d]$ on $[a,b]$, using the edge score
$$
 f_\eta(i,j)=(1-\eta)\frac{(W(j)-W(i))^2}{l}
      -(1+\eta)\frac{l^3}{12}-l(W(i)+W(j)),\qquad l=j-i.
$$
At $\eta=0$ this is the fitting score up to a term common to all
lists at fixed ends. The perturbation subtracts $\eta$ times the
actual loss. Fix $s>0$, $h\ge s+d$ and set
$$
 D_\eta(t)=S_\eta(0,t)-S_\eta(s,t),\qquad
 L_\eta=\inf_{h\le t\le h+2d}D_\eta(t),\qquad
 U_\eta=\sup_{h\le t\le h+2d}D_\eta(t).
$$
For $0<\gamma\le1$,
$$
 \frac{E(L_0-U_\gamma)}{s\gamma}
 \ \le\ R(d,0)\ \le\
 \frac{E(U_{-\gamma}-L_0)}{s\gamma}. \tag{EX}
$$
For fixed $s,\gamma$ the intervals nest as $h$ increases.
First let $h\to\infty$, then $\gamma\downarrow0$. Both bounds
tend to $R(d,0)$.

**Extension.** Each maximum exists by compactness. The feasible
counts are constant between successive multiples of $d$ in
span, and for each fixed feasible count the value is continuous
up to the ends of its range of spans. Indeed one can adjust the
widths in $[d,2d]$ to change the total, moving every cut by at
most the change of span. Include the exceptional endpoints
separately. This also proves measurability of the strip extrema.
Over a bounded window the scores are bounded by a constant
times one plus the squared supremum of $W$.

Every list ending beyond the strip visits it by the width cap.
For a maximising list starting at zero take such a visit $v$
and replace its prefix by a maximiser from $s$. This gives
$D_\eta(t)\le D_\eta(v)$. Starting from the other maximiser
gives the reverse bound with its own visit. Thus $[L_\eta,U_\eta]$
encloses the entire future of $D_\eta$, proving nesting.

Put $P_\eta=\lim_{T\to\infty}E S_\eta(0,T)/T$. To see existence
add $2\int_i^j W$ to the edge score, which leaves the expected
maximum unchanged and makes the score stationary. Expected maxima
are superadditive for lengths at least $d$. They are bounded in
absolute value by $O_d(1+T)$ for $|\eta|\le1$, since each bin can
be charged to the $d$-cell of its left endpoint, with cost bounded
by a constant times one plus the squared oscillation over three
cells. Tile with any fixed length leaving a bounded remainder
of length at least $d$ to obtain the limit. Now
$E D_\eta(t)=E S_\eta(0,t)-E S_\eta(0,t-s)$, so averaging on
$t=ns$ and telescoping gives
$$
 E L_\eta\le sP_\eta\le E U_\eta .
$$
An unperturbed optimum can always be taken in the width cap by
splitting. Evaluating both perturbations there and applying
[(A)](#the-original-fit-with-data-chosen-width-and-price)
gives $(P_0-P_\gamma)/\gamma\le R(d,0)
\le(P_{-\gamma}-P_0)/\gamma$, proving (EX).

These two secants converge to the risk. Indeed along any
sequence of nonzero tilts tending to zero choose horizons
tending to infinity with both expected maxima per length
within $o(|\eta|)$ of their limits. The tilted optimisers have
expected unperturbed deficits $O_d(|\eta|T)$ by the same cell
bound on loss. By (A) their mean losses per length tend to
$R(d,0)$ too. The finite secants are sandwiched between the
two mean losses per length.

**Loss of dependence on the right endpoint.** There are constants
$C,c>0$ depending on $d,s$ such that
$$
 E(U_\eta-L_\eta)\le C e^{-ch},\qquad |\eta|\le 1 .
$$
Measure time in floor units
on a block of length twelve and write the rescaled noise as $M w$.
Divide scores by $A=(1-\eta)M^2+d^{3/2}M$, positive for
$|\eta|\le1$. Up to common terms the objective is a convex
combination of
$$
 \sum\frac{(w(j)-w(i))^2}{j-i}\qquad\text{and}\qquad
 -\sum (j-i)(w(i)+w(j))
$$
minus $\frac{(1+\eta)d^3}{12A}\sum(j-i)^3$.
The last coefficient is at most $d^{3/2}/(6M)$.

Take cuts within the first and last two units. Use the convex template
$$
 w_*(x)=\sum_{t\in\{4.5,6,7.5\}} (|x-t|-t).
$$
For the template, visiting all the kinks and subdividing both
tails in $[1,2]$ maximises both leading sums. The first recovers
all the squared derivative energy. The second is minus twice the
integral of the interpolant, which majorises the template.
Missing a kink by at least $\rho$ costs at least $2\rho$ in the
first sum by approximating the two slopes by one constant on its
two adjacent $\rho$-intervals. It costs at least $2\rho^2$ in
the second, since even the closer chord on $[t-\rho,t+\rho]$
leaves an area of $\rho^2$ above the template. The bounded number
of bins and vanishing cubic perturbation force all three
visits on a small uniform neighbourhood for $M$ large enough.

Use the reflected [Brownian peak event](../lean/Penalised/BrownianPeak.lean)
shifted by the deterministic function $M(w_*+w_{\rm tent})$,
where $w_{\rm tent}(x)=(3/2-|x-6|)_+$. This shift vanishes at
zero, is piecewise linear and constant on the middle window,
so Brownian equivalence gives positive probability of the
required approximation with a distinguished minimum and upward
departure at least half the displacement across that window.
The visits are consecutive with incident widths strictly inside
the bounds. At the template the derivatives in the middle height
are $-4,-3$ respectively and both time derivatives at fixed
height vanish by symmetry. For small $\rho$ and sufficiently
accurate approximation, uniformly the height derivative of the
sum is below $-2$ and the absolute time derivative below $1/2$.
Thus moving to this minimum improves the total unless already there.

One such block between $s$ and $h$ forces the same cut in
every maximisation defining the increments for $t\ge h$.
The suffix then cancels exactly, so $L_\eta=U_\eta$. Use
independent disjoint blocks and Cauchy–Schwarz with the square
integrable strip bound at $h=s+d$, using nesting. This proves
the exponential estimate and completes the limiting assertion.
The proof gives no useful numerical rate for the first occurrence
of a forcing block.

#### Integrating away the first minimum width

**Proposition (Paper).** Take $s=d$, $h\ge3d$ in
[(EX)](#measuring-what-one-extra-interval-contributes).
One normal integral suffices to remove the whole path on
$[0,d]$ and leave only increments after $d$. Both its error
and the loss from interchanging extrema can be bounded.
An independent AI agent checked the proof.
No human has read this.

Anchor the noise at $d$, which shifts every $D_\eta$ by the
same term. Put $W(0)=-\sqrt d\,z$ in these coordinates.
Conditionally on the path after $d$, $z$ is standard normal.
For $d\le x\le2d$ use
$$
 \begin{aligned}
 q^\eta_x(z)
 &= (1-\eta)(W(x)+\sqrt d\,z)^2/x
    -(1+\eta)x^3/12-x(W(x)-\sqrt d\,z),\\
 C^\eta_x(t)&=S_\eta(x,t)-S_\eta(d,t).
 \end{aligned}
$$
All the suffixes are feasible. A first cut at $x$ gives
$D_\eta(t)=\sup_x(q^\eta_x(z)+C^\eta_x(t))$. Thus in the
anchored coordinates
$$
 \widehat L_\eta(z)=\sup_x(q^\eta_x(z)+\inf_t C^\eta_x(t))
 \le L_\eta,\qquad
 U_\eta(z)=\sup_x(q^\eta_x(z)+\sup_t C^\eta_x(t)).
$$
Here $t$ ranges over the entire strip. In particular we may
replace $L_0$ by $\widehat L_0$ on both sides of (EX).
The extra loss in score is bounded by $U_0-\widehat L_0$.
Its expectation decays exponentially, since the same extension
argument applies to every $C^\eta_x$, and a forcing block
between $2d$ and $h$ makes them all constant in $t$ at once.
Use the bounded initial window at $h=3d$ for domination as
before. The modified tests retain the converse. Measurability
also follows by splitting $x,t$ by the finitely many lines
where a feasible count changes. On each resulting face the
score terms extend continuously to its closure. Equivalently,
one can project compact polytopes and take countable limits.

**Normal integration.** Both envelopes are convex in $z$ for
$|\eta|\le1$. Put $A=1-\eta$ and
$B=\sqrt d(2d+2A\sup_{[d,2d]}|W|/d)$. Each quadratic has
leading coefficient in $[0,A]$ and linear coefficient bounded
in magnitude by $B$. Partition $[-K,K]$ into intervals of
width at most $\delta$. For either envelope $g$, integrate
between the value at the conditional mean times the probability
of each interval and the integral of the secant on it. These
are lower and upper bounds by convexity. On both tails use
$g(\pm K)$ with error at most
$$
 A(z^2-K^2)+B(|z|-K).
$$
Indeed this bounds the change in each quadratic on that tail.
The full gap between the two integral bounds is at most
$$
 \frac{\delta^2}{4\sqrt{2\pi}}(4AK+2B)
 +4A[K\varphi(K)+(1-K^2)\overline\Phi(K)]
 +4B[\varphi(K)-K\overline\Phi(K)] ,
$$
where $\varphi$ is the standard normal density. For an interval
$[u,v]$, the gap at the conditional mean is at most
$(v-u)(g'_-(v)-g'_+(u))/4$, by the two slopes from that
mean to the endpoints. Bound its mass by $\delta/\sqrt{2\pi}$
and sum the disjoint derivative increments. The two remaining
terms integrate twice the tail error. These bounds apply also
to any finite first-cut and endpoint grids. At $d=1.9$,
$\gamma=1/4$, $K=8$, $\delta=1/128$, the total expected gap
in either risk test from these integrations is below $0.0017$
in exact arithmetic. Indeed $A\le1.25$ and $E B<10.24$ by
the martingale $L^2$ maximal inequality. Bound $\varphi(8)$ by
$6\cdot10^{-15}$ and omit the negative terms. This leaves the
outer expectation and the continuous cut optimisation.

#### Choosing the final cut before seeing the first interval

**Proposition (Paper).** The lower test for each expected
increment in (EX) can put the infimum over the strip **outside**
the conditional expectation. With $D_\eta$ as in (EX), let
$\mathcal G$ consist of the increments after $s$. Then
$$
 E\inf_t E[D_\eta(t)\mid\mathcal G]\ \le\ sP_\eta .
$$
For $s=d$, anchor at $d$ as in the normal calculation and use
$$
 E\inf_t E_z\sup_x(q^\eta_x(z)+C^\eta_x(t)).
$$
This is at least $E L_\eta$ and retains the normal error bound
by its uniformity over $t$. An independent AI agent checked the proof. No human has read this.

Indeed for any fixed horizon $T>h+2d$ use a maximiser from $s$
to $T$ chosen from the increments after $s$, and let $v$ be a
measurable visit to the strip. Replacing its prefix by an optimal
one from zero gives $D_\eta(T)\ge D_\eta(v)$. Condition on
$\mathcal G$ and then telescope in expectation as for (EX).
Use the product-law version of the conditional expectation at
every $t$. Splitting at count changes gives measurability as
in (EX) by dominated convergence on each face. The anchoring
shift has mean zero.

**A simultaneous version for both bounds (Paper).** Take $k$
Brownian windows sharing only increments on the strip $[h,h+2d]$
and afterwards, using any coupling with the correct marginals
and fresh common increments beyond the strip. Use centred scores
with $2\int W$ added as in the extension proof so that suffixes
of the same increments have identical scores. Write $A_r(t)$
and $B_r(t)$ for these maximum scores from $0$ and $s$ to $t$
in window $r$. Define
$$
 M(A,B)=\frac1k\inf_{t_1,\dots,t_k}
 \left(\max_{\sigma\in S_k}\sum_r A_r(t_{\sigma(r)})
                     -\sum_r B_r(t_r)\right).
$$
Then
$$
 E L_\eta\le E M(A,B)\le sP_\eta\le
             -E M(B,A)\le E U_\eta .
$$
An independent AI agent checked the proof. No human has read this.

For the lower bound take each $t_r$ from the optimiser starting
at $s$ and ending at the same distant $T$. The optimisers from
zero beat any collection of prefixes ending at the permuted sites
followed by the corresponding permuted suffixes. Sum, cancel the
suffix scores, take expectations and telescope. Exchange the
roles for the upper bound. The identity permutation gives the
outer inequalities since the centring shift in each difference
has mean zero. Hence the limiting sharpness is preserved.
Only finitely many permutation sums occur and one can split
each coordinate at count changes. For independent prefixes the
bounds improve monotonically with $k$ by omitting each index
in turn and averaging the optimal permutations on the remaining
indices. Indeed the embedded partial permutation matrices sum
to $(k-1)$ times a doubly stochastic matrix, a mixture of
permutations. This also works with any consistent exchangeable
family of prefixes.

**Integrating over two minimum widths (Paper).** One can take $s=2d$
and $h\ge5d$ in (EX) and still use only a single normal variable
and a single pair of bridge barriers per level. Anchor the path
at $2d$ and condition on the increments after $2d$. Given the
remaining standard normal $z=-W(0)/\sqrt{2d}$ the unknown path
is the chord plus a standard bridge on $[0,2d]$.
For the first two cuts $x,y$ we have $d\le x\le2d$ and
$d\le y-x\le2d$, so $2d\le y\le4d$. Write
$C^\eta_y(t)=S_\eta(y,t)-S_\eta(2d,t)$ and
$A^\eta_{xy}=f_\eta(0,x)+f_\eta(x,y)$. The suffixes are
feasible, and the same first-cut comparison gives
$$
 \widehat L_\eta=\sup_{x,y}(A^\eta_{xy}+\inf_t C^\eta_y(t))
 \le L_\eta,\qquad
 U_\eta=\sup_{x,y}(A^\eta_{xy}+\sup_t C^\eta_y(t)).
$$
Only the ordinate at $x$ in $A^\eta_{xy}$ is hidden after
conditioning on $z$. Its quadratic coefficient is
$(1-\eta)(1/x+1/(y-x))\ge0$. At fixed $z$, a sublevel event for
either envelope is therefore a single pair of bridge barriers,
obtained by intersecting over $y$ at each $x$. No barrier is
needed before time $d$. The Gaussian transition to the first
observed bridge site simply has its longer elapsed variance.
The shift of origin in height changes the increments by a common term of mean zero.
A forcing block between $4d$ and $h$ makes every $C^\eta_y$
constant in $t$ simultaneously. Thus the modified lower and
upper tests keep the converse. An independent AI agent checked the proof. No human has read this.

#### A grid error for score increments

**Proposition (Paper).** Assume $s/d$ and $h/d$ are integers.
Use $m\ge2$ steps per floor and grid cuts throughout (EX),
including the far strip. Use genuine Brownian ordinates on
this grid. Put
$$
 T=h+2d,\quad \Delta=d/m,\quad Z=2\sqrt T,\qquad
 V_*=\sqrt{8\Delta(1+\log(4T/\Delta))},
$$
$$
 e_\eta=(1-\eta)(8ZV_*/d+4Z^2\Delta/d^2)
       +(1+\eta)d^2\Delta+2Z\Delta+4dV_* .
$$
For $|\eta|\le1$, the expected absolute error in either strip
extremum of $D_\eta$ is at most $(2T-s)e_\eta/d$. Hence the
grid **mean** of the lower test, less
$(2T-s)(e_0+e_\gamma)/(ds\gamma)$, is a valid lower bound.
One may use the smaller grid lower test obtained by integrating
away the first width when $s=d$. For the upper test add the
analogous error with $-\gamma$. An independent AI agent
checked the proof. No human has read this.

Choose for each terminal time $t$ its grid neighbour $t'$ below
or above in the strip with exactly the same feasible counts
from both starts. If $t$ is a grid point keep it. Otherwise
take a neighbour in the same open interval between successive
multiples of $d$. This last precaution handles a possible jump
when the shortest feasible count changes. Round all the cuts
in the chosen direction. This preserves the width bounds since
they are grid multiples. Conversely a grid list can reach $t$
by adding or removing $|t-t'|$ among its widths, possible at
its count. In either direction each cut moves by at most
$\Delta$ and each width changes by at most $\Delta$.

On $[0,T]$ let $Z_0=\sup|W|$ and $V_0$ be the modulus of
continuity at $\Delta$. On each edge both increments have
magnitude at most $2Z_0$ and they differ by at most $2V_0$.
Term by term the edge error is bounded by the expression
for $e_\eta$ with $Z_0,V_0$ in place of $Z,V_*$. Sum over
at most $(2T-s)/d$ edges. The comparison is simultaneous
for every strip endpoint and every list. Every grid endpoint
is used, so the bound survives both extrema.

By the martingale maximal inequality $\|Z_0\|_2\le Z$.
Every pair at distance at most $\Delta$ is within $\Delta$
of a common grid point. Reflection in both time directions
from the grid points and a union bound give
$\Pr(V_0>2x)\le(4T/\Delta)\exp(-x^2/(2\Delta))$.
Indeed there are $2T/\Delta$ directed cells, with two-sided
tail at most $4\overline\Phi(x/\sqrt{\Delta})$ on each.
Integrate the minimum with one to obtain
$\|V_0\|_2\le V_*$. Cauchy–Schwarz gives the formula.

This ensures convergence but the general error is large.
For example at $d=s=1.9$, $T=9d$, $\gamma=1/4$ the deduction
is still over $0.30$ at $m=2^{35}$ and falls below $0.058$
at $m=2^{40}$. These are sufficient-error estimates only.
They give no necessary resolution.

**Diagnostic (Simulation).** At $d=s=1.9$, $\gamma=1/4$
take 4,096 pseudorandom paths per grid with $m$ steps per
floor. Write $T=h+2d$. At $T=9d$ compare the original lower
test in (EX), the lower test sharing the first cut across the
strip and both tests with that choice integrated over the
first normal. The last two columns vary the window for the
integrated lower test. The same paths are used within each row.

| $m$ | Original | Shared | Integrated lower | Integrated upper | Lower at $8d$ | Lower at $10d$ |
|--:|--:|--:|--:|--:|--:|--:|
| 4 | 0.96728 | 0.96728 | 0.93364 | 1.03191 | 0.87357 | 0.95215 |
| 8 | 0.91262 | 0.91260 | 0.92664 | 1.07641 | 0.83624 | 0.95741 |
| 16 | 0.93044 | 0.92977 | 0.92449 | 1.14136 | 0.79778 | 0.97280 |
| 32 | 0.89809 | 0.89801 | 0.88846 | 1.14644 | 0.74007 | 0.94360 |

At $T=9d$ the sample means of the computed normal integration
gaps for the lower test are below $0.000053$. On the finest
grid the estimated standard error falls from $0.01801$ for
the original lower test to $0.01244$ after integration. The
change between the shared and integrated sample means also
includes sampling variation of the first increment. These
figures omit the grid error above. They give no bound on
the continuous risk. Parameters were chosen after pilots.
No human has read this.

In the [simulation directory](../sim/homogeneous/) build the
[replay](../sim/homogeneous/local-extension.cpp) with

~~~sh
g++ -O3 -std=c++17 local-extension.cpp -o /tmp/local-extension
/tmp/local-extension --check
/tmp/local-extension
~~~

The checks include direct enumeration on small grids, nesting
as the endpoint strip advances, normal moments, the mean of
an absolute normal and nesting of the integration bounds
under subdivision.

#### A one-sided test using the minimum in each cell

**Theorem (Paper).** Fix $d>0$ and zero price. The following
expectation bounds the **continuous** risk from below at any
of the stated resolutions. It uses only independent triples
of scalar random variables. Its time rounding charge is
$d^2/(6m^2)$. An independent AI agent checked the proof.
No human has read this.

For $m\ge2$ put $\Delta=d/m$. On each of the cells
$[i\Delta,(i+1)\Delta]$, $0\le i\le n$, let $w_i$ be the
minimum of Brownian motion and $\tau_i$ its time. Use two
directed graphs with these same heights. Write $F(i,j)$
and $G(i,j)$ for maximum path sums between vertices $i,j$.
Their respective edges $a\to b$ are as follows.

* For $F$, put $l=\tau_b-\tau_a$. Allow $m\le b-a\le2m+1$
  if $l\ge d$. Use the score
  $(w_b-w_a)^2/l-l^3/12-l(w_a+w_b)$.
* For $G$, put $l=(b-a)\Delta$. Allow $m\le b-a\le2m$.
  Use the score $-l^3/6-l(w_a+w_b)$.

Take integers $k\ge1$, $n\ge k+3m+1$. Then
$$
 R(d,0)\ \ge\
 \frac1{k\Delta}E\left[
  \min_{n-2m\le j\le n}(F(0,j)-F(k,j))
  -\max_{n-2m< j\le n}(G(0,j)-G(k,j))
 \right]-\Delta^2/6 . \tag{MC}
$$
All index gaps of at least $m+1$ are feasible in both graphs.
Indeed $F$ allows all gaps $m+1,\ldots,2m+1$ and $G$ allows
$m,\ldots,2m$. The two strips in (MC) have different numbers
of sites because the largest steps differ.

**Proof.** Use $P_0,P_1$ of
[(EX)](#measuring-what-one-extra-interval-contributes), so
$R(d,0)\ge P_0-P_1$. In expectation both graph maxima depend
only on the index difference. Indeed the Brownian value at the
left boundary of cell $i$ is independent of the subsequent
increments and centred. Subtracting it changes all path sums
between fixed vertices by the same value times twice the
elapsed time. In the lower graph even this random elapsed time
uses only the subsequent increments.

For graph $F$ the minimum in (MC) bounds $F(0,N)-F(k,N)$
from below for every $N>n$, using the first visit to the strip
on an optimal path starting at $k$. The maximum similarly
bounds $G(0,N)-G(k,N)$ from above. Average in expectation over
$N$ increasing in steps of $k$. By telescoping it suffices to show
$$
 \limsup_N E F(0,N)/(N\Delta)\le P_0,\qquad
 \liminf_N E G(0,N)/(N\Delta)\ge P_1-\Delta^2/6 .
$$

The first follows by using the actual cuts from $\tau_0$ to
$\tau_N$ and joining to fixed ends at $-d,(N+1)\Delta+d$.
The two added scores have bounded expectations uniformly in
$N$. For the final edge use the independence of the
centred Brownian level at $N\Delta$ from the last cell and the
increments after it. Split any overlong bins without losing
unperturbed score.

For the second bound use [the random shift](homogeneous-gap.md#3-a-finite-brownian-integral-sufficient-for-a-lower-bound)
on an optimal $S_1$ list with fixed ends $0,N\Delta$. Extend
the noise to the left and right. Independently shift the grid
uniformly through one cell and round all cuts to the left ends
of their cells. Each width $l$ rounds to a width $l'$ in
$[d,2d]$ with conditional mean $l$, variance at most
$\Delta^2/4$ and $|l'-l|\le\Delta$. Thus
$E[(l')^3\mid l]\le l^3+l\Delta^2$. First leave the heights
unchanged. Their terms are unbiased over the shift, then replacing
each by its cell minimum can only increase the score. The
rounded endpoints are exactly $N$ cells apart. Reanchoring at
the left grid point gives the usual graph law conditional on
the shift and changes the mean by zero since the total rounded
length is fixed. Sum, take expectations and divide by $N\Delta$.

**Sampling variables.** On a fresh cell draw $u$ with the
arcsine law on $[0,1]$ and independent standard Rayleigh
variables $X,Y$ independent of $u$. Relative to the starting
height, the minimum is $-\sqrt{u\Delta}\,X$, its time from
the start is $u\Delta$, and the rise to the end is
$\sqrt{(1-u)\Delta}\,Y$ by the
[two sides of a Brownian minimum](critical-curve.md#2-two-sides-of-a-brownian-minimum).
This is the full integral in (MC). It requires no conditional
search over bridges.

#### Finite alphabets for both scores

**Proposition (Paper).** In [(MC)](#a-one-sided-test-using-the-minimum-in-each-cell)
the two graphs can use **different** finite alphabets of
independent cell labels. The following changes preserve
the lower bound after a single extra deduction. As the
alphabets are refined at fixed $m,k,n$, these lower tests
converge to the original one, with no monotonicity claim.
An independent AI agent checked the proof. No human
has read this.

Let $p_i=\tau_i-i\Delta$, $D_i$ be the drop to the minimum
from the cell start and $Y_i$ the rise to the cell end. Write
$w_i=\sum_{r<i}(Y_r-D_r)-D_i$.

**Lower score by conditional moments.** Use a finite
partition of each scalar input to the cell. Use intervals
for the phase $p_i$ and the two independent Rayleigh
variables. Use their three labels as a single letter. Given
the word, indicate conditional means by bars and compute
all variances and covariances conditionally. Keep a step of
exactly $m$ cells only if the phase interval at its start
lies wholly before the one at its end. All longer steps of
the lower graph remain available.

For an edge $i\to j$ put $Z=w_j-w_i$, $l=(j-i)\Delta+p_j-p_i$
and $\beta=\bar Z/\bar l$. Use the edge score
$$
 \begin{aligned}
 &\frac{\bar Z^2+\sum_{i<r<j}\operatorname{Var}(Y_r-D_r)}
        {\bar l}
 +\frac{\operatorname{Var}(Y_i+\beta p_i)
           +\operatorname{Var}(D_j+\beta p_j)}
         {(j-i+1)\Delta}
 -\frac{\overline{l^3}}{12}
 -\bar l(\bar w_i+\bar w_j)\\
 &\hspace{25mm}
 +\operatorname{Cov}(p_i,Y_i-2D_i)
 +\operatorname{Cov}(p_j,D_j).
 \end{aligned}
$$
This bounds the conditional expected score from below.
Indeed
$\overline{Z^2/l}=\bar Z^2/\bar l+
\overline{(Z-\beta l)^2/l}$.
The centred interior increments are independent of both
endpoint cells, so for their variance use Jensen on $1/l$.
The remaining square has mean equal to the sum of the two
endpoint variances shown. For this part use the maximum
possible width in the denominator. The last two terms are
exactly the covariance corrections to the linear part of
the score. Maximising **after** these replacements gives
a lower bound on the conditional expected maximum, since
each label-feasible list is truly feasible. Apply this on
the long interval before using the strip argument. Taking
conditional expectations of the strip minimum itself in
this way would not be justified.

The label probabilities and moments are scalar integrals.
For the phase use $p=\Delta\sin^2(\pi u/2)$ with $u$ uniform
on $[0,1]$. Thus moments require only integrals of products
of integer powers of sine and cosine and truncated Rayleigh
moments through order two. The latter have elementary or
normal tail formulas by integration by parts.

**Upper score by random rounding.** Clip $D_i,Y_i$ at
$K\sqrt\Delta$ and round each to one of the two adjacent
points of a common finite grid in $[0,K\sqrt\Delta]$ which
includes both endpoints, preserving its clipped value in
conditional mean. Use one uniform draw per cell for both
roundings, with different cells independent. Compute $G$
on the resulting heights. The extra deduction in (MC) is
$$
 8m\sqrt\Delta[\varphi(K)-K\overline\Phi(K)] .
$$
In fact the graph maximum on a fixed interval is convex in
all drops and rises jointly, so conditional random rounding
can only raise its mean. For clipping, add the common
trapezoid $\Delta\sum_{i<N}(w_i+w_{i+1})$ on the long
interval $[0,N\Delta]$. Each edge score with its part of this
addition depends only on the height increments of the edge.
Each coefficient has absolute value at most $(2m-1)\Delta$,
since the coefficient on increment $i+h$ of an edge of $L$
cells starting at $i$ is $(L-2h-1)\Delta$ for $0\le h<L$.
Each increment is $Y_i-D_{i+1}$. The mean absolute change
of each drop or rise is
$e=2\sqrt\Delta[\varphi(K)-K\overline\Phi(K)]$
by its half-normal law. Thus the expected maximum changes
by at most $2(2m-1)e$ per unit length after this addition.
Removing the trapezoid costs at most $2e$ since each mean
height changes by $e$, with expected cell increment still
zero. The total is the stated deduction. The joint letter
probabilities use the density
$$
 2(x+y)\varphi_\Delta(x+y)/\Delta,\quad x,y>0,
$$
of the drop and rise by reflection, where $\varphi_\Delta$
has variance $\Delta$. Integrate against the lengths of
the corresponding intervals of the common uniform draw.
The density tail can be bounded by the two half-normal tails.

In both modified graphs the expected maxima are still
translation invariant by the same centring argument.
Consequently the strip comparison applies unchanged.
To see convergence take nested partitions generating all
three inputs in the lower graph. The conditional moments
converge almost surely and in every finite $L^p$ by martingale
convergence. Distinct phases eventually separate. For the
upper graph take $K\to\infty$ and the largest grid spacing
to zero. At fixed $n$ there are only finitely many edges,
and uniform integrability follows from the bounded moments
and minimum width. The resulting finite sums can be bounded
by rational intervals using outward rounding throughout.
This proves convergence without asserting practical cost.

**Diagnostic (Simulation).** Take $d=1.9$, $n=14m$, $k=6m$.
The table gives sample means of the tests after both deductions
on 4,096 pseudorandom paths per row. In the first column of
means use (MC) directly. In each other column divide the
uniform input for the phase into $r$ equal pieces. Bin each
standard Rayleigh variable at multiples of $4/r$ up to
$4(r-1)/r$, with the last interval extending to infinity.
For the upper graph use $K=6$, step $2\sqrt\Delta/r$ and
one uniform draw per cell shared by the two roundings.

| $m$ | Direct | $r=4$ | $r=8$ | $r=16$ | $r=32$ |
|--:|--:|--:|--:|--:|--:|
| 8 | 0.79671 | 0.68412 | 0.75133 | 0.78292 | 0.79118 |
| 12 | 0.82924 | 0.69869 | 0.79742 | 0.82652 | 0.82596 |
| 16 | 0.85729 | 0.78587 | 0.84259 | 0.84179 | 0.85417 |
| 24 | 0.87649 | 0.73914 | 0.83016 | 0.87332 | 0.87101 |
| 32 | 0.88974 | 0.76003 | 0.83248 | 0.86383 | 0.87694 |

The five estimated standard errors for $m=16$ are
$0.00484,0.02339,0.01291,0.00788,0.00570$. Rounding
can increase variance because the two scores no longer
use identical heights. These settings were chosen after
exploratory runs. The replay uses floating point and
approximates the conditional phase moments by 2,048
midpoints per interval. It gives no confidence or rounding
guarantee. No human has read this.

In the [simulation directory](../sim/homogeneous/) build the
[replay](../sim/homogeneous/local-minima.cpp) with

~~~sh
g++ -O3 -std=c++17 local-minima.cpp -o /tmp/local-minima
/tmp/local-minima --check
/tmp/local-minima
~~~

The checks compare the strip calculations with exhaustive
enumeration on small arrays, using uncentred chord scores
in the direct case. They also recover unconditional moments
from the letters, integrate both roundings over their common
uniform draw, and compare the lower edge with a direct
average over all 81 outcomes of four independent three-point
laws. These are consistency checks in floating point.

**Size of the remaining sum (Paper).** At $m=16,r=8$ the
lower graph uses $512$ letters and the upper graph at most
$625$. Each word has $225$ letters. Even just the lower graph
has $512^{225}=2^{2025}$ words of positive probability.
Selecting the most probable complete words cannot by itself
resolve this size problem. This estimate has had no independent
AI review. No human has read this.

Indeed a lower letter has probability at most $1/(32e)$.
Each bounded Rayleigh interval has mass at most
$1/(2\sqrt e)$ by the peak density. The remaining tail from
$3.5$ is smaller. Include the independent phase mass $1/8$.
For the upper graph every letter has mass at most $1/32$.
Conditional on the uniform rounding draw, a non-cap output
requires a rectangle with both sides at most $1/4$ on the
standardised drop and rise scale. The joint density has peak
$2\varphi(1)<1/2$. Either cap coordinate already requires
a half-normal at least $5.75$. Thus to account for even half
the probability by individual complete words requires more
than $10^{435}$ lower words and at least $2^{1124}$ upper
words. This says nothing against grouping or integrating
out coordinates.

No error for switching from continuous to grid cuts remains
to be estimated in (MC). The open step is to get a tight
enough deterministic lower bound for the difference of
the two expectations without enumerating all those words.

#### Fewer variables and more candidate cuts

**More cuts for the lower graph (Paper).** In (MC) one may
give each cell two vertex types, the minimum and the left
boundary. Keep the minimum as the starting vertex.
Use the actual times and heights in every edge of $F$, with
the same index restrictions and the same minimum width.
Take the minimum in (MC) over **both** types of last vertex
in the strip. The proof is unchanged. Every gap $m+1$ through
$2m+1$ is available for any two types. Telescope increments
of scores ending at the minimum type in distant cells, so
the distribution and joining arguments apply exactly as
before. An independent AI agent checked the proof.
No human has read this.

**Conditional times (Paper).** Further candidate times need
only some extra phases at the right end. Denote the fractional times of
the minima by $u_i$. In cell $i$ also offer a cut at phase
$u_{i-m}$ and one at phase $u_{i+m}$, using all types in the
final strip. Draw the extra $m$ phases to the right as needed
for strip vertices. Only the minimum type is used at the
initial cells of the two paths. Thus every earlier phase
required by either path lies at or after its start. For a
path ending at a distant minimum every later phase needed
by intermediate vertices is at or before the final cell.
An independent AI agent checked the proof. No human has read this.

Given the triples of (MC), let $v_a,b_a$ be the mean and
variance of the actual noise ordinate at the vertex $a$.
The lower graph can use
$$
 ((v_b-v_a)^2+b_a+b_b)/l-l^3/12-l(v_a+v_b).
$$
Indeed the ordinates in distinct cells are conditionally
independent. Every admissible path uses at most one vertex
from each cell, and each list has the displayed conditional
mean score. The best such mean is bounded by the conditional
mean of the actual maximum. All translation, extension and
joining arguments therefore still apply.

To compute these moments on a side of the minimum, let $L$
be the time to the corresponding cell boundary, $H$ its
height above the minimum, and $x$ the fraction traversed
from the minimum towards that boundary. By the pinned
Brownian meander law the excess height has the distribution
of the norm of a three-dimensional normal with mean vector
of length $a=xH$ and coordinate variance $s^2=Lx(1-x)$.
Indeed the two meanders at the minimum are independent given
its time. Given its endpoint a meander is a three-dimensional
Bessel bridge, the radial part of a three-dimensional Brownian
bridge from zero to that endpoint along any fixed direction.
The mean of the norm is
$$
 (a+s^2/a)\operatorname{erf}(a/(\sqrt2s))+
       s\sqrt{2/\pi}\exp(-a^2/(2s^2))
$$
by radial integration, and its second moment is $a^2+3s^2$.
Use continuous limits when $a$ or $s$ vanishes.

**Removing one coordinate per cell (Paper).** The min-only
version of (MC) uses just $2n+1$ scalar coordinates.
Keep all $n+1$ phases $u_i$ and condition on them. The
$n$ differences
$$
 z_i=w_{i+1}-w_i
   =\sqrt{\Delta(1-u_i)}\,Y_i-\sqrt{\Delta u_{i+1}}\,X_{i+1}
$$
are now independent, since every Rayleigh variable appears in
at most one difference. Reconstruct all heights with $w_n$
set to zero. This is valid **in mean for the combined test**.
Indeed subtracting the actual $w_n$ adds
$2w_n\Delta(u_k-u_0)$ to the numerator, with expectation zero
by exchangeability of cells zero and $k$ before $n$. The last
height is the sum of all increments before cell $n$, plus
the negative of its own drop. Anchoring at the **first** minimum would require
a correction since that height depends on its own phase.
An independent AI agent checked the proof. No human has read this.

For each difference write $\alpha^2=\Delta(1-u_i)$ and
$\beta^2=\Delta u_{i+1}$. To obtain its density at $z$, put
$C=\alpha^2+\beta^2$, $\mu=\alpha^2 z/C$,
$\sigma^2=\alpha^2\beta^2/C$ and $l=\max(0,z)$. With
$J_q=\int_l^\infty t^q\exp(-(t-\mu)^2/(2\sigma^2))\,dt$,
the conditional density is
$$
 \frac{\exp(-z^2/(2C))}{\alpha^2\beta^2}(J_2-zJ_1).
$$
This follows by integrating the two scaled Rayleigh densities
at $t,t-z$. The integrals reduce to normal tails and elementary
terms by integration by parts.

One can still offer the left boundary of every cell as an
extra vertex type in the lower graph without adding coordinates.
Use its **conditional mean score** instead of its actual score.
Given phases and differences, the boundary after minimum $i$
has height $w_i+t$ where
$$
 E(t^q\mid z_i=z,u)=\frac{J_{q+2}-zJ_{q+1}}{J_2-zJ_1}.
$$
These offsets are conditionally independent. For distinct
vertices with conditional mean heights $v_a,v_b$ and
variances $b_a,b_b$, the edge score becomes
$$
 \frac{(v_b-v_a)^2+b_a+b_b}{l}-l^3/12-l(v_a+v_b).
$$
Keep the starting type and the distant terminal type minima,
so the boundary before cell zero is never required. The
conditioning comparison applies to the whole graph maximum
on a long horizon, not directly to the difference of two
maxima. To check stationarity after conditioning, define the
means and variances on the actual noise scale using $w_i$ as
origin at each adjacent boundary. The resulting long-horizon
maximum between minima depends after translation only on the
cells between and including its endpoints. Its expectation is
bounded by the unconditioned maximum by first anchoring at
the starting minimum, conditioning, then restoring the common
additive term. The extension comparison for these new scores
and the reanchoring cancellation in the combined test above
are unchanged.

**The first $m$ cells (Paper).** For $k\ge m$ in the direct version of (MC) the
intermediate cells $1,\dots,m-1$ can be discarded. Anchor at
the left boundary of cell $m$ and use all cells from $m$ onwards
in that coordinate system. With $u_0$ fixed the initial minimum
has height
$$
 x=-\sqrt{\Delta(1-u_0)}\,Y_0-\sqrt{(m-1)\Delta}\,Z
$$
for an independent standard normal $Z$ and independent standard
Rayleigh $Y_0$. No other vertex before cell $m$ can occur on
either path. The anchoring adds
$2W(m\Delta)\Delta(u_k-u_0)$ to the combined numerator. In
these coordinates **deduct** the following from the resulting
risk test to retain its original mean,
$$
 \frac{2}{3k}\sqrt{2\Delta/\pi}.
$$
Indeed $E[W(m\Delta)u_k]=0$ and
$E[W(m\Delta)u_0]=-\sqrt{2\Delta/\pi}/3$ by the arcsine
moments of $u_0\sqrt{1-u_0}$ and $u_0^{3/2}$.

At fixed $u_0,Y_0$ and future cells one can integrate $Z$
by ordinary truncated normal moments. For each strip endpoint
the path maximum from zero is an upper envelope of finitely
many quadratics or affine functions in $x$, one for each
possible first vertex with all later scores fixed. The scores
from $k$ do not use $x$. All extrema, including the strip
extrema, are therefore polynomial of degree at most two on
intervals cut out by the finitely many real intersection
points. This applies also when offering left boundaries in
the lower graph. An independent AI agent checked the proof.
No human has read this.

**Adaptive phase comparisons (Paper).** A finite lower
alphabet can be refined only on phase ties. Use dyadic
intervals on the *uniform* variable before applying the
arcsine transform. First expose $b$ bits of every such variable.
At each successive level expose one more bit at a cell if it
still shares its current dyadic interval with either neighbour
$m$ indices away. Stop at depth $B\ge b$. An independent AI agent
checked the proof. No human has read this.

Equivalently read at each cell to the maximum of $b$ and the
first differing bit indices with the two neighbours, capped
at $B$. Thus the intervals on cells $0,\dots,n$ use only
the raw phase letters on cells $-m,\dots,n+m$. At most
$4\cdot2^{-b}$ further bits per cell are exposed in expectation,
since the probability of a tie after $j$ bits is at most
$2\cdot2^{-j}$. Even if $B$ tends to infinity, no equal
phase pair survives almost surely. This counts the data
revealed by the comparison rule, not a bound on the number
of words or on the entropy of the amplitudes.

The conditional moment calculation is unchanged. Each
transcript of the comparison procedure imposes just the
individual dyadic intervals it read. All decisions are
determined by those bits, leaving independent uniform
remainders. One can work on a finite extended interval by
reading all $B$ bits of the extra $m$ cells on either side.
Run the long graph with the same translation invariant
comparison rule, keeping only steps with certified order.
The initial level subtracted on translating a subpath may
be correlated with its revealed phase labels. Nevertheless
if $A$ is the true noise level at the starting cell boundary
and $l$ is the elapsed time between the two minima, their
conditional means satisfy
$E[\bar A\bar l]=E[Al]=0$ by conditional independence and
then ordinary independent increments. This is exactly the
centring needed for the strip proof. Conditional moment
formulas use only the final intervals of the involved
cells, so the lower bound remains a finite expectation.

#### A correction for minima in the wrong order

**Proposition (Paper).** There is a nonnegative correction to
the direct [cell test](#a-one-sided-test-using-the-minimum-in-each-cell)
(MC) using the same triples. When a rounded edge has the minimum
width $d$, the phase of its true right cut must be at least
that of its true left cut. If the two cell minima are in the
opposite order, using both minima overstates the rounded
reward. The following conditional calculation allows arbitrary
dependence of the selected edges on the unobserved paths.
An independent AI agent checked the proof. No human has read this.

Use the original upper graph $G$ on cells $0,\dots,n$,
$n\ge5m$, and let $u_i$ be the fractional phase of the
minimum in cell $i$.
Call $i$ reversed if $u_i>u_{i+m}$, and write $b_i$ for
its indicator. On each reversed $i$ in $[2m,n-3m]$ put
$$
 t_i=(u_i+u_{i+m})/2,\qquad
 c_i^-=\frac{2d}{1+b_{i-m}},\qquad
 c_i^+=\frac{2d}{1+b_{i+m}} .
$$
In cell $i$ take the minimum excess of the noise above its
cell minimum over phases $[0,t_i]$, and in cell $i+m$
over phases $[t_i,1]$. Multiply these two excesses by
$c_i^-,c_i^+$ respectively and call the lesser $D_i$.
For each such edge choose $p_i\ge0$ and put
$$
 \phi_i(p_i)=E[(p_i-D_i)_+\mid \text{cell triples}].
$$
Subtract $p_i$ on edge $i\to i+m$ only, writing $G_p$
for the new path maxima. Then **add** to the right side
of (MC) the quantity
$$
 \frac{1}{(n-2m+1)\Delta}
 E\sup_{p\ge0}
 \left\{\min_{\substack{0\le a<2m\\ n-2m<b\le n}}
          [G(a,b)-G_p(a,b)]-\sum_i\phi_i(p_i)\right\}. \tag{MO}
$$
The expression inside the expectation is nonnegative by
$p=0$. Any family of prices selected using the observed
triples gives a valid test, and one can take a running
maximum over trials.

**Proof.** Use the actual rounded cuts from the upper graph
argument. At an interior cut the excess of the upper graph
reward from using the minimum is the height error times
the sum of its two rounded incident lengths, at least $2d$
times that error. On a selected reversed edge the left cut
has phase at most $t_i$ or the right one at least $t_i$.
Indeed for true cut phases $v_i,v_{i+m}$ the true width is
$d+\Delta(v_{i+m}-v_i)$, forcing $v_i\le v_{i+m}$. Thus that
edge can be charged $D_i$. These charges fit simultaneously.
At a site shared by two reversed edges each coefficient is
$d$, and otherwise a coefficient is at most $2d$.

Write $\rho=n-2m+1$ and use consecutive blocks
$[j\rho,j\rho+n]$ of sites in the long rounded list. Neighbouring
blocks share exactly the $2m$ sites $[(j+1)\rho,(j+1)\rho+2m-1]$.
Select **one common cut** in each such strip, possible by
the width cap. In local indices each charged edge has both
ends in $[2m,n-2m]$, strictly between the two selected
strip cuts $a,b$. Thus no site used for a charge lies in
either shared strip. In particular all incident edges needed
to pay for these charges are present in this segment.

Let $Q$ be the rounded score between these cuts with the
original cut heights. For any vector of prices,
$$
 Q\le G_p(a,b)+\sum_i (p_i-D_i)_+ .
$$
Indeed subtract the available $D_i$ on each selected charged
edge, then overestimate the remaining price errors by their
positive parts on all charged edges. Therefore $G(a,b)-Q$
is at least the minimum endpoint difference in (MO) less
these errors, even when $a,b$ depend on unobserved paths.
Concatenate the no-price optima $G(a,b)$ at the common
strip cuts and use the rounded list with minimum heights
on the two end pieces. This compares their sum with a single
long upper-graph maximum.

Condition on the local triples of drops, rises and phases
in each block separately. The common uniform shift preserves
their cell law. The difference $G(a,b)-G_p(a,b)$ is known
from these triples since an additive change of the local noise
level shifts both maxima by the same term. Prices depending
on these triples can be chosen before integrating the errors.
The expected deduction per block is at least the expectation
inside (MO), by taking successively better measurable prices.
No independence between blocks is needed. The supremum is
measurable by restricting to rational prices using continuity.
Use any unpriced winner as a competitor to bound the endpoint
difference by $\sum_i p_i$. Thus the supremum is at most
the sum of the conditional means of the $D_i$, hence integrable.
There is one block per $\rho\Delta$ units of length
asymptotically. Writing $B$ for (MO), this improves the
long-graph comparison to
$$
 \liminf_N E G(0,N)/(N\Delta)\ge P_1-\Delta^2/6+B .
$$
Hence (MO) can also be added separately when using the
[finite alphabets](#finite-alphabets-for-both-scores)
in (MC). The correction itself uses the unrounded triples.
The block length for (MO) may be chosen independently of the
strip horizon in (MC), holding the cell size fixed.

**Combining sizes (Paper).** Denote (MO) by $B_n$.
For $n_1,n_2\ge5m$ put $n=n_1+n_2-2m+1$ and
$\rho_i=n_i-2m+1$. Then
$$
 (\rho_1+\rho_2) B_n\ \ge\ \rho_1 B_{n_1}+\rho_2 B_{n_2}.
$$
Overlap the two windows on their common strip of $2m$ sites.
Use their two price lists jointly, zero elsewhere. Their priced
edges are disjoint and the flags defining the coefficients on
each are unchanged. For each outer endpoint pair, take a priced
maximiser on the combined window and a visit to the common
strip. The unpriced graph may also use that visit. Thus the
combined score difference is at least the sum of the two local
minimum differences. The charges add because each uses only
the two incident cells and the neighbouring flags. Take the
suprema and then expectations. In particular $B_n$ tends to
its supremum as $n$ grows. The gains are bounded by the same
integrability estimate per site, and one can tile by any fixed
size leaving a bounded remainder of admissible size.
An independent AI agent checked the proof. No human has
read this.

**The one-dimensional integrals.** In either incident
cell consider the side from its minimum to the corresponding
boundary, of duration $L$ and final height $H$ above the
minimum. Let $r$ be the fraction of that side before reaching
phase $t_i$ from the minimum. The probability that the minimum
excess on the rest of this side exceeds $z$ is, for $0<z<H$,
$$
 S(z)=\Phi\!\left(\frac{rH-z}{s}\right)
 -\left(\frac{2z}{H}-1\right)
   \exp(2z(H-z)/L)
   \Phi\!\left(\frac{r(2z-H)-z}{s}\right),\qquad
 s=\sqrt{r(1-r)L}.
$$
Use $S(0)=1$ and $S(z)=0$ for $z\ge H$. Indeed, by the
[two sides of a Brownian minimum](critical-curve.md#2-two-sides-of-a-brownian-minimum),
the side is a three-dimensional Bessel bridge from zero to $H$.
With $\varphi_v$ the normal density of variance $v$, the
entrance law at $rL$ followed by a transition killed at $z$
gives
$$
 \int_z^\infty\frac{x\varphi_{rL}(x)}{r H\varphi_L(H)}
 [\varphi_{(1-r)L}(H-x)-\varphi_{(1-r)L}(H+x-2z)]\,dx .
$$
Here the radial kernel factors telescope, leaving the
entrance density proportional to $x\varphi_{rL}(x)/(rL)$
and normalising factor $H\varphi_L(H)/L$. Completing the two
squares gives normal means $rH,r(2z-H)$ with variance $s^2$.
Their normalising constants relative to $\varphi_L(H)$ are
$1$ and $\exp(2z(H-z)/L)$. The two lower-limit density terms
cancel since the transition densities in brackets agree at
$x=z$. The incident cells are conditionally independent,
so
$$
 \phi_i(p)=\int_0^p
 [1-S_-(z/c_i^-)S_+(z/c_i^+)]\,dz .
$$
Right sums give upper bounds, with error at most the mesh
width since the integrand increases from zero to at most one.

For a single reversed edge $i$, let $g$ be the minimum over
strip endpoints of the drop in $G$ when that edge is forbidden.
Allow $+\infty$ if no avoiding path exists. With just this
price nonzero the endpoint minimum equals $\min(g,p_i)$ by
separating paths through and avoiding the edge. Thus the
best value inside the expectation is
$E[\min(g,D_i)\mid\text{cell triples}]$, attained at $p_i=g$
or at the smaller scaled pin height if $g$ is larger. Indeed
$\phi_i$ increases with slope at most one. This also gives a
simple test with no search over prices.

The objective in (MO) is concave in the prices. It is enough
to try finitely many prices, since any tried value gives a
lower bound. For instance start with $p=0$ and at the current
minimising endpoint pair take a best path for $G_p$.
Its indicators of charged edges, minus the conditional
probabilities $\Pr(D_i\le p_i\mid\text{cell triples})$, form
a supergradient wherever the probabilities are continuous.

To approximate (MO) itself from below by finite sums one
can first restrict the supremum to a growing finite menu of
rational prices including zero, and use right sums as above.
Partition the independent triples into boxes and take zero
on boxes containing extreme phases, zero or unbounded heights,
or a possible phase tie for a comparison. Use lower interval
bounds for the finite maximum on the other boxes, including
zero as a fallback. For fixed prices and mesh this converges
almost surely as the boxes shrink, since off those exceptional
sets all formulas are continuous, including $S$ at the pin.
Fatou and then refinement of the right sums and price menus
give convergence of the lower sums.

**Exact threshold for strictness (Paper).** At every fixed
$d>0$ and $m\ge2$, the correction (MO) is strictly positive
if and only if $n\ge7m-2$. Indeed for $5m\le n<7m-2$ choose
$a=2m-1$ and $b=n-2m+1$. Their distance is less than $3m$.
Using a charged edge strictly inside this span would require
at least three edges, so $G_p(a,b)=G(a,b)$ for all prices.

For $n\ge7m-2$ put $q=3m-1$. Take minimum heights at the
sites $j=0,\ldots,n$ close to the convex template
$$
 M\big(|j-q|+|j-q-m|-8m\big)
$$
and require $u_q>u_{q+m}$. This has positive probability
for every $M>0$. The first target is negative. Choose each
intermediate cell boundary strictly above both adjacent targets,
then choose the final boundary above the last target. This
specifies positive drops and rises. Their joint density with
the phases is positive throughout the open ranges.

For every endpoint pair in (MO) a path visiting both kinks
exists, since $q-a\ge m$ and $b-(q+m)\ge m$. For the exact
template such paths maximise the sum of the height terms in
$G$ because this sum is minus twice the integral of the interpolant
in physical time.
Missing either kink strictly increases that integral.
The menu is finite, so for $M$ large and sufficiently accurate
approximation the cubic term cannot change the requirement
to visit both kinks. The two visits are consecutive. Thus
all maximisers at all endpoint pairs use the same reversed
edge $q\to q+m$, with $2m\le q\le n-3m$. A sufficiently small
positive price only on this edge decreases every maximum
by the full price. Its charge is strictly less than that price
since the two excesses are positive almost surely by uniqueness
of the minima.
This proves the claim. An independent AI agent checked the proof. No human has read this.

**Small replay (Simulation).** Take $d=1.9$ and $n=14m$.
The table reports just the additional term from (MO) on
96 independent simulated blocks per row. The same triples
on a block give both its graph scores and its conditional
charge integrals.

| Steps per floor | Mean addition | Estimated standard error |
|--:|--:|--:|
| 8 | 0.016998 | 0.001645 |
| 12 | 0.007503 | 0.000944 |
| 16 | 0.006166 | 0.000847 |

Start with zero mass on each charged edge. At each of 24
trials take its price to be the first grid value at which the
conditional distribution function of $D_i$ reaches that
mass. Use 128 equal steps from zero to the lesser of the
two scaled pin heights and right sums on that grid for
$\phi_i$. At trial $j$ starting from zero, move the masses
a fraction $2/(j+2)$ towards the edge indicators of a
currently minimising endpoint pair's best priced path.
Keep the best resulting lower test including zero. No
claim of attaining the supremum is needed. These settings
followed exploratory runs. The replay uses floating point
and gives no confidence or rounding guarantee.
No human has read this.

In the [simulation directory](../sim/homogeneous/) build
the [replay](../sim/homogeneous/local-order.cpp) with

~~~sh
g++ -O3 -std=c++17 local-order.cpp -o /tmp/local-order
/tmp/local-order --check
/tmp/local-order
~~~

The check compares the survival formula with direct numerical
integration of the killed kernel. It verifies both sides of the strictness
threshold on a convex example and tests the dynamic program and simultaneous
deductions on two overlapping blocks against exhaustive small-grid
calculations.

#### Reading one cell at a time

**Theorem (Paper).** There is a different finite calculation for
the [cell test](#a-one-sided-test-using-the-minimum-in-each-cell).
It reads independent cells one at a time. An open bin has a
small list of possible states. For each state retain the largest
score so far. These numbers suffice for path optimisation.
Averaging that vector over the past before maximising would
in general lose information. The [comparison below](#bounding-the-mean-with-a-finite-list-of-vectors)
specifies what is sufficient for an expectation bound.
An independent AI agent checked the proof. No human has read this.

Write $h=\Delta$. In the lower graph keep the minimum as the
only cut offered by each cell. At site $i$ write $p_i=\tau_i-ih$
and let $D_i,Y_i$ be the drop and rise in physical units. For a
step of $m$ sites require that $p_i$ be in a strictly earlier
interval than $p_{i+m}$ in a fixed partition of $[0,h]$ into
$r$ intervals. Use a finite menu $S$ of fitted heights relative
to the **start of the cell** where the bin opens. In $F$ charge
each permitted bin from $i$ to $j$ the extra loss
$$
 l\min_{v\in S}
 \left(ih+v-\frac{\tau_i+\tau_j}2-\frac{w_j-w_i}{l}\right)^2
 \qquad(l=\tau_j-\tau_i).
$$
Call this graph $F_S$. Leave $G$ unchanged.

**Update rule.** Work just before each cell. For $F_S$ retain
the number $a$ of cells since the opening cut, its choice
$v\in S$, and, until and including age $m$, its phase interval.
Here $1\le a\le 2m+1$. The current relative height is $s=v-ah$.
One may continue if $a<2m+1$ or cut if $a>m$ or if $a=m$
and the required phase order holds. For $G$ retain the chosen
duration $q\in\{m,\ldots,2m\}$ and age $1\le a\le q$.
Use $s=(q/2-a)h$ and cut exactly at $a=q$. Thus the numbers
of states are respectively
$$
 (rm+m+1)|S|,\qquad \sum_{q=m}^{2m}q=3m(m+1)/2.
$$

Put $C_z(s)=\int_0^z(s-t)^2\,dt$. Use $\alpha=1$ and the
observed $p=p_i$ for $F_S$, but $\alpha=2,p=0$ for $G$.
For the new cell with drop $D$ and rise $Y$ the two possible
updates are as follows.

* Continuing adds $-\alpha C_h(s)+2s(Y-D)$ and increments age.
* Cutting ends the old bin and starts one of relative height
  $s'$, chosen from $S$ or equal to $q'h/2$ for a new duration
  $q'$, respectively. Add
  $$
  -\alpha[C_p(s)+C_h(s')-C_p(s')]+2(s'Y-sD).
  $$
  The age before the next cell is one.

Take the maximum incoming total at each new state, using
$-\infty$ for an empty set. Each update uses the same random
input at every state. Start with all scores zero. Let $P_F^S$
and $P_G$ be the limits of the expected highest score divided
by elapsed physical time. Here the subscript $G$ refers to
the cell graph, distinct from the continuous pressure $P_1$.
Then
$$
 R(d,0)\ \ge\ P_F^S-P_G-h^2/6 . \tag{SC}
$$
The [order correction](#a-correction-for-minima-in-the-wrong-order)
can be added. One may also replace each allowed transition
of $F_S$ by its conditional mean given a finite cell letter
revealing the phase interval, and use the resulting lower
pressure. This needs only conditional means of $D,Y,p,p^2$,
since the cubic terms in $p$ cancel. In particular it needs
no moment of an unobserved path maximum.

**Why this works.** Give a complete bin $i\to j$ absolute
fitted height $c=ih+v$. In $G$ use $c=(i+j)h/2$ and take
$\tau_i=ih$ throughout the calculation for this graph.
The deterministic part of its updates is
$-\alpha\int_{\tau_i}^{\tau_j}(c-t)^2dt$.
Writing $B_t=W(th)$ for integer $t$, the noise part is
$$
 \begin{aligned}
 &2\sum_{t=i}^j(c-th)
       (\mathbf1_{t<j}Y_t-\mathbf1_{t>i}D_t)\\
 &\qquad=2c(w_j-w_i)-2jh\,w_j+2ih\,w_i
             +2h\sum_{t=i+1}^j B_t .
 \end{aligned}
$$
Indeed $B_{t+1}=w_t+Y_t$ and $B_t=w_t+D_t$.
Complete the square in $c$. The sum of the two parts is
exactly the required graph score at this choice plus
$$
 2p_j w_j-2p_i w_i+2h\sum_{t=i+1}^j B_t,
$$
with zero phases for $G$. This extra term telescopes and
has mean zero on every fixed interval of sites. The products
$p_i w_i$ have a common mean by independence of $B_i$ and
the current cell. The update on a cut allocates the incoming
drop to the bin ending there and the rise to the one starting
there. For fixed endpoints omit the first incoming and last
outgoing pieces. Conditional on a word of letters, every
permitted state path has known expected score. Maximising
these expectations gives the claimed lower comparison.

Compare $N+1$ free updates at sites $0,\ldots,N$ with fixed
cuts at $0,N$. Freeing the ends has no effect in the limit. Complete-bin maxima between fixed sites have
stationary superadditive expectations, finite and at most
linear in span. Each site contributes at most a constant
times $1+D_i+Y_i$ in absolute value, and all gaps at least
$m+1$ are feasible. Tiling as in (EX) gives a limit. A
free path can be joined to specified cuts at the two ends by
retaining the first and last cuts at distance at least $m+1$
from either end and replacing the two outer pieces. At most
$O(m)$ cells at each end are affected since the duration is
bounded. Conversely one can extend a fixed-site path to the
free convention by cutting at both end sites and supplying
the two missing pieces. The expected discrepancies are
bounded independently of span. These arguments also hold
for the conditional scores. Now apply the long-graph inequalities
in (MC) and use $F_S\le F$.

**Cost of the height menu (Paper).** Compare to the pressure
of the complete-bin graph at the same phase resolution with
unrestricted heights.
Let $S$ be an equally spaced grid on $[-B,B]$, spacing $e$,
including both ends and with $B>(2m+3)h/2$. The pressure
lost is at most
$$
 \frac{e^2}{4}+
 \sum_{q=m}^{2m+1}
 (q+1)\frac{4V_q^2}{b_q^2}\exp(-b_q^2/(2V_q)),
 \qquad
 V_q=(q+1)h/d^2,\quad b_q=B-(q+2)h/2 .
$$
An independent AI agent checked the proof. No human has read this.

Indeed inside the grid the squared error is at most $e^2/4$.
Outside, the error in height on an edge of $q$ steps is at
most $(|w_j-w_i|/d-b_q)_+$. At fixed indices the difference
is the sum of a rise, $q-1$ whole increments and the negative
of a drop, independent. Thus its moment generating function
at $t$ is
$$
 e^{(q+1)ht^2/2}\,4\Phi(t\sqrt h)\Phi(-t\sqrt h)
 \le e^{(q+1)ht^2/2}.
$$
Apply the two-tail exponential bound and integrate against
$2x\,dx$ at level $b_q+x$, dropping the $x^2$ in the exponent.
This gives the displayed factor before $q+1$. Count **all**
candidate edges, each of length at most $(q+1)h$, to cover
selection. In the interior rounding estimate the selected
lengths simply sum to the elapsed length up to one cell.
For $d=1.9,m=16,B=8,e=0.1$ the displayed bound is less
than $0.00251$. This last comparison also follows with
rational arithmetic by bounding $\exp(x)$ below by its
Taylor sum through order 60 at positive $x$. It excludes the loss from resolving the phases or from taking
conditional scores.

**Resolution check (Simulation).** At $d=1.9$ use the strip
test (MC) with $n=14m$, $k=6m$, replacing $F$ by $F_S$.
The strip argument still applies to this graph. The table
uses $B=8,e=0.1$ and splits the **uniform** variable for
the minimum time into $r$ equal intervals, using the actual
time in the scores. The last column uses the full original
$F$. At $r=1$ no step of exactly $m$ sites is allowed.

| $m$ | $r=1$ | $2$ | $4$ | $8$ | $16$ | Original |
|--:|--:|--:|--:|--:|--:|--:|
| 8 | 0.75756 | 0.76877 | 0.77416 | 0.77797 | 0.78052 | 0.78366 |
| 12 | 0.81448 | 0.82180 | 0.82480 | 0.82693 | 0.82877 | 0.83109 |
| 16 | 0.83973 | 0.84604 | 0.84860 | 0.85053 | 0.85174 | 0.85375 |
| 24 | 0.86052 | 0.86432 | 0.86614 | 0.86772 | 0.86824 | 0.86995 |

At $m=16,r=8$ using $e=0.4,0.2$ gives $0.83827,0.84807$.
There are 4,096 independent draws per row and the estimated
standard errors are below $0.0051$. The columns within a row
use the same draws. The settings followed exploratory runs.
These are floating point diagnostics without error guarantees.
In particular the differences between strip tests do not
bound the pressure differences. No human has read this.

In the [simulation directory](../sim/homogeneous/), build
the [replay](../sim/homogeneous/local-states.cpp) with

~~~sh
g++ -O3 -std=c++17 local-states.cpp -o /tmp/local-states
/tmp/local-states --check
/tmp/local-states
~~~

The check compares the individual cell updates to direct
optimisation with the original fitted heights on small graphs,
including phase ties and large displacements. The table uses
the equivalent faster cut graph with nearest heights.

#### Integrating out the time of the minimum

**Proposition (Paper).** At $r=1$ in (SC) one can integrate
the phase out of the lower score exactly before optimisation,
using just the two heights observed by $G$. Even retaining
only a **single standard normal** per cell for $F_S$ gives
a valid lower test with explicit coefficients. Each conditioning
step may lose pressure. There is no change in the correction
$h^2/6$. An independent AI agent checked this proof.
No human has read this.

In one cell write
$$
 x=D/\sqrt h,\quad y=Y/\sqrt h,\quad L=x+y,\quad
 z=y-x,\quad T=p/h,\quad R=\sqrt{L^2-z^2}.
$$
Here $R$ denotes a cell variable only. Then $z$ and $R$
are independent standard normal and standard Rayleigh,
respectively. Indeed the density in $(z,L)$ is
$L\varphi(L)$ for $L>|z|$ by reflection. Write
$M(t)=\overline\Phi(t)/\varphi(t)$.
Conditional on $z,L$ the moments needed are
$$
 E T=x/L,\qquad E[T(1-T)]=(xy/L)M(L).
$$
To see this, in units $h=1$ write $f_x(t)=x\varphi_t(x)/t$,
the first hitting time density of $x$. The conditional density
of $T$ is $f_x(t)f_y(1-t)/f_L(1)$ by the arcsine and Rayleigh
formula. Multiplying a hitting time density by time gives
$x\varphi_t(x)$. Taking Laplace transforms in the total time
gives $e^{-x\sqrt{2s}}$ for $f_x$ and
$xe^{-x\sqrt{2s}}/\sqrt{2s}$ for $tf_x$. Multiply the
transforms and invert at unit total time. For the second
moment shown, use that $e^{-L\sqrt{2s}}/s$ inverts to the
hitting probability $2\overline\Phi(L)$ there.

For normal data alone, put $t=|z|$. Then
$$
 E[L\mid z]=t+M(t),\quad E[T\mid z]=(1-zM(t))/2,\quad
 E[T(1-T)\mid z]=(1-t^2+t^3M(t))/6 .
$$
More generally, for $R\in[a,b)$ define $l=\sqrt{z^2+a^2}$ and
$$
 J(a)=e^{-a^2/2}
 \left(1,\ l+M(l),\ M(l),\
 \frac{l^2+2-3z^2+(3z^2l-l^3)M(l)}{12}\right).
$$
Divide $J(a)-J(b)$ by its first coordinate, taking
$J(\infty)=0$. The last three coordinates give the respective
conditional means of $L,1/L,T(1-T)$. Indeed integrate the
density $l\varphi(l)/\varphi(t)$ on the corresponding range.
In the last coordinate integrate
$(l^2-z^2)\overline\Phi(l)/(4\varphi(t))$ by parts.
These formulas give all four conditional moments used by
the update rule with no phase labels.

**Upper graph with finitely many choices at each $z$.**
For fixed $z$, clip $R$ at $K$ and round $L$ to adjacent
values $\sqrt{z^2+a^2}$ with $a$ on a fixed grid from zero
to $K$, preserving the clipped mean given **both** $z$
and the original $R$. The rounding
is independent from cell to cell. The maximum is convex in
the heights and the boundary increments do not change.
Clip only in $G$ and subtract
$$
 2m\sqrt h\,\sqrt{2\pi}\,\overline\Phi(K)
$$
from (SC). Indeed each minimum rises by at most
$\sqrt h(R-K)_+/2$. On any one list the change costs
at most $4d$ times the sum of these errors over all sites,
and $E(R-K)_+=\sqrt{2\pi}\,\overline\Phi(K)$.
The rounding probabilities given $z$ follow by integrating
the two affine weights in $L$ using the band means above.

**Strip calculation.** To apply (MC) to the conditional
scores write $f_i$ for the conditional mean height of the
minimum and $P_i,Q_i$ for the means of $p_i,p_i^2$.
For $m+1\le j-i\le2m+1$ set $l=(j-i)h$ and
$$
 X=f_j-f_i+(l^2+Q_j-Q_i)/2+lP_j .
$$
Use the lower edge
$$
 \max_{v\in S}\{2v X-(l+P_j-P_i)v^2\}
       -l(l^2/3+lP_j+Q_j+2f_j).
$$
Indeed expand the complete-bin identity in (SC) before
maximising, with $c=ih+v$. Drop the additive
$2h\sum_{t=i+1}^j B_t$ and the telescoping difference of
conditional third phase moments divided by three. Both
have mean zero between fixed sites. Changing the starting
level shifts all sums between these sites equally, with
mean zero for the Brownian starting level. This proves
the translation property for the strip proof. A nearest
menu point to $X/(l+P_j-P_i)$ attains the maximum.

**How much conditioning costs (Simulation).** Use $d=1.9$,
$B=8$, $e=0.1$, $n=14m$, $k=6m$, and 4,096 independent draws
per row. The first two means use $G$ unchanged with both $z,R$. For the lower
score condition on both drop and rise or only the normal $z$.
The remaining columns use $c$ equal intervals from zero to
six in the Rayleigh coordinate, extending the final interval
to infinity for $F_S$. Use the displayed rounding for $G$
with $K=6$ and include the clipping charge. Each comparison
uses the same raw inputs within its row. All means include
the time rounding charge.

| $m$ | Drop and rise | Normal alone | $c=3$ | $4$ | $6$ | $12$ |
|--:|--:|--:|--:|--:|--:|--:|
| 12 | 0.80464 | 0.69702 | 0.68158 | 0.72764 | 0.76787 | 0.79522 |
| 16 | 0.83705 | 0.73738 | 0.72276 | 0.76614 | 0.80165 | 0.82718 |
| 24 | 0.86594 | 0.78260 | 0.76680 | 0.80854 | 0.83540 | 0.85785 |
| 32 | 0.87115 | 0.80088 | 0.78779 | 0.82242 | 0.84623 | 0.86472 |
| 48 | 0.88840 | 0.82913 | | | | |
| 64 | 0.89540 | 0.84317 | | | | |
| 80 | 0.90773 | 0.85943 | | | | |

All estimated standard errors are below $0.0051$. The larger
grids were chosen after seeing the first four rows. These
are floating point estimates without confidence or rounding
guarantees. No human has read this.

Run the [same executable](../sim/homogeneous/local-states.cpp)
with `--marks`. Its checks include numerical integration of
the hitting time densities and of the band moments, plus a
comparison of the conditional edge formula to the individual
cell contributions.

#### Bounding the mean with a finite list of vectors

**Theorem (Paper).** Fix either of the two finite state lists
in [(SC)](#reading-one-cell-at-a-time), including the version
with finite letters. There are upper and lower certificates for
its pressure to any accuracy. They require inequalities
integrated over **one independent cell**, however long the
original word. There is no claim that a sufficiently accurate
list is small. An independent AI agent checked the proof.
No human has read this.

Denote the update by $A_x$ for a cell input $x$. Thus
$(A_x v)_j=\max_i(v_i+f_x(i,j))$ with $-\infty$ for
forbidden transitions. Write $P$ for this graph's pressure.
Take any finite nonempty collection of vectors $v^p$.
They may have $-\infty$ coordinates, but each must have
at least one finite entry. Given $p,x$, compare $A_xv^p$
only to vectors $v^q$ with the same finite support as
that output. Require at least one match almost surely.
In the expressions below the index $i$ ranges over that
support. Then
$$
 \min_p E_x\max_q\min_i
       [(A_xv^p)_i-v^q_i]
 \ \le\ hP\ \le\
 \max_p E_x\min_q\max_i
       [(A_xv^p)_i-v^q_i]. \tag{PV}
$$
One may use different collections for the two sides.
For a certificate with prescribed routing, just use any
measurable choice $q=q(p,x)$ in place of the optimisation
over $q$.

**Verification.** On each step the output dominates the
chosen next vector shifted by the least difference, and
is dominated by that vector shifted by the largest difference.
The updates are monotone and commute with constant shifts.
Iterate these inequalities, then take expectations using
independence of the next letter. The terminal vectors contribute
bounded maxima.

The limit is unchanged when starting from any one of the
listed vectors. To check this, every starting state allows
some next cut after at most $2m$ continuations. At any
time $N\ge 6m+4$ the reachable states from it are precisely
those whose last opening at $N-a$ carries a compatible
phase label if such a label is retained. Indeed one may
start with the first available cut, then reach $N-a$
by a sum of unrestricted gaps. The remaining distance
before that opening is at least $m+1$. In $G$ fix the
first cut by the remaining duration and choose the
subsequent durations. In $F_S$ one may always wait until
a step longer than $m$ is permitted. With the same future
inputs, any two initial vectors thus give equal supports
after $6m+4$ updates. Their difference in maximum norm
on this support has finite expectation by the one-cell
bound. It cannot increase thereafter, proving the claim.

**Sufficiency of a finite list.** Round the finite transition
scores to a bounded grid of equally spaced values, keeping
the masks exactly. Clipping and rounding can make the
expected maximum absolute change in the one-cell scores
less than any $\epsilon>0$. The input now gives finitely
many matrices. The pressure per cell changes by at most
$\epsilon$ by pathwise summation. A certificate evaluated
on the original scores also changes by at most $\epsilon$
on each side, with the same vectors, by the maximum norm
bound for the minima and maxima.

In the rounded system start with all scores zero and
subtract the largest entry after every update. Only
finitely many normalised vectors are reachable. Indeed
write $J=6m+4$ and bound the rounded scores by $M$ in
absolute value. Over the last $J$ steps the state with
highest score at their start can reach any currently
possible state. Therefore every finite coordinate lies
in $[-2JM,0]$ on a common grid. The same bound holds
before $J$ steps. Keep each normalised vector $u^p$,
and write
$$
 A_xu^p=u^{q(p,x)}+a(p,x)\mathbf 1
$$
for the rounded updates. The indices form a finite Markov
chain with average reward $hP_{\rm round}$ from every
starting index by the support argument. Hence there are
real numbers $b_p$ with
$$
 E_x[a(p,x)+b_{q(p,x)}-b_p]=hP_{\rm round}
 \quad\text{for every }p .
$$
Indeed the right hand side minus the expected rewards is
orthogonal to every invariant row vector, since these are
spanned by the stationary laws of the closed classes.
Take $v^p=u^p-b_p\mathbf 1$. Using the indicated routing
in (PV) gives equality on both sides for the rounded
system and an error at most $2\epsilon$ per cell in the
original. This is an existence argument. Verification
of a proposed list needs no computation of stationary
probabilities and one may round its finite entries to
rationals with at most twice the maximum rounding error
per cell.

#### A bound on the number of vectors

**Proposition (Paper).** The exponent in a sufficient list
size for [(PV)](#bounding-the-mean-with-a-finite-list-of-vectors)
can be linear in $m$ independently of the size of the height
menu. Put $J=6m+4$. Suppose the transition scores of (SC)
are bounded by $M$ in absolute value after clipping as below,
with expected maximum change at most $\epsilon$. For any
$\rho>0$ one list with a single routing gives an interval
for $hP$ of width at most $\rho+2\epsilon$ using at most
$$
 L(1+4JM/\rho)^b
$$
vectors, where
$$
 \begin{array}{c|cc}
 &L&b\\ \hline
 F_S&r^m&(2m+1)\min(3,|S|)-1\\
 G&1&4m-2
 \end{array}
$$
The constants in $M$ can depend on the height range.
If all $r$ phase intervals have positive probability,
any list for $F_S$ under the same-support rule already needs
at least $r^m$ vectors, since every word of the last $m$
phases produces a distinct support after $J$ inputs.
An independent AI agent checked the proof. No human
has read this.

For the Brownian inputs let $H$ bound the absolute values
of all relative heights $s,s'$ in (SC). Clip both drop and
rise at $K\sqrt h$, leaving phases and all masks unchanged.
Then one can take
$$
 M=\alpha h(H+h)^2+4HK\sqrt h,\qquad
 \epsilon=8H\sqrt h[\varphi(K)-K\overline\Phi(K)].
$$
Indeed the expected excess of each variable over the
threshold is $2\sqrt h[\varphi(K)-K\overline\Phi(K)]$
by the half-normal law. These estimates still hold for
conditional scores by clipping before conditioning.
For bounded finite letters one can use their actual bound
and $\epsilon=0$.

**Counting.** Consider all clipped score vectors reachable
after at least $J$ inputs from the zero vector, normalised
by subtracting the largest entry. This set is closed under
further clipped updates and renormalisation. There are at
most $L$ supports. On a fixed support, identify vectors
differing by a constant and use the norm
$\|v\|_{\rm osc}=\max v-\min v$ on the quotient, ignoring
forbidden coordinates. Reachable vectors have norm at most
$2JM$ by the last-$J$ argument above.

They lie in an affine space of dimension at most $b$.
Indeed all states of age $a$ come from the same opening
cell. The maximum past score there, including the piece
ending at the cut, is independent of the choice for the
new bin. For the subsequent continuations write $v$ for
the height relative to the opening cell, equal to $qh/2$
in $G$. The score added since the cut is quadratic in $v$.
The allowed choices have all had to continue to this age,
so the quadratic is common to them. In $F_S$ this uses at
most three coefficients per age. In $G$ the quadratic
coefficient is fixed at $-2ah$, so two coefficients suffice,
and at age $2m$ only one value is needed. Conditioning on
cell letters preserves these properties. Subtract one
dimension for the overall additive shift.

For each support take a maximal set of reachable vectors
at pairwise distance greater than $\rho$. There are at most
$(1+4JM/\rho)^b$ points. Indeed in the affine space the
disjoint open balls of radius $\rho/2$ around the chosen
points have union $E$ of diameter at most $4JM+\rho$.
In dimension $b'$ the Brunn–Minkowski inequality gives
$\operatorname{vol}(E-E)\ge2^{b'}\operatorname{vol}(E)$.
The difference set lies in the ball of radius $4JM+\rho$
in the associated linear space. Comparing volumes proves
the bound. Using instead a ball about any one chosen point
gives the elementary variant $(1+8JM/\rho)^b$.

**Routing.** At a chosen vector $u^p$, route the clipped
output to a nearest representative $u^q$ with the same
support, breaking ties by index. The differences between
output and representative have range at most $\rho$.
Write $a(p,x)$ for their minimum. Select one closed
irreducible class of this finite chain and keep its vectors.
Except on a null set the routing stays in the class.
As in (PV) solve for $b_p$ such that
$E[a(p,x)+b_q-b_p]$ is constant throughout the class,
equal to its stationary mean reward $\mu$. With vectors
$u^p-b_p\mathbf 1$ this gives lower and upper bounds $\mu$
and $\mu+\rho$ for the clipped system. On the original
scores the same list and routing give a bracket inside
$[\mu-\epsilon,\mu+\rho+\epsilon]$. This construction
does not round the transition scores separately, which
could destroy the quadratic structure.

**Separate lists (Paper).** An independent AI agent checked
this proof. No human has read this.
If the two sides may use different
lists, one can obtain width $\delta$ with
$O_{d,m,S,r}(\delta^{-b})$ vectors on each side, at fixed
data of the state graph. In particular no logarithm from
clipping is needed in this estimate.

To see this use a small $u>0$ and clip at $K=u^{-1/2}$,
so $M=O(u^{-1/2})$ and $\epsilon=O(u)$ for the Brownian
inputs. For bounded letters just keep their fixed bound.
In each support split the reachable vectors after $J$ steps
into shells
$$
 2^j\le1+\|v\|_{\rm osc}<2^{j+1},\qquad j\ge0.
$$
Take the representatives separately in each nonempty shell,
with radius $u4^j$ there. The preceding volume estimate
uses $O((1+1/(u2^j))^b)$ vectors per shell. Since
$2^j\le1+2JM=O(u^{-1/2})$, the sum is $O(u^{-b})$.
Route each clipped output to a representative in its own
shell. At output norm $s$ the oscillation error is at most
$u(1+s)^2$, hence is bounded by a fixed constant uniformly
in $u$.

Use a stationary law on a closed class of this routing.
The output norm $s$ has second moment bounded independently
of $u$. Indeed over the last $J$ steps the exact clipped
updates from the same starting vector would give norm at
most twice the sum of their maximum absolute edge scores
by the support argument. These maxima have uniformly
bounded second moments by the original cell bound.
The routed updates introduce only bounded error on each of
the $J$ steps, since the exact updates do not expand the
oscillation of a difference on equal supports. Thus in
stationarity the mean oscillation error is $O(u)$.

Now apply the Poisson shift on that class twice, once for
the minimum difference on each routed transition and once
for the maximum. This gives two lists whose respective
bounds on the clipped system are the stationary means of
those two rewards. Their difference is exactly the stationary
mean oscillation error. Each bound changes by at most
$\epsilon$ on the original scores. Choosing $u$ a sufficiently
small constant times $\delta$ proves the claim.

#### A numerical obstruction for a common routing

**Proposition (Paper).** In $G$ with Brownian inputs, use
the same representatives and the same routing for the two
bounds (PV), allowing different additive shifts of those
representatives on each side. If the interval for the
pressure $P$ has width $w$, the number $K$ of representatives
satisfies for every $1\le n<2m$
$$
 K\ge\left(\frac{\sqrt{\pi h/2}}{2(n+1)w}\right)^n
 \prod_{a=1}^n L_a,\qquad L_a=2m-\max(a,m).
$$
At $d=1.9,m=16$, width $0.02$ therefore needs more than
$9\cdot10^{18}$ vectors with $n=25$ in the bound.
Width $0.01$ needs more than $10^{27}$ by taking $n=28$.
These comparisons follow by squaring with $\pi>3.14$.
For fixed $d,w$ and large $m$ this estimate gives a lower bound of
the form $\exp(c_{d,w}\sqrt m)$. Indeed for $n\le m$ the right side is
$(\sqrt{\pi d m/8}/((n+1)w))^n$, so one can take
$n=\lfloor\sqrt{\pi d m/8}/(3w)\rfloor-1$.
The estimate need not apply when the routings differ, or
when reusing a list with independent choices of optimiser
for the two sides of (PV). An independent AI agent checked the proof. No human has read this.

Start the indices in a stationary law of a closed class,
with full supports by (PV). The stationary mean of
$\|A_xu^p-u^q\|_{\rm osc}$ is at most $hw$. Indeed subtract
the routed lower reward from the upper one and average.
The additive shifts cancel by stationarity. After $n$
inputs let $V$ be the exact output from the starting vector.
The expected distance in oscillation from $V$ to the final
routed representative is at most $nhw$ by nonexpansion.

At age $1\le a\le n$ compare durations $2m$ and $\max(a,m)$.
Their scores in $V$ differ by a deterministic constant plus
$$
 h L_a\left[Y_{n-a}+\sum_{i=n-a+1}^{n-1}(Y_i-D_i)\right].
$$
Indeed the incoming maximum at the opening is shared, and
the subsequent noise terms in (SC) differ by the stated amount.
For a fixed representative $v$, the event
$\|V-v\|_{\rm osc}\le e$ requires each such difference to
lie in a prescribed interval of length $2e$. Exposing the
cells in reverse order, the conditional probability at age
$a$ is at most $2e\sqrt{2/(\pi h)}/(hL_a)$ by the half-normal
density. Thus this ball has probability at most $Ce^n$ with
$$
 C=\frac{(2\sqrt{2/\pi}/h^{3/2})^n}{\prod_{a=1}^n L_a}.
$$
The expected distance to the nearest representative is at
least
$\int_0^\infty(1-KCe^n)_+\,de=\frac n{n+1}(KC)^{-1/n}$.
Comparison with $nhw$ proves the bound.

#### How many vectors each side requires

**Theorem (Paper).** Fix $d>0$, $m\ge2$ and $G$ with the
original Brownian inputs. Let $K_-(\delta)$ and $K_+(\delta)$
be the minimum list sizes to certify $hP$ within $\delta$
from below and above respectively in (PV), allowing its full
choice of routings. For either sign, as $\delta\downarrow0$,
$$
 K_\pm(\delta)=\Theta_{d,m}(\delta^{-(4m-2)})
$$
for these vector comparisons. This does not bound the
complexity of other integration algorithms. The upper estimate
is the separate-list bound above. An independent AI agent checked the proof. No human has read this.

We prove the lower estimate. Divide times by $h$, noise
heights by $h^2$ and scores by $h^3$, so the update formulas
use unit cell length. This only changes fixed constants,
and we write $\lambda,\delta$ for the pressure per cell and
tolerance in these units. Put $M=2m$ and $N=5M$.
The coordinates we shall need are
$$
 I=\{(a,q):q=M-1,M,\quad 1\le a\le q\}.
$$
There are $2M-1$ such coordinates. We show that on some
input box their values have $2M-2$ degrees of freedom up to
a common shift, and that each coordinate can decide the
optimal score on a continuation of arbitrary length.

**Accumulated loss of a certificate.** Use the routing of
the asserted bound, choosing a measurable optimiser in
(PV) if needed. Start its indices in a stationary law $\pi$
on a closed class. These vectors have full support by the
support argument above. Apply $N$ exact updates to the initial
vector and call the output $V$. With $c$ the sum of the
$N$ shifts used by the bound and $p_N$ its ending index, put
$U=v^{p_N}+c\mathbf1$. We have $U\le V$ in the lower proof
and $U\ge V$ in the upper proof.

Write $H_j(v)$ for the expected maximum after $j$ more
independent inputs and $\bar H_j=\sum_p\pi_p H_j(v^p)$.
By stationarity and commutation with shifts,
$$
 E[H_j(V)-H_j(U)]=\bar H_{N+j}-\bar H_j-Ec .
$$
The left side has a fixed sign. Its Cesàro mean in $j$
tends to $N\lambda-Ec$ by telescoping and
$\bar H_j/j\to\lambda$. The limit has absolute value at
most $N\delta$, since the bound on every row gives
$Ec\ge N(\lambda-\delta)$ on the lower side or
$Ec\le N(\lambda+\delta)$ on the upper side. Thus any
loss of score still present after all sufficiently long
continuations, in expectation, is charged to the tolerance.

**Coordinates of the input.** In scaled units use boundary
heights $B_i$, $B_0=0$, and write
$$
 z_i=-w_i=i^2/2+\xi_i,\qquad
 D_i=B_i+z_i,\qquad Y_i=B_{i+1}+z_i.
$$
Changing from drops and rises to $B_1,\ldots,B_N$ and
$\xi_0,\ldots,\xi_{N-1}$ is invertible affine. Near any
choice with all drops and rises positive the density is
continuous and strictly positive.

Let $T_t$ be the best score at a cut at $t$, through the
incoming piece only, minus $2\sum_{i=1}^tB_i+t^3/3$.
The complete-bin formula in (SC) gives, for $t\ge M$,
$$
 T_t=\max_{m\le q\le M}
      \{T_{t-q}+q(\xi_{t-q}+\xi_t)\}. \tag{PV1}
$$
Indeed $q((t-q)^2+t^2)/2-q^3/6=(t^3-(t-q)^3)/3$.
At time $N$, with $t=N-a$, the vector has coordinates
$$
 V(a,q)=T_t+q\xi_t+c_{a,q}(B). \tag{PV2}
$$
The added terms here depend only on the boundary heights
and fixed parameters. The outgoing piece contributes
$qY_t$ to the noise and later continuation increments use
only boundary heights.

**Making long predecessors strict.** We construct a box
of positive probability on which the maximum in (PV1) is
strictly at $M$ throughout $4M\le t<5M$. The construction
is uniform over initial vectors, after subtracting their
largest entry. Set $B_i=0$ for $i<N$, $\xi_0=1$ and
$\xi_i=0$ for $1\le i<3M$. All $T_i$ on $[2M,3M)$
are uniformly bounded. For the lower bound there, the
initial state of highest score makes its first cut before
$M$ and can reach any such $i$ by unrestricted durations.

First solve an auxiliary recurrence (PV1) with $T_i=0$ on
$[2M,3M)$. On $3M\le i<4M$ prescribe
$T_i+M\xi_i=b_i$, initially $b_i=1$, in increasing order
of $i$. This uniquely specifies $\xi_i>0$. Indeed
$$
 T_i+M\xi_i=\max_{m\le q\le M}
       [T_{i-q}+q\xi_{i-q}+(M+q)\xi_i]
$$
is strictly increasing from $-\infty$ to $+\infty$.
At $\xi_i=0$ every term is less than one, since a predecessor
in the same block has $q<M$ and
$T_{i-q}+q\xi_{i-q}=1-(M-q)\xi_{i-q}$. The solutions vary
continuously in the targets.

Set $\xi_t=0$ for $4M\le t<5M$. Perturb the $b_i$ slightly
into a strictly increasing strictly concave sequence.
Then $T_t=b_{t-M}$ in this last block, uniquely attained
at $q=M$. Indeed shorter edges from the preceding block
are strictly worse by continuity from the constant targets.
Those from within the last block are worse by strict
increase and induction.

Now multiply the inputs $\xi_i$ on $[3M,4M)$ by a large
fixed factor $L$. The auxiliary $T$ values scale by $L$.
Restoring the actual initial scores on $[2M,3M)$ changes
the subsequent maxima by at most their uniform bound
by (PV1). Thus taking $L$ large keeps all the required
inequalities strict, and makes
$T_t=L b_{t-M}+O(1)$ throughout the last block.

**Forcing each coordinate.** Given $(a,q)\in I$ put
$t=N-a$, $R=t+q$. The next cut of a path in this state is
forced to be $R\in[N,N+M)$. For a continuation with first
cut $R$ the incoming choice from $u\in[N-M,N)$ is compared
by
$$
 T_u+(R-u)\xi_R
$$
among feasible $u$. Choose $\xi_R$ equal to $L$ times
a strict supporting slope of the sequence $b$ at $t-M$,
using an exterior slope at an end. By strict concavity,
with $L$ large enough the specified $t$ wins by more than
two, uniformly over the starting vector.

Put $\xi_i=-A$ at all other sites of $[N,N+M)$ and
$\xi_i=0$ on $[N+M,N+4M)$. For sufficiently large $A$
a path whose first future cut differs from $R$ loses by
more than two as well. Indeed that cut is in $[N,N+M)$,
hence incurs a negative term of magnitude at least $mA$.
Retain its first cut $j\ge N+3M$, which occurs before
$N+4M$ on sufficiently long paths. Instead arrive there
via the specified opening $t$, then $R$, $R+M$ and a
feasible continuation to $j$. This avoids all negative
sites. All other terms in the comparison through $j$
are bounded above on the old path and bounded on the
replacement, independently of $A$, by (PV1). The suffix
is unchanged. Thus for every horizon of at least $4M$
further cells, the specified coordinate beats every
different starting coordinate.

Choose $B_N$ and all further boundary heights through
$N+4M$ equal to a fixed constant larger than $A+1$.
This permits every indicated choice with positive drops and
rises. By shrinking neighbourhoods we obtain one bounded
box $\mathcal B$ of past inputs of probability $p_0>0$,
and a separate open box of future drops and rises for
each coordinate, each of probability at least $p_1>0$.
The inequalities persist with winning margin at least one.
Indeed the comparisons involve only finitely many scores,
all continuous in the inputs with a uniform modulus over
initial vectors by the maximum rule. The future boxes are
chosen about the indicated drops and rises at the nominal
$B_N$, so work for all nearby starting heights. The value
of $B_N$ did not enter (PV1) for $t<N$.

**Small balls.** For any fixed vector $v$, uniformly in
the starting vector,
$$
 \Pr(\mathcal B,\ \|V-v\|_{{\rm osc},I}\le e)
 \le C_{d,m}\,e^{2M-2},
$$
where oscillation is restricted to $I$. Fix all inputs
except $\xi_t,\xi_{t-M}$ for $4M<t<5M$. The reference
coordinate $V(M,M)$ is already determined by (PV1) at $4M$
and (PV2). Comparing durations $M-1,M$ at age $N-t$
restricts each $\xi_t$ to an interval of length at most
$2e$ by (PV2). Now fix those $\xi_t$ as well. In increasing
order of $i=t-M$, compare $V(N-t,M)$ with the reference
coordinate. By (PV1) the former equals
$T_i+M\xi_i+2M\xi_t+c_{N-t,M}(B)$.
It is increasing in $\xi_i$ with slope at least $M+m$,
independently of the later remaining variables. This
restricts each $\xi_i$ to an interval of length at most
$2e/(M+m)$ given its predecessors. Integration over the
box with its bounded density proves the claim.

On $\mathcal B$ if $|V_i-U_i|>e$ at any $i\in I$, with
$0<e<1$, then
$|H_j(V)-H_j(U)|\ge p_1 e$ for every $j\ge4M$. Indeed on
the corresponding future box the winning coordinate has
margin at least one for $V$. On the lower side all competing
coordinates can only decrease, and the winning one loses
at least $e$. On the upper side that coordinate alone
gains at least $e$. Off this future box monotonicity still
fixes the sign.

The Cesàro estimate therefore bounds the probability of
such bad pasts by $N\delta/(p_1 e)$. Take
$e=2N\delta/(p_0p_1)$ for small $\delta$. On a set of
probability at least $p_0/2$ in $\mathcal B$, the vector
$V$ is within oscillation $2e$ on $I$ of the final listed
vector, since the accumulated shift cancels. Summing the
small-ball bound over the list proves the lower estimate.

#### Averaging several next vectors

**Theorem (Paper).** Let $G$ have the original Brownian
inputs at fixed $m\ge2,d>0$. Allow averaging in the upper
bound of (PV). For each finite real vector $v^p$ and input
$x$ choose measurable probabilities $\omega_q(p,x)$ on the
list and put $\bar v=\sum_q\omega_q v^q$. Then
$$
 hP_G\le\max_p E_x a(p,x),\qquad
 a(p,x)=\max_i[(A_xv^p)_i-\bar v_i]. \tag{AV}
$$
The minimum size of a list giving error at most $\delta$
per cell in (AV) is
$$
 \Theta_{d,m}(\delta^{-(2m-1)})\qquad(\delta\downarrow0).
$$
In particular averaging halves the exponent in
[the single-choice rule](#how-many-vectors-each-side-requires).
An independent AI agent checked the proof. No human has read this.

Use $H_j$ from that proof, the expected maximum after $j$
fresh cells. It is increasing, convex, and commutes with
constant shifts. Hence
$$
 H_{j+1}(v^p)\le E_x\left[a(p,x)+\sum_q\omega_q H_j(v^q)\right].
$$
Iterate from $H_0(v)=\max_i v_i$ and divide by the number
of steps. This proves (AV).

**Cost of averaging.** For $j\ge2m$ write
$H_j(v)=E\max_i(v_i+C_i)$, with $C_i$ the best continuation
from state $i$. For any two distinct states the difference
of the two continuation values lies in an interval of length
$l$ with probability at most $C l$, uniformly in $j$ and
interval location, with constants depending on $d,m$.

Indeed each state has a forced first cut at offset $q-a$.
In the earlier of the two cut cells vary the drop $D$,
holding $Y-D$ fixed. If only one state cuts there, the
other continues and sees no change. The cutting state gains
at rate at least $2mh$ from its incoming and outgoing pieces
together, even after maximising the outgoing choice. If both
cut there the best outgoing terms are identical and the
incoming rates differ by at least $h$. Thus the allowed set
of drops has length at most $l/h$. Integrate the joint density
of $D,Y$ along these lines. The integral over $z=Y-D$ of
its supremum on the line is $8\varphi_h(\sqrt h)$, by
maximising $2u\varphi_h(u)/h$ over $u\ge |z|$. All other
cells are independent.

Consequently for any random perturbation $Z$ of mean zero
independent of the future cells,
$$
 0\le E H_j(v+Z)-H_j(v)
       \le C' E\|Z\|_{\rm osc}^2 . \tag{AV1}
$$
Indeed the entry winning at $v$ contributes a linear term
of mean zero. For fixed $Z$ the remaining gain is at most
$\|Z\|_{\rm osc}$, and requires two entries within this
distance. Sum the interval estimate over pairs.

**Upper estimate on size.** Use the affine space of dimension
$b=4m-2$ from [the vector count](#a-bound-on-the-number-of-vectors),
taking one coordinate zero to represent the quotient by
constant vectors. This space is invariant under updates
followed by subtracting that coordinate. Indeed at age one
the best incoming piece is common to all the new durations.
A continuation increases age by one and adds the required
quadratic, preserving the forms at every age.

Use $u>0$ small and clip the cell inputs as there at
$K=u^{-1/2}$. The expected maximum error in a step is now
$O(u^2)$ by the normal tails. For each clipped output $y$
in the quotient with
$2^l\le1+\|y\|_{\rm osc}<2^{l+1}$ use the vertices of the
surrounding cube of mesh $u4^l$ in fixed affine coordinates.
Choose probabilities giving mean exactly $y$, for example
by rounding coordinates to their neighbours with a common
uniform draw, rounding up when that draw is below the
fractional part. This uses at most $b+1$ vertices. In the original coordinates the
corresponding vector mean is the clipped output minus a
constant shift $a_0$. The oscillation errors of the choices
are at most $C u(1+\|y\|_{\rm osc})^2$.

Start at one fixed point of the affine space and keep all
vertices reachable with these choices. All outputs have
norm at most $C_0 u^{-1/2}$ for small enough $u$. Indeed
on any stretch of $J=6m+4$ steps the exact clipped updates
from an arbitrary initial point have final norm at most
$2JM$ with the score bound $M=O(u^{-1/2})$. On an initial
shorter stretch add the fixed starting norm. Take $C_0$
large enough that both estimates are at most half the
proposed bound. Up to the first putative violation all
rounding errors are bounded by a constant depending on
$C_0$, so nonexpansion over the last $J$ steps proves
the assertion. There are $O((1+1/(u2^l))^b)$ vertices
per shell. Summing gives $O(u^{-b})$.

Take a stationary law on one closed class of the resulting
finite chain. The output norms have uniformly bounded fourth
moments by the same last-$J$ argument, using the sum of
the actual maximum absolute scores instead of $JM$.
Write $\bar H_j$ for the stationary mean of $H_j$ at the
representatives. By (AV1) applied conditionally at each
clipped output and by the clipping bound,
$$
 |\bar H_{j+1}-\bar H_j-E a_0|=O(u^2),\qquad j\ge2m.
$$
Here $H_j$ always uses the original future inputs. Dividing
the telescoping sum by the number of steps gives
$|hP_G-E a_0|=O(u^2)$. Apply the Poisson shift of (PV)
to the mean rewards $a_0$ on this class. Subtracting $b_p$
from each representative changes its clipped shift by
$-b_p+\sum_q\omega_q b_q$, so every row has expected
shift $E a_0$. On the original inputs (AV) costs at most
the clipping error extra. Taking $u$ a sufficiently small
constant times $\sqrt\delta$ proves the upper estimate.

**Lower estimate on size.** Use the scaled coordinates,
past box $\mathcal B$, set $I$, future boxes and $N=5M$,
$M=2m$, of [the lower estimate for (PV)](#how-many-vectors-each-side-requires).
All constants may change with $d,m$. Given the exact past
output $V$ on this box and any perturbation $z$, put
$e=\min(1,\|z\|_{{\rm osc},I})$.
For $j\ge4M$ let $g$ be the probability vector of the
winning initial state for $V$ on the next $j$ inputs,
breaking ties by index. We claim, uniformly on the box,
$$
 H_j(V+z)-H_j(V)-g\cdot z\ \ge\ c e^2 . \tag{AV2}
$$

To see this suppose $e>0$ and let $D_0$ be the total
number of states. Between the least and greatest $z_i$
on $I$, the ordered values over **all** states leave a
gap of length at least $s=e/D_0$. Split the states there
into lower and higher groups. Each group contains a
coordinate of $I$. There are therefore two fixed future
boxes in the first $4M$ cells where respectively the lower
and higher group wins at $V$ by at least one, independently
of all later inputs.

Fix those later inputs and interpolate along a straight line
between interior points of the two boxes in the drop and rise
coordinates. The difference between the two best group scores
is Lipschitz along this line with a uniform constant. Each
path uses bounded coefficients on just the first $4M$ inputs
that vary. On a portion of length at least $c_1s$ the
lower group wins by between $s/4$ and $s/2$, by continuity
and the Lipschitz bound. This holds also on parallel segments
obtained by a sufficiently small common transverse translation
of the endpoints. They sweep a tube in the positive orthant
where the density has a positive lower bound. There are
only finitely many pairs of boxes. Consequently this event
has probability at least $c_2s$. On it, changing to the
best member of the higher group at $V$ gives gain at least
$s/2$ over keeping the old winner after the perturbation.
The gain elsewhere is nonnegative. This proves (AV2).

Now run the certificate from a stationary law of its indices,
sampling the next index with the specified probabilities.
Use $U$ for the final listed vector plus the sum of the
shifts $a$ in the first $N$ steps. Given the initial index
and the past inputs, $E[U]\ge V$ coordinatewise. This
follows inductively from (AV) by monotonicity, convexity
of each update and commutation with shifts. Apply (AV2)
to $z=U-V$ and take conditional expectations. The linear
term has nonnegative expectation. Outside the box use
convexity and monotonicity alone. Thus the same Cesàro
estimate as in (PV) gives
$$
 c E\left[\mathbf1_{\mathcal B}
       \min(1,\|U-V\|_{{\rm osc},I})^2\right]\le N\delta .
$$
For a sufficiently large fixed $C$, the balls of oscillation
radius $C\sqrt\delta$ about the listed vectors therefore
cover at least half the probability of the box for small
$\delta$. The common shift in $U$ cancels. The earlier
small-ball estimate gives at most $O(\delta^{2m-1})$
probability in each ball on this box, proving necessity.

#### A lower bound with averaging

**Proposition (Paper).** Use $F_S$ at $r=1$ in (SC) with
the actual times, drops and rises. Suppose the current
relative heights $s=v-ah$ are distinct over the open states.
For fixed $m,d,S$ and $\delta\downarrow0$ the following
lower test can get within $\delta$ of $hP_F^S$ with
$$
 O(\delta^{-b/2})\quad\text{vectors},\qquad
 b=(2m+1)\min(3,|S|)-1 .
$$
One can arrange distinctness by perturbing the finite menu.
For example at $d=1.9,m=16$ use the equally spaced grid on
$[-8,8]$ with spacing $8/81$. Its ratio to $h$ in lowest
terms has numerator $1280>2m$. An independent AI agent
checked the proof. No human has read this.

Let $n$ be the number of states, $g$ the minimum separation
of their current heights and $H$ a bound on $|s|,|s'|$ in
the updates. Define
$$
 C=\frac ng\left[
 \sqrt{\frac2{\pi h}}+
 \frac{(H+h)^2+2H\sqrt{\pi/(2h)}}{g}\right],
 \qquad B(t)=t\min(1,Ct).
$$
Use the weights and average $\bar v$ of (AV) with finite
real vectors and write $t_q=\|v^q-\bar v\|_{\rm osc}$. Then
$$
 hP_F^S\ge\min_p E_x
 \left\{\min_i[(A_xv^p)_i-\bar v_i]-\sum_q\omega_q B(t_q)\right\}.
 \tag{AL}
$$

**Why the subtraction suffices.** For $j\ge1$, fix any
initial scores. Condition on the last $j-1$ of the $j$
future cells, and on the standardised rise $Z=Y/\sqrt{h-P}$
of the first cell with phase $P$ in physical units.
The best total from each initial state is affine in the
first drop $D$, of the form $b_i(P)-2s_iD$, since cutting
and continuing have the same coefficient on that drop.
The allowed transitions do not depend on $P$. By the
deterministic cut integral and the change in the rise,
$$
 |b_i(P)-b_i(0)|\le P L_Z,\qquad
 L_Z=(H+h)^2+2HZ/\sqrt h.
$$
Indeed $\sqrt h-\sqrt{h-P}\le P/\sqrt h$, and the bound
holds before maximising over every allowed next choice.

Each line wins on an interval on the real axis. Within
that interval it can be within $t$ of a rival only within
$t/(2g)$ of an end, by the slope separation. Each finite
endpoint $r(P)$ moves by at most $P L_Z/g$ from $r(0)$,
as it is an extremum of crossings obeying that bound.
Use the lower and upper constraints defining the interval
separately, even when it is empty at zero.

The conditional drop density
$f_P(x)=x_+\exp(-x^2/(2P))/P$ is $1/P$-Lipschitz.
For any fixed displacement $y$ from such an endpoint,
$$
 E_P f_P(r(P)+y)\le E_P f_P(r(0)+y)+L_Z/g
 \le \sqrt{2/(\pi h)}+L_Z/g .
$$
Here $Z$ is independent of $P$ and the marginal drop is
half-normal. Integrate over the inward strips of length
$t/(2g)$ at both ends, sum over lines and use
$E Z=\sqrt{\pi/2}$. The probability that the two highest
totals are within $t$ is at most $\min(1,Ct)$, uniformly
over initial scores.

The argument of (AV1) therefore bounds the expected gain
of the mixture over its mean by $\sum_q\omega_q B(t_q)$.
Use $H_{j+1}(v^p)=E H_j(A_xv^p)$ and monotonicity to
get the reverse of the iteration in (AV) with this charge,
starting at $j=1$. This proves (AL).

**Number of vectors.** Use the shell construction of (AV)
with a small mesh parameter $\eta$. The quadratic space
for $F_S$ in the [vector count](#a-bound-on-the-number-of-vectors)
is invariant for the same reason as for $G$. At age one
the best incoming score is independent of the new height,
and continuing adds a quadratic in the opening height.
The same argument gives $O(\eta^{-b})$ representatives,
clipping cost $O(\eta^2)$ and stationary
$E\sum_q\omega_q t_q^2=O(\eta^2)$. The mean charge is
therefore $O(\eta^2)$. Consequently the mean shift
$E a_0$ from the clipped barycentric update differs from
$hP_F^S$ by at most this order, by the same telescoping
argument as in (AV). Apply the Poisson shift to the clipped
rewards less the charges, which are unchanged by the
shifts because they use oscillation. The bound in (AL)
then has the same error order. Taking $\eta$ a small
constant times $\sqrt\delta$ proves the result.

#### Integrating a certificate row

**Proposition (Paper).** For $G$, at rational $h$ and with
a given list of rational vectors, each row in the optimised
[averaged upper test](#averaging-several-next-vectors) reduces
to finitely many standard normal densities and distribution
functions. In the lower test (PV) for $F_S$ conditioned only
on the normal increment at $r=1$, one can use one-dimensional
piecewise affine interpolation with an error bound independent
of the list. These statements concern verification, leaving
the choice of a good list open. An independent AI agent checked the proof. No human has read this.

**Upper row.** Write $y=A_xv^p$ and $u_i$ for weights on
coordinates. At each input, linear programming duality gives
$$
 \min_{\omega\ge0,\ \sum\omega_q=1}
 \max_i\left[y_i-\sum_q\omega_q v_i^q\right]
 =
 \max_{\substack{u\ge0\\\sum u_i=1}}
       \left[u\cdot y-\max_q u\cdot v^q\right].
$$
For instance apply the finite minimax theorem with column
payoffs $y_i-v^q_i$. Split the simplex on the right according
to which $q$ attains the maximum. Its finitely many pieces
are fixed rational polytopes independent of the cell input.
On each, it suffices to test vertices. Since $u\ge0$ and
$y_i$ is a maximum of affine functions of the physical
drop and rise, the optimised charge is a maximum of finitely
many rational affine functions of $D,Y$. Measurable optimal
routing follows by choosing a basic optimum of the primal,
breaking ties by index.

Substitute $D=t,Y=z-t$ for $0\le t\le z$. Integrate first
over $t$ using the density $2z\varphi_h(z)/h$. The breakpoints
are affine in $z$ until lines exchange order or hit either
end, with finitely many rational division points. Parallel
lines can be compared at the left endpoint, splitting also
where their intercepts agree. The remaining integral is a
piecewise polynomial of degree at most three against the
normal density on $[0,\infty)$. This proves the assertion,
including the last unbounded interval. Normal values at
the scaled arguments can be enclosed with arbitrary precision.

**Lower row.** Take the [normal-only version](#integrating-out-the-time-of-the-minimum)
of $F_S$. Let $H$ bound $|s|,|s'|$ in the state update and set
$$
 C_1=hH^2+4Hh^2+4H\sqrt h,\qquad
 C_2=hH^2+\tfrac{20}3 Hh^2+3H\sqrt h .
$$
Replace each finite transition score as a function of the
standard normal input by its secants on $[-K,K]$ of width
at most $b$, freezing the end values on the tails. The
resulting error on either optimised row in (PV), **per unit
time**, is at most
$$
 \frac{b^2 C_2}{8h}
 +\frac{2C_1}{h}[\varphi(K)-K\overline\Phi(K)] .
$$
For example at $d=1.9,m=64,B=8$ one can take $H=12$.
Using $K=8,b=1/512$ costs less than $0.0002$, since
$0.029<h<0.03$, $\sqrt h<0.174$ and
$\varphi(8)<6\cdot10^{-15}$.

To verify the constants, for $t=|z|$ put
$I_j(t)=\int_0^\infty u^j\exp(-tu-u^2/2)\,du$.
Then $M(t)=I_0(t)$ and $I_j'=-I_{j+1}$.
The functions $E[x\mid z],E[y\mid z]$ have absolute first
and second derivatives bounded by $1$ and $0.63$ respectively.
Indeed the common sum is $t+M(t)$ with derivative in $t$
equal to $1-I_1(t)$, vanishing at zero. The mean of $T$ has
derivative $-I_2(t)/2$ in $z$, by integration by parts.
For $E[T(1-T)\mid z]$ use $(3I_1(t)-I_3(t))/6$ by the
same recurrence. Its derivative vanishes at zero.
Thus the first derivatives of the means of $T,T^2$ are
bounded by $1,2$, and their second derivatives on each
open half-line by $1,10/3$. These follow by replacing
the integrals in absolute bounds by their values at zero,
using $I_0(0)=\sqrt{\pi/2}, I_1(0)=1$ and
$I_{j+2}(0)=(j+1)I_j(0)$. All first derivatives match
at zero.

In a cut update the time-dependent terms have coefficients
$h((s')^2-s^2)$ and $h^2(s-s')$ on those two moments.
The claimed derivative bounds $C_1,C_2$ follow, including
the affine continuation updates. Secant error is at most
$b^2 C_2/8$, and the tail error follows by integrating
$C_1(|z|-K)_+$. The row optimisations are nonexpanding
in maximum absolute score error. For rational list entries and knot locations,
with rational approximations to all the knot values the operations reduce to comparisons
of affine functions on intervals and truncated normal
moments. Add the maximum knot error divided by $h$ to
cover that approximation.

#### Why one upper vector fails

**Proposition (Paper).** Take $d=1.9$, $m=16$, $h=d/m$.
Even using the full cell-minimum pressure for $F$ and adding
any [order correction](#a-correction-for-minima-in-the-wrong-order)
(MO), the test (SC) with just one upper vector in (PV) for $G$
gives less than $0.501<r_*$. This holds also with the finite
upper alphabet and its clipping charge. An independent AI agent checked the proof. No human has read this.

Write $P_F$ for the pressure with the original $F$ edges,
$B$ for (MO) and
$$
 U(v)=h^{-1}E\max_{i\to j}\{v_i+f_x(i,j)-v_j\}
$$
for the upper certificate. Support matching forces all entries
of $v$ finite, since a nonempty support invariant under one
step of $G$ contains every state. We show
$$
 U(v)>4.20,\qquad P_F\le3.95,\qquad B<0.751 .
$$

**Balancing a single cycle.** Use only duration $q=32$. Set
$Z=(Y-D)/\sqrt h$, $L=2\min(D,Y)/\sqrt h$ for one cell.
Then $Z$ is standard normal and $L$ is half-normal. Indeed
their joint density at $z,l$, $l>0$, is
$(|z|+l)\varphi(|z|+l)$ by reflection. On the event $A$
where $L$ is in its upper $1/q$ tail, take the cut back
into the same duration. Otherwise, writing $F_0,F_1$ for
the distribution functions of $Z$ conditional on $A^c,A$,
take the continuation of age $q-k$ with
$$
 k=1+\lfloor (q-1)F_0(Z)\rfloor .
$$
Every cycle edge thus has probability $1/q$, so the potential
terms cancel. The deterministic terms sum over the cycle to
$-2\int_0^{qh}(t-qh/2)^2\,dt$, giving $-(qh)^2/6$ per unit time.

In units of $\sqrt h$ per unit time the noise reward is
$q(|Z|+L)$ on $A$ and $2(k-q/2)Z$ otherwise. Compare with
$2q(\Phi(Z)-1/2)Z$, of mean $q/\sqrt\pi$ by integration
by parts. On $A$ the gain is at least $qL$. On $A^c$ use
$$
 k-q\Phi(Z)=\left(\tfrac12-\{(q-1)F_0(Z)\}\right)
             +\left(\tfrac12-F_1(Z)\right),
$$
where braces denote fractional part. The first term has
conditional second moment $1/12$ and the second is bounded
by $1/2$ in absolute value. Thus Cauchy-Schwarz gives
$$
 U(v)\ge -(qh)^2/6+
 \sqrt h\left(q/\sqrt\pi+2.5-1/\sqrt3-\sqrt{2/\pi}\right)
 >4.20 .
$$
Indeed the upper threshold $z_*$ satisfies
$\overline\Phi(z_*)=1/64$ and $z_*<2.155$, hence
$E[L\mid A]=64\varphi(z_*)>64\varphi(2.155)>2.5$. The maximum
defining $U$ is convex in $D,Y$, so unbiased rounding after clipping cannot
lower the clipped mean. The clipping loss is covered by the
[usual charge](#finite-alphabets-for-both-scores), since each
coordinate slope before dividing by $h$ has magnitude at
most $2mh$.

**A pressure bound for the lower graph.** For a fixed path
of indices condition only on the phases at its cuts. To
each $F$ edge $i\to j=i+q$ add the terms from
[(SC)](#reading-one-cell-at-a-time) with one extra difference,
$$
 2p_jw_j-2p_iw_i+2h\sum_{k=i+1}^j B_k-h(w_j-w_i).
$$
Here $B_k=W(kh)$. This changes the total by a path-independent
variable of mean zero at fixed end sites. The adjusted score is
$$
 H=N^2/l-l^3/12+J,
 \quad
 N=Y_i+\sum_{k=1}^{q-1}Z_k-D_j,
 \quad
 J=aY_i+\sum_{k=1}^{q-1}(a-2kh)Z_k+bD_j ,
$$
where $Z_k$ are the whole-cell increments from cell $i+k$,
$r=h-p_i$, $s=p_j$, $l=(q-1)h+r+s$,
$a=qh-r+s$, $b=qh+r-s$. Conditionally the increments here
are independent normals of variance $h$ and the endpoint
variables are independent Rayleighs scaled by $\sqrt r,\sqrt s$.
The adjusted scores are conditionally independent along the
path since neighbouring edges use opposite sides of a minimum.

A standard Rayleigh $R$ has
$\log E\exp(tR)\le t\sqrt{\pi/2}+t^2/2$ for all real $t$.
Indeed under the exponential tilt integration by parts gives
$E_t R=t+E_t(1/R)$. The derivative is
$1+\operatorname{Cov}_t(R,1/R)\le1$. Thus for exponential
moments of linear combinations we may replace the endpoint
variables by independent normals, keeping the means and
increasing the variances to $r,s$ respectively. The same
upper bound works for $E\exp(\lambda H)$ with $\lambda=2/5$, by writing
$\exp(\lambda N^2/l)$ as the expectation of
$\exp(\sqrt{2\lambda/l}\,gN)$ over a fresh standard normal $g$.

For the normal comparison put $u=\sqrt{\pi h/2}$,
$x=\sqrt{r/h}$, $y=\sqrt{s/h}$. We have
$$
 \begin{aligned}
 EN&=u(x-y),& EJ&=u[ qh(x+y)-h(x-y)^2(x+y)],\\
 \operatorname{Var} N&=l,&
 K=\operatorname{Cov}(N,J)&=(r-s)(h-r-s),\\
 V_J=\operatorname{Var} J&\le l^3/3+lh^2+h^3/2 .
 \end{aligned}
$$
For the last line, the midpoint sum for $(l-2t)^2$ on
$[0,l]$ with pieces $r,h,\ldots,h,s$ is at most its integral.
The endpoint coefficients increase the sum by at most
$(2l+h)[r(h-r)+s(h-s)]$.

Completing the square gives
$$
 \log E e^{\lambda H}
 \le -\tfrac12\log(1-2\lambda)-\lambda l^3/12
 +\lambda EJ+\lambda^2 V_J/2+
 \frac{\lambda(EN+\lambda K)^2}{l(1-2\lambda)} .
$$
Here $|K|\le2h^2|x-y|$, and for feasible edges
$$
 \frac{(u+2\lambda h^2)^2}{l(1-2\lambda)}
 \le\frac{(u+2\lambda h^2)^2}{d(1-2\lambda)}
 <0.52.
$$
Put $z=x+y$. To bound the terms involving the means, use
$$
 uqh z+0.52(x-y)^2
 =uqh z-0.52z^2+1.04(x^2+y^2)
 \le \frac{(0.432qh)^2}{2.08}
       +1.04\left(1+\frac{p_j-p_i}{h}\right).
$$
The phase differences telescope. Since $l\le34h$, we have
$\lambda^2(lh^2+h^3/2)/2<0.005$. Define
$$
 W_q=\sqrt5\exp\left(0.005
 +0.4\left[1.04+\frac{(0.432qh)^2}{2.08}\right]
 -\max(d,(q-1)h)^3/150\right).
$$
Thus the conditional exponential moment of a feasible path sum
is at most $e^{0.416}$ times the product of these weights.
This estimate conditions only on phases at the specified
cuts. Give infeasible paths zero in the exponential sum.
Their exclusion lets us halve $W_{16}$ after averaging the
phases, since each run of $j$ such steps requires $j+1$
independent continuous phases in order, with probability
$1/(j+1)!\le2^{-j}$. Distinct runs use disjoint phase sets.

With this halving, $\sum_{q=16}^{33} W_q\exp(-3.95\lambda qh)<0.991$.
To check it, replace $\sqrt5$ by $2.237$ and each negative
exponential by the reciprocal of the Taylor sum through
degree 12 at the corresponding positive argument. Consequently
the products of the weights $W_q\exp(-3.95\lambda qh)$ over
paths of any fixed span sum to at most one, by induction on
the span starting with the empty path. Thus the expected
exponential at $\lambda$ of the maximum adjusted score on $n$
steps is at most $e^{0.416+3.95\lambda nh}$. Jensen and passage
to the limit give $P_F\le3.95$.

**Bounding the correction.** In (MO) fix endpoints $0,n$
and one unpriced optimal path chosen from the cell triples.
The minimum there is at most $G(0,n)-G_p(0,n)$, itself at
most the sum of the prices on this path. After subtracting
the charges, each selected term is at most the conditional mean of its
$D_i$ in (MO), now denoting the wrong-order cost. Taking
expectations bounds the numerator by the expected sum of
these costs on the selected edges.

Put $X_i=D_i/(2d\sqrt h)$ for the charged edges and zero
elsewhere. Then $\Pr(X_i>z)\le8\overline\Phi(z)^3$ for
$z\ge0$. Indeed, if $t_i\ge1/2$, this event requires an excess
above $z\sqrt h$ both for the minimum on the first half of
the left cell and for the endpoint of the right cell.
If $t_i<1/2$ use the reflected tests. The two cells are
independent and the scaled endpoint excess is half-normal.
The scaled first-half excess has law
$(|g|-|g'|)_+/\sqrt2$ for independent standard normals,
by looking both ways from the midpoint. Its tail is
$2\overline\Phi(z)^2$ by rotation.

With $\rho=n-2m+1$ there are at most $\rho/m$ selected
charged edges by spacing, and at most $\rho$ candidates.
Clip at $0.9$ and pay the excess on all candidates, obtaining
$$
 B\le2\sqrt h\left(0.9+
  8m\int_{0.9}^\infty\overline\Phi(z)^3\,dz\right)
 \le2\sqrt h\left(0.9+\frac{8m(0.185)^3}{3(1.43)}\right)
 <0.751 .
$$
The hazard $\varphi/\overline\Phi$ is increasing by the
normal tail bound and exceeds $1.43$ at $0.9$, since
$\varphi(0.9)>0.265$ and $\overline\Phi(0.9)<0.185$.
All decimal normal estimates above follow by integrating
the Taylor bounds of degrees 19 and 20 for $e^{-x}$ at
$x=t^2/2$, with $3.14159<\pi<3.14160$.

The [rational checks](../sim/homogeneous/check-local-vectors.py)
reproduce these decimal inequalities and the height menu bound.

#### A matrix using only the previous duration

**Result (Computer-assisted).** For the upper graph of (SC)
at $d=1.9,m=16$, a $17$ by $17$ matrix gives $P_G<1.469$.
The best upper value obtainable with this particular exponential
test is **above** $1.468$ even after varying both parameters.
Thus with $F$ unchanged and no order correction, this route
would need a lower pressure exceeding $2.295$ to pass $r_*$.
This is a limitation of the test, not a lower bound on $P_G$.
The [rational checker](../sim/homogeneous/check-local-pressure.py)
verifies both numerical assertions. An independent AI agent
checked the proof and the code. No human has read this.

Let $\beta,v>0$ and $h=d/m$. Use the following notation for
durations $p,q\in\{m,\ldots,2m\}$,
$$
 A_q=(qh)^3/6,\quad C_q=h^3q(q-1)(q-2)/6,\quad
 \theta=\beta/\sqrt v,
 \qquad M_{pq}(\theta)=E\exp[\theta h(pD+qY)] ,
$$
where $D,Y$ are the physical drop and rise on one cell.
For a proposed pressure $z$ form the positive matrix
$$
 T_{pq}=M_{pq}(\theta)
 \exp\left(\tfrac32 q(v-1-\log v)
            -\beta(zqh+A_q)+\theta^2 C_q\right).
$$
If its spectral radius is at most one then $P_G\le z$.

**Derivation.** In the exponential of $\beta$ times the
centred score less $\beta z$ times elapsed length, add at
each cell the common term
$$
 \tfrac12(v-1)(3-(D+Y)^2/h).
$$
It has mean zero by the joint density. In the exponential
integral this multiplies the mass by
$\exp(\tfrac32(v-1-\log v))$ and scales both $D,Y$ by
$1/\sqrt v$. On a fixed list, each interior site of a
bin of length $qh$ contributes noise $(q-2a)h(Y-D)$ at
age $a$. The sum of their variances before scaling is
$2C_q$. The shared cut of durations $p,q$ contributes
$h(pD+qY)$, accounting for the joint factor $M_{pq}$.
The deterministic score of a whole bin is $-A_q$.

Consequently the exponential moment for a specified sequence
of durations is the product of the entries of $T$ up to
bounded endpoint factors. Indeed count the first cell of each
bin with it and take any fixed preceding duration at the first
cell, correcting for its absent incoming piece. At the
terminal cell only the incoming piece and common term remain.
For a positive right vector $u$ with $Tu\le u$, replacing
each entry by $T_{pq}u_q/u_p$ gives substochastic transitions,
with bounded total change of factor. For a fixed span the
sum of their path products is at most one, since partial
sums of positive durations can hit that span at most once.
Bound the exponential of the maximum by the sum over lists.
Jensen and division by the span prove the criterion.

**Upper verification.** Use $\beta=1.07,v=1.11,z=1.469$.
The checker verifies $(Tu)_p/u_p\le0.999300$ in every
row with the integer vector in the code.
Continuity gives the strict bound. For independent
$L=(D+Y)/\sqrt h$ and $D/(D+Y)$, the first has the Maxwell
density $2l^2\varphi(l)$ on $l>0$ and the second is uniform.
Consequently
$$
 M_{pq}(\theta)
 =\sum_{k\ge0}\frac{E|Z|^k}{k!}(\theta h^{3/2})^k
              \sum_{i=0}^k p^i q^{k-i},\qquad Z\sim N(0,1).
$$
The coefficient ratio two orders apart is
$\theta^2 h^3/(k+2)$. The homogeneous sum grows by a factor
at most $32^2(k+3)/(k+1)$ over those two orders, by comparing
the integrals of the powers of a uniform convex combination
of $p,q$. Thus the checker can sum through order 37 and
bound the remaining terms geometrically.

**Lower verification over all parameters.** Take the fixed
probability law on durations in the checker. Write $p,q$
for independent draws from it, and
$$
 D_0=E q,\quad A=E A_q,\quad C=E C_q,\quad
 H=\text{entropy of the law in nats},\quad
 g(t)=E\log M_{pq}(t).
$$
Whenever $Tu\le u$ for a positive vector, Jensen applied
to each row divided by $u_p$ gives
$0\ge E\log T_{pq}+H$, since the log vector terms cancel.
The checker bounds $g(t)$ below by $a t+b$ for all $t>0$.
Indeed $g$ is convex. At $1.015$ bound the derivative
from both sides by secants of step $10^{-5}$. Use the lower
slope estimate for the linear coefficient and the upper
one when subtracting to obtain the intercept.

Put $w=\sqrt v$. Rearranging the row inequality and minimising
over $\theta>0$ yields
$$
 z h D_0 + A \ge
 \frac{a+2\sqrt{C[H+b+\tfrac32D_0(w^2-1-2\log w)]}}{w}.
$$
Here $H+b>0$. For $B=1.468hD_0+A$ the checker proves
$$
 4C[H+b+\tfrac32D_0(w^2-1-2\log w)]-(Bw-a)^2>0
$$
by replacing $\log w$ by its tangent at $1.054$ and
minimising the resulting quadratic. This rules out
$z\le1.468$ for any choice of the parameters. In fact
the same strict quadratic test persists for slightly
larger $B$, so the infimum is strictly above $1.468$.
The argument covers spectral radius at most one by the
positive eigenvector theorem. The checker uses rational
Taylor and geometric bounds, with logarithms reduced to
$[1,2]$ and enclosed by the series for twice the inverse
hyperbolic tangent.

**How far the two pressures are apart (Simulation).** Use
the original two graphs of (MC) without rounding their inputs.
For each graph the minimum and maximum of its differences over
its own strip bracket its pressure in expectation after
division by $kh$. This follows from the two prefix
replacements in (EX), using the strip appropriate to the
largest step in each graph. The following are sample means of
the four tests, without the $h^2/6$ charge, at $d=1.9$,
$n=14m$, $k=6m$, on 16,384 draws per row.

| $m$ | Lower for $F$ | Upper for $F$ | Lower for $G$ | Upper for $G$ |
|--:|--:|--:|--:|--:|
| 8 | 1.68620 | 1.68939 | 0.87843 | 0.89258 |
| 16 | 1.71085 | 1.71398 | 0.83859 | 0.85443 |
| 32 | 1.70556 | 1.70915 | 0.80656 | 0.82524 |

Run [the cell replay](../sim/homogeneous/local-states.cpp)
with `--pressures`. It adds the same centred quantity
$2\sum_{i=1}^k W(ih)/k$ to all four estimates to control
variance. These draws include the corresponding paths of
the height menu comparison. The estimated standard errors are
below $0.0034$. The means do not give guaranteed intervals.
In particular the apparent shortfall for the exponential
test is a diagnostic only. No human has read this.

#### Keeping the best split inside each group

**Proposition (Paper).** The [duration matrix](#a-matrix-using-only-the-previous-duration)
has a convergent version at every fixed $m,d$. Group $k$
successive bins. For fixed preceding duration $p$, final
duration $q$ and total span $s$ in sites, let $J_{pqs}$
be the maximum score over the group, using (SC) on cells
$0,\ldots,s-1$. Cut in the first cell, adding the incoming
term $phD_0$ from the preceding bin. Omit the incoming
term at site $s$, since that cell belongs to the next
group. Here $D_i$ denotes the drop. Put
$$
 T^{[k]}_{pq}=\sum_s E\exp\left[
 \beta(J_{pqs}-zsh)+\frac{v-1}{2}
 \sum_{i=0}^{s-1}\left(3-\frac{(D_i+Y_i)^2}h\right)\right]
$$
over feasible spans. The same spectral radius condition
gives $P_G\le z$. For fixed parameters the matrices satisfy
$$
 T^{[1]}=T,\qquad T^{[2]}=T^2,\qquad
 T^{[a+b]}\le T^{[a]}T^{[b]}
$$
entrywise, and $T^{[3]}<T^3$ entrywise.
Writing $z_k$ for the best upper value, as an infimum over
the test parameters,
$$
 0\le z_k-P_G\le
 2\sqrt{\frac{2d}{k}\log[(m+1)((k-1)m+1)]}.
$$
An independent AI agent checked the proof. No human has read this.

At fixed group labels the groups use disjoint cells.
For lists with a final incomplete group, split off those
fewer than $k$ bins. They have finitely many possible
durations and uniformly bounded exponential moments for
fixed parameters by the same change of measure. For each
such remainder the substochastic argument applies to the
preceding groups with span labels, since their positive
spans still have a unique hit. This proves the test.
Summing exponentials instead of maximising at one group
boundary proves the product inequality. Two durations are
known given their sum and the last one. For three durations
one can exchange $m,m+1$ in the first two positions, giving
two positive terms for a common span and every $p,q$.
This proves strictness. In particular bounds improve weakly
along multiples of any group size.

For the error bound take $v=1$. The complete-bin optimum
over a fixed span $sh$ has mean at most $shP_G$ by
superadditivity. Thus
$$
 E J_{pqs}\le sh P_G+(p-q)h E D_0
$$
by restoring the last incoming term. The group maximum
is $2d\sqrt{sh}$-Lipschitz in the Cameron–Martin norm.
Indeed on each cell the noise term of a fixed list is a
multiple of the whole increment on a continuation, and
at a cut is $ahD_i+bhY_i$ for neighbouring durations
$a,b$. The latter is the maximum over split times of
linear functionals with coefficients $-ah$ to the left
and $bh$ to the right. All coefficients have magnitude
at most $2d$. By the Gaussian concentration inequality
in exponential moment form,
$$
 E e^{\beta(J_{pqs}-E J_{pqs})}
 \le \exp(2\beta^2 d^2 sh).
$$
One may apply the finite-dimensional inequality first
on a nested time grid and pass to the continuous minimum
by uniform convergence and integrability of the Brownian
supremum. Use right vector $u_q=\exp(\beta qh E D_0)$.
The endpoint terms cancel. There are at most
$(m+1)((k-1)m+1)$ choices of $q,s$ and $sh\ge kd$.
Consequently it suffices that
$$
 z-P_G\ge 2\beta d^2+
 \frac{\log[(m+1)((k-1)m+1)]}{\beta k d}.
$$
Minimise over $\beta$ to obtain the bound.

**Small groups (Computer-assisted).** For $m=16,d=1.9$,
$$
 z_3>1.179,\qquad z_4>0.971 .
$$
The [same checker](../sim/homogeneous/check-local-pressure.py)
verifies these estimates. An independent AI agent
checked the proof and the numerical bounds. No human has read this.

Use the law of independent durations $q_1,\ldots,q_k$ from
the lower verification for $T$, with independent preceding
duration $p$ of the same law. For each fixed tuple, the
summand of $T^{[k]}_{p,q_k}$ corresponding to its span
dominates the product of its $k$ single-bin entries, by
taking just that tuple. Apply Jensen to the row as before,
but use the probabilities of the observed pair of labels
$(q_1+\cdots+q_{k-1},q_k)$. Conditional on those labels,
the log of the summand dominates the conditional mean of
the log product. After taking expectations, the vector
terms cancel and the log product contributes $k$ times
the old single transition average. Divide by $k$.
The sole change in the previous quadratic test is to
replace the entropy $H$ by
$$
 \frac{H+\operatorname{entropy}(q_1+\cdots+q_{k-1})}{k}.
$$
The sum law is obtained by rational convolution. Tangency
points $1.04$ and $1.032$ give the stated strict bounds
for $k=3,4$ respectively.

**Balancing durations (Computer-assisted).** At the same
$m=16,d=1.9$ the checker also gives
$$
 z_5>0.949,\qquad z_6>0.869 .
$$
An independent AI agent checked the proof and code. No human has read this.

Use $k=5,6$ and put $n=k-1$. Choose the sum $S$ of the
first $n$ durations on $16n,\ldots,32n$ with probabilities
proportional to $0.90^{S-16n}$. For $S=an+b$ with
$0\le b<n$, use $n-b$ copies of $a$ followed by $b$ copies
of $a+1$. Independently choose the final duration $q$ and
the duration $p$ preceding the group, each with probabilities
proportional to $0.88^{q-16}$ on $16,\ldots,32$.

The label entropy per bin is now
$[\operatorname{entropy}(S)+\operatorname{entropy}(q)]/k$.
For the expectations defining $g,A,C,D_0$ use the joint
law of two consecutive durations at a uniformly chosen
transition among the $k$ transitions, counting the first
from $p$. Indeed for each $p$ the tuple attached to a
label is feasible, so its log product is again a lower
bound on the log of the summand. Its expectation divided
by $k$ is exactly the expectation of the log entry under
this pair law. The log vector terms still cancel since
$p$ and $q$ have the same marginal. Thus the identical
quadratic test works. For $k=5,6$ respectively, take
secants at $0.81,0.77$ with the same step as before, and
log tangents at $1.030,1.027$.

**A second split at six bins (Computer-assisted).** In fact
$z_6>0.872$ for the same test. An independent AI agent
checked the proof and code. No human has read this.

In the six-bin trial, consider $S=5a+b$ with $b=2,3$.
Where the first five durations change from $a$ to $a+1$,
the list contains four consecutive durations
$$
 a,\ a,\ a+1,\ a+1 .
$$
Swap the middle two. This gives another tuple for the same
label, including the same last duration. Its product of
matrix entries divided by the original one is
$$
 \frac{M_{a,a+1}(\theta)^2}
      {M_{a,a}(\theta) M_{a+1,a+1}(\theta)}\ge1 .
$$
Indeed under the cell law tilted by
$\exp[\theta ha(D+Y)]$, the increasing functions
$e^{\theta hD},e^{\theta hY}$ have nonpositive covariance.
To see this, the log joint density is a concave function
of $D+Y$, up to an additive constant. Thus as $D$ increases
the conditional density of $Y$ has decreasing likelihood
ratio with respect to the previous one. Its conditional
exponential moment decreases. Taking covariance with the
increasing function of $D$ proves the inequality using
symmetry.

Look at the cell of the original middle junction. Use the
original tuple if $Y-D>0$ there and the swapped tuple
otherwise. For each tuple the exponential integral on its
event equals its product of entries times the probability
of that event under its own normalised exponential weight.
This follows from the same independent-cell factorisation
as in the single-duration test. Under the original weight
the probability is at least $1/2$ by symmetry before
tilting and the larger coefficient on the rise. Under the
swapped weight this site is a continuation at age $a$
in a bin of duration $a+1$. Its coefficient on $Y-D$ is
$(1-a)h$. After the common rescaling this gives probability
$\Phi(\theta(a-1)h^{3/2})$ for the nonpositive sign.

Consequently the log summand gains at least
$$
 \log(1/2+\Phi(0.61\theta))
 \ \ge\ 0.20\min(\theta,1),
$$
since $15h^{3/2}>0.61$. Use monotonicity and concavity on
the positive axis. At one, bound the excess of $\Phi(0.61)$
over $1/2$ below by $x=0.398(0.61-0.61^3/6)$ and use
$\log(1+x)\ge x-x^2/2$.

Thus in the quadratic check one can add
$\Pr(b\in\{2,3\})/30$ to the slope for $\theta\le1$
and to the intercept for $\theta\ge1$. The checker tests
the two resulting quadratics separately at the claimed
threshold. This rules out six bins for that upper-score
budget, without deciding the value of $P_G$.

#### Choosing five cuts together

**Two positions per cut (Computer-assisted).** At $m=16,d=1.9$,
the sign of a single increment between each pair of candidate
positions suffices to prove $z_7>0.880$. Thus seven bins cannot
meet the proposed $0.872$ budget for the upper pressure, either.
The [rational checker](../sim/homogeneous/check-local-pressure.py)
verifies this and the limitation on fixed lists below. An
independent AI agent checked the argument and code. No human
has read this.

Keep the preceding and last durations independent with the
same law as in the six-bin calculation. Choose the total of
the first six durations as $96+a$, independently, with mass
proportional to $0.92^a$ on $0\le a\le60$. Put
$r=\min(5,\lfloor a/2\rfloor)$. Start the six durations
at 16. Distribute $a-2r$ extra sites evenly, giving the
remainder to the last bins. Add two sites to each of the
last $r$ bins. Call the resulting durations $b_1,\ldots,b_6$.

At each of the last $r$ internal cuts among these six bins,
either keep the cut or move it two sites to the right.
Write $e_i$ for the shift after bin $i$, zero at all other
positions including both ends. The durations become
$b_i+e_i-e_{i-1}$. The checker verifies feasibility for every
choice and every $a$. In particular the site **between**
the two possible cut positions is always a continuation.
If the earlier cut is used, this site has age one in a
bin of length at least 18. If the later cut is used it
is one site before the end of a bin of length at least 18.

Use the earlier cut for a positive increment at that
intervening site, the later cut otherwise. Under the
normalised exponential law of any specified list the
$r$ tested sites are independent, each with probability
at least $\Phi(16h^{3/2}\theta)$ of selecting that list's
choice. This uses the coefficient $(q-2a')h$ at age $a'$
of a duration $q$, including its sign. The events selecting
the $2^r$ lists partition the paths. Sum their integrals
and bound the arithmetic mean of their matrix products
by the geometric mean from below. The resulting log
lower bound is the **uniform** mean of the log products
plus at least
$$
 r\log(2\Phi(0.65\theta))\ \ge\ 0.39r\min(\theta,1).
$$
Use concavity up to one and monotonicity thereafter.
At one use the same Gaussian density bound as at six bins.

Average the transition counts over the uniform shifts,
the spare length and the two outer durations. Only the
two labels contribute to the row entropy. The factor $2^r$
has already been counted in the sign gain. As in the
six-bin proof add $0.39 E r/7$ to either the slope or
the intercept. Both quadratic checks pass with secants
at $0.72$ and log tangent at $1.025$.

**How many fixed tuples are needed (Computer-assisted).** At
$m=16,d=1.9$ no test using just one fixed tuple per label
$(p,q,s)$ in place of the within-group maximum can prove
a lower bound of $0.808$ on $z_k$ for any $k\ge7$. Even
the maximum over $2^{k-6}$ fixed tuples per label cannot
reach $0.872$ for any $k\ge6$. Tuples may depend on
$(p,q,s)$ and on the test parameters. They are fixed before
seeing the cells. This limits lower bounds obtained solely by
this restriction, including those with an optimised conditional
label law. It gives no upper bound on $z_k$ or $P_G$.

To check this, use $u_p=M_{p,16}(\theta)$. The same
nonpositive covariance as in the swap argument, with tilt
at $16,16$ and nonnegative exponents proportional to
$p-16,q-16$, gives
$$
 T_{pq}u_q/u_p\le T_{16,q}M_{16,q}/M_{16,16}.
$$
Let $b_i$ bound this last expression at $q=16+i$ for
$i=0,\ldots,16$. Use the rational checker to take decreasing,
strictly log-concave bounds. For a given final duration and
sum of the first $n=k-1$ durations, the product of these
bounds is greatest when the first $n$ durations differ
by at most one. Indeed moving one site from the larger of
two durations to the smaller increases the product if
they differ by at least two. Thus for one fixed tuple
per label the row ratio is at most
$$
 R_n=\left(\sum_i b_i\right)
 \left[b_{16}^n+\sum_{i=0}^{15}\sum_{j=0}^{n-1}
                    b_i^{n-j} b_{i+1}^{j}\right].
$$
For $N$ tuples take $NR_n$ by summing the exponentials.
The sequence $R_n$ is log-concave. Indeed, set
$c_i=(1-b_{i+1}/b_i)^{-1}$ and $c_{16}=1$. The brackets,
divided by $b_0^n$, equal
$$
 c_0-\sum_{i=1}^{16}(c_{i-1}-c_i)(b_i/b_0)^n.
$$
This is positive and concave in $n>0$ since the $c_i$
decrease. Hence $R_{n+1}/R_n$ is nonincreasing.

At $z=0.808,\beta=0.7505,v=1.0485$ the checker gives
$R_6<1$ and $R_6<R_5$. At $z=0.872,\beta=0.801,v=1.054$
it gives $R_5<0.992$ and $R_6/R_5<0.476$. Thus in the
second case $R_{k-1}<0.992(0.476)^{k-6}$.
The stated restricted matrices have spectral radius
strictly below one at these parameters, with the bounds
persisting just below the respective targets by continuity
for each fixed $k$ (there are finitely many lists).
An independent AI agent checked the proof and code. No human
has read this.

#### A window measured from the preceding cut

**Result (Computer-assisted).** At $m=16,d=1.9$ no group of
at most 33 bins can certify $P_G<0.872$ by this grouped
matrix. The [rational bounds](../sim/homogeneous/check-local-pressure.py)
give the following strict lower bounds on $z_k$. They do
not give lower bounds on $P_G$. An independent AI agent
reviewed the proof and code, including the entropy bound
and the conditioning on the next duration.
No human has read this.

| $k$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| lower bound | 1.31 | 1.24 | 1.19 | 1.15 | 1.123 | 1.09 | 1.06 | 1.03 | 1.02 | 1.00 |

| $k$ | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|---|
| lower bound | .99 | .98 | .97 | .96 | .95 | .93 | .916 | .913 | .909 | .906 |

| $k$ | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| lower bound | .903 | .900 | .897 | .894 | .891 | .888 | .885 | .882 | .879 | .876 | .8727 |

The first $k-2$ cuts search disjoint windows. The trial
law first samples their locations. Given these locations,
a long following bin can reward a larger rise from the
current minimum. We exploit this dependence in the
integral while keeping a simple rule for the cuts.

**Choosing the splits.** First rescale the cells by the
common radial tilt as in the duration matrix. Their drops
and rises can now be generated from independent standard
Brownian cells, with multiplier $\theta h^{3/2}$ on the
noise coefficients in sites. In particular fresh Brownian
paths inside the cells suffice. The radial change of measure
is only on the cell drops and rises.

Set $n=k-2$ and start at site zero. For each of the first
$n$ durations look at the window of $L\le16$ cells starting
16 cells after the preceding cut. Write $W$ for the
standard Brownian path on this window starting from zero.
Let $T$ minimise $B_t=W_t+F(t)$ there. Write
$$
 \omega=\theta h^{3/2},\quad b_0=(L-1)/2,\quad
 V=\sum_{i=0}^{L-1}(i-b_0)^2,\quad
 F(t)=\mu t+\kappa\omega P(t),
$$
where $P$ starts at zero with slope $i-b_0$ on cell $i$.
Thus $P(L)=0$ and $\sum_{i=1}^{L-1}P(i)=-V$.
We may change this deterministic drift separately for
each tilt. Its varying slope lets us account for part of
the continuation score by changing measure.
Use the cut cell at index $e=\lfloor T\rfloor$ of the
window, giving duration $16+e$. To lower bound the cut
score we may use the height of $W$ at $T$. Its true
minimum in the cell can only increase the score since
both adjacent durations are positive. Leave the last two
durations $u,q$ free on $16,\ldots,32$.

The windows are disjoint since each new start is at least
16 cells later. For fixed span and final duration, prefix
choices that first differ at a given window use disjoint
events. The same prefix then determines $u$ uniquely.
Every window fits within its group's span since a duration
of at least 16 follows it. Thus one can sum the integrals
on these events without overcounting. Equivalently,
after summing over labels one integrates over $n$
independent windows and sums over $u,q$. For a direct
verification, fix all $e$'s and both terminal durations
first. The windows are at deterministic positions and
the remaining cells have their product law. Summing over
the $e$'s reassembles the integral over independent windows.

**One window.** Let $b=16+e$ and let $R$ be the following
duration. Write $D=B_0-B_T$, $Y=B_L-B_T$, $f=L-1-e$
and $H_i=B_i-B_T$. Summing the continuation coefficients
on both sides by parts and inserting $W=B-F$ gives the
following lower bound on the window score in noise units,
$$
 (16-e)D+(R-2f)Y+2\sum_{i=1}^{L-1}H_i
 +(b+R)F(T)-(R-2f)F(L)-2\sum_{i=1}^{L-1}F(i).
$$
Multiply by $\omega$ for the exponential. Using standard
Brownian motion as reference for $B$ adds the log density
$$
 \mu(Y-D)-L\mu^2/2+
 \kappa\omega\left[b_0(D+Y)-\sum_{i=1}^{L-1} H_i\right]
 -\kappa^2\omega^2 V/2.
$$
This follows by multiplying the normal increment densities
since the drift is linear on each cell. Together these give
a contribution in the exponent of at least
$\mu(Y-D)-L\mu^2/2+\omega J+\omega^2 I$ where
$$
\begin{aligned}
 J={}&(16-e+\kappa b_0)D+(R-2f+\kappa b_0)Y+
       (2-\kappa)\sum_{i=1}^{L-1}H_i\\
    &+\mu\{bT-e(e+1)-R(L-T)+f(f+1)\},\\
 I={}&\kappa[(b+R)P(T)+2V-\kappa V/2].
\end{aligned}
$$
Here $P(T)=(e-b_0)T-e(e+1)/2$.

Let $\nu$ be the law of $16+e$ and $\tau$ the terminal
law in the checker. Use three independent draws from
$\tau$ for the preceding duration $p$ and the last two
$u,q$. Let
$A,D_0$ be the usual mean cubic and mean duration for
$(n\nu+2\tau)/k$. Define $C$ as $h^3/(2k)$ times the
expected sum of $(b-2j)^2$ over all continuation cells
outside the windows. Here $b$ denotes the current
duration and $j$ its age. Start at age one or, after a
window, at $L-e$. Stop before age $16$ when another
window follows, otherwise before $b$.

For the trial, sample all the times $T$ independently
of each other and of $p,u,q$. Given these, choose the window
paths independently, allowing the right side in each
window to depend on $R$. This can reward larger rises
when the next bin is longer. It changes no part of the
rule selecting the competing path. For $R$ with law
$\sigma=\nu$ or $\tau$ set
$$
 G_\sigma(\theta)=\omega E J+\omega^2 E I-K_\sigma,
$$
where $K_\sigma$ bounds the relative entropy of the time
law and mean conditional path law against the standard
Brownian reference, plus $\mu E(D-Y)+L\mu^2/2$. Sum the
conditional entropies by the chain rule, averaging over
all the sampled times and terminal durations. Then Jensen
in the row integral and averaging over $p$ show that
spectral radius at most one requires
$$
\begin{aligned}
 \theta w(zhD_0+A)\ \ge\ &
 \tfrac32D_0(w^2-1-2\log w)+C\theta^2\\
 &+\frac{2H(\tau)+g(\theta)+(n-1)G_\nu(\theta)+G_\tau(\theta)}{k},
\end{aligned}
$$
where $w=\sqrt v$ and
$g(\theta)=E[\log M_{p,b_1}(\theta)+\log M_{u,q}(\theta)]$,
$b_1\sim\nu$ independent of $p$. These are the two cut
cells outside the windows. All remaining uncovered cells
give the displayed Gaussian factor. The two terminal
entropies come from the free choices of $u,q$ and the
vector terms cancel by the identical laws of $p,q$.
There is no further entropy for the hidden $e$'s.
Use the same quadratic test as for single durations,
with secants for $g$ at $0.69,0.55,0.36$ respectively
for $3\le k\le9$, $10\le k\le18$ and $19\le k\le33$,
of step $10^{-5}$. The window lengths for these three
ranges are $12,12,14$.

**Trial law on a window.** First describe it relative
to standard Brownian motion on $B$. By the
[two-sided meander law](critical-curve.md#2-two-sides-of-a-brownian-minimum),
$T$ has the arcsine law on $[0,L]$. Conditional on $T$
the sides from the minimum are independent meanders.
On a side of length $x$, the endpoint divided by
$\sqrt{x}$ is Rayleigh. Conditional on the endpoint
the side is a radial three-dimensional Brownian bridge.

Use the following representation of a side. Take
$Z=(Z_1,Z_2,0)$ with two independent standard normals and
an independent standard three-dimensional Brownian bridge
$U^*$ of length $x$. At distance $r$ from the minimum take
the norm of
$$
 (r/\sqrt x)Z+U^*_r .
$$
Rotational invariance gives the stated conditional law.
For $x>0$ put $\psi(r)=\sqrt{3/x^3}\,r(x-r)$. It vanishes
at both endpoints and $\int_0^x(\psi')^2=1$. Thus the
bridge has an independent standard normal vector coefficient
on $\psi$, by Gaussian projection in each coordinate.
In a preliminary trial, replace the endpoint vector by
$sZ$ and the bridge coefficient $V_0$ by $cZ+\sqrt{1+g}\,V_0$,
using the original independent normals. The relative
entropy against the original law is at most
$$
 s^2-1-2\log s+c^2+\tfrac32(g-\log(1+g)).
$$
This follows from the chain rule for the joint Gaussian
law and data processing under the norm. The endpoint
has mean $\sqrt{\pi/2}\,s\sqrt{x}$. At an internal
integer point $i$ sites from the outer end of this side,
put $r=x-i$ and
$$
 m=s r/\sqrt{x}+c\psi(r),\qquad
 b=\sqrt{ir/x+g\psi(r)^2}.
$$
The three independent coordinates have variances
$m^2+b^2,m^2+b^2,b^2$. By uniform direction in three
dimensions the mean height is
$$
 N(m,b)=\sqrt{8/\pi}\int_0^1\sqrt{b^2+m^2(1-u^2)}\,du.
$$
It is convex and increasing in $m,b\ge0$.

**Endpoint map.** The following duration $R$ is independent
of the current time. Write $a,v_R$ for its mean and
variance under $\sigma$. With independent side variables
conditional on all times and terminal durations, refine
the trial as follows. On each side replace the
trial endpoint $sZ$ by
$$
 (s+U+\eta f_0(X))Z,\qquad
 X=|Z|^2/2,\quad f_0(X)=e^{-X}-1/4 .
$$
Here $X$ has the unit exponential law, $U=\lambda(R-a)$
on the right and $U=0$ on the left. Keep the bridge
coefficient $cZ+\sqrt{1+g}\,V_0$ with the *original*
standard normals. The map of $Z$ is invertible as shown
below, so the conditional bridge entropy stays the same.
Indeed given the transformed endpoint vector we also
know $Z$ and hence the shift of the bridge coefficient.
The mean endpoint on a side of length $x$, averaged over
$R$, becomes
$$
 \sqrt{\pi x/2}\,[s+\eta(1/\sqrt8-1/4)].
$$
For the product $RY$ add $\lambda v_R\sqrt{\pi x/2}$
to $a$ times this right endpoint mean. All other
explicit factors of $R$ can use $a$ directly.

The two Jacobian factors of the endpoint map are
$s+U+\eta f_i(X)$, $i=0,1$, with
$f_1(X)=(1-2X)e^{-X}-1/4$. Both functions are bounded
below by $-0.7$ by differentiation. The checker verifies
$u=s-\lambda(a-16)-0.7\eta>0$ with $\lambda=0$ on
the left. Thus the map increases the radius strictly
from zero to infinity. For $m_j=E U^j$ and
$b_j=\eta^j E(f_0^j+f_1^j)$ the increase in the entropy
bound averaged over $R$ is at most
$$
 m_2+\tfrac7{144}\eta^2+
 \frac{2m_2+b_2}{2s^2}-\frac{2m_3+b_3}{3s^3}
 +\frac{2m_4+6m_2 b_2+b_4}{4s^3u}.
$$
Indeed $E[X f_0]=0$, $E[X f_0^2]=7/144$, and the
unscaled moments $E(f_0^j+f_1^j)$ for $j=1,2,3,4$
are $0,85/216,-1/72,497473/3600000$ by integrating
$E[X^j e^{-iX}]=j!/(i+1)^{j+1}$.
The first two terms above are the change in Gaussian
energy. For the inverse Jacobian use
$-\log(1+x)\le -x+x^2/2-x^3/3+s x^4/(4u)$ when
$1+x\ge u/s$, by integrating the geometric remainder.

**Internal heights.** At the point $i$ from the outside
end write $\rho=(x-i)/\sqrt x$, and let $m,b'$ be the
two coordinates for the preliminary mean norm. Relative
to the Gaussian vector $mZ+b'G$, with $G$ a standard
three-dimensional normal independent of $Z$, the new
term is $\rho(U+\eta f_0(X))Z$. Within a time part
$s,c,g,\lambda,\eta$ are fixed and $R$ is independent of
$T$. For fixed $m,b',\rho$ take the mean over $G,Z,R$.
The mean norm is convex in these three coordinates.
Let $m_*,b_*,\rho_*$ be the chord lower bounds on their
conditional means. Use the supporting plane at
$(m_*,b_*,0)$. The first two slopes are nonnegative by
the formula for $N$. The third slope $S$ is nonnegative
as shown below. Thus after averaging within this part
the mean height is at least
$$
 N(m_*,b_*)+\rho_* S .
$$

At $(m,b',0)$ the third slope is
$$
 \eta\left[\frac{N_m(m/\sqrt2,b')}{2\sqrt2}
                     -\frac{N_m(m,b')}{4}\right].
$$
The term in $U$ cancels by independence. Weighting
the planar normal by $e^{-X}$ gives half the mass and
halves the coordinate variances. Differentiate the
angular integral for $N$ to bound this slope below by
$$
 \frac{\eta\sqrt{8/\pi}\,m^3}{15AB(A+B)},\qquad
 A=\sqrt{(b')^2+6m^2/7},\quad B=\sqrt{(b')^2+3m^2/7}.
$$
Indeed put $z=1-u^2$ in the angular integrand. Rationalise
the difference of reciprocal square roots. The resulting
integrand after extracting $\eta\sqrt{8/\pi}\,m^3/8$ is
$z^2/[A_z B_z(A_z+B_z)]$, where $A_z,B_z$ replace $6/7$
by $z$. The reciprocal factor is log-convex, hence
convex, in $z$ since each denominator factor is positive
and concave.
Use Jensen with weight $z^2$ of mass $8/15$ and weighted
mean of $z$ equal to $6/7$. A zero $m$ needs no gain.

**Rational enclosures.** Write $T=t_e(u)$, $0<u<1$,
using $t_0(u)=u^2$, $t_{L-1}(u)=L-(1-u)^2$, and
$t_e(u)=e+u$ otherwise. Split each unit interval into
twelve equal parts. Choose the part with mass $p_*$
proportional to the piecewise linear weight at its
midpoint, given in the checker at $0,1/2,1$ for each $e$.
Within the part take $u$ uniform. Write $t=E T$ there,
computed exactly by Simpson's rule. The time entropy is
at most the average of
$$
 \log(12p_*\pi\sqrt{\Delta}),\qquad
 \Delta=\begin{cases}
 (L-t)/4 & e=0,\\
 t/4 & e=L-1,\\
 t(L-t)&\text{otherwise}.
 \end{cases}
$$
Indeed the reference density in $u$ is
$t_e'(u)/(\pi\sqrt{T(L-T)})$. Cancel the endpoint
factors and use concavity of log. To get $K_\sigma$, add the
two mean side costs and
$\mu(E D-E Y)+L\mu^2/2$ for the drift.

Each row of the two tables in the checker gives the
three density weights, then the two pairs of endpoint
scales $s$ in thousandths. Use linear interpolation at
the midpoint of a time part. In the middle range keep
the short table's weights and replace every $s$ by
$1+0.7(s-1)$. With constants from the checker take
$$
 (c,g)=(c_0,g_0)(E x/L)^{3/2},\qquad
 \eta_{\rm left}=\eta_1\sqrt{t/L},\qquad
 \eta_{\rm right}=\eta_2,\qquad
 \lambda_{\rm right}=\lambda_0\sqrt{(L-t)/L}.
$$
Use the mean side length $E x$ in the part and round
the power $3/2$ and the two square roots down to
$10^{-18}$ before multiplying by the constants.

The endpoint means have the chord lower bound and the
Jensen upper bound for $\sqrt{x}$, choosing the correct
direction even if $a-2f+\kappa b_0<0$. For internal heights use
the chord lower bounds on the conditional means of $m,b,\rho$
and the supporting plane above, using $2-\kappa\ge0$. Indeed
as functions of $x\ge i$, $m,b,\rho$ are increasing and
concave since $s\ge\sqrt3 c$ and $0\le3g\le1$. For $m$ expand it as
$s\sqrt{x}-(s-\sqrt3 c)i/\sqrt{x}-\sqrt3 c i^2/x^{3/2}$.
Setting $s=1,c=0$ gives $\rho$. For $b^2$, putting
$z=i/x$, differentiate
$i[1-z+3gz(1-z)^2]$ twice in $x$. The sign of the
second derivative is that of $-1+3g(1-6z+6z^2)\le0$
and the first derivative is nonnegative. The required
compositions in $u$ preserve concavity. On the short
side $x=u^2$ or $(1-u)^2$ only the endpoint is used and
its square root is affine.

Finally for $z=m^2/(m^2+b^2)$ use the expansion
$\int_0^1\sqrt{1-zu^2}\,du=1-\sum_{j\ge1}a_j z^j$
with $a_j=|\binom{1/2}j|/(2j+1)>0$.
The negative tail after twelve terms costs at most
$z^{13}(1-\pi/4-\sum_{j=1}^{12}a_j)$ by evaluation at
one. The code uses rational bounds throughout. For the
last step use the tangent to $\log w$ listed in the
checker for each $k$. All quadratic margins are strictly
positive, so the inequalities also exclude some larger
value of $z$ by continuity.

#### An upper bound from neighboring paths

**Result (Computer-assisted).** At $m=16,d=1.9$ we have
$$
 z_7<1.297,\qquad z_{64}<1.210,\qquad P_G<1.197 .
$$
In fact $z_k<1.197$ for all sufficiently large $k$.
This calculation uses a signed matrix of order 253
irrespective of group size. Its [second-order extension](#using-two-preceding-cut-positions)
tightens all three bounds. The [integer checker](../sim/homogeneous/check-local-filter.py)
verifies the numerical inequalities. An independent AI agent
checked the argument, tested the matrix against direct
enumeration and reviewed the enclosures. No human has read this.

**Why compare neighbors?** Bounding a maximum by a sum
charges for both paths even if they always score alike.
Instead put the square roots of the exponential weights
in a vector. Take a difference along each movable cut,
one coordinate at a time. A suitable normalization keeps
the sum of squares an upper bound. This makes a saving
when moving a cut by one site often changes little.

**One coordinate.** Fix $p,q,s$ in the
[grouped matrix](#keeping-the-best-split-inside-each-group).
The first $k-2$ internal cut sites are the free coordinates.
The remaining cut is fixed at $s-q$. For each feasible
list put $X$ equal to the exponential of **half** its
individual exponent in that matrix, including the common
cell term. We want $E\max X^2$.

Holding all other coordinates fixed, the possible sites
for one cut form an integer interval. On that interval
transform a vector $x$ to $y$ by
$$
 y_{\min}=x_{\min},\qquad
 y_j=(x_j-r_jx_{j-1})/\sqrt{1-r_j^2}\quad(j>\min)
$$
with $0\le r_j<1$. Here $\min$ denotes the lowest feasible
site. Every row of the inverse has Euclidean norm one.
Indeed in $x_j=\sqrt{1-r_j^2}y_j+r_j x_{j-1}$ the two
terms use disjoint sets of $y$ coordinates. Apply these
transforms from the first free cut to the last. On
undoing them one at a time the maximum squared entry is
bounded by a sum of squares on that coordinate, by
Cauchy–Schwarz. More explicitly, reconstructing one
original entry branches first over the possible values
of the first cut, then over the second, and so on. At
each branch the squared coefficients sum to one. Branches
cannot meet again as later operations preserve every
earlier choice. The inverse row still has norm one. Thus
$$
 \max X^2\ \le\ \sum_{\text{anchors }H} \widehat X(H)^2
$$
where $\widehat X$ is the transformed vector and each
anchor is a feasible list of cut sites.

**Two paths in the square.** Expand each transformed entry
from the last free cut back to the first. If its anchor
site is $H_i$, the site in the first path is $H_i-x$
and in the second is $H_i-y$, with $x,y\in\{0,1\}$.
All offsets at fixed cuts are zero. A state ending at
the current cut is
$$
 (u,e,f,x,y),\qquad
 16\le u-x\le u-x+e\le32,\qquad
 16\le u-y\le u-y+f\le32 .
$$
Here $16\le u\le32$ is the preceding anchor duration and
$e,f$ are the two offsets at its left endpoint. The
inequalities check each gap first after shifting its right
endpoint and then after shifting both. They are necessary
and sufficient since expansion proceeds right to left.
A transition goes to $(v_0,x,y,X',Y')$ with anchor duration
$v_0$. The two pairs of durations
at the current cut are
$$
 (p_1,a_1)=(u-x+e,v_0-X'+x),\qquad
 (p_2,a_2)=(u-y+f,v_0-Y'+y).
$$
When deciding the first path's coefficient the left cut
is still at its anchor and the right one has already
moved. The two gaps before moving the current cut are
therefore $u,w=v_0-X'$. At $u=16$ or $w=32$ it is the
lowest site and only $x=0$ is possible, with coefficient
one. Otherwise take
$$
 0\le t<1,\quad r_j=2t/(1+t^2),\qquad
 \text{coefficient}=
 \begin{cases}
 (1+t^2)/(1-t^2)&x=0,\\
 -2t/(1-t^2)&x=1.
 \end{cases}
$$
Use $w=v_0-Y'$ and $y$ for the second path. Multiply both
coefficients at each free cut. Fixed cuts use coefficient one.

**Choosing the coefficients from the cells.** The inverse
row proof is pointwise. The rule can read the cells,
provided it gives the same $r_j$ for both terms in a
difference. After radial rescaling, work in standard units
on each cell. Let $D,Y$ denote the unit drop and rise,
and put $b(x)=\min(11,\lfloor4x\rfloor)$. At anchor
site $j$ use
$$
 \Delta=b(Y_{j-1})-b(D_j).
$$
Before binning, $Y_{j-1}-D_j$ is exactly the change in
minimum height between the two candidate cells. A small
change suggests a large $r_j$. The four parameters
in the checker give the trial
$$
 d_0=s_0(1+a_0(u+w-40))(\Delta/4+b_0(u-w-1)),\quad
 r'=\exp(-\sqrt{m_0^2+d_0^2}).
$$
Use $t$ equal to $r'/(1+\sqrt{1-(r')^2})$ rounded to
a thousandth. Floating point is only used to propose these
rational numbers. For any choices passing the range check
the proof uses their exact values. In the product of the
two coefficients use the **same** $\Delta$, with each
path's own gap $w$.

**Integrating a transition.**
Put $\ell=\tfrac32(v-1-\log v)$ and $c=\theta h^{3/2}$.
Use the two paths' average exponent. For the deterministic
and radial terms multiply by
$$
 \exp\left\{(\ell-\beta zh)(a_1+a_2)/2
              -\beta(A_{a_1}+A_{a_2})/2\right\}.
$$
This allocates the radial factors correctly in the product
since the lengths in each path sum to $s$. Integrate cells
from the earlier current cut to just before the earlier
next cut, thus partitioning the cells without gaps. Relative
to the current anchor these indices are
$-\max(x,y)\le j<v_0-\max(X',Y')$.
For path one put $i=j+x$. Its coefficients on the unit
drop and rise, before multiplication by $c$, are
$$
 (p_1,a_1)\quad(i=0),\qquad
 (-d,d)\quad(i\ne0),\qquad
 d=\begin{cases}-p_1-2i&i<0,\\a_1-2i&i>0.\end{cases}
$$
The negative case is the preceding bin's last continuation.
For path two use $j+y,p_2,a_2$. Average the two coefficient
pairs. If both continue, integrate the normal increment
to give $\exp(c^2\bar d^2/2)$. Otherwise use the same
Maxwell moment as in the duration matrix with the averaged
coefficients, which may be signed.

**Integrating the coefficients.** For fixed paths the
normalized cell laws after weighting by their average
exponent are independent. Every free anchor reads just
two cells, at its own site and the site immediately
before it. Different anchors read disjoint pairs. Thus
we multiply the unconditional moment factors by the
expected coefficient products under these normalized
laws, one expectation for each free transition. The site
just before an anchor may have contributed its moment
on the previous transition. Its tilted law is known
from the current state and the next state, by the same
coefficient formula at $j=-1$. This uses its normalizing
moment only once.

To integrate the binned rise of a cell with tilt
$\exp(\lambda D+\eta Y)$, put
$G(x)=\int_0^\infty e^{xl}\varphi(l)\,dl$. Direct integration
of the joint density gives
$$
 E[e^{\lambda D+\eta Y}\mathbf1_{\{Y\ge d\}}]
 =2e^{\eta d-d^2/2}
  \frac{\eta G(\eta-d)-\lambda G(\lambda-d)}{\eta-\lambda}.
$$
Indeed shift $Y$ by $d$, integrate along lines of constant
$D+Y$ and use $G'(x)=xG(x)+\varphi(0)$. For equal slopes
take the derivative of $xG(x-d)$ at their common value.
Difference the tails, retaining the entire final tail,
and divide by the value at $d=0$. For a binned drop
interchange the slopes. Multiply the two bin probabilities,
then average the product of the two signed coefficients.

**Matrix test.** Sum over anchors, including all feasible
spans. Let $B$ take the first transition from
$(p,0,0,0,0)$, $M$ a free transition, and $C$ the last
transition into $(q,0,0,0,0)$. The coefficients at the
first and last transitions are one. These definitions give
$$
 0<T^{[k]}\le B M^{k-2} C\qquad(k\ge2)
$$
entrywise. There are 253 states and 16,005 allowed
transitions of $M$. Its signs matter. The product is
nonnegative by its sum of squares representation.

The checker uses the following parameters and positive
right vectors recorded in the code. The last column
bounds the largest component ratio for the product.

| $k$ | $z$ | $\beta$ | $v$ | $(m_0,s_0,a_0,b_0)$ | Ratio at most |
|--:|--:|--:|--:|:--|--:|
| 7 | 1.297 | 0.850 | 1.082 | (0.14, 0.64, 0.033, 0.018) | 0.996795 |
| 64 | 1.210 | 0.755 | 1.070 | (0.13, 0.57, 0.036, 0.016) | 0.911099 |

At $z=1.197$, take $\beta=0.745,v=1.069$,
$(m_0,s_0,a_0,b_0)=(0.13,0.56,0.036,0.016)$ and
$\alpha=0.99956633$. The checker gives
$$
 \|M^7-\alpha M^6\|_\infty\le0.000080<1-\alpha .
$$
Indeed any eigenvalue $\lambda$ of modulus at least one
would give $|\lambda|^6|\lambda-\alpha|\ge1-\alpha$,
contradicting this norm bound. Thus $M^n\to0$, which
proves the claim for sufficiently large groups. All the
strict tests persist at slightly smaller $z$ by continuity.

**Arithmetic.** The checker uses intervals in integer units
of $10^{-95}$. It bounds $\pi$ by the alternating series in
Machin's identity and $\log v$ by the series in $(v-1)/(v+1)$.
For the exponential it divides the argument by 16, bounds
the positive series by backward recursion, squares four
times and takes the reciprocal. For the Maxwell moment
normalize the two coefficients by 32, so the absolute
homogeneous sum of degree $j$ is at most $j+1$. Use the
absolute-normal recurrence with squared scale $32^2c^2\le2$.
Starting at degree 200 the resulting absolute majorant has
ratio below $1/2$ two terms apart. The checker bounds both
tails and rounds every signed product outwards.
For $G(x)$ start with $1/2,x/\sqrt{2\pi}$, multiplying
by $x^2/j$ to get term $j$ from term $j-2$. The checker
verifies $x^2\le50$ and bounds both absolute tails after
orders 300 and 301 by another copy of the last two terms.

For the norm test it also rounds $M$ to a matrix with
denominator $10^{24}$, checking entry errors at most
$10^{-24}$ and both maximum absolute row sums at most 22.
It evaluates the residual of this matrix by exact integer
products. Telescoping the powers adds at most
$253(7\cdot22^6+6\cdot22^5)10^{-24}$ to the norm.

#### Using two preceding cut positions

**Result (Computer-assisted).** For $m=16,d=1.9$,
$$
 z_7<1.288,\qquad z_k<1.195\quad(k\ge64),\qquad P_G<1.17925 .
$$
In fact $z_k<1.17925$ for all sufficiently large $k$.
Run [the same checker](../sim/homogeneous/check-local-filter.py)
with `--order-two`. An independent AI agent checked the
enclosures and compared the transfer with direct enumeration
and separate quadrature of the observations. No human has read this.

**One coordinate.** Extend the
[neighboring paths calculation](#an-upper-bound-from-neighboring-paths).
When $j$ has at least two predecessors in its feasible
interval, put $\sigma_j=\sqrt{1-r_j^2}$ and use
$$
 y_j=\frac1{\sqrt{1-c_j^2}}
 \left(\frac{x_j-r_jx_{j-1}}{\sigma_j}
       -c_j\frac{x_{j-2}-r_{j-1}x_{j-1}}{\sigma_{j-1}}\right),
 \qquad 0\le c_j<1 .
$$
Keep the previous rules for the first two sites. In the
inverse, consecutive rows have inner product $r_j$ and all
rows have norm one. Indeed for the first two rows this is
immediate. By induction the rows for $x_{j-1}$ and
$(x_{j-2}-r_{j-1}x_{j-1})/\sigma_{j-1}$ are orthonormal
and both miss the new $y_j$ coordinate. The inverse row
for $x_j$ combines these rows and the new coordinate
with weights $r_j,\sigma_j c_j,\sigma_j\sqrt{1-c_j^2}$.
This proves both assertions. As before, the inverse row
for the full transform has norm one since distinct branches
cannot meet again.

This allows offsets $0,1,2$ throughout the same transfer.
Use the same $r_j$ as before, including its dependence on
the two cells. Importantly $r_{j-1}$ uses its own data
and gaps $u-1,w+1$. Write $d_i$ for the trial exponent's
signed argument $d_0$ at site $i$, and $r'_i$ for the
unrounded trial correlation. Take $c_j=0$ except when
$d_{j-1}\ge0\ge d_j$. In that case set
$$
 L=\frac{e^{d_{j-1}}-r'_{j-1}}{\sqrt{1-(r'_{j-1})^2}},
 \qquad R=\frac{e^{-d_j}-r'_j}{\sqrt{1-(r'_j)^2}} .
$$
Use $0.7\min(L,R)/\max(L,R)$ as the trial value of $c_j$,
with the same rational parametrization and rounding as
for $r_j$. This seeks an extra saving when the estimated
score at $j-1$ is below both neighbors. Only the range
checks and consistency of the $r_i$ matter to the proof.

**Three observed cells.** The two observed differences use
$Y_{j-2},D_{j-1},Y_{j-1},D_j$. Both paths use the same
observations at this anchor. Between anchors the observed
sets are disjoint. For the middle cell the two observations
need their joint law. Under the normalized tilt with
coefficients $\lambda,\eta$ the identity
$$
 \Pr(D\ge a,Y\ge b)=e^{(\lambda-\eta)a}\Pr(Y\ge a+b)
$$
follows by changing variables to $(D-a,Y+a)$ in the
integral on the left. Thus differences of the old tails
suffice. In the site formula allow $i=-2$ as well as
$i=-1$ for the preceding bin.

Interchanging the paths leaves each transition unchanged
if the interchange is made at both ends. Therefore $C$
has constant rows within each pair of interchanged states
and the middle matrix preserves vectors constant on these
pairs. Keep one representative per pair, adding all
transitions to the same target pair. This gives exactly
the same $B M^{k-2} C$ with 669 states and 89,169 terms
in the middle matrix before adding duplicate targets.
At $k=7,z=1.288$ use the same $\beta,v$ and trial
parameters as for seven bins above. The maximum component
ratio with the checker's vector is at most $0.986560$.

**Bounding the matrix powers.** Take the parameters
of the preceding large-group test, with $z=1.18$,
$\alpha=0.9973215633$, $\eta=0.99785$ and
$E=M^7-\alpha M^6$. For the positive vector $u$ in the
checker, put $x_t=M^t C u$ and
$R_t=\max_i |(B x_t)_i|/u_i$. The checker verifies
$$
\begin{aligned}
 \|E\|_\infty &<0.0005<\eta^6(\eta-\alpha),\\
 \max_i\sum_j |(B E)_{ij}|/u_i &< 0.000007/10^6,\\
 \|x_t\|_\infty &\le16\cdot10^6\eta^t\quad (0\le t\le6),
 \qquad R_6<4.482 .
\end{aligned}
$$
Since $x_{t+7}=\alpha x_{t+6}+E x_t$, the same norm
bound holds for every $t$ by induction. Applying $B$ gives
$R_{t+7}\le\alpha R_{t+6}+0.000112\,\eta^t$. As
$0.000112<0.22(\eta-\alpha)$, a second induction, now starting with exponent zero in
the bound on $R_6$, gives
$$
 R_{k-2}<4.262\,\alpha^{k-8}+0.22\,\eta^{k-8}
 \qquad(k\ge8).
$$
At $k=64$ the right side is below $\exp(0.015\beta kd)$,
and this persists for larger $k$. Raising $z$ by $0.015$
reduces each term of the **original grouped matrix** by
a factor at most $\exp(-0.015\beta kd)$ since the span is
at least $kd$. This proves the second claim. Lowering
$z$ instead by $0.00075$ increases each term by a factor
at most $\exp(0.00075\beta\,2kd)$ by the upper span bound.
Since $0.00075\beta\,2d<1-\eta$, the resulting test passes
strictly for sufficiently large $k$. Strict row inequalities
persist for slightly lower $z$ by continuity.

**Error bounds.** Use the same integer enclosures as above,
allowing $x^2\le50$ in $G$ and a reduced exponential
argument of at most two. The checker rounds each of
the three discrete laws, the unfiltered pair integral
and the signed coefficients to precision $10^{-32}$.
For the three laws the total absolute errors are at most
$12,144,12$ times that unit, with each rounded total at
most two. Thus the product law error in absolute sum is
at most $4(12+144+12)$ units. Both exact and rounded
coefficient magnitudes are at most three and the rounded
unfiltered factor is at most 100. The resulting error per
transition, before rounding to the nearest multiple of
$10^{-24}$, is below $10^6\cdot10^{-32}$. In particular
one unit of $10^{-24}$ per term suffices after rounding.
For each of $B,M,C$ there are at most 153 terms per row.
As before, use interval products for the short calculations.
For $E$ and $BE$ telescope products using norm bounds
49 on $B,M$ and their approximations. The respective errors
are at most $153(j\cdot49^{j-1}+(j-1)49^{j-2})10^{-24}$
for $j=7,8$.

The checker packs integer coefficients in one integer
to multiply the three discrete laws by convolution and
to evaluate the matrix polynomials. For the convolution
the radix exceeds the total mass before scaling back.
For signed matrix rows it exceeds twice every intermediate
absolute row sum. Thus the integer operations recover
all coefficients exactly, adding half the radix to each
signed digit before unpacking.

#### Integrating all splits on the same cells

**Simulation.** At $d=1.9,m=16$ the seven-bin matrix gives an
estimated root of about $1.243$ at a locally tuned tilt. This is
far above the proposed $0.872$ budget. The following are roots of
$\rho(T^{[k]})=1$ at the indicated parameters. They estimate neither
$P_G$ nor a certified minimum over tilts. An independent AI agent checked the derivation and replayed
the sampler with different proposal parameters. No human has read this.

| $k$ | $\beta$ | $v$ | Mean root | Standard error | Minimum fraction | Maximum share |
|--:|--:|--:|--:|--:|--:|--:|
| 3 | 0.974962 | 1.096799 | 1.38587 | 0.00012 | 0.8917 | 0.00007 |
| 6 | 0.815106 | 1.076070 | 1.26569 | 0.00012 | 0.5222 | 0.00089 |
| 7 | 0.786198 | 1.072896 | 1.24308 | 0.00018 | 0.4080 | 0.00112 |
| 12 | 0.683458 | 1.060637 | 1.17508 | 0.00020 | 0.0912 | 0.01141 |
| 16 | 0.626909 | 1.055549 | 1.14379 | 0.00020 | 0.0408 | 0.01506 |

Compile [the group sampler](../sim/homogeneous/local-groups.cpp)
with `g++ -O3 -std=c++17 local-groups.cpp -o local-groups`.
Run it without arguments for seven bins or with `--wider`
for the other rows. Two local Newton steps choose the tilt on
one training batch. Each reported mean and standard error uses
eight fresh batches of $65\,536$ draws each for seven bins,
$32\,768$ each otherwise. For each batch let $w_i$ be the matrix
contribution of draw $i$ multiplied on the left and right by the
fitted positive Perron vectors at its root. The last two columns
give the smallest $(\sum w_i)^2/(N\sum w_i^2)$ and the largest
$\max w_i/\sum w_i$ across batches. These diagnostics can miss
rare influential draws. The matrix estimator is unbiased in exact
arithmetic at fixed parameters. Its fitted root can be biased and
the standard errors omit tuning error.

**Sampling method.** Put $n=k-1$ and let $S$ count the sites
spanned by the first $n$ bins. On cells $0,\ldots,S$ write
$X_\gamma$ for the score of these bins along path $\gamma$,
including the terminal drop and omitting the initial incoming
drop. Write $X_*=\max X_\gamma$ over paths with these $n,S$,
$R=\frac12\sum_{i=0}^S(3-(D_i+Y_i)^2/h)$ and
$\ell(v)=\frac32(v-1-\log v)$. At proposal parameters
$\beta_0,v_0,z_0$ fix both outside durations to $a=21$.
Draw $\gamma=(r_1,\ldots,r_n)$ with probabilities proportional to
$$
 e^{\ell(v_0)} T^0_{a,r_1} T^0_{r_1,r_2}\cdots
 T^0_{r_{n-1},r_n} M_{r_n,a}(\theta_0).
$$
Here $T^0$ is the single-duration matrix at the proposal.
Compute the normalising sum $Z$ by backward recursion. Draw the
cells under the corresponding exponential tilt. Relative to
counting measure on $S$ and the original cell laws the resulting
density after forgetting the path is
$$
 Z^{-1} e^{\beta_0[ah(D_0+Y_S)-z_0Sh]+(v_0-1)R}
 \sum_\gamma e^{\beta_0 X_\gamma}.
$$
On these same cells compute $X_*$ and the sum in this density
by dynamic programming. Put $A=e^{\beta_0 X_*}/\sum_\gamma
e^{\beta_0 X_\gamma}\le1$. Dividing the desired integrand by the
density and integrating the last $q-1$ cells analytically gives
the following contribution to entry $p,q$ at any test tilt.
$$
\begin{aligned}
 ZA\exp\big[&
 (\beta-\beta_0)X_*+(v-v_0)R+(\beta_0z_0-\beta z)Sh\\
 &+h[(\beta p-\beta_0a)D_0+(\beta q-\beta_0a)Y_S]\\
 &+(q-1)\ell(v)-\beta(A_q+zqh)+\theta^2 C_q\big].
\end{aligned}
$$

For the tilted cells, use units $\sqrt{h/v_0}$ and
$t=\theta_0 h^{3/2}$. On a continuation at age $j$ in
a duration $r$ the increment has unit variance and mean
$t(r-2j)$. Given increment $x$, the squared sum of drop and
rise is $x^2+2E$ with $E$ an independent unit exponential,
by the joint density. At a cut from $p$ to $q$ draw a Maxwell
radius $l$ scaled by $\sqrt2$ and split it uniformly into
$d,y$. Accept with probability
$\exp[t(pd+qy)-l^2/4-t^2\max(p,q)^2]$, at most one by completing
the square.

The `--check` run compares the dynamic program with direct
enumeration for $k=2,3,4$ and five draws at $k=7$. A second check replaces $A$ by one
and $X_*$ by the sampled path score in the reweighting formula.
This integrates a sum over all paths and so recovers
$T^k$ at the test parameters. At $\beta=1.07,v=1.11$ the four
sampled roots for $k=2,3,4,7$ were within $0.00009$ of the
one-bin root computed directly. At $k=2$ sum and maximum
also agree on every draw.

#### Testing many group sizes at once

**Simulation.** At $d=1.9,m=16$ a one-sided statistical test
gives $z_k\ge0.8725$ for every $1\le k\le3072$ at a
simultaneous error level of $10^{-12}$. The smallest log
product lower bound, rounded down, was $82.616672$ at
$k=3072$, against a rejection threshold below $34.967959$.
This is statistical evidence about the grouped matrix method.
It gives no lower bound on $P_G$. The error guarantee assumes
independent uniform seed words. An independent AI agent
reviewed the argument and code and reproduced the reported
statistics from the stored words. No human has read this.

**Fixed protocol.** For each $k=1537,\ldots,3072$ test the null
that some $\beta,v>0$ give $\rho(T^{[k]})\le1$ at
$z=0.8725$. Use 40 independent batches of 48 particles,
the same batches for all sizes. Reject when a lower bound on
the log product below exceeds $\log(1536\cdot10^{12})$.
The probability of any false rejection is at most $10^{-12}$.
This also tests every smaller $k$ by doubling until it lies
in the tested range. Indeed at fixed parameters
$T^{[2k]}\le (T^{[k]})^2$. Thus rejecting the doubled size
excludes the smaller one. Exclusion at this $z$ implies
$z_k\ge0.8725$ since the matrix decreases with $z$.

The [driver](../sim/homogeneous/check-group-confidence.py)
and [calculation](../sim/homogeneous/check-group-confidence.cpp)
were fixed after exploratory runs and before obtaining the
[validation seed](../sim/homogeneous/local-group-seed.bin) in
one call to `os.urandom`. Use all $5\,990\,400$ bytes as
little-endian 16-bit words. Treat any failed run as a nonrejection.
Run `python3 oracle/sim/homogeneous/check-group-confidence.py`
to replay the same sample. The validation used the following
SHA-256 digests. The two programs were fixed before the draw.

| File | Digest |
|:--|:--|
| Python driver | `ec97bc157090c053b4605e1cbfc7df43ed1f275e1145efbf1e4670f634ea7e47` |
| C++ evaluator | `2c82d4152a4be693c65300d4f8dd3b59341726cc1e17b7a27183646f35fc2136` |
| Seed | `42a34215258be7284e2d016253bbabe91e741f141a6a50c3c3beaab11558a1d8` |

**A positive statistic for each batch.** Write $n=k-1$,
$S$ for the span of the first $n$ bins and $X_*$ for their
[maximum score](#integrating-all-splits-on-the-same-cells).
Put $\ell(v)=\frac32(v-1-\log v)$. The row sum at $p=16$
is the smallest, so it is at most the spectral radius.
Change the law on cells $0,\ldots,S$ by the common radial
tilt $v_0=1.006$, leaving the remaining factor
$$
 \exp[(S+1)\ell(v_0)+(v-v_0)R],\qquad
 R=\tfrac12\sum_{i=0}^S(3-(D_i+Y_i)^2/h).
$$
Under this law the drop and rise are scaled by $1/\sqrt{v_0}$.
Integrate the last $q-1$ cells as before. Use Jensen with
uniform $q=16,\ldots,32$ for the sum over last durations.
With bars denoting these uniform averages, this bounds the
smallest row sum below by
$$
 17e^{D(v-1-\log v)+C\beta^2/v}
 \sum_S E_{v_0}\exp[(S+1)\ell(v_0)+(v-v_0)R+\beta X],
$$
where
$$
 D=\tfrac32(\bar q-1)=34.5,\quad C=\overline{C_q},\qquad
 X=X_*+16hD_0+24hY_S-\overline{A_q}-zh(S+24).
$$
Only the first $73\,728$ cells are sampled. Drop spans
$S\ge73\,728$ and any other unwanted terms.

One word per site selects a cell class. Within each class
condition on the class labels and use Jensen again. Any feasible
path on the class means gives a lower estimate of the conditional
mean of $X_*$. For each retained observation $i$ take
$x_i\le E[X\mid\text{classes}]$ and
$r_i\le E[R\mid\text{classes}]\le r_i^+$. With particle weight
$w_i$ including span subsampling, choose
$$
 a_i\le\log w_i+(S+1)\ell(v_0)-v_0r_i^+ .
$$
Our batch statistic at a fixed tilt is
$$
 Y_b(\beta,v)=17 e^{D(v-1-\log v)+C\beta^2/v}
       \sum_{i\in b}e^{a_i+\beta x_i+v r_i}.
$$

**Sampling weights.** Start each particle with mass $1/48$.
At each site apply a fixed word permutation for each particle
to one fresh uniform word. The code uses exclusive-or masks.
Only the marginal conditional law of each particle matters
for the expected weighted sum. After every 64 cells except
the final block, split $48\cdot65536$ consecutive integer
positions into 48 intervals based on current particle scores.
Use successive points $U+j\cdot65536$ for $0\le j<48$
with one fresh uniform word $U$. Each point gives one copy
of the particle whose interval contains it. The expected
number of copies of a particle is its interval length
divided by $65536$, say $\mu$. Divide its mass by $\mu$
on each copy. An interval of length zero drops that particle.
Thus the conditional expected weighted sum of any nonnegative
function of histories cannot increase. Induction, alternating
these resamplings and fresh cell draws, bounds the expected
weighted sum at a given span by the expectation under
independent cell classes.

Once per batch, take a separate uniform residue $J$ modulo
128 from a fresh word. For particle slot $j$ retain only
spans with $S+J+17j=0\bmod 128$ and multiply their masses
by 128. The particle updates do not use $J$. This preserves
the expected sum. Further discards can only decrease it.
Hence $E Y_b(\beta,v)\le \rho(T^{[k]})$ for every fixed tilt.

**Removing both tilt parameters.** At any fixed null witness
the product of the 40 independent batch statistics has
expectation at most one. It suffices to lower bound the log
product simultaneously over the two parameters. Markov's
inequality at that one witness and a union bound over the
1536 nulls then prove the error guarantee. No independence
between group sizes is needed.

Choose any probability law $\alpha_b$ on each batch's
observations, even after seeing all batches. Let $\bar x,\bar r$
be the means of $x_i,r_i$ under these laws averaged over batches
and let $L$ be the average of
$E_{\alpha_b}a_i+\operatorname{entropy}(\alpha_b)$.
By Jensen the log product divided by 40 is at least
$$
 \log17+L+\beta\bar x+v\bar r+D(v-1-\log v)+C\beta^2/v .
$$
Minimise first over $\beta>0$ and then $v>0$. For
$T=\bar r-\min(\bar x,0)^2/(4C)>-D$ this gives
$$
 \log17+L+D\log(1+T/D).
$$
The program uses floating point to choose intervals, discard
terms and suggest nonnegative integer weights for $\alpha_b$.
The bound applies to every such choice. It normalises the
integer weights exactly and rounds the bound down, including
$L,\bar x,\bar r,C$.

**Finding feasible paths quickly.** On the class means, offer
an extra reward $\lambda$ per bin, for $\lambda$ equal to
$5/16$ times each integer from $-3$ through 3. Compute the
best rewarded score $U_\lambda(S)$ and its count $c_\lambda(S)$
without prescribing the count. An exact count match gives
$U_\lambda(S)-\lambda n$. To obtain more matches, for two
consecutive rewards $\sigma<\lambda$ replace a prefix of a
winning $\lambda$ path ending at a cut $j$ with a winning
$\sigma$ path to $j$. This saves $g=c_\lambda(j)-c_\sigma(j)$
bins and loses
$$
 U_\lambda(j)-U_\sigma(j)-(\lambda-\sigma)c_\sigma(j)
$$
in rewarded score. For each $0\le g<64$ carry forward the
least such loss on the chosen predecessor path, also offering
a replacement at the current site. When $g=c_\lambda(S)-n$,
deduct that loss and $\lambda n$ from $U_\lambda(S)$.
The counts increase weakly with the reward, as follows by
adding the two optimality inequalities. Each candidate uses
exactly $n$ bins. Missing candidates
simply give no credit.

**Arithmetic.** Use 256 equal-probability intervals each for
the independent Maxwell radius $l=(D_i+Y_i)\sqrt{v_0/h}$ and
uniform fraction $D_i/(D_i+Y_i)$. For $j=1,2$ the tail
moment $E[l^j1_{l>x}]$ equals, respectively,
$$
 \sqrt{2/\pi}(2+x^2)e^{-x^2/2},\qquad
 3\Pr(l>x)+\sqrt{2/\pi}x^3e^{-x^2/2}.
$$
The driver brackets all interior quantiles on the grid of
step $2^{-64}$ by rational bisection. For the exponential and
the Maxwell distribution function integrate or evaluate
the first 90 terms of the exponential series on $[0,4]$,
bounding the remainder by the first omitted term.
At scale $B=2^{30}$ the driver verifies integer lower bounds
within two units for class means of $h(D_i+Y_i)$ and
$(3-l^2/v_0)/2$. Splitting the former by the conditional
uniform mean and rounding down gives lower bounds within
three units each for $hD_i,hY_i$. Cut coefficients are
positive. Continuation coefficients on $h(Y_i-D_i)$ have
absolute value at most 32, so deducting $96(S+1)$ units
suffices for a whole path. Round cubic costs up.

For an integer $1\le x\le2^{54}$ put
$j=\lfloor\log_2 x\rfloor$, $t=(x-2^j)/(x+2^j)$.
At scale $2^{48}$ the logarithm routine rounds down
$j\log2+2\sum_{k=1,3,\ldots,39}t^k/k$.
The floor for $\log 2$ is $195103586505167$, also checked by
the same series at $1/3$. The tail costs less than one unit.
Rounding $t$ and each successive power down costs at most
three units per power by induction since $t\le1/3$.
Including the integer divisions and $j\log2$, adding 256
units gives an upper bound. The driver enables integer
overflow checks and treats a failed check as nonrejection.

#### A sharper statistical test at seven bins

**Simulation.** The validation gives $z_7\ge1.2365$ at
familywise error level $10^{-12}$. At $1.2365$ the lower
log product rounded down was $30.066167$ against the
cutoff 28. At the next step $1.2370$ it was $25.821670$.
Nonrejection there gives no upper bound.
It gives no lower bound on $P_G$. The guarantee assumes
independent uniform input bits. An independent AI agent
reviewed the derivation and code. No human has read this.

Use $k=7$, $m=16$, $d=1.9$ and the 40 candidate values of
$z$ from $1.2205$ through $1.2400$ in steps of $0.0005$.
For each $z$ the null is that
$\rho(T^{[7]})\le1$ for some $\beta,v>0$ at this $z$. As in the
[larger test](#testing-many-group-sizes-at-once), rejection excludes
every smaller budget by monotonicity. The following changes make
the statistical test effective much closer to the estimated
seven-bin root.

**Averaging over both endpoint durations.** Let $\pi$ be the law
on $16,\ldots,32$ specified by the integer frequencies in the
[checker](../sim/homogeneous/check-seven.cpp). For the matrix at
any fixed tilt, the positive right eigenvector and Jensen give
$$
 \log\rho(T^{[7]})\ge H(\pi)+\sum_{p,q}\pi_p\pi_q
                                     \log T^{[7]}_{pq}.
$$
The log eigenvector terms cancel. Each entry sums over the same
spans $S$ of the first six bins, integrating the same first
$S+1$ cells after integrating the final $q-1$ cells. Hölder
therefore bounds the product of entries to these powers below
by the integral of the corresponding product of integrands.
This step uses counting measure on $S$. With bars denoting
averages under $\pi$, the result is
$$
 \rho(T^{[7]})\ge e^{H(\pi)+D(v-1-\log v)+C\beta^2/v}
 \sum_S E_{v_0}e^{(S+1)\ell(v_0)+(v-v_0)R+\beta X},
$$
where $D=3(\bar q-1)/2$, $C=\overline{C_q}$, $v_0=1.073$ and
$$
 X=X_*+\bar q h(D_0+Y_S)-\overline{A_q}-zh(S+\bar q).
$$
Here $X_*$ is the [maximum score of the first part](#integrating-all-splits-on-the-same-cells)
and $R$ counts cells $0,\ldots,S$. As before, condition on
equal-probability classes and apply Jensen. Use 256 intervals
for the Maxwell radius and 64 for the drop fraction, so every
class has mass $1/Q$ with $Q=16384$.

**Sampling from a mixture of paths.** Draw a tuple of six
durations, then draw independent cell classes given that tuple.
Write $\nu(S,c)$ for the resulting joint probability of span
$S$ and class list $c$, forgetting the tuple. In the preceding
integral replace the counting and class measures by expectation
under $\nu$ and multiply by
$$
 1/[Q^{S+1}\nu(S,c)].
$$
We need an **upper** bound on the denominator. It must count
every latent tuple giving the observed span. The following
calculation avoids enumerating them.

Use the same scale $2^{30}$, downward representatives $d_i,y_i$
of conditional mean $hD_i,hY_i$ and upward rounded costs
$\widehat A_q$ as in the larger test. Let $\widehat X_\gamma$
be the resulting score of a path $\gamma$ with six bins.
In particular
$$
 E[X_*\mid c]\ge\max_\gamma\widehat X_\gamma-
                         96(S+1)2^{-30}.
$$
For the proposal fix $b=25/32$ and the two outside durations
to 21. At a cut from $p$ to $q$ the score coefficients on
$d_i,y_i$ are $(p,q)$. On a continuation at age $j$ in
a bin of duration $q$ they are $(2j-q,q-2j)$.
Write $g_\alpha(c_i)$ for the chosen probability of a class
at coefficients $\alpha$. For each coefficient pair take
an upper bound
$$
 b_\alpha\ge\max_{c_i}\big\{\log[Q g_\alpha(c_i)]
                            -b\,\alpha\cdot(d_i,y_i)\big\}.
$$
Put $\kappa=-7/64$. With $n$ bins still to choose and preceding
duration $p$, write $P_n(q\mid p)$ for the proposal probability
of the next duration. Compute
$$
\begin{aligned}
 B_0(p)&=b_{(p,21)},\\
 B_n(p)&=\max_q \big\{\log P_n(q\mid p)+B_{n-1}(q)
       +b_{(p,q)}+\sum_{j=1}^{q-1}b_{(2j-q,q-2j)}
       +b\widehat A_q-\kappa q\big\}.
\end{aligned}
$$
Adding these bounds on a path and summing over paths gives
$$
 \log[Q^{S+1}\nu(S,c)]
 \le B_6(21)+\kappa S+21b(d_0+y_S)
               +\log\sum_\gamma e^{b\widehat X_\gamma}.
$$
The last sum is a second recursion alongside the maximum.
The two recursions operate on exactly the same classes. The
class probabilities approximate exponential tilting. At each
duration choice the probabilities approximately equalise the
terms inside the maximum. Only the resulting integer interval
lengths out of $2^{40}$ enter the bounds.

**One batch.** Use 96 marginal draws from this proposal. The
batch statistic is the sample average of the displayed
integrand times the prefactor and reciprocal density, using
the stated lower bounds. Its expectation under uniform words
is at most $\rho(T^{[7]})$ at any fixed tilt. For each draw use
the notation $a_i,x_i,r_i$ of the
[larger test](#testing-many-group-sizes-at-once), taking
$\log w_i$ to be $-\log 96$ less the upper log density.
The same minimisation with a single batch gives a lower bound
$$
 J=H(\pi)+L+D\log(1+T/D)
$$
on the log batch statistic simultaneously over $\beta,v>0$.
The empirical law in $L$ and $T$ may depend on all the draws
of that batch. Every such choice is valid. Use the factor
$f=\exp(\min(1,J))$, taking zero on failure.

**Short seed.** Each draw uses 199 words of 40 bits. Six
choose durations and the remaining 193 suffice for every
possible span. The 96 draws use the same words with distinct
fixed exclusive-or masks. They need only the correct marginal
law. To obtain 640 batches start with a uniform vector of 199
coordinates in the field of order $p=2^{61}-1$. Between batches
add $a(1,b',\ldots,(b')^{198})$ with fresh uniform field
elements $a,b'$. At each batch use the low 40 bits of each
coordinate. Their joint mass relative to independent uniform
words is at most $(1+1/p)^{199}$, since $2^{40}$ divides
$p+1$. Thus for a fixed null witness the expected batch statistic
under a uniform field vector is at most this quantity.

**All thresholds at once.** If any null is true, take a single
fixed witness at the smallest such $z$. Let $g$ be the batch
statistic at this witness, capped at $e$. Every factor for any
true null is at most $g$ on the same field vector. Indeed the
proposal stays fixed throughout the grid and the batch
statistic at a fixed tilt decreases with $z$. The checker
rounds $h(S+\bar q)/2000$ up at scale $2^{30}$ and uses
the resulting cost for every step, preserving this inequality.
This comparison does not require the optimised lower bounds
themselves to be monotone.

As in the [continuous count test](#a-statistical-test-for-continuous-cuts),
each nonconstant Fourier character survives averaging over $a$
only at roots of a nonzero polynomial in $b'$ of degree at most
198. The transition minus averaging has operator norm at most
$198/p$. Sandwiching the transition between multiplications by
$\sqrt g$ gives norm at most $(1+1/p)^{199}+3\cdot198/p$, since
$g\le e<3$. The expected product of the 640 values of $g$ is at most
this bound to the power 640. By Markov, the probability of any
false rejection is below $10^{-12}$ when each test rejects for
a log product above 28. Report the largest rejected $z$.

**Arithmetic and replay.** Use the integer log bounds of the
larger test. In the logarithm of a sum of two exponentials, the
correction to the larger argument is $\log(1+e^{-\delta})$ for
gap $\delta$. Round the gap down to $j/M$, $M=2^{14}$, capped
at 24. Upper bound $e^{-j/M}$ by $(M/(M+1))^j$, rounding up
after each multiplication at scale $2^{48}$. All uses of
floating point merely select integer interval lengths or
empirical weights.

The protocol and programs were fixed after synthetic
pilots in commit `e2796d4d`. The fresh seed came from one call to
`os.urandom`. Do not draw a second seed on failure. Run
~~~
python3 oracle/sim/homogeneous/check-seven.py
~~~
The [driver](../sim/homogeneous/check-seven.py) reads one
[seed](../sim/homogeneous/local-seven-seed.bin) of 11,816 bytes.
For each of $199+2\cdot639$ little-endian 64-bit words take
the low 61 bits. A word equal to $p$ or any failed check gives
nonrejection. Conditional on all words being admissible they
are independent uniform field elements. Running with `--pilot`
uses a fixed synthetic input instead and has no confidence
interpretation.

#### An upper confidence endpoint for seven bins

**Simulation.** The following one-sided protocol tests
the upper threshold $1.247$. The two seven-bin tests together
have error probability below $10^{-12}$ under the independent
uniform bit model. An independent AI agent reviewed the
derivation and the program. No human has read this.

**Fixed parameters.** Take $m=16,d=1.9,\beta=25/32,v=1.073$
and $z=1.247$. Use the positive vector $u$ in the
[checker](../sim/homogeneous/check-seven-upper.cpp), with
$u_{16}=1$ and $u_p\ge1$. The null is that some
$V_p=(T^{[7]}u)_p/u_p\ge1$. If all rows pass we reject this
null. Then the spectral radius is below one, which by
continuity gives $z_7<1.247$.

**Row integral.** Integrate the last $q-1$ cells as
[before](#integrating-all-splits-on-the-same-cells). Sum over
all possible spans $S$ of the first six bins and final
durations $q$. Put $t=\beta\sqrt{h^3/v}$. On each cell
$0,\ldots,S$ use standard coordinates $x,y\ge0$ with density
$K(x+y)e^{-(x+y)^2/2}$ where $K=\sqrt{2/\pi}$.
Take the maximum over all six-bin paths $\gamma$ of span $S$
of the following integrands, and integrate against these cells.

* Each duration $r$, including the last, contributes
  $F_r=\exp(r\ell(v)-\beta(A_r+zhr))$.
* Each cell contributes $\exp(t(ax+by))$. The coefficients are
  the adjacent durations at cuts, including $(p,r_1)$ and
  $(r_6,q)$. At age $j$ inside a prefix bin of duration $r$
  they are $(2j-r,r-2j)$.
* Multiply by $(u_q/u_p)\exp(\beta^2 C_q/v)$.

**Lattice domination.** Split the quadrant into squares of
side $\delta=2^{-15}$. Use midpoints $X,Y$, with
$X+Y=l=m'\delta$, for $1\le m'\le10/\delta$.
The remaining region has $x+y\ge10$. Use
$\tau=4142386/2^{27}$, so $0\le\tau-t<2^{-27}$.
The mass of each retained square is at most
$$
 H_{m'}=K\,m'\delta^3\exp(-l^2/2+50\delta^2).
$$
Indeed for uniform coordinates in the square put $w=x+y-l$.
Discard $e^{-w^2/2}$, then use the negative covariance of
$l+w$ with $e^{-lw}$ and
$E e^{-lw}\le e^{l^2\delta^2/2}$.
For every path the cell exponential on the square is at most
$$
 \exp(\tau(aX+bY)+32\tau\delta+320/2^{27}).
$$
Write $G_{ab}(X,Y)$ for this bound times $H_{m'}$.
Round $\beta A_r$ down in $F_r$ at scale $2^{43}$, giving
$\widehat F_r$. The pathwise bound on the exponentials is pointwise. The
base density is common to all paths. Thus on a product of
squares we can take the maximum of the lattice terms even
when the winning path changes within that product.

**Drawing squares.** For each coefficient pair the program
constructs a probability law $P_{ab}$ and a constant $M_{ab}$
with $G_{ab}\le M_{ab}P_{ab}$ on every square. For a list of
integer lengths with sum $W\le N$, select the index containing
$\lfloor UW/N\rfloor$ for uniform $U=0,\ldots,N-1$. An index
of length $w$ has probability at least $(w-1)/W$.

Let $A=\max(a,b)$ and $D=|a-b|$. Index the coordinate with
smaller coefficient by $j=0,\ldots,m'-1$, breaking ties in
a fixed order. Then $aX+bY=A l-D(j+1/2)\delta$. Choose
integer lengths
$$
 w_j\ge1+2^{28}e^{-\tau D j\delta},\qquad
 R_{m'}\ge1+2^{43}m'\delta^3 e^{-l^2/2+\tau A l}
                      \sum_{j<m'} w_j/2^{28}.
$$
Draw $m'$ with lengths $R_{m'}$, then $j$ with the first
$m'$ lengths $w_j$. The probability bound twice gives the
desired domination with
$$
 M_{ab}=K\exp(50\delta^2+32\tau\delta+320/2^{27})
                       \sum_{m'} R_{m'}/2^{43}.
$$

**Drawing durations.** Start with outside duration 32 for
every row. With $n$ durations left and preceding duration $a$,
let $P_n(r\mid a)$ be the next-duration probability.
Write $L_n(a)$ for an upper bound given recursively by
$$
 \max_r\frac{M_{ar}\widehat F_r}{P_n(r\mid a)}
 \begin{cases}
 u_r\exp(\beta^2 C_r/v), & n=1,\\
 L_{n-1}(r)\prod_{j=1}^{r-1}M_{2j-r,r-2j},& n>1.
 \end{cases}
$$
Floating point chooses integer lengths aiming to equalise
these terms. The integer lower probability bound suffices
for the recursion. The program checks $L=L_7(32)<120$.

Draw seven durations and the squares at their coefficients.
For each outcome let $W_\gamma$ be the lattice term above at
$p=32$ **before division by** $u_{32}$, for a possible
prefix path $\gamma$, retaining the sampled $S,q$ and
squares. Each such term is at most $L$
times the probability of that exact path, final duration and
squares. Sum over these paths before taking the ratio
$$
 A_*=\frac{\max_\gamma W_\gamma}{\sum_\gamma W_\gamma}.
$$
The common factors cancel. In particular keep the
duration cost $-\beta zhr$ exact here since its sum is
fixed. The program rounds this cost upwards only in
the envelope calculation. Compute the maximum and sum by the
two prefix recursions, now rounding the sum down. Hence the
retained part of $V_p$ is at most $E Z_p$, where
$$
 Z_p=L\,A_*\,e^{(p-32)\tau X_0}/u_p,\qquad 0\le Z_p<120 .
$$
Here $X_0$ is the first drop midpoint. The change of row is
exact on the lattice.

**Tail.** For any coefficient pair, the tilted cell integral
is at least one by Jensen. Its discarded part is at most
$$
 K\int_{10}^\infty l^2 e^{-l^2/2+l}\,dl
 \le e^{-40}\int_0^\infty (10+x)^2e^{-9x}\,dx <10^{-15}.
$$
For any path the fraction discarded is at most
$\epsilon=193\cdot10^{-15}$. Sum over paths to bound the
discarded part of the maximum. The sum of retained path
integrals at row 32 before division by $u_{32}$ is at most $L$
by the same domination.
The other rows have smaller incoming coefficient and
$u_p\ge1$. Thus
$V_p\le E Z_p+L\epsilon/(1-\epsilon)<E Z_p+10^{-9}$.

**A short seed for an upper test.** Suppose some $V_p\ge1$
and fix one such row. Put $\mu=1-10^{-9}$ and
$f=1+(\mu-Z_p)/120$. Each computed factor is bounded above by
this positive function and rounds down in the log domain. Use a group of 96 draws with six-wise
independence. For a bound on the expected product replace
$Z_p$ throughout by $\mu Z_p/E Z_p$. This can only increase
the product. Factoring out $1+\mu/120$ from each new factor
leaves one minus a variable in $[0,1]$ with mean
$\mu/(120+\mu)$. The degree-six Bonferroni upper bound for the
product has the same expectation as under independence.
Under independence the full product, including the constant,
has expectation one. The degree-seven lower bound therefore
gives the following bounds for the original group product $g$.
$$
 0\le g\le(121/120)^{96}<9/4,\qquad
 E g\le1+(121/120)^{96}{96\choose7}/120^7<1.000074.
$$

Take the field of prime order $P=2^{24}-3$. Each draw needs
seven words for durations and two words per cell, at most
393 words. Pair field elements to give uniform words of
range $N=P^2$. For each of the 786 field coordinates take
a uniform independent polynomial of degree at most five and
evaluate it at $0,\ldots,95$. Interpolation gives the required
six-wise independence. The vector of coefficients has
dimension 4716. Start it uniformly, and between groups add
$a(1,b,\ldots,b^{4715})$ with fresh uniform field elements
$a,b$.

As in the [lower test](#a-sharper-statistical-test-at-seven-bins),
the transition $T$ has all nonconstant Fourier eigenvalues
in $[0,\lambda]$ for $\lambda=4715/P<0.000282$. With $\Pi$
denoting averaging,
$0\le T\le(1-\lambda)\Pi+\lambda I$ as quadratic forms.
Thus the operator sandwiched between multiplications by
$\sqrt g$ has norm at most
$(1-\lambda)E g+\lambda\sup g<1.000074+0.000282(5/4)$.
Bounding the two end vectors as well, the expected product
over 2400 groups is below $e^{1.024}$. Reject only if every
row's log product lower bound exceeds 30. Markov at the fixed
witness row bounds the chance of false rejection by
$e^{1.024-30}<2.61\cdot10^{-13}$. The lower test's bound
before rounding is below $6.92\cdot10^{-13}$, giving the
claimed joint guarantee by addition.

**Arithmetic.** Use the previous integer logarithm bounds
with scale $2^{52}$, the floor $3121657384082679$ for
$2^{52}\log2$, and arguments up to $2^{58}$. The same
256-unit allowance suffices. Use $K<0.797884561$ from $\pi>3.141592653$. For
$|x|\le10^{-3}$ bound $e^x$ above by
$1+x+x^2/2+\max(x,0)^3$. At scale $2^{56}$ round up the
initial ratios and each multiplication in the geometric
sequence for $w_j$ and the sequence for $R_{m'}$ with
successive ratios
$\exp(\tau A\delta-(m'-1/2)\delta^2)$.
For log-sum-exp round the gap up to $j/2^{16}$, use
$(1-2^{-16})^j$ rounded down after each multiplication
to bound the negative exponential below, and omit the
correction at gaps above 20. For $Z_p$ increase exponents
below $-20$ to $-20$, reduce by $2^{20}$ and square 20 times
with upward rounding. Only the choice of integer interval
lengths and the optional printed diagnostic use floating point.

**Replay.** The protocol was fixed in commit `ca04fab0`
before drawing 28,734 fresh bytes in one call to
`os.urandom`. Read little-endian triples
and skip values at least $P$. Conditional on enough accepted
values, these are independent uniform field elements.
Any failure counts as a nonrejection. Do not redraw. The optional synthetic
pilot has no confidence interpretation.

Run the [driver](../sim/homogeneous/check-seven-upper.py) on
the [fixed seed](../sim/homogeneous/local-seven-upper-seed.bin) with

~~~
python3 oracle/sim/homogeneous/check-seven-upper.py
~~~

#### Direct confidence bound for the upper pressure

**Result (Simulation).** At $d=1.9,m=16$ the one-sided
upper confidence endpoint for $P_G$ is $0.867190$ at
error level $10^{-12}$. This clears the proposed
$0.872$ budget under the independent uniform bit model.
The validation used $104\,483\,030$ bits. There were
87 tail or residual cells. The conditional score bound
per unit length rounded up to $0.847465$, before adding
the boundary charge $160/(Nh)$ and sampling margin $0.0195$.
Replay the [stored sample](../sim/homogeneous/local-pressure-seed.bin)
with `python3 oracle/sim/homogeneous/check-pressure-confidence.py`.
The deterministic inequality remains open.

**Protocol.** At $d=1.9,m=16$
test $P_G\ge0.872$ at one-sided error level $10^{-12}$.
The [driver](../sim/homogeneous/check-pressure-confidence.py)
and [integer calculation](../sim/homogeneous/check-pressure-confidence.cpp)
were fixed in commit `afa49518` before drawing the validation bits.
Use one fresh file of $14\,000\,000$ bytes from
`os.urandom`, read most significant bit first in each
byte. Assume the bits are independent and uniform.
Take $N=6\,000\,000$ cells and exponential parameter 20.
Reject only if the upper endpoint returned by this pair
of programs is strictly below $0.872$. A failure to
finish, including exhaustion of the bits, is a nonrejection.
Do not draw another file. The pilot used a separate
pseudorandom stream. An independent AI agent reviewed the
protocol and code. No human has read this.

**Why the upper endpoint works.** Write $V_N$ for the
maximum complete $G$ score on the $N$ cells with any
first site from 0 through 31 and any final site from
$N-32$ through $N-1$. Here the score is centered as
in the [duration matrix](#a-matrix-using-only-the-previous-duration),
without a fictitious incoming duration, and with the
last incoming drop included. We have
$$
 P_G\le (E V_N+160)/(Nh).
$$
Indeed split a long path into blocks of $N$ sites.
At each boundary $b$, including the final endpoint,
remove the edge $i<b\le j$. This leaves a path in
the specified strips of each block. The discarded score
at that boundary is at most $2d$ times the sum of the
physical drops and rises over sites $b-32,\ldots,b+31$.
Extend the Brownian path past the last site if necessary.
The expected sum times $2d$ is at most $2d\cdot64\sqrt{3h}<160$.
This argument allows arbitrary dependence of the crossing
edge on the cells. Divide by the length and take the limit.

The squared Lipschitz constant of $V_N$ in the
Cameron–Martin norm is at most $L^2=h^3(342N+1024)$.
Indeed with the factor $h^3$ removed the continuations
of a bin of duration $q$ contribute $f(q)=q(q-1)(q-2)/3$.
A shared cut contributes at most $\max(p,q)^2$ by the
same minimum representation as in the
[group concentration bound](#keeping-the-best-split-inside-each-group).
Close the duration list in a cycle. The driver checks
$$
 f(p)+f(q)+2\max(p,q)^2\le342(p+q)
$$
for all pairs. Sum over the cycle and halve. Replacing
the artificial shared cut by the two true endpoints adds
at most $\min(p,q)^2\le1024$.

For any sampled classes $\mathcal C$, including randomized
ones, Jensen and Gaussian concentration give
$$
 \Pr\{E V_N>E[V_N\mid\mathcal C]+0.0195Nh\}
 \le\exp[-(0.0195Nh)^2/(2L^2)]< e^{-28}<10^{-12}.
$$
Indeed apply Jensen to the conditional expectation inside
the negative exponential moment. It remains to compute
a pathwise upper bound on $E[V_N\mid\mathcal C]$.

**Sampling the classes exactly.** In each cell write
$D=\sqrt h\,lU,\ Y=\sqrt h\,l(1-U)$, where $l$ has the
unit Maxwell law and $U$ is independent uniform. Use
intervals of width $1/64$ for $l$ on $[0,5)$ and one
tail interval. Within each interval allocate a mass
of the form $a/2^{40}$ no larger than its probability,
using an independent thinning coin conditional on the
interval. Give all leftover mass a separate class.
This construction leaves the conditional radial law
in each retained interval unchanged. The residual class
has a mixture of the original interval laws.
The driver bounds the probabilities and the first
moments by integrating the first 120 terms of the
exponential series as in the
[group test](#testing-many-group-sizes-at-once).
It verifies a conditional mean radius at most six
on every interval.

The integer sampler locates an interval in a partition
of $2^{40}$ equally likely outcomes. It reads just the
prefix of bits that decides the interval. The unused
bits stay independent and uniform. Use further bits to
choose a dyadic interval for $U$, with width $w$ such
that $2w\sup(l\wedge 5)\le1/64$ on the selected class,
except on the residual class where no split is needed.
Repeat independently. One can first take an infinite
stream of bits. Returning no rejection if the given
file runs out cannot increase the error probability.

**Charging for variation within a class.** Clip the tail
at five and set the radius to zero on the residual
class. At either type of cell the loss in conditional
expected maximum is at most $32h^{3/2}\cdot6<10$, since
every list's score changes by at most $32h^{3/2}$ times
the absolute radial change. Charge 10 for each such cell.

On the modified data use a fixed list and an exponential
parameter $t=20$. In each cell with maximum absolute
coefficient $a$ in sites, changing the radius alone
changes the score by at most $ah^{3/2}/64$. The same
holds for the uniform fraction by the choice of $w$.
The two are conditionally independent. The bounded
differences exponential inequality therefore adds at
most $t h^3 a^2/(4\cdot64^2)$ to the conditional mean
score in its log moment divided by $t$. Bounding a
shared cut by $p^2+q^2$ in this calculation gives a
total charge bounded by the sum over durations of
$$
 t h^3 q(q+1)(q+2)/(12\cdot64^2).
$$
The mean score uses the class means of $hD,hY$. The
driver verifies the mean of the scaled radius within
one unit of $2^{-28}$, before multiplication by the
midpoint of the fraction interval. The resulting two
coordinates each have error at most two units. Add
128 units per site for this rounding.

For each list let $A$ be its score on the rounded
means plus the charges depending on its durations.
By Jensen and bounding the exponential of the maximum
by the sum of exponentials, an upper bound is
$$
 \frac1t\log\sum_{\rm lists}\exp(t A)
 +128N\,2^{-28}+10\,\#\{\text{tail or residual cells}\}.
$$
The recurrence at a site sums all permitted last
edges and also offers an empty path at each permitted
start. Finally sum over the allowed terminal sites.
Round the net cubic penalty down. For summing log
weights use the larger score plus
$t^{-1}\log(1+\exp(-t|\mathrm{difference}|))$. Round the
argument $t|\mathrm{difference}|$ down to a multiple of
$1/1024$, capping it at 24. The driver bounds the decay
factor by the reciprocal of a positive cubic Taylor
sum and rounds upwards. For $\log(1+x)$ it uses the
series in $x/(2+x)$ through order 39, with the tail
bounded at the true argument, at most $1/3$. Each
table entry is rounded up. The C++ evaluator uses
integer overflow checks.

**Implication for the groups (Simulation).** At the same
error level all $k\ge4\,000\,000$ satisfy $z_k<0.872$.
This uses the same sample. Indeed, for the half-open
group convention with a specified initial duration,
the squared Lipschitz constant is at most $342h^3s$
on $s$ sites. Count each starting cut with its bin and
use $f(q)+32^2\le342q$ for $16\le q\le32$. Apply the
[concentration argument](#keeping-the-best-split-inside-each-group)
with $v=1$, $\eta=0.00481$, $\beta=\eta/(342h^2)$ and
$\gamma=\eta^2/(684h^2)$. If $P_G\le0.867190$, the
row ratios at $z=0.872$ are at most
$$
 \sum_{s\ge16k} 17 e^{-\gamma sh}
 =\frac{17e^{-\gamma kd}}{1-e^{-\gamma h}}<0.723.
$$
At $k=4\,000\,000$ use the exponential series through
order 40 in the numerator's reciprocal and
$e^{\gamma h}\ge1+\gamma h$ in the denominator.
Strictness persists at slightly smaller $z$.

Together with the [group exclusions](#testing-many-group-sizes-at-once)
this places the first passing size between 3,073 and
4,000,000 at simultaneous error level $2\cdot10^{-12}$.
The union bound requires no independence between the two
tests. This interval makes no assertion of monotonicity
between consecutive group sizes.

#### A lower confidence bound for the continuous score

**Result (Simulation).** At $d=1.9$ the lower test gives
$P_0>1.701864$ at error level $10^{-12}$ for the unperturbed
continuous pressure. Combining this with the
[upper test](#direct-confidence-bound-for-the-upper-pressure)
gives the one-sided result
$$
 R(1.9,0)>1.701864-0.867190-(19/160)^2/6>0.832323>r_*
$$
at combined error level $2\cdot10^{-12}$ under the independent
uniform bit model. The [loss sample](#refine-only-the-affordable-continuations)
gives a larger endpoint by another method. The interest here
is that the two pressures work separately. Neither the
deterministic inequality nor a uniform comparison follows.

By [(EX)](#measuring-what-one-extra-interval-contributes)
and the rounding argument in
[(MC)](#a-one-sided-test-using-the-minimum-in-each-cell),
$$
 R(d,0)\ \ge\ P_0-P_G-h^2/6,\qquad h=19/160 .
$$
For this comparison we can test $P_0$ directly. It suffices
to exhibit scores on admissible continuous partitions between
deterministic endpoints. This procedure does not test $P_F$.

**Protocol.** Use $N=16\,384$, $T=Nh$, 20 independent batches, $M=1536$
paths per batch and $\lambda=700$. For each $z$ from 1.68
through 1.72 in steps of $10^{-6}$, reject $P_0\le z$ only
if the product of the factors below exceeds $10^{12}$.
Report the largest rejection, if any. Under the independent
uniform bit model the probability of any false rejection
is at most $10^{-12}$. After fixing the
[driver](../sim/homogeneous/check-lower-confidence.py) and
[integer calculation](../sim/homogeneous/check-lower-confidence.cpp)
using synthetic pilots in commit `6352c1a1`, the validation
took one fresh [seed](../sim/homogeneous/local-lower-seed.bin)
of 2,621,480 bytes in one call to `os.urandom`. Any failure gives
nonrejection. Do not draw another seed. An independent
AI agent reviewed the proof and code. No human has read this.

**Replay.** The 20 batch scores average at least 1.706124.
At the reported endpoint the product rounded down is
1,005,777,338,675. Even replacing each batch score by its
printed floor in millionths gives a product above
1,002,588,876,151. At 1.701865 the product using the original
scores rounds up to 998,675,011,953. Replay the fixed file using

~~~sh
uv run oracle/sim/homogeneous/check-lower-confidence.py
~~~

**A variance bound on the true optimum.** Write $U$ for the
continuous optimum on $[0,T]$ after adding the common term
$2h\sum_{i=1}^N W(ih)$ of mean zero. Superadditivity
gives $EU/T\le P_0$. If $P_0\le1.72$ then
$$
 \operatorname{Var} U \le 18T .
$$
To see this, restrict to widths in $[d,2d]$ by splitting
overlong bins. First maximise over a finite deterministic
family of such partitions. For each list write the score
as $X-Y+J$ where $X=\sum (\Delta W)^2/l$, $Y=\sum l^3/12$,
$l$ denotes bin length and $J$ is linear in the path,
including the common term. On a winner $EJ\ge0$, since
using this same list on $-W$ changes its value by $-2J$
and the two maxima have equal means. Thus
$$
 E(X+Y)\le (1.72+2d^2/3)T .
$$
In independent standard normal coordinates on the combined
mesh the squared gradient norm of the maximum is almost
everywhere
$$
 4\int_0^T (c(t)-h\lfloor t/h\rfloor)^2\,dt,
$$
where the winning level on a bin is its midpoint plus
$\Delta W/l$. Indeed differentiating in a normalised
increment of mesh length $w$ gives the displayed
difference times $2\sqrt w$. Also
$\int_0^T(c(t)-t)^2\,dt=X+Y$.
Gaussian Poincaré and the triangle inequality in $L^2$
therefore bound the variance by
$4T(\sqrt{1.72+2d^2/3}+h/\sqrt3)^2<18T$.
Take increasing finite families dense for each feasible
count. Continuity and domination by a constant depending on
$T,d$ times $1+\sup_{[0,T]}|W|^2$ give the result.

**From cells to a lower score.** Use independent cell classes.
For a class list $\mathcal C$ let $L$ be the computed lower
score divided by $T$. We need only
$$
 L\le L^*=E[U\mid\mathcal C]/T .
$$
Use the minimum of each interior cell as a possible cut.
The [cell representation](#a-one-sided-test-using-the-minimum-in-each-cell)
gives independent angles uniform on $[0,\pi/2]$ and pairs of
independent standard Rayleigh variables. With angle $a$ the
fractional time of the minimum is $u=\sin^2 a$, and the drop
and rise are the two Rayleigh variables times $\sqrt h\sin a$
and $\sqrt h\cos a$. Use 1024 equal angle intervals and 2048
equal-probability classes of each Rayleigh variable. A word
of 32 bits selects these three indices from low to high.
At zero use $u_0=D_0=0$ and the entire first increment as
$Y_0$. At $N$ set $u_N=D_N=0$. Allow index gaps $17,\ldots,33$,
and gap 16 if the phase rank strictly increases, giving
both deterministic endpoints rank $-1$. These widths are
at least $d$ on every compatible path.

For a bin $i\to j=i+q$ choose a level $ih+h v$. As in
[(SC)](#reading-one-cell-at-a-time), optimising the
affine-in-noise score over levels recovers the continuous
score. Indeed sum the bin contributions
$$
 -\int_{ih+hu_i}^{jh+hu_j}(ih+hv-t)^2\,dt
 +2\int_{ih+hu_i}^{jh+hu_j}
       (ih+hv-h\lfloor t/h\rfloor)\,dW(t).
$$
The last integral means the finite sum of weighted increments,
also at these random endpoints. Completing the square on
each bin gives exactly the original score with the common term
after summation. For a lower bound optimise **after** taking
conditional means. In units of $1/A$, $A=8\cdot160^3$, write
$$
 K=Ah^3,\quad p_i=K E[u_i\mid\mathcal C],\quad
 r_i=K E[u_i^2\mid\mathcal C].
$$
Let $d_i,y_i$ be the conditional means of $AhD_i,AhY_i$
and $z_i=y_i-d_i$. Integrating and dropping cubic phase terms
that telescope to zero gives the quadratic $-av^2+bv+c$ with
$$
\begin{aligned}
 a&=qK+p_j-p_i,\\
 b&=q^2K+2qp_j+r_j-r_i+
        2\left(y_i+\sum_{l=1}^{q-1}z_{i+l}-d_j\right),\\
 c&=2qd_j-2\sum_{l=1}^{q-1}l z_{i+l}
       -q^3K/3-q^2p_j-qr_j.
\end{aligned}
$$
The maximum is $c+b^2/(4a)$. Sum the lower estimates of
these maxima by dynamic programming, requiring cuts at $0,N$.

**Rounding.** Python-FLINT encloses the angle integrals
by elementary antiderivatives. At a Rayleigh quantile $x$
with survival probability $t$, use
$E[R\,1_{R\ge x}]=xt+\sqrt{\pi/2}\operatorname{erfc}(x/\sqrt2)$.
The checker verifies lower integer values within one unit
for $p_i,r_i$. It multiplies the angular and scaled radial
means rounded down at scales $2^{25},2^{11}$ and divides
by $2^{36}$ rounding down. The product error before division
back to integer units, expressed at the final scale, is at
most $5Ah^{3/2}/2^{25}+2^{-11}<1$. Thus $d_i,y_i$ on
ordinary cells are rounded down with errors below two.
The increment error is below two in absolute value,
including at site zero. Use the resulting values in the
display, rounding $q^3K/3$ up. Increase $a$ by one,
decrease $|b|$ by $6q+5$ with a floor of zero, subtract
$3q^2+q$ from $c$ and round the gain down. These bounds
follow by summing the coefficient errors. The driver
enables signed overflow checks.

**Pairwise independence within a batch.** Use independent
uniform bit strings $A',B'$ of lengths $32N$ and $32N+16$
in each batch, most significant bit first. For each of
the first $M$ Gray codes $u$ starting at zero take the stream
$$
 S^u_i=A'_i\ \mathbin{\mathrm{xor}}\
             \bigoplus_{j:u_j=1} B'_{i+j},\qquad 0\le i<32N .
$$
The index $j$ counts bits from the low end of $u$.
Each pair of streams is independent and uniform. The
exclusive-or of the pair is uniform by the full row rank
of its map from $B'$ (use the first nonzero shift), and
the independent mask $A'$ makes either stream uniform
conditionally on $B'$.

**Decision rule.** With bars denoting the batch averages,
use factors
$$
 \frac{[1+\lambda(\bar L-z)]_+^2}
      {1+18\lambda^2/(MT)} .
$$
Under the null $E L^*\le z$. By total variance and pairwise
independence $\operatorname{Var}(\bar L^*)\le18/(MT)$.
The numerator is at most
$(1+\lambda(\bar L^*-E L^*))^2$. Hence each factor has mean
at most one. This argument needs no variance bound for the
rounded dynamic program. Independence of batches and Markov's
inequality give the claimed error at the smallest true null.
Monotonicity of the product in $z$ then covers the whole grid.

#### Ending a group at a prescribed distance

**Proposition (Paper).** One can keep the matrix size and the
number of terminal labels bounded as groups grow, at fixed $m,d$. Prescribe a
positive integer distance $L$ in sites. End each group at the first
cut at distance at least $L$ from its start. For the maximum $X_*$
of the first part of the group in the [same-cell integral](#integrating-all-splits-on-the-same-cells),
now allow every number of bins with the specified span $S$, including
the empty list of score zero for $S=0$. Write $U_S$ for this maximum,
leaving out infeasible spans. Put
$$
\begin{aligned}
 H^{(L)}_{pq}
 &=e^{(q-1)\ell(v)-\beta A_q+\theta^2 C_q}
   \sum_{\max(0,L-q)\le S<L}
   E\exp\big\{\beta[U_S+h(pD_0+qY_S)-zh(S+q)]\\
 &\hspace{52mm} +(v-1)R\big\}.
\end{aligned}
$$
The sum omits infeasible spans. Here $R$ uses the cells $0,\ldots,S$. The condition
$\rho(H^{(L)})\le1$ suffices for $P_G\le z$. The infimum
$z^{(L)}$ of such values satisfies
$$
 0\le z^{(L)}-P_G
 \le 2\sqrt{\frac{2d^2}{Lh}\log\!\left(\sum_{q=m}^{2m}q\right)}.
$$
An independent AI agent checked the argument.
No human has read this.

Indeed the stopping rule requires exactly $S<L\le S+q$.
Integrating the final $q-1$ cells gives the displayed formula.
For fixed labels $(S,q)$ the group has deterministic length
and its cells end before the next group's first cell. Every list
has a unique decomposition of this kind followed by a residual
list of fewer than $L$ sites. Thus the substochastic argument
for [fixed bin counts](#keeping-the-best-split-inside-each-group)
applies unchanged. At $v=1$ the same concentration argument
applies to the maximum over all allowed counts at the fixed
span. Its complete score still has expected value at most
$(S+q)hP_G$, and the same endpoint vector cancels the expected
incoming terms. Use the label count $\sum_{q=m}^{2m}q$ and the
minimum length $Lh$ in that argument, then minimise over $\beta$.

For $m=16$ there are at most 408 labels and 32 values of $S$.
On any one path the recursion for $U_S$ uses the previous 32
sites and takes time linear in $L$.

#### The leading constant for a prescribed distance

**Result (Paper).** At $d=1.9,m=16$ the distance test has
an exact first-order error. Write $B_s$ for the centred
complete optimum of [(SC)](#reading-one-cell-at-a-time)
for $G$ from site zero to site $s$. Include the incoming
drop at $s$ and omit the incoming term at zero. There
is no restriction on the number of bins. Write
$$
 R_s=\tfrac12\sum_{i=0}^{s-1}\left(3-(D_i+Y_i)^2/h\right).
$$
There is a positive definite matrix
$\Sigma=\lim_{s\to\infty}s^{-1}\operatorname{Cov}(B_s,R_s)$,
using the joint covariance matrix. Put
$$
 \sigma^2=\Sigma_{11}-\Sigma_{12}^2/\Sigma_{22},\qquad
 \Sigma_{22}=3/2.
$$
Then
$$
 \lim_{L\to\infty}\sqrt L\,(z^{(L)}-P_G)
 =\frac{\sigma}{h}\sqrt{2\log408}.
$$
The radial tilt removes exactly the variance from linear
regression on $R_s$ in this limit. An independent AI agent
checked the argument. No human has read this.

**A joint central limit theorem.** First,
$E B_s=shP_G+O(1)$. For the lower estimate force cuts at
all interior multiples of $s$ on a much longer span of
length $js$. At each such multiple retain existing cuts
16 to 47 sites on both sides and fill the two gaps to the
prescribed cut. This costs a bounded amount in expectation
per multiple by the cell bound in (SC). Divide by $j$ and
let it grow. The other inequality follows by superadditivity.

On an infinite stream partition the cells into independent
blocks of 160 cells. Use the whole blocks inside $[0,s)$.
With positive probability every unrestricted optimum crossing a whole
block must cut at its centre, at offset 80, with duration 32
immediately before and after. Indeed bound all noncentral
drops and rises by one in standard units. At the centre
require $|Y-D|/\sqrt h<1$ and $M<(D+Y)/\sqrt h<M+1$ for
a sufficiently large constant $M$. Retain old cuts 48 to
79 sites to either side of the centre. One can insert the
required two bins since all remaining gaps have at least
16 sites. This gives coefficient $32h^{3/2}$ on the
central standard radius, whereas missing either duration
or the cut gives at most $31.5h^{3/2}$. Other differences
are bounded independently of $M$. Choose $M$
so this also holds when subtracting a fixed charge
$|\lambda|\le1$ per bin. The number of bins changed is
bounded. Call such a block a success.

Between successive successful centres record the length
and the two rewards, using the complete score for the
first and the half-open interval for the second. These
triples form a stationary one-dependent sequence with
exponential tails. Indeed successive independent packages
consist of a successful block and the following run of
failures. Each triple uses two adjacent packages, the
failure count is geometric, and each block's cell bound
has exponential moments even conditional on failure.
In fact, given all success indicators, the blocks are
independent, each with one of two conditional laws.
The two rewards add along successful centres because
the endpoints are forced and the two pieces at a shared
cut add. The first and last incomplete pieces are tight
with bounded second moments by the same geometric bound.
This includes the event of no success before the horizon.

By the strong law the two mean rewards divided by mean
length are $hP_G,0$. One can pass to expectations here by
the linear cell bound and the second moments of the
normalised radial sums. Subtract these rates times length
from each triple. The central limit theorem for stationary
one-dependent sums now gives
$$
 \big(B_s-shP_G,R_s\big)/\sqrt s\ \Rightarrow\ N(0,\Sigma).
$$
Indeed one can replace the random number of complete
segments by the integer part of $s$ divided by mean
length. The count error is $o_P(s)$ by the law of large
numbers. Within $\epsilon s$ terms of the deterministic
index use the maximal inequality on even and odd terms
separately, forwards and backwards, then send $\epsilon$
to zero. [Gaussian concentration](#keeping-the-best-split-inside-each-group)
for $B_s$ with constant $2d\sqrt{(s+1)h}$ and
the chi-square law for the radial sum give uniform
exponential moments of both normalised variables for any
fixed exponent once $s$ is large enough. Hence covariances
converge too.

For positive definiteness, reveal all success indicators,
all noncentral cells and all unsuccessful centres. Each
successful central radius $x$ then contributes
$(32h^{3/2}x,(3-x^2)/2)$ to the pair of rewards, up to
terms independent of those radii. The remaining radii
are conditionally independent with the same nondegenerate
continuous law. Their contributions have positive definite
covariance since a nonzero linear combination of $x,x^2$
is nonconstant there. The expected number of successes
grows linearly in $s$.

**Passing to the test.** For each terminal label $(S,q)$
and initial state $p$ put $s=S+q$. Its maximum differs
from $B_s$ by a random variable with uniformly bounded
exponential moments for large $L$. In fact, letting
$C_{s,q}$ denote the complete score of the final bin,
$$
 0\le B_s-B_{s-q}-C_{s,q}
 \le K\sum_{i=s-79}^s(1+D_i+Y_i).
$$
The first inequality follows by concatenating. For the
other retain an old cut 48 to 79 sites back, insert $q$
and fill the remaining gap. This works also with a charge
of absolute value at most one on every bin, including the
last. Changing the outside conventions costs at most
$32h(D_0+D_s)$. Now set
$$
 \beta=a/\sqrt L,\quad v=1+b/\sqrt L,\quad
 z=P_G+x/\sqrt L .
$$
Since $L\le s<L+32$, each label's exponential moment tends to
$$
 \exp\left\{\tfrac12 (a,b)\Sigma(a,b)^{\mathsf T}-ahx\right\}.
$$
Convergence is uniform on compact parameter sets by the
exponential moment bounds, which also bound derivatives
there. Each row has 408 terms for $L\ge48$ since every
prefix span in the sum is then feasible.

For $x$ above the proposed constant choose
$a=hx/\sigma^2$, $b=-a\Sigma_{12}/\Sigma_{22}$. All row
sums are eventually below one. For nonnegative $x$ below
that constant the limiting row sums exceed one everywhere
by minimising the same quadratic. This excludes bounded
parameters uniformly. To handle escaping parameters take
a large circle about the origin on which the limiting
moment of *each label* exceeds one, by positive definiteness.
For all large $L$ the same holds on that circle. On each
ray in $(a,b)$ the log moment is convex and zero at the
origin. Thus each label's moment exceeds one also beyond
the circle wherever admissible. The minimum row sum
excludes the test there. This proves the limit including
the infimum over all tilts.

#### Keeping only the overshoot

**Result (Paper).** The 17-state distance test has a scalar
variant with just 32 labels. Its leading error constant
is smaller by the factor $\sqrt{\log32/\log408}$.
An independent AI agent reviewed this argument.
No human has read this.

For fixed $y=0,\ldots,31$ let $s=L+y$. In the score
before exponential weighting write $J_{pqs}$ for the
constrained maximum with incoming duration $p$, last
duration $q$ and span $s$, allowing any count. Fix a
physical height $c$, for instance the median of $D_0$.
Use
$$
 J_y^\circ=\max_{\substack{16\le p,q\le32\\q>y}}
             \{J_{pqs}-hcp+hcq\}.
$$
Omit infeasible terms, including any label with no feasible
choice of $q$ ($s-q$ must be zero or at least 16).
Then $P_G\le z$ if
$$
 \sum_{y=0}^{31} E\exp\{\beta(J_y^\circ-zsh)+(v-1)R_s\}\le1.
$$
Indeed $q>y$ is exactly the crossing requirement. The
price terms telescope on any consistent list of groups.
The scalar criterion now follows by summing over
positive span labels as before. The maximisation over $p$
is only the term $h\max_p p(D_0-c)$. The maximisation
over $q$ must use the same cells within each span.

Write $z_L^\circ$ for the infimum at fixed $c$.
The same limit proof gives
$$
 \lim_{L\to\infty}\sqrt L\,(z_L^\circ-P_G)
 =\frac{\sigma}{h}\sqrt{2\log32}.
$$
Indeed the finite maximum for one label still differs
from $B_s$ by terms with bounded exponential moments,
and each label occurs once. Even optimising over $c$
cannot change the leading constant. The lower moment
bound can retain only $p=q=32$ for every $y$ once $L\ge48$, cancelling
$c$ identically. Also
$$
 z_L^\circ-P_G\le 16E|D_0-c|/L+
                       \sqrt{684h\log(32)/L}.
$$
For this bound, $J_y^\circ-B_s$ is at most
$h\max_p p(D_0-c)+h\max_q q(c-D_s)$, of expectation
$16hE|D_0-c|$. Use $v=1$ and the Lipschitz constant
$h\sqrt{342sh}$. Indeed the sum of squared coefficients
per bin, in cell units, is at most
$q(q-1)(q-2)/3+32^2\le342q$ counting the initial cut
with the larger of the two slopes. The expression on
the left divided by $q$ is convex and at most 342 at
both endpoints. This also improves
the 17-state bound to $\sqrt{684h\log(408)/L}$.

**Finite consequence (Simulation).** At the
[direct confidence endpoint](#direct-confidence-bound-for-the-upper-pressure)
for $P_G$, the scalar test with $c=0$ reaches $0.872$
for every $L\ge12\,300\,000$ sites at the same error
level. Indeed $E D_0\le\sqrt{3h}$ and $\log32<3.47$
give an error below $0.00479$. This uses the same draw.
No human has read this.

#### The error for a fixed bin count

**Result (Paper).** At $m=16,d=1.9$ the
[grouped matrix](#keeping-the-best-split-inside-each-group)
has a larger error than grouping by distance at comparable
mean spans. With $\sigma$ as in the
[distance limit](#the-leading-constant-for-a-prescribed-distance)
and $\nu$ the limiting optimal count per site,
$$
 1/32<\nu<1/16,\qquad
 \lim_{k\to\infty}\sqrt{\frac{k}{\log k}}\,(z_k-P_G)
 = x_0=\frac{\sigma}{h}\sqrt{\frac{3\nu}{2}}.
$$
More precisely, let $\nu(\lambda)$ be the limiting mean
count per site for the complete optimum with a charge
$\lambda$ per bin. Set $\nu=\nu(0)$, $\kappa=-\nu'(0)>0$
and $a_0=h x_0/\sigma^2$. Then
$$
 \frac{k h^2(z_k-P_G)^2}{2\nu\sigma^2}
 =\frac34\log k-\frac14\log\log k+
   \log\left(17\sqrt{\frac{2\pi\kappa}{a_0\nu^3}}\right)+o(1).
$$
The number 17 counts final durations. The remaining factor
inside the logarithm comes from summing the nearby spans.
The remainder has no explicit finite bound. An independent
AI agent reviewed the argument. No human has read this.

**Why this scale?** At span $s$ the complete optimum
typically uses about $\nu s$ bins. Forcing a count $k$
costs approximately $(\nu s-k)^2/(2\kappa s)$ when the
difference is small relative to $s$ but large relative to
$\sqrt s$. At the relevant exponential tilt only spans
within order $k^{3/4}(\log k)^{-1/4}$ of $k/\nu$ therefore
contribute appreciably. Use a charge to obtain the
quadratic cost, then local changes of one bin each to meet
the exact count.

**The count derivative.** Write $B_s(\lambda)$ for the
complete optimum after subtracting $\lambda$ per bin, and
$M_s(\lambda)$ for its bin count. Then for $|\lambda|\le1$
there is a Lipschitz function $\nu(\lambda)$ such that
$$
 E M_s(\lambda)=s\nu(\lambda)+O(1)
$$
uniformly in the charge. In the interior $\nu$ is continuously
differentiable. In particular $\nu(0)=\nu$ and
$\kappa=-\nu'(0)>0$. Thus the limiting score per site satisfies
$$
 F(\lambda)=\lim_s E B_s(\lambda)/s
 =hP_G-\nu\lambda+\tfrac12\kappa\lambda^2+o(\lambda^2),
 \qquad E B_s(\lambda)=sF(\lambda)+O(1).
$$

For the proof, extend the cell stream to both sides. At site
$i$ put disjoint 160-cell blocks to its left and right, starting
immediately outside cell $i$. Use the nearest successful block
on each side, with the forcing level chosen to work simultaneously
for all $|\lambda|\le1$. Write $A,B$ for their centres. They
are independent of cell $i$, and $B-A$ has an exponential tail.
Define $\nu(\lambda)$ as the probability that the complete
charged optimum between these centres cuts at $i$. This is the
same for all $i$ by translation. When both whole blocks fit
inside $[0,s)$ both centres are forced in the full problem.
Its decision at $i$ agrees almost surely at each fixed charge,
by uniqueness and additivity at fixed cuts. The probabilities
of failure of this comparison sum to $O(1)$ over the internal
sites, proving the mean estimate. Here the blocks for different
$i$ need not coincide.

Fix all other cells and the increment $Z_i=Y_i-D_i$. Each
list $\pi$ between the two centres has score
$$
 c_\pi D_i+b_\pi-\lambda n_\pi,
$$
where $n_\pi$ counts bins and $b_\pi$ is independent of the
choice of drop at fixed increment. Lists avoiding $i$ have
$c_\pi=0$, and lists through it have $32h\le c_\pi\le64h$.
Both classes are feasible because the centres are at distance
at least 80 on each side. With $V(\lambda)$ the best value
avoiding $i$, the optimum uses $i$ precisely above the drop
threshold
$$
 T(\lambda)=\min_{\pi\ \mathrm{through}\ i}
 \frac{V(\lambda)-b_\pi+\lambda n_\pi}{c_\pi},
$$
apart from ties. This continuous piecewise affine function
has Lipschitz constant at most $2(B-A)/(32h)$.

For fixed $\lambda$ the two optimizing lists defining this
threshold are unique almost surely. The only extra issue
beyond ordinary two-list ties is a tie of *three* lists at the
threshold. On every deterministic interval the vectors of
noise coefficients of three different lists are never collinear.
Indeed use the independent-cell coordinates $(D_j,Z_j)$.
The positive drop coefficients mark the cut sites exactly.
If one coefficient vector were a strict convex combination
of two others, its cuts would be the union of their cuts.
At the first common cut where their outgoing durations differ,
the union takes the smaller duration. But the coefficient
of $Z_j$ there is $h$ times the outgoing duration, which would
have to be strictly intermediate. This is impossible.
Consequently equating the two through-list thresholds for
a specified avoiding list gives a nontrivial affine equation
in the remaining coordinates, since the coefficient of $D_i$
cancels. Also $T(\lambda)=\max(0,-Z_i)$ has probability zero.
In the comparison with an avoiding list, the first divergence
is strictly before $i$, so a different increment has nonzero
coefficient even after substituting this endpoint. All these
null-set claims hold for the random interval by a countable
union over deterministic intervals and lists.

Thus, for almost every exterior and increment at any fixed
charge, the conditional probability is differentiable there,
with derivative continuous on a neighbourhood. If $\pi$ and
$\delta$ are the optimizing through and avoiding lists, the
derivative is
$$
 -f_{D\mid Z}(T(\lambda)\mid Z_i)
       \frac{n_\pi-n_\delta}{c_\pi},
$$
using density zero off the support. Difference quotients and
derivatives are dominated in absolute value by
$2(B-A)\sup_d f_{D\mid Z}(d\mid Z_i)/(32h)$. This is integrable
because $B-A$ is independent of $Z_i$ and
$\int\sup_d f_{D,Z}(d,z)\,dz=8\varphi_h(\sqrt h)$ by
[the averaging estimate](#averaging-several-next-vectors).
Dominated convergence proves the assertions about $\nu$.

Integrate the finite piecewise affine optimum in $\lambda$,
whose derivative is $-M_s(\lambda)$ almost everywhere.
The uniform mean estimate gives
$F(\lambda)=hP_G-\int_0^\lambda\nu(u)\,du$ and the claimed
bounded error.

**Cheap changes by one bin.** In a block of 256 cells
place two very deep cuts at offsets 80 and 176.
As in the unrestricted forcing argument, keep the increments small
and take both drops very large, within one of the same
level. This forces both cuts and the four durations 32
incident to them, with all other drops in any fixed
bounded neighbourhoods specified beforehand. Choose the level to
work for the whole charge range $|\lambda|\le1$. Indeed
retain exterior cuts 48 to 79 sites away, fill the two
outer gaps and obtain the full coefficient on the two
large drops. The remaining inner gap is 32.

For that inner gap $[u,u+32]$, the uncharged gain of two bins
over one is
$$
 A_{32}-2A_{16}+16h(w_u+w_{u+32}-2w_{u+16}).
$$
At zero increments take the two endpoint drops equal
to $1+(A_{32}-2A_{16})/(32h)$ and the middle drop close
to one. The gain changes sign at one. On sufficiently
small fixed neighbourhoods of all other inputs and of the
middle increment, the threshold remains in the interior
of a fixed positive drop interval. The joint density
is bounded below on a smaller rectangle there. The
charge subtracts $\lambda$ from the gain. Thus
uniformly for all small $|\lambda|$ and small $\tau>0$,
the probability of the forcing event with charged gain
in $(0,\tau)$ is at least $c\tau$, and likewise for
$(-\tau,0)$. Switching the choice changes the total
count by one at cost at most $\tau$. The events in
disjoint blocks use independent cells and the changes
can be made simultaneously. This also shows the strict
bounds on $\nu$, since both lengths 16 and 32 occur with
positive densities in expectation.

To prove strict curvature, use the independent
256-cell blocks for a change of one bin. For small
$\lambda>0$, on each forcing event with zero-charge gain
in $(0,\lambda/2)$ switch the uncharged winner to one bin in
the inner gap. These simultaneous edits improve its charged
value by at least $\lambda/2$ per event. Each event has
probability at least $c\lambda$, so
$F(\lambda)\ge F(0)-\lambda\nu+c'\lambda^2$ with $c'>0$.
Hence $\kappa>0$.

**Fluctuations of the count.** Uniformly for $|\lambda|\le1$,
$$
 \Pr(|M_s(\lambda)-\nu(\lambda)s|>r)
 \le Cs\exp(-cr^2/s),\qquad 0<r\le s .
$$
Include counts among the rewards between successive
successful centres. Their exponential moments near zero
are bounded uniformly since they are bounded by segment
length. Their mean per unit length is $\nu(\lambda)$ by
the strong law, bounded convergence and the mean estimate.
Subtract this rate times length from each count. For every
deterministic number of segments up to $s$, apply the
exponential moment bound to even and odd segments separately.
The centred log moment is bounded by a constant times the
square of its parameter near zero. Take the parameter a
small constant times $r/s$ and sum over all possible
numbers of segments. Initial and terminal lengths have
geometric tails.

**A uniform moment estimate.** Put $t=\sqrt{(\log k)/k}$. For $s$ between
$16k$ and $32k$, $|\lambda|\le k^{-1/8}$ and bounded $a,b$,
$$
 \log E e^{t[a(B_s(\lambda)-sF(\lambda))+bR_s]}
 =\tfrac12 st^2 (a,b)\Sigma(a,b)^{\mathsf T}+o(1).
 \tag{MG}
$$
Here $\Sigma$ is still the covariance at zero charge.
The error is uniform on the indicated sets.

To prove this, first use $|\lambda|\le1$.
Forcing cuts as in the mean estimate costs at most
a fixed constant times the sum of $1+D_i+Y_i$ within
47 sites of each join, even with the charge. Thus
$E B_s(\lambda)=sF(\lambda)+O(1)$ uniformly by
superadditivity and joining repeated pieces. Omit the
terminal drop before maximising on each separate piece
to make the pieces independent. This changes each
optimum by at most $32hD$ at the terminal cell.

Let $V_n(\lambda)$ be the covariance matrix per site of
the complete score and the radial sum. The centred pair
divided by $\sqrt n$ has uniform exponential moments near
zero by Gaussian concentration and the chi-square law.
At a single join the error has bounded second moment.
Cauchy–Schwarz therefore gives
$$
 V_{2n}(\lambda)=V_n(\lambda)+O(n^{-1/2})
$$
entrywise, including the effect of omitting the terminal
drops. Iterating gives a limit within $O(n^{-1/2})$ of
$V_n(\lambda)$. To see it is independent of the starting
$n$, the segment argument for the joint central limit
theorem applies unchanged to every fixed charge in this
range, so $V_n(\lambda)$ converges as $n\to\infty$.
Denote its limit by $\Sigma(\lambda)$. Comparing charges
at $n=\lceil1/|\lambda|\rceil$ when $\lambda$ is small
gives
$$
 \Sigma(\lambda)=\Sigma+O(\sqrt{|\lambda|}).
$$
Indeed the score changes by at most $n|\lambda|$ before
normalising. These rates also hold with the terminal
drop omitted.

Now split $s$ into independent pieces of lengths $n$
between $\lfloor k^{3/5}\rfloor$ and twice that value,
using the convention omitting each terminal drop.
The sum of the mean errors times $t$ is $O(k^{2/5}t)=o(1)$.
For the centred pair on each piece use Taylor's formula
for the log moment at $t\sqrt n$. Its remainder
$O((t\sqrt n)^3)$ is uniform by the exponential moment
bound, and summing these remainders gives $o(1)$.
Replacing each covariance per site by $\Sigma$ costs
$O((k^{-3/10}+k^{-1/16})\log k)=o(1)$. This proves
(MG) for the disjoint sum.

The absolute error when rejoining is bounded by a sum
of $O(k^{2/5})$ local bounds on disjoint neighbourhoods
with uniform exponential moments near zero. Use Hölder
with exponent $p=1+(\log k)^{-2}$ on the disjoint sum
and its conjugate $p'$ on the error. The latter costs
$O(k^{2/5}t)=o(1)$ in log units since $p't\to0$,
and the change to the quadratic term is
$O((p-1)\log k)=o(1)$. For the reverse inequality apply
the same argument to the disjoint sum at $t/p$ in terms
of the original moment at $t$. This proves (MG), also
allowing any additional error bounded by a fixed number
of endpoint terms with uniform exponential moments.

**The effective number of spans.** Take
$\beta=a t$, $v=1+b t$ and $z=P_G+x t$. Define
$$
 Q(a,b,x)=\tfrac12(a,b)\Sigma(a,b)^{\mathsf T}-ahx,
 \qquad W=\sqrt{k/t}=k^{3/4}(\log k)^{-1/4}.
$$
For each $p,q$ we will show
$$
 T^{[k]}_{pq}
 = k^{Q/\nu}\,W\left(\sqrt{\frac{2\pi\kappa}{a\nu^3}}+o(1)\right).
 \tag{LS}
$$
The estimate is uniform on compact sets with $a>0$.

Write $\Delta=\nu s-k$ and $u=(s-k/\nu)/W$. First
take $|u|$ bounded and choose the charge by
$\nu(\lambda)=k/s$. The expansion at zero and continuity
give a choice with
$$
 \lambda=\frac{\Delta}{\kappa s}+o(W/k),\qquad
 t[sF(\lambda)+\lambda k-shP_G]
 =-\nu^3u^2/(2\kappa)+o(1).
$$
At fixed $s$, the complete maximum over exactly $k$ bins
is bounded above by $B_s(\lambda)+\lambda k$. The same
upper bound holds for $J_{pqs}$ with an extra endpoint
term bounded by $32h(D_0+D_s)$.

For a lower comparison use the charged optimum on $s-q$
sites. With probability at least $1-C\exp(-k^c)$ its
count differs from $k-1$ by at most $C k^{5/8}$ by
the count estimate. Here and below $c,C>0$ can change
from one inequality to the next. Set $\tau=k^{-1/4}$.
The independent blocks for changes by one bin supply
at least $c k^{3/4}$ edits of each sign except with
probability $C\exp(-c k^{3/4})$, by the binomial
lower-tail bound. These two high-probability events
need no independence from each other. Change the count
to $k-1$ in the charged problem at cost $O(k^{3/8})$.
Append $q$ and undo the charge on exactly $k$ bins.
The terminal repair estimate, valid also for charged
optima, shows that
$$
 J_{pqs}\ge B_s(\lambda)+\lambda k-O(k^{3/8})-W_s
$$
on the good event, where $W_s$ is a sum of endpoint
bounds with uniform exponential moments.

After multiplication by $\beta$, the deterministic cost
is $o(1)$. The exceptional set costs less than any power
of $1/k$ in the centred moment by Cauchy–Schwarz and
(MG) at twice the parameters. Thus the log contribution
at this span is
$$
 (Q/\nu)\log k-\frac{a\nu^3}{2\kappa}u^2+o(1).
$$
We used $st^2=(\log k)/\nu+o(1)$. This estimate still
holds uniformly on compact sets allowing $a=0$.

For the tails choose $\lambda=c_0\Delta/s$ with $c_0$
small. Then $sF(\lambda)+\lambda k\le shP_G-c\Delta^2/s$
throughout the menu by the quadratic bound at zero.
If $|\Delta|\le k^{7/8}$, (MG) and the upper comparison
give an upper log contribution
$$
 (Q/\nu)\log k+O(|\Delta|t^2)-c'u^2+o(1)
$$
with $c'>0$ uniform when $a$ stays bounded away from zero.
The middle error tends uniformly to zero. For
$|\Delta|> k^{7/8}$ use the same comparison and the
$O(\log k)$ bound on centred log moments from Gaussian
concentration for the charged score, the chi-square law
and Cauchy–Schwarz. The negative term $-c'u^2$ dominates
every multiple of $\log k$. Since $\nu$ is strictly
interior, every bounded range of $u$ is feasible for
each fixed final duration for large $k$. Riemann sums
with this Gaussian tail bound give (LS).

**Optimising all tilts.** The minimum and maximum row sums
have the same equivalent in (LS), with the extra factor 17.
Fix $x$ tending to $x_0=\sigma\sqrt{3\nu/2}/h$. The unique
minimum of $Q$ is at
$$
 a=hx/\sigma^2,\qquad b=-a\Sigma_{12}/\Sigma_{22},
 \qquad Q_{\min}=-h^2x^2/(2\sigma^2).
$$
Escaping parameters cannot improve it. On a sufficiently
large semicircle $a\ge0$ the quadratic $Q$ is positive,
so each label in $|u|\le1$ has moment greater than one
there, uniformly. The convexity argument on rays in the
distance proof applies to each such label. On the
remaining compact set the same inner range already
excludes parameters bounded away from the limiting
minimiser, since $\log W\sim(3/4)\log k$ and
$Q_{\min}\to-3\nu/4$. Near the minimiser the prefactor
in (LS) can therefore be evaluated at
$a_0=h x_0/\sigma^2$, with relative error tending to zero
for any asymptotically minimising sequence.
Taking
$$
 \frac{k h^2(z-P_G)^2}{2\nu\sigma^2}=
 \log W+\log\left(17\sqrt{\frac{2\pi\kappa}{a_0\nu^3}}\right)
 \pm\epsilon
$$
with $z>P_G$ gives $x=(z-P_G)/t\to x_0$. For every
fixed $\epsilon>0$ the plus choice passes eventually,
while the minus choice fails at all tilts eventually.
Monotonicity in $z$ and then $\epsilon\downarrow0$ give
the expansion.

#### Bounding the residual variance

**Result (Paper).** For $d=1.9,m=16$ we have
$$
 P_G>0.46,\qquad
 \frac{\sigma}{h}\ge
 \frac{P_G+d^2/6-B\sqrt h}{\sqrt I}>0.09,
 \qquad B<2.15,\quad 0<I<12.5,
$$
with $B,I$ defined below. The bound applies to both the
[distance](#the-leading-constant-for-a-prescribed-distance)
and [count](#the-error-for-a-fixed-bin-count) constants.
An independent AI agent checked the argument.
No human has read this.

**An elementary lower pressure.** Use a window of nine
cells starting 16 sites after each chosen cell. Choose
the next cell at the minimum of this window, without
drift. Write $T$ for the minimum time, $e=\lfloor T\rfloor$
and $D,Y$ for the window drop and rise in standard units.
The durations $16+e$ are independent with mean 20 and
third moment below $20^3+3\cdot20\cdot10=8600$.
Indeed $e-4$ is symmetric, and by the arcsine density
$$
 E(e-4)^2=\frac4\pi\sum_{j=1}^4(9-2j)\arcsin(\sqrt j/3)<10.
$$
Use the upper bounds $0.340,0.491,0.616,0.730$ on the
four angles, verified by the sine series through degree
seven and squaring, and $3.14<\pi<22/7$. The expected noise per window, in units of
$h^{3/2}$, is
$$
 52 E D-3E[eD].
$$
Indeed use the [window formula](#a-window-measured-from-the-preceding-cut)
for $J$ at $L=9,\mu=\kappa=0$. The next duration has
mean 20 independently, $E[eD]=E[(8-e)Y]$ by reversal,
and $E H_i=E D=E Y=\sqrt{18/\pi}$. The uncovered
continuations have mean zero. By the Rayleigh conditional
law $E[D\mid T]=\sqrt{\pi T/2}$ and the arcsine density,
$$
 E[eD]/E D=\sum_{i=1}^8\sqrt{1-i/9}<5.44
$$
by rounding each square root of an integer up to the
next thousandth before dividing by three.
Consequently
$$
 P_G\ge \frac{35.68}{20}\sqrt{18h/\pi}-8600h^2/120>0.46.
$$
To justify the long-run comparison, generate the infinite
sequence of independent windows and the intervening
independent cells. The window scores use at most the next
window too, and the gap scores depend only on adjacent
windows and the gap. The strong law applies by separating
even and odd indices. Stop with between 32 and 55 sites
left and complete the path with one or two bins. Altering
a bounded number of terminal cells costs $o(N)$ almost
surely on length $N$ by the Gaussian tails, and convergence
also holds in mean by the uniform second-moment bound from
a constant times $1+N^{-1}\sum_{i=0}^N(D_i+Y_i)$.

**A cell deformation.** In one standard cell write
$Z=Y-D$, $L=D+Y$, here reusing $L$ for the random radius.
Their joint density on $|Z|<L$ is $L\varphi(L)$.
For $\xi=\min(1,(L-|Z|)/0.4)$ set
$$
 B=\frac3{E[L\xi]},\quad J=E(L-B\xi)^2,\quad
 a_\delta=(1+\delta^2J/3)^{-1/2}.
$$
Since $|Z|$ given $L$ is uniform on $[0,L]$,
$E[L\xi]\ge\sqrt{8/\pi}-0.2$ and $B<2.15$.
Use the trial cell
$$
 (Z',L')=a_\delta\big((1+\delta)Z,(1+\delta)L-\delta B\xi\big).
$$
For small positive $\delta$ the map is one-to-one onto
the same cone by monotonicity in $L$ at fixed $Z$.
It preserves $E(L')^2=3$. Its relative entropy $K_\delta$
satisfies
$$
 K_\delta=\tfrac12 I\delta^2+O(\delta^3),\qquad
 I=B^2 E[\xi^2+\xi^2/L^2+\xi_L^2]-6<12.5,
$$
where $\xi_L$ denotes the almost everywhere derivative.
Indeed the Gaussian energy cancels and the change of
variables gives
$$
 K_\delta=-3\log a_\delta-\log(1+\delta)
 -E\log(1+\delta(1-B\xi/L))
 -E\log(1+\delta(1-B\xi_L)).
$$
Both ratios being expanded are bounded. Integration by
parts in $L$ gives $E[\xi_L+\xi/L]=E[L\xi]$, cancelling
the linear term. Before simplifying the quadratic
coefficient one has
$I=J+1+E(1-B\xi/L)^2+E(1-B\xi_L)^2>0$.
For the upper estimate use
$E L^{-2}=1$ and
$E\xi_L^2\le E[L^{-1}]/0.4<2$.

**Applying the deformation.** Take $\delta=r/\sqrt s$ on all $s+1$ cells of a
complete optimum, $r>0$ fixed, keeping the original cut
list on the deformed cells. This time the half-duration
coefficients including endpoints add to exactly $s$.
The linear part is multiplied by $a_\delta(1+\delta)$
apart from the cost at cuts, at most
$a_\delta\delta B h^{3/2}s$ since $\xi\le1$.
The total positive cubic cost is at least $shd^2/6$.
Hence the mean score increases by at least
$r\sqrt s\,h(P_G+d^2/6-B\sqrt h)+o(\sqrt s)$ and the
radial sum still has mean zero. Use Jensen under this law
in the normalised joint moment for coefficients $(1,b)$,
subtracting $(s+1)K_\delta$ for the change of measure.
The limit and the exponential moment bound
give
$$
 \tfrac12(1,b)\Sigma(1,b)^{\mathsf T}
 \ \ge\ rh(P_G+d^2/6-B\sqrt h)-Ir^2/2 .
$$
Optimise in $b,r$. This argument plus
$\Sigma_{22}=3/2$ is an alternative to the conditional
variance argument for positive definiteness.

**Covariance check (Paper).** Let $A(\pi)$ be the sum
of the positive cubic costs on the complete winning list.
Then
$$
 -\Sigma_{12}=\lim_{s\to\infty}\frac{E[B_s+A(\pi)]}{2s}.
$$
Indeed, with the final cell also counted in $R_s$, this
identity holds for the signed covariance per site before
taking limits. Integrate by parts in each standard Maxwell
radius $x$, keeping the angular fraction fixed. Its density
is proportional to $x^2e^{-x^2/2}$ so that
$E[(x^2-3)B_s]=E[x\,\partial_x B_s]$.
The maximum of finitely many affine functions is Lipschitz
and differentiable almost everywhere. Summing the radial
derivatives multiplied by their radii recovers exactly the
noise on the winning list. The terminal covariance omitted
from $R_s$ is bounded
in absolute value by $16h^{3/2} E x$, since the slope there
is bounded by $32h^{3/2}$. An independent AI agent checked
the argument. No human has read this.

#### Measuring the grouping constants

**Scale of the constants (Simulation).** On 32,768 paths,
estimate the limiting covariance matrix by the sample
covariance divided by the number of sites and $\nu$ by
the mean count per site. The table substitutes these
estimates into the three leading constants. Horizons use
prefixes of the same paths.

| Sites | $\nu$ | $\sigma^2$ | 408 labels | 32 labels | Fixed count |
|---:|---:|---:|---:|---:|---:|
| 256 | .05182 | .07079 | 7.769 | 5.899 | .625 |
| 1,024 | .05172 | .05718 | 6.982 | 5.301 | .561 |
| 4,096 | .05170 | .05451 | 6.817 | 5.176 | .548 |
| 16,384 | .05169 | .05341 | 6.748 | 5.124 | .542 |

On a second sample of 4,096 paths estimate $\kappa$
by comparing counts on each path with charges $-a$ and
$a$ and dividing their difference by twice $a$ times
the horizon. At 16,384 sites the estimates for steps
$0.20,0.05,0.01$ were $0.001573,0.001586,0.001594$
with standard errors $0.000007,0.000015,0.000034$.

For an error of 0.03 the leading terms in the last
row suggest about 2,560 bins per count group or
49,500 sites at the observed count density. Using
$\kappa=0.00158578$, $\nu=0.0516928$ and
$\sigma^2=0.0534079$ gives a constant term of 4.8793 in
[the squared error formula](#the-error-for-a-fixed-bin-count).
Including that constant and $-(\log\log k)/4$ shifts the
estimate to **4,646 bins**, about 89,900 sites. For
grouping by distance the two leading terms suggest
50,600 and 29,200 sites respectively. The finite-horizon
bias and the errors in these approximations are uncontrolled.
These estimates give no finite exclusion or certificate.

Compile [the replay](../sim/homogeneous/local-variance.cpp)
with `g++ -O3 -std=c++17 local-variance.cpp -o local-variance` and run without arguments.
Its `--check` option compares the ordinary recurrence
with direct cell scoring and checks the count ordering
under the six charges. In the final row the empirical
covariance per site was $-0.10799$ against $-0.10812$
from the [radial identity](#bounding-the-residual-variance).
No human has read this.

#### A numerical test of the distance rule

**Simulation.** At $m=16,d=1.9$ the [distance matrix](#ending-a-group-at-a-prescribed-distance)
appears to reach the proposed budget of $0.872$ near
$46\,000$ sites. This is a fixed-tilt calculation, without a
guarantee for the expectation or an optimisation over all tilts.
The [scalar test](#keeping-only-the-overshoot) appears to
reach it around $26\,000$ sites at the same tilt. An
independent AI agent reviewed the method and reran both
calculations.
No human has read this.

Use $\beta=0.065,v=1.005$, chosen after exploring a grid and
then tested on fresh streams. The roots solve $\rho(H^{(L)})=1$
in $z$ using the **average matrix** from 24 runs with 192
particles each. The last column evaluates the spectral radius
at $z=0.872$. Distances use common draws within a run.

| $L$ in sites | Root | Estimated standard error | $\rho(H^{(L)})$ at the budget |
|--:|--:|--:|--:|
| 32,768 | 0.87830 | 0.00017 | 4.928 |
| 40,960 | 0.87399 | 0.00017 | 1.874 |
| 45,056 | 0.87245 | 0.00018 | 1.167 |
| 47,104 | 0.87172 | 0.00016 | 0.904 |
| 49,152 | 0.87105 | 0.00015 | 0.698 |
| 61,440 | 0.86817 | 0.00015 | 0.163 |
| 81,920 | 0.86532 | 0.00015 | 0.0146 |
| 98,304 | 0.86389 | 0.00013 | 0.00213 |

**Method.** Scale the drop and rise by $1/\sqrt v$ and include
the factor $e^{(S+q)\ell(v)}$ analytically. Compute $U_S$ from
the previous 32 sites by maximising over the last duration.
Store matrix contributions separately by the overshoot
$r=S+q-L$, initially at $z_0=0.872$. For a different $z$,
multiply each contribution by
$\exp[-\beta(z-z_0)h(L+r)]$.

Start the particles with equal weights and generate independent
new cells. After each block of 128 sites except the last, ending
at $s$, use the following score to give more copies to
high-scoring prefixes.
$$
 V_s=\beta\left(21hD_0+\max_{0\le j<16}
       \{ U_{s-j}+20hY_{s-j}+0.9hj\}\right).
$$
Omit negative or unreachable sites. With $V_{\rm prev}=0$ at
the start, give particles expected offspring proportional to
$\exp(V_s-V_{\rm prev})$. Divide each offspring's weight
by its parent's expected number of copies. This is systematic
resampling with one uniform offset per block. The expected
weighted sum of a function of histories is unchanged, conditional
on the parents. Consequently in exact arithmetic each sampled
matrix at fixed $z$ is unbiased. The spectral radius and its
root can be biased. The errors in the table are jackknife
standard errors deleting one independent run at a time. They
can miss rare influential samples.

**Checks.** The [program](../sim/homogeneous/local-distance.cpp)
prints additional diagnostics. At the pooled root, multiply
each run's matrix by the pooled left and right Perron vectors
to obtain a weight. No run supplied over $9.2\%$ of the total
weight for any row in the table. The average of the individual
roots differed from the pooled root by at most $0.00015$.
At $L=61\,440$ the same tilt gave $0.86802$ with 64 particles
and resampling every 256 sites, and $0.86810$ with 512 particles
and resampling every 64 sites. These used 16 and 12 fresh runs
respectively. At that distance three other tilts gave
$$
\begin{array}{c|ccc}
(\beta,v)&(0.05,1.004)&(0.08,1.006)&(0.10,1.0075)\\ \hline
\text{root}&0.86875&0.86929&0.87166
\end{array}
$$
with 12 new runs each, 128 particles and a 96-site interval.

Compile with `g++ -O3 -std=c++17 local-distance.cpp -o local-distance`
and run without arguments for the table. Use `--tilts` for
other parameters and `--stress` for a change in particle
count and resampling interval. The `--check` run compares the
recursion with direct cell scoring. For $L\le32$ there is
at most one bin before the final one, so the exact matrix is
$$
 H^{(L)}_{pq}=1_{\{q\ge L\}}T_{pq}+
      \sum_{16\le r<L} T_{pr}T_{rq}.
$$
At $L=1,17,32$ the observed relative errors of the individual
matrix entries at $\beta=0.22,v=1.015,z=0.872$ were below $0.003$.

**Overshoot alone.** Run the program with `--scalar`.
Use $c=0.23$, $\beta=0.065,v=1.005$, again with 24 runs
of 192 particles and resampling every 128 sites. For
each $s=L+y$, just before generating cell $s$, maximise
the score of the prefix plus the last bin over $q>y$
on the same history. Include the terminal price and
maximise the incoming term over $p$. Use the same guide
as above and the factor $e^{s\ell(v)}$, now also sampling
the interior cells of the last bin. This directly estimates
the scalar sum. For the small test $L=1,c=0$ the sum is
$\sum_q T_{32,q}$ because there is only the crossing bin.
The relative error of the replay was below 0.0004.

| $L$ in sites | Root | Estimated standard error | Sum at the budget |
|--:|--:|--:|--:|
| 16,384 | 0.88112 | 0.00025 | 3.171 |
| 20,480 | 0.87608 | 0.00022 | 1.908 |
| 24,576 | 0.87289 | 0.00021 | 1.184 |
| 26,624 | 0.87165 | 0.00022 | 0.930 |
| 28,672 | 0.87060 | 0.00022 | 0.733 |
| 30,720 | 0.86958 | 0.00021 | 0.563 |
| 32,768 | 0.86869 | 0.00020 | 0.433 |
| 40,960 | 0.86636 | 0.00019 | 0.168 |
| 61,440 | 0.86316 | 0.00015 | 0.015 |

#### All tilts from cell extrema

**Theorem (Paper).** Both sides of [(EX)](#measuring-what-one-extra-interval-contributes)
have convergent finite tests using just independent triples
of cell extrema and endpoint increments. At fixed $d>0$,
zero price, each pressure has deterministic approximation
error $O_d(m^{-1/2}\sqrt{\log m}+m/k)$, uniformly in
$|\eta|\le1$. An independent AI agent checked the proof.
No human has read this.

Take $\Delta=d/m$, $m\ge2$, $k\ge4m$, $n=k+3m$. Use the
following alternatives to the two graphs in (MC). Both
allow index gaps $m,\ldots,2m$ and score an edge by $f_\eta$
at its lattice times, with the following heights.

* $A_\eta$ uses only $W(i\Delta)$ at vertex $i$.
* $B_\eta$ has two vertices at $i$, with heights the minimum
  and maximum on cell $i$. The height at each visit is shared
  between the incoming and outgoing edges. Allow both choices
  at the start and end.

Write $C(i,j;\sigma)$ for the best score from $i$ to a
specified state $\sigma$ at $j$ in either graph, and $C(i,j)$
for the maximum over terminal states. On $n-2m<j\le n$
put
$$
 \begin{aligned}
 a_\eta &= \frac{E\min_j[A_\eta(0,j)-A_\eta(k,j)]}{k\Delta},\\
 b_\eta &= \frac{E\max_{j,\sigma}
 [B_\eta(0,j;\sigma)-B_\eta(k,j;\sigma)]}{k\Delta}
        +(1+\eta)\Delta^2/12 .
 \end{aligned}
$$
Then
$$
 a_\eta\le P_\eta\le b_\eta,\qquad
 \frac{a_0-b_\gamma}{\gamma}\le R(d,0)
 \le\frac{b_{-\gamma}-a_0}{\gamma}\quad(0<\gamma\le1).
$$
The risk bounds converge by first taking $m,k/m\to\infty$,
then $\gamma\downarrow0$. Thus strict separation from
$r_*$ on the lower side is equivalent to a strict win in
some finite lower test.

**Inequalities.** The strip comparison and telescoping in
(MC) apply with the visited state $\sigma$ kept fixed at the
splice. Every $A$ path is feasible. To bound the continuous
maximum by $B$ in expectation, use the same random lattice
shift as in (MC). For fixed original heights the reciprocal
length in the quadratic score is convex, so rounding only
increases its conditional mean. The linear part is unbiased
and the cubic charge is $(1+\eta)\Delta^2/12$ per unit
length. At fixed rounded times the entire path score is
convex in the vector of heights. Its maximum over their cell
intervals is therefore at a vertex of the box, as required
by $B$. This proves the pressure bounds. The risk bounds
follow from the secant inequalities.

**Endpoint error.** Uniformly for either graph, for the
indicated strip and $q=k\Delta$,
$$
 C(0,j;\sigma)-C(k,j;\sigma)=C(0,k)+O_d(1+R^2),
 \qquad R=\operatorname{osc}_{[q-3d,q+4d]}W .
$$
Subtract $W(q)$ first, which shifts the two sides equally.
The suffix from $k$ to $j$ always has bounded cost in these
units. One can extend a winner ending at $k$ to $j$ in
the specified state. Conversely, truncate a winner ending
at $j$ at its last vertex at or before $k-m$ and rejoin
to $k$. The gap is between $m$ and $3m$ and can be filled.
These changes use boundedly many edges in the stated range.

Similarly $E S_\eta(0,q)/q=P_\eta+O_d(1/q)$. In a long
horizon made of such tiles, force a cut at each tile boundary
$r$ by replacing the sublist from the last cut at or before
$r-d$ to the first at or after $r+d$. These cuts are within
$3d$ of $r$. Each half can be filled and earlier tile
boundaries are untouched. By subtracting $W(r)$ at each
replacement, the sum of the losses has expectation bounded
by a constant times the number of boundaries. Concatenation
gives the other inequality.

**Mesh error.** For graph $A$ round a continuous winner
on $[0,q]$ down to the lattice. Widths stay within the bounds.
For $B$ replace each selected extremum by its cell's left
height to obtain a feasible list. In both comparisons add
twice the edge integral of $W$ to its score, a common total
over the horizon. This lets us reanchor on each edge.
For an edge starting in $[jd,(j+1)d)$ let $R_j$ be the
oscillation on $[jd,(j+3)d]$ and $U_j$ the largest cell
oscillation there. The score change in absolute value is at
most
$$
 C_d\bigl[(1+R_j^2)\Delta+(1+R_j)U_j\bigr].
$$
Indeed lengths change by at most $\Delta$, endpoint heights
by at most $U_j$, both lengths exceed or equal $d$, and the
integral changes on a set of length at most $2\Delta$.
Each $j$ occurs at most once. By reflection and a union bound
on the $3m$ cells,
$E U_j^2=O_d(\log m/m)$. The mean bound follows by
Cauchy–Schwarz and summation. Together with the two endpoint
estimates this proves the stated rate.

The common random input on each cell consists of its increment
and its relative minimum and maximum. The joint probabilities
for intervals of each are accessible from the killed Brownian
kernel by endpoint integration and subtraction. The kernel
applies with the lower and upper barriers specified by the two
extrema inequalities.

### How large a window at zero price?

**Simulation.** At $d=1.9$, even giving both boundary cuts to the
adversary leaves the average lattice cost over $[-d,d]$ above
$r_*=0.82548\ldots$ in the sample means at radius $H=6d$.
The table gives means with Monte Carlo standard errors in parentheses.

| Steps per $d$ | Paths | $H=5d$ | $H=6d$ | $H=8d$ |
|---:|---:|---:|---:|---:|
| 8 | 1024 | 0.871 (0.014) | 0.939 (0.015) | 0.972 (0.016) |
| 16 | 1024 | 0.891 (0.015) | 0.983 (0.017) | 1.030 (0.018) |
| 32 | 384 | 0.891 (0.025) | 0.968 (0.026) | 1.018 (0.027) |
| 64 | 192 | 0.878 (0.035) | 0.986 (0.039) | 1.040 (0.041) |

The [full results](../sim/homogeneous/local-window.csv) also give the
minimum at a point, the minimum over the middle half of each window
($u=H/2$), and the cost over $[-d,d]$ with endpoints fixed at $-H,H$.
Each minimum is taken separately. At 64 steps per floor and radius
$6d$ the fixed-endpoint mean is $1.045$. Only $28\%$ of paths have
all endpoint choices agree on this central average to $10^{-10}$.
Agreement reaches $88\%$ at radius $8d$. The agreement check compares
costs only. Only the coarsest mesh includes radii above $12d$. Different resolutions use separate random streams. Within a
resolution all radii use the same paths.

Run `node local-window.js` in the [simulation directory](../sim/homogeneous/)
to reproduce the CSV. The [program](../sim/homogeneous/local-window.js)
solves a longest path for each left endpoint and minimises over the
right endpoints. The edge score is the chord energy with a common
fixed-endpoint term subtracted. It uses the trapezoid for the noise
integral, which cancels in comparisons on this grid. The code checks
all partitions on tiny grids by raw chord scores including longer
bins, checks reflection symmetry, and tests nesting for the point and
fixed central interval on every path. It uses floating point. Distinct
partitions at fixed grid endpoints tie with probability zero.
The sampling errors cover neither discretisation nor arithmetic.

### Testing every triple

**Proposition (Paper).** Fix $d>0$, price zero and the [window](#finite-windows-with-unknown-endpoints)
with $H=6d$, $u=d$. Let $Q_2$ be the minimum of $C_d$ over the
same lists as for $Z_{6d,d}$, replacing the score test by the
following condition. Every run of three consecutive bins must beat or
tie **all** two-bin replacements at its own outside cuts, with each
new width at least $d$. Write $Q_{23}$ for the minimum when each run
must also beat or tie every three-bin replacement. Then
$$
 U\le Q_2\le Q_{23}\le Z_{6d,d},
$$
where $U$ [drops all score tests](#paths-close-to-the-minimum-loss).
Both local minima are limits almost surely and in mean of the grid
minima below with a vanishing tolerance. For $Q_{23}$ see also
[zero tolerance](#removing-the-tolerance-for-joint-triples) and
[convergence at fixed levels](#strict-levels-also-converge).
An independent AI agent checked this proof. No human has read this.

For raw cumulative data $Y(x)=W(x)+x^2/2$ put
$$
 F_1(a,b)=\frac{(Y(b)-Y(a))^2}{b-a},\qquad
 F_j(a,b)=\max_{a+d\le x\le b-(j-1)d}
   \{F_1(a,x)+F_{j-1}(x,b)\}.
$$
The local conditions compare the sum of the three old scores to
$F_2$ and, for $Q_{23}$, to $F_3$. No upper bound applies to the
new widths. The three-bin test includes moving either individual cut.
For the last inequality use [restriction](#finite-windows-with-unknown-endpoints).
A better replacement has spare length, since in the only exceptional
case $j=3$, $b-a=3d$ there is only one such list. Mixing with equal
widths makes the challenger strict. The tests are closed by continuity
of $F_j$, so the minima exist by compactness.

To see continuity, write the $j$ widths as
$d+(b-a-jd)t_i$ with $(t_i)$ in the closed unit simplex. Moving both
endpoints by at most $h$ moves each cut by at most $h$ for fixed
proportions, even when all the spare length disappears. This also
works in reverse. On a compact window Brownian paths are almost surely
Hölder of order $2/5$. Since widths are bounded below, all score changes
are then $O_W(h^{2/5})$ for fixed $d$.

Use grid step $h=d/n$ and grid cuts for candidates and challengers.
Allow a challenger to improve the triple score by at most $c n^{-1/3}$
for any fixed $c>0$.
For the upper limit round down every cut of a continuum minimiser.
The endpoints stay in the strips, and the widths stay in $[d,2d]$
since the strip edges and width limits are grid multiples. The
score changes, including those in $F_j$, are eventually smaller
in total than the tolerance. The rounded cost tends to the minimum.

For the lower limit take any converging subsequence of minimising
lists at constant count. The grid challenger maxima differ from
the continuous ones by $O_W(h^{2/5})$ by rounding down their internal
cuts. Every limit list therefore passes the continuous tests. Its cost
is the subsequential limit, since overlaps are continuous. Compactness
gives the lower limit claim. For existence on each grid, take
a full winner between $-6d$ and $6d$ with the largest count among
ties. A bin wider than $2d$ would admit a split with no score loss.
For convergence of means use the [same integrable bound](#lattice-interpretation).
The lower limit argument also works with **zero** tolerance. For
$Q_{23}$ the [reverse inequality below](#removing-the-tolerance-for-joint-triples)
gives convergence even in this case. Neither argument gives a
continuum lower bound from a fixed grid mean.

### Removing the tolerance for joint triples

**Theorem (Paper).** For $Q_{23}$ in
[the two-test window](#testing-every-triple), at each fixed $d>0$
and zero price, the grid minima with **zero tolerance** converge to
$Q_{23}$ almost surely and in mean. This uses the full grids with
$n$ steps per floor, for candidates and challengers alike. It gives
no error bound at a specified $n$.

More precisely, work in floor units and trim a passing list down
to its last cut at or before $-4$ and its first at or after $4$.
Almost surely every such trimmed list is a limit of passing lists
of the same count with rational outside cuts, widths strictly in
$(1,2)$ and strict wins against every different two- or three-bin
challenger on each triple. The approximants need only stay in
the original endpoint strips. Trimming preserves the central cost.
An independent AI agent checked the proof. No human has read this.

The difficult lists have some widths equal to one, including the
whole lattice with a phase selected from the data. We first show
that even their immobilised cuts have nonzero jumps. A small change
of the data can then make the comparisons stable under moving the
outer endpoints. We use countably many possible changes to recover
the density assertion on the original noise.

#### A record cannot coincide with a zero second difference

Use $Y(x)=B(x)+Tx^2/2$, $T=d^{3/2}$, on $[-6,6]$ with standard
Brownian motion $B$ starting at the left. Write $J_i$ for the
fitted slope to the left of $x_i$ minus that to its right. If a cut
can move even one way, $J_i\ne0$ and it has a one-sided support
$$
 \sigma B(z)\le \sigma B(x_i)+M|z-x_i|,\qquad
 \sigma=\operatorname{sign}J_i,
$$
on that side for some finite $M$, by the
[fixed-height argument](noise-response.md#which-bins-can-attain-the-floor).
These supports exclude all exact unit runs with slack on both
sides by the two-record argument there. They also exclude an
internal bin of width exactly two. Its two endpoints have inward
supports at positions separated by two, giving the same two-record
contradiction with the directions reversed. No deterministic
position from a given countable set can have even one such
support, by reflection with drift.

Suppose $J_i=0$ at an immobilised cut $q=x_i$. The two adjacent
unit bins merge with no score loss. Use a triple with one more bin
on either side available. In the merged pair of bins the remaining
cut at $q-1$ or $q+1$ can move towards $q$ through a positive
distance. The two-bin test ensures that this pair wins against all
such moves. Hence it has the one-sided support above. But also
$$
 Y(q-1)-2Y(q)+Y(q+1)=0. \tag{ZD}
$$

Here is why this coincidence is almost surely impossible, even
with $q$ selected from the path. A coincidence with an endpoint
of the horizon would give a deterministic $q$. Otherwise localise
$q$ to the interior of a short rational interval on which the
three translates by $-1,0,1$ are disjoint and interior. Use
an integer slope bound and a sign for the support and make the
interval short enough to have the support to the appropriate
edge. Traverse the three translates synchronously, reversing time
if necessary, so the support gives a running maximum of the
signed noise on the chosen translate plus a linear drift. The
three paths have joint law equivalent to independent Brownian
motions with independent normal starting values. Indeed the
connecting gaps contribute strictly positive transition densities,
also in reverse by symmetry. Write $R$ for the signed path with
drift and $Z$ for the left side of (ZD) divided by $\sqrt6$
along the interval. Their increments have nonsingular Brownian
covariance. We may discard their constant drifts by equivalence.

Let $G(t)=\max_{s\le t}R(s)-R(t)$ and write
$$
 dG=dU+dK,\qquad dZ=\gamma\,dU+\sqrt{1-\gamma^2}\,dW,
$$
where $U,W$ are independent standard Brownian motions,
$|\gamma|<1$, and $K$ is the nondecreasing running maximum,
increasing only at $G=0$. Put $H=(Z-\gamma G)/\sqrt{1-\gamma^2}$,
$\alpha=\gamma/\sqrt{1-\gamma^2}$. Then $(G,H)$ is planar
Brownian motion reflected in direction $(1,-\alpha)$ on the
boundary $G=0$. In polar coordinates on this half-plane take
$-\pi/2\le\theta\le\pi/2$. The harmonic function
$\log r-\alpha\theta$ has zero derivative in this reflection
direction on the boundary away from zero. By Itô's formula it is
a bounded martingale stopped between two positive radii. The start
has nonzero radius almost surely. Before a fixed larger radius
and the end of the interval, the chance of reaching $\epsilon$
tends to zero by the logarithm, since the angular term is bounded.
Let the larger radius tend to infinity. This rules out $G=Z=0$,
proving simultaneously that all jumps in all passing lists are
nonzero.

The exclusions using only supports of $B$ still apply after
adding any Lipschitz function to $Y$. In particular on any
*rational* pair of outside cuts, if a passing list has some
slack then no bin is exactly unit. A terminal unit run would put
a one-sided support at an integer translate of a rational point,
and a run between slacks is impossible as above.

#### Changing the data on a countable family of lines

Use directions $h$ vanishing at $-6$ with rational piecewise
constant derivative on a finite rational subdivision. Suppose
that from a path outside a Borel event $A$ one of these directions
enters $A$ for all sufficiently small $t>0$, replacing $B$ by
$B+th$. Almost surely no such path occurs. For each direction,
condition on the independent bridges on its subdivision. The
increments have a positive Gaussian density. On lines parallel
to the increment vector of $h$, almost every point outside $A$
is a right density point of the complement by Lebesgue
differentiation and Fubini. Countably many directions suffice.

We apply this twice, using any fixed count, any open rational box
of cut positions, and existence in the box of a passing list with
rational outside cuts and widths in $(1,2)$. First the comparisons
can be weak, then we require strict wins. These are measurable
events. For the weak test use compact projection, exhausting open
bounds by closed ones. For the strict test it suffices to require
in addition that each internal cut be a maximum or minimum of
the noise on one of countably many rational panels, taking the
leftmost such point. Indeed with both adjacent widths above one
each cut is a strict local extremum by the two-sided support and
[sharp contact](greedy-risk.md#3-continuity-on-a-fixed-brownian-interval).
This remains true for any Lipschitz perturbation of the noise,
since the support transfers to $B$ and its sharpness survives
the perturbation. This extra requirement gives a Borel event by
enumerating the panels and checking each resulting tuple.
Strict wins can be tested on compact challenger sets keeping a
distance at least $1/k$ from the current cuts, for all $k\ge1$.
The fixed-width simplex parametrisation of the challengers
gives measurability by compact projection.

We now prove the needed deterministic perturbation assertion on
the almost sure event above. Brownian motion is nowhere Lipschitz
on an interval, so no Lipschitz change can introduce an affine
interval. Write the trimmed list as
$x_0<\cdots<x_m$. The width bound and the definitions of the
trimming cuts give
$$
 -6<x_0\le-4<x_1,\qquad x_{m-1}<4\le x_m<6.
$$
The list has at least four bins. By the support exclusions its
positive slacks, if any, are consecutive. Denote the corresponding
bins by $p+1,\ldots,r$, where bin $i$ ends at $x_i$.
Thus $0\le p<r\le m$ and the initial and final unit runs may be
empty. Call $p<i<r$ the central cuts. They have two-sided supports.

**Far comparisons.** Denote the fitted step function by $f$. On
a triple with challenger fit $g$, let $S,S'$ be the old and new
scores there. Replacing $Y$ by $Y+th$ changes the difference to
$$
 S-S'+2t\langle f-g,h'\rangle+O(t^2).
$$
This is uniform for bounded $h'$, by expanding the squares.
At $h'=f$ on the triple, twice the inner product is
$S-S'+\|f-g\|_2^2$. Since both jumps are nonzero, the same
step function requires both of the old cuts. Thus for every
fixed $\delta>0$ there is a strictly positive uniform lower
bound on this derivative over all two-bin challengers and all
three-bin challengers moving some cut by at least $\delta$.
Use compactness and bounded slopes. This persists for $h'$
sufficiently close to $f$ in $L^1$. Such comparisons are strict
on the original list at $Y+th$ for all sufficiently small $t>0$.

If the original list is all unit, there are no other comparisons.
For each small $t>0$ move both terminal cuts slightly outwards to
rational positions and maximise the score at the old count between
them. The resulting widths are below two and tend uniformly to
one as the movements tend to zero. These fits pass the three-bin
tests by optimality and retain the strict two-bin comparisons by
continuity. The total slack is positive, so the rational-endpoint
exclusion proves that all widths exceed one. This gives the first
perturbation assertion in this case.

**Near comparisons when there is slack.** Choose rational outside
cuts within $e$ of the original ones and maximise the perturbed
score with the following extra constraints on the internal cuts
$y_i$, besides the floor.
$$
 y_i\le x_i\ (1\le i\le p),\qquad
 y_i=x_i\ (p<i<r),\qquad
 y_i\ge x_i\ (r\le i<m). \tag{OC}
$$
At a terminal unit bin move the endpoint outwards. At a terminal
bin of width two move it inwards. There is room in its strip,
since equality at $-4$ or $4$ there would give a movable cut at
$-2$ or $2$. If the terminal bin of width two carries the only
slack, take this inward movement larger than the outward movement
at the other end. In all remaining cases choose any sufficiently
small rational endpoint change in the strip consistent with the
stated directions. Here the resulting positions must be rational.
The feasible set is nonempty by keeping the internal cuts fixed.
Every feasible internal cut lies within $e$ of its original position
by the floor on its unit run, or by (OC). For small $e$ every
original positive slack stays positive and every width stays
strictly below two, using also the exclusion of internal widths
equal to two.

For a three-bin challenger clip the two new cuts to (OC), leaving
the other cuts as they were in the constrained fit. This preserves
the floor. On a unit run the displacements relative to $x_i$ must
be nondecreasing, which taking a minimum or maximum with zero
preserves, including at the terminal endpoint moved outwards.
Across the positive slacks all clipped cuts are within $e$ of the
old ones. At each cut changed by clipping, the clipped position is
$x_i$ itself. Write $z_i$ for the move from the clipped to the
challenging position there, and set the other $z_i$ to zero.
For challengers near the old cuts this same vector is feasible
from the **original** list. Indeed it respects the order on the
unit runs and is small compared to every positive slack.
A nonzero component on the initial run must be a right move of
$p$, possibly together with $p-1$, in which case
$0<z_{p-1}\le z_p$. Symmetrically on the final run only $r$
and possibly $r+1$ can move left. Ignore indices that are
not internal cuts.

Let $u_i,v_i$ be the old left and right slopes, $\mu_i=(u_i+v_i)/2$
and $J_i=u_i-v_i$. Write
$$
 L_i=2J_i\,[Y(x_i+z_i)-Y(x_i)-\mu_i z_i].
$$
With $R$ the refitting gain, the old inequalities give
$\sum L_i+R\le0$. Indeed the trial score with heights $f$ is
additive in these cut changes. On bin $k$ of original length $l_k$
and slope $f_k$ the refitting contribution is
$$
 R_k=\frac{(\Delta_k-f_k(z_k-z_{k-1}))^2}
             {l_k+z_k-z_{k-1}},
$$
where $\Delta_k$ is the change in its data increment from moving
the cuts. If each active cut can move alone, each $L_i\le0$.
For the exceptional pair $p-1,p$ we have $L_p\le0$ and
$L_{p-1}+L_p\le0$. The reversed assertion holds for $r,r+1$.
At central cuts sharp contact gives $L_i\le-M|z_i|$ for any
prescribed $M$ by taking the moves sufficiently small.

Let $a_i,b_i$ denote the averages of $h'$ on the old bins left
and right of $x_i$, with
$\nu_i=(a_i+b_i)/2$ and $\lambda_i=(a_i-b_i)/J_i$.
We use directions with $\|h'\|_\infty\le 2+2\|f\|_\infty$ and
$$
 1/2\le\lambda_i\le2,\qquad
 \lambda_{p-1}<\lambda_p,\qquad \lambda_{r+1}<\lambda_r \tag{JM}
$$
whenever the corresponding two-cut move on a unit run is present.
For moving cuts of these runs, including a single $p$ or $r$,
we also require, for $|z_i|\le1/4$ in the allowed direction,
$$
 2J_i[h(x_i+z_i)-h(x_i)-\nu_i z_i]\le -J_i^2|z_i|/4.
 \tag{SD}
$$
Such rational directions can approximate $f$ in derivative $L^1$
arbitrarily closely. First prescribe a step function on the old
bins with jumps $J_i$, increasing the jumps at the internal
indices $p,r$ by the factor $1+\kappa$ for a small $\kappa>0$.
Keep the first height unchanged. Shift its breaks very slightly
to rational positions and approximate its heights by rationals.
Shift to the left of each cut moving right and to the right of
each cut moving left. Then on the required side for length $1/4$
the derivative is as close as desired to the prescribed step
height on that side. The averages also approach their prescribed
values. At those values the left side of (SD) is
$-\lambda_i J_i^2 |z_i|$. Taking the approximations sufficiently
accurate for each fixed $\kappa$ preserves both (JM) and (SD).
Finally let $\kappa$ decrease.

**Why clipping wins.** Fix $h$ as above and $0<t\le1/4$. At the
clipped configuration and data $Y+th$, the fitted jumps have
ratios to the old jumps
$$
 \beta_i=1+t\lambda_i+o_e(1),
$$
and the fitted slope midpoints are $\mu_i+t\nu_i+o_e(1)$,
uniformly as $e\to0$. Take $e$ small enough that all ratios are
at least $1+t/3$ and have the strict ordering in (JM).
Put $D=\max_i|z_i|>0$, $\omega=1+t/4$. Then
$$
 \sum_i\beta_i L_i
 \le \omega\sum_i L_i-\frac{Mt}{12}\sum_{p<i<r}|z_i|.
$$
For example on the exceptional initial pair the extra term is
$(\beta_{p-1}-\omega)(L_{p-1}+L_p)+(\beta_p-\beta_{p-1})L_p\le0$.
The same argument applies on the final pair. Other movers have
their individual inequalities.

The perturbed trial gain from the clipped to the challenging
positions equals $\sum\beta_i L_i$ plus
$$
 \sum_i 2t\beta_i J_i
 [h(x_i+z_i)-h(x_i)-\nu_i z_i]+o_e(1)D .
$$
On unit runs use (SD). On central cuts the absolute contributions
are at most $K t|z_i|$ with $K$ depending only on the original
list and data, by the uniform derivative bound. Choose $M$ large
enough. Thus the trial gain is at most
$\omega\sum L_i-c t D+o_e(1)D$ for a fixed $c>0$.

The new refitting gain is at most
$$
 (1+K e)R+K(t+o_e(1))D\,(\Omega(D)+D),
$$
with $\Omega$ the modulus of continuity of $Y$. Indeed in the
formula for $R_k$ the final lengths differ by $O(e)$ and the
terms being squared change by at most $K(t+o_e(1))D$. Every
nonzero move starts at its original cut, so the data increment
changes differ only by the Lipschitz perturbation. The original
terms being squared are $O(\Omega(D)+D)$.

Choose $\delta\le1/4$ sufficiently small for the central contact
bounds, feasibility of the moves from the original list and
$K(\Omega(\delta)+\delta)<c/4$. This choice uses only uniform
bounds on the directions. Choose $h$ satisfying (JM),(SD) and
close enough for the far comparisons at this $\delta$. Choose any
sufficiently small $t>0$, then take $e$ sufficiently small, in
particular $1+K e\le\omega$. For $0<D\le\delta$ the full gain is
strictly negative by $\sum L_i+R\le0$. Thus a near challenger
violating (OC) loses to clipping. A challenger respecting (OC)
cannot beat the constrained maximum. The far comparisons and
two-bin tests persist as $e\to0$ by strictness and compactness.
This proves that the constrained fit passes all the tests. Its
rational outside cuts and positive total slack exclude unit bins.
It lies arbitrarily close to the original list.

The line argument now proves the first density assertion with weak
tests on the original noise. Apply it again starting from any
passing positive-slack list with rational outside cuts and widths
below two. All internal cuts now have sharp two-sided contact.
At $Y+th$ the same list strictly beats every sufficiently near
different challenger, uniformly for $\|h'\|_\infty\le2+2\|f\|_\infty$
and small $t$. Indeed moving any single cut a sufficiently small
nonzero distance decreases the score even when its neighbours are
near their original positions. Its fitted jump keeps its sign and
is bounded away from zero, so the trial loss dominates both the
bounded terms linear in distance and the quadratic refitting gain
by sharp contact. Apply this successively for the two cuts.
For far comparisons take a rational direction as above approximating
$f$ in derivative $L^1$. Thus the same list passes strictly after
the perturbation. The second line argument gives strict approximants
on the original noise. Countably many boxes give the simultaneous
assertion.

#### Passing to the grids

Take a strict approximant. In a sufficiently small closed box
about its internal cuts the total score, with outside cuts fixed,
has a unique maximum at that list. This follows by the same
single-cut sharpness argument, moving the cuts one at a time.
Take the box small enough that all widths remain in $(1,2)$
even for nearby outside cuts. Round the outside cuts to grid
points in their strips. Maximise total score over internal grid
cuts in the box. By compactness, density of the grids and the
unique maximum, the resulting cuts converge to the approximant.
For all sufficiently fine grids they pass the tests with zero
tolerance. Three-bin challengers staying in the box cannot
improve by optimality there. Otherwise infinitely many improving
challengers would have a subsequential limit either outside the
interior of the box or using two bins, contradicting strictness
on the limiting triple.

Taking strict approximants to a trimmed minimiser proves the
upper limit for the grid minima. The reverse limit and integrable
domination are as in [the original grid proof](#testing-every-triple).
This proves the theorem.

### Strict levels also converge

**Corollary (Paper).** For every fixed $d>0$ at zero price,
$Q_{23}$ has no atoms. Hence the zero-tolerance grid probabilities
converge at every strict level, including all 32 in the
[level test](#how-much-do-crossings-contribute). An independent AI agent checked
the proof. No human has read this.

Fix a level $v$ of the scaled excess $V=2d(C_d-d^2/12)$. For a list let $l_i$,
$w_i$ and $z_i$ be the width, overlap with $[-1,1]$ and mean noise
increment $\Delta B_i/l_i$ of bin $i$. Write
$$
 V=D+\sum w_i z_i^2,\qquad
 D=\frac{T^2}{12}\sum w_i(l_i^2-1),\qquad C=\sum w_i z_i .
$$
Adding drift $a$ to the noise in floor units preserves every score comparison
and adds $2aC+2a^2$ to $V$. On almost every path attaining
the level, every minimising list must have $C=0$. Otherwise
one of the two drift directions gives a strict decrease for all
small positive movements, excluded by the
[line argument](#changing-the-data-on-a-countable-family-of-lines).
We will exclude **all** passing trimmed lists with $C=0,V=v$.

**At least one positive slack.** Use the notation in the
[proof of density](#changing-the-data-on-a-countable-family-of-lines)
with $p+1,\ldots,r$ for the positive-slack bins. A cut contributing to
a bin of positive overlap is strictly between $-3$ and $3$.
For $p<i<r$ such cuts are strict local extrema of the noise.
The remaining relevant cuts on each initial or final unit run
are determined by one phase, $x_p$ or $x_r$, by integer shifts.
Count a phase only if some cut in its run is relevant. In that
case the run has at least two unit bins, since it reaches from
an outer strip strictly into $(-3,3)$.

Localise to fixed indices of the bins with positive overlap,
with those overlaps bounded below by a positive constant, and
use disjoint short rational intervals around the cuts. On
intervals for the relevant central extrema, specify a unique
maximum or minimum on a rational subinterval locating each one.
On the two intervals at the inner end of each relevant run use
the following additional restriction. For example at the initial
run write $x=x_p$, so $x_{p-1}=x-1$. The single move of $x$ right
and the simultaneous move of the two cuts right are available
through some fixed $b>0$. With $X_1(t),X_2(t)$ the respective
increments of $B$ from $x,x-1$ to the right, we must have
$$
 U_1(t)\ge0,\qquad U_1(t)+\eta U_2(t)\ge0,\qquad
 U_j(t)=Mt-\sigma_j X_j(t),\qquad 0\le t\le b .
$$
Indeed use the trial gains, a sufficiently large integer slope
bound $M$, the two jump signs $\sigma_j$ and any rational
$0<\eta<|J_{p-1}|/|J_p|$. This is where the
[nonzero jumps](#a-record-cannot-coincide-with-a-zero-second-difference)
are needed. The final run gives the reversed test. Choose $b$
small enough that these observations stay in the specified
intervals, with some room to spare. All localisations are countable.

For a phase panel of length $h$, the chance of these two supports
somewhere in that panel is $O(h^{1/2+c})$ for some $c>0$ depending
on the localisation. To see this for a right move, expose the
increments within the panel and its translate. Start both tests at
the right edges with common allowance $R$ equal to $Mh$ plus the
sum of the two oscillations. If the supports hold anywhere then
the continued motions starting at $(R,R)$ with drift $(M,M)$
must stay in a wedge of angle $\theta=\pi-\arctan\eta$ through
time $b/2$. Their increments are independent of the panels.
Without drift this costs at most
$$
 K(R/h^\beta)^{\pi/\theta}+K e^{-c' b/h^{2\beta}}
$$
for any small fixed $\beta>0$, by the
[sector and disk bounds](#why-the-first-moment-is-finite).
Restoring the fixed drift raises the bound to any fixed power
less than one and costs a constant by Hölder. Since
$E R^q=O_q(h^{q/2})$ for $q>0$ and $\pi/\theta>1$, this proves
the claim. Use independent increments in the separate intervals
for the two phases.

Now expose the increments within all the short intervals. For
$k\le2$ relevant phases use one panel each, replacing each phase
by a panel endpoint and translating its run accordingly. The
other relevant cuts are known by the specified extrema. On paths
with a fixed Hölder bound of order $1/2-\xi$, the relations
$C=0,V=v$ then require, for the resulting nominal quantities,
$$
 \left|\sum w_i z_i\right|\le K h^{1/2-\xi},\qquad
 \left|\sqrt{\sum w_i z_i^2}-\sqrt{(v-D)_+}\right|
       \le K h^{1/2-\xi}.
$$
Use only the fixed indices of positive overlaps. Their weights
stay bounded below and change by $O(h)$, as does $D$. Taking
the norm before estimating the error gives this bound even
when $v-D$ vanishes. The Hölder bound can be dropped after
this implication.

There are two or three such bins, since an internal bin cannot
have width two. Their nominal increments each contain a separate
unexposed Gaussian gap of variance bounded below. Thus the
coordinates $\sqrt{w_i}z_i$ have bounded conditional joint
density. The two displayed restrictions together have volume
$O(h^{1-2\xi})$. Resolve the vector along $(\sqrt{w_i})$ and
its orthogonal complement. The first component lies in an interval
of this tolerance $O(h^{1/2-\xi})$, so the orthogonal norm also
lies in a shell of that thickness and bounded radius, even in
dimension one. Multiplying by the support bounds and summing
over $O(h^{-k})$ choices gives
$O(h^{1-2\xi-k/2+kc})$, tending to zero for small enough $\xi>0$.
Use countably many Hölder bounds and exponents.

**All bins unit.** A fixed phase is immediate by a normal
density. For phase $s\in(0,1)$ the three unit increments $X_i$
between $-2+s,-1+s,s,1+s$ have weights $s,1,1-s$. On compact
subintervals of $(0,1)$ their joint process is equivalent to a
three-dimensional Brownian motion with constant nonsingular
covariance and a nonsingular normal starting law. Use four
disjoint translates as for (ZD), then difference consecutive
coordinates. It suffices to work with that Brownian motion.
For $v>0$ the conditions $C=0,V=v$ describe a smoothly moving
nondegenerate ellipse in three-space. Indeed in the coordinates
$\sqrt{w_i}X_i$ this is a great circle of radius $\sqrt v$ with
normal $(\sqrt{w_i})$.

The expected time in its $\epsilon$-tube is $O(\epsilon^2)$ by
bounded densities and a cover by $O(1/\epsilon)$ balls at each
time. But a hit before a fixed interior cutoff gives conditional
expected occupation at least $c\epsilon^2\log(1/\epsilon)$.
At time $t$ after the first hit, for $\epsilon^2\le t\le t_0$
with fixed small $t_0$, an arc of length comparable to $\sqrt t$
on the new ellipse is within $K\sqrt t$ of the hit point by
smooth motion. Its tube contains disjoint balls of radius
$\epsilon/4$ with total volume at least $c\epsilon^2\sqrt t$
by uniform nondegeneracy. The transition density there is at
least $c t^{-3/2}$. Integrate by the strong Markov property.
Letting $\epsilon$ decrease excludes the hit. For $v=0$ even
two of the three coordinates must hit zero together, excluded
by planar polarity. Countably many intervals and cutoffs suffice.
This proves the corollary. In particular, for any fixed finite
set of thresholds, all the corresponding decisions are eventually
correct almost surely, by [convergence of the minima](#removing-the-tolerance-for-joint-triples).
There is no rate in this assertion.

### Counting interior cuts with movable neighbours

**Theorem (Paper).** In floor units let $Y(t)=B(t)+Tt^2/2$ on
$[-6,6]$, with $B$ standard Brownian motion from the left endpoint
and $T=d^{3/2}$ for fixed $d>0$. Fix $0<\rho\le1$ and an integer
$n\ge1$. Count the **distinct tuples** $x=(x_0,\ldots,x_n)$ for
which some $y_-,y_+$ give an increasing list
$$
 y_-,x_0,\ldots,x_n,y_+
$$
in this interval with all widths in $[1,2]$, both outer widths
at least $1+\rho$, and every triple passing both
[score tests](#testing-every-triple) at zero price. The two outside
cuts can depend on the entire path and the tuple. They do not
contribute multiplicity. Write $s(x)=\min_{1\le i\le n}
(x_i-x_{i-1}-1)$. Almost surely all these slacks are positive, and
$$
 E\sum_x (1+\log(1/s(x)))^p <\infty
 \qquad (0\le p<4). \tag{IC}
$$
The count with any Borel restrictions on the path and tuple has the
integral below. An independent AI agent checked the argument.
No human has read this.

This gives a first moment upper bound for existence. One can
also [count just one cut per list](#projecting-a-list-onto-one-cut)
and remove duplicate points, even with a loss budget. The assertion requires
slack on **both** outside bins. It cannot count all lists with free
endpoints. With positive probability even a continuum of translates
of the unit lattice pass both tests, by the strict two-bin loss at
zero noise and the absence of three-bin moves there.

**The supports at a cut.** Let $J_i=u-v$ at $x_i$, where $u,v$
are the fitted data slopes immediately to the left and right.
A single cut can move to any $z$ preserving the floor. Keeping
the two fitted slopes fixed gives trial gain
$$
 2J_i\left[Y(z)-Y(x_i)-(u+v)(z-x_i)/2\right]. \tag{CS}
$$
This follows by writing the score on a bin as the maximum of
$2f\Delta Y-lf^2$ over $f$. The gain must be nonpositive. Gains add
when moving two consecutive cuts together in their triple. A movable
cut has $J_i\ne0$ since otherwise refitting after every single move
would force $Y$ affine on an interval. No exact unit gap occurs
almost surely, by the
[two-record argument](noise-response.md#which-bins-can-attain-the-floor).
Indeed a maximal run of unit gaps here has two internal ends with
outward moves by the exterior slack, precisely the two one-sided
supports used to rule out such a run there. The argument is simultaneous
over positions, signs and positive radii. Thus all $J_i$ are nonzero.

Set $\Lambda=1+12T+2\sup|B|$. On $\Lambda\le C$, $C\ge1$,
(CS) gives, with $\sigma_i=\operatorname{sign} J_i$,
$$
 V_i^\pm(t)=Ct-\sigma_i[B(x_i\pm t)-B(x_i)]\ge0
$$
for $t$ up to the slack on the respective side. The constant $C$
bounds the sum of the absolute signal derivative and any absolute
fitted slope. For two consecutive cuts displaced the same distance
in the same direction, the weighted sum of the two $V$'s with
weights $|J_i|$ is nonnegative whenever the move is feasible.
This last test can continue after one single move ceases to be
feasible.

#### The integral for the expected count

For deterministic $x$ choose a positive arm length on each side of
each cut. The lengths may be Borel functions of $x$ bounded by the
respective slacks, using $\rho$ on the two outer sides. The arms
must have disjoint interiors. Restrict to $x$ geometrically possible
with positive slacks. For each of the $2^{n+1}$ choices of signs
use the following independent measures to build the path.

* On an arm of length $a$ give $V$ the positive Brownian entrance
  measure $H_C^a$ with drift $C$. At $t>0$ its entrance density
  is $q_t^C(z)=2z\varphi_t(z-Ct)/t$ for $z>0$, followed by Brownian
  motion with drift $C$ killed at zero until $a$. Here $\varphi_t$
  is the centred normal density of variance $t$. At an intermediate
  time the remaining survival weight is still to be included.
  Recover the outward noise increment as $\sigma_i(Ct-V(t))$.
* Use ordinary independent Brownian increments on all remaining
  intervals. Concatenate the increments from the left endpoint,
  traversing the left arms in reverse.

Call the product measure $\mathcal H_{x,\sigma,C}$. Let $F$ be
a nonnegative Borel function of $(B,x,\sigma)$ supported on paths
and tuples satisfying all the displayed arm inequalities. Then
$$
 E\sum_{x,\sigma} F(B,x,\sigma)
 = 2^{-(n+1)}\sum_\sigma
   \int\!\!\int F(B,x,\sigma)\,d\mathcal H_{x,\sigma,C}(B)\,dx.
 \tag{CI}
$$
On the left count only points satisfying the arm inequalities.
One can take $F$ to impose $\Lambda\le C$, the existence of the
two outside cuts with the score tests and indicated signs, and
any further restrictions on the tuple and path. Existence is
measurable by compact projection, taking a countable union of
closed lower bounds on strict inequalities when needed. Different
outside cuts cannot give different signs for the same tuple, by
[sharp contact](greedy-risk.md#3-continuity-on-a-fixed-brownian-interval).
The cutoff $C$ is deterministic. To remove it, sum (CI) on disjoint
bands of $\Lambda$ with $C$ the upper endpoint of each band.

**Proof of (CI).** First mark the ordinary maximum of Brownian
motion on one deterministic interval. Its location is unique almost
surely, by comparing the maxima on disjoint rational subintervals
with a gap. With respect to location $dx$, the two downward paths
from the maximum to the endpoints have joint measure
$\tfrac12 H_0^a H_0^b$, with $a,b$ the distances to the endpoints.
Here and below use increments on the interval, so the value at the
maximum relative to the left endpoint is the end value on the
left arm.

To verify this, specify values at a finite subdivision including
the right endpoint. For a subinterval of length $t$ from $u$ to
$v$ the transition density below $m>\max(u,v)$ is
$\varphi_t(v-u)-\varphi_t(2m-u-v)$ by reflection. For the maximum
to be in a given subinterval at height in $dm$, differentiate
only its factor in the product and multiply by $dm$. Its derivative
is
$$
 \tfrac12\int_0^t q_s^0(m-u)q_{t-s}^0(m-v)\,ds,
$$
since $q_s^0(z)/2$ is the first passage density to $z$ and passage
times convolve. The remaining factors are exactly the killed
transitions on the two arms. Subdividing further localises the
maximum and proves the formula on path space. The same holds for
a minimum by reflection.

Now partition the horizon into deterministic dyadic panels and
temporarily require each $x_i$ to maximise $\sigma_i B$ in its
panel. Also require that each arm reaches its panel edge, so all
these panels are distinct up to endpoints. These extra requirements
increase to the full count under refinement, since every two-sided
cone point is a strict local extremum by sharp contact. There are
almost surely no such points on panel edges. Apply the maximum
formula independently on the selected panels, keeping independent
noise outside. At fixed $x$ the only change from (CI) on an arm is
as follows. Up to the panel edge at distance $\delta$, give $V(t)-Ct$
measure $H_0^\delta$. Thereafter run $V$ with drift $C$ killed
at zero through $a$.

These finite measures increase as $\delta\downarrow0$, since imposing
$V(t)\ge Ct$ up to the old edge recovers the old measure by the
killed transition law. To identify the limit, the entrance density
at $t>\delta$ before later survival is
$$
 \int_0^\infty q_\delta^0(z)
  p_{t-\delta}^{C,+}(z+C\delta,y)\,dz,
\quad p_v^{C,+}(u,y)=
 e^{C(y-u)-C^2v/2}\big[\varphi_v(y-u)-\varphi_v(y+u)\big].
$$
It converges to the derivative in $u$ at zero of $p_t^{C,+}(u,y)$,
namely $q_t^C(y)$. Indeed $\int z q_\delta^0(z)\,dz=1$ and
$\int(\delta+z^2) q_\delta^0(z)\,dz=O(\sqrt\delta)$, and the first
two derivatives are bounded for fixed $t,y,C$ and $\delta<t/2$.
This identifies all finite dimensional measures by monotone
convergence, including the finite total mass at time $a$. Monotone
convergence over panels and locations proves (CI).

As a check, count ordinary maxima with two fixed arm lengths $a,b$,
using just one point, sign $+1$ and $C=0$. The integral gives
intensity $1/(\pi\sqrt{ab})$ per unit length, since the two entrance
masses are $\sqrt{2/(\pi a)}$ and $\sqrt{2/(\pi b)}$.

#### Why the first moment is finite

Write $s_i=x_i-x_{i-1}-1$ and
$2^{-m_i-1}<s_i\le2^{-m_i}$ for $1\le i\le n$. Set
$m_0=m_{n+1}=0$. Use arm lengths
$$
 a_i=r2^{-m_i},\qquad r=\min(\rho,1/16)/2.
$$
Here $a_i$ is used on both sides facing gap $i$, with $a_0,a_{n+1}$
used once each at the outside. The product of inverse square roots of
all arm lengths is $r^{-n-1}2^{\sum m_i}$. Its growth cancels the
volume bound $12\cdot2^{-\sum m_i}$ for the tuple. This leaves a
sum over the indices $m_i$, for which single moves alone give no
saving.

**A bound on each arm.** Below, constants can depend on $n,\rho,T$.
An arm of length $a$ has mass
$2\varphi_a(Ca)+2C\Phi(C\sqrt a)$, at most $K(1+C)/\sqrt a$.
The mass with $\sup|V(t)-Ct|>u\sqrt a$ is at most
$$
 K(1+C)e^{-c u^2}/\sqrt a. \tag{AT}
$$
For drift zero the mass reaching $u\sqrt a/2$ before killing is at
most $2/(u\sqrt a)$ by gambler's ruin. Start at positive time
$\delta$, use $\int z q_\delta^0(z)\,dz=1$, and let $\delta$
decrease to zero. Reaching twice that height by $a$ then costs
at most $2e^{-u^2/8}$ by reflection. For positive drift first use
this tail through $b=\min(a,C^{-2})$ with the density factor
$e^{CV(b)-C^2 b/2}$ on $H_0^b$. Since $C\sqrt b\le1$, summing in
unit ranges of $\sup V/\sqrt b$ retains a Gaussian tail on this
scale. On the rest of the arm drop killing and use reflection.
This proves (AT), since $1/\sqrt b\le(1+C)/\sqrt a$.

Group the indices by $L\le\max_i m_i<2L$ for dyadic $L$ large.
Fix $P=3n+30$. It suffices to work with $\Lambda\le C=A\sqrt{\log L}$
for a sufficiently large constant $A$. Indeed on each further band
$C'<\Lambda\le2C'$ use (CI) with slope $2C'$. One of the finitely
many arms or independent gaps then has noise oscillation at least
$c C'$ for $C'$ large. By (AT) and reflection, after the volume
cancellation, the cost per index vector is at most a polynomial
in $C'$ times $e^{-c'(C')^2}$. Summing over doubled cutoffs gives
$O(L^{-P})$ per vector. The same argument gives a finite contribution
for each bounded index vector. Below any fixed polynomial in
$\log L$ is denoted by $(\log L)^{O(1)}$.

**A large change of scale.** For a gap with a much shorter arm than
its left neighbour, put $g=m_i-m_{i-1}>0$. Use the left arms from
$x_{i-1},x_i$ of lengths $b=a_{i-1}$ and $a=a_i=b2^{-g}$. Moving
both cuts left by any common distance through $b$ is allowed, since
the first bin can shrink by $b$ and the shared width does not change.
Suppose $|J_i|\ge\eta |J_{i-1}|$, $0<\eta\le1$. On $[0,b]$ write
$V_1,V_2$ for the two processes in that order, continuing the
second into the free noise after $a$. By (CS) we have
$$
 V_1\ge0,\qquad V_1+\eta V_2\ge0.
$$
Indeed these follow from $V_1\ge0$ and the actual weighted sum,
regardless of the unknown ratio. The continuation is available
independently, since $b$ stays clear of the opposite arm in gap $i$.
The analogous constraints hold to the right when
$g=m_i-m_{i+1}>0$, with $|J_{i-1}|\ge\eta |J_i|$.

For $g\ge G=(\log L)^3$ the mass on these two arms with the indicated
constraints is at most
$$
 (ab)^{-1/2}(\log L)^{O(1)}g^2\,2^{-g(\nu-1)/2},
 \qquad \nu=\frac{\pi}{\pi-\arctan\eta}. \tag{WA}
$$
Here are the details. Start the two coordinates with $H_C^a$
independently. After $a$ both have independent Brownian increments
with drift $C$, required to remain in a wedge of angle $\pi/\nu$
through $b$. Keep only a time $t=b/(g C^2)$ after $a$. Without
drift, starting at $z$, survival costs at most
$$
 K(|z|/R)^\nu+K e^{-c t/R^2},\qquad
 R^2=t/(D g).
$$
The second term bounds staying in the disk of radius $R$, by
checking successive times $R^2$ apart. For the first term the
probability of reaching the circle before the sides from polar
coordinates $(s,\theta)$ in the wedge is
$\tfrac4\pi\operatorname{Im}\operatorname{arctanh}
((s/R)^\nu e^{i\nu\theta})$ for $s<R$. This bounded harmonic
function has boundary values one on the arc and zero on the
sides. The finitely many corners are polar for planar Brownian
motion by the [log radius argument](noise-response.md#which-bins-can-attain-the-floor).
The series for $s\le R/2$ and the trivial bound otherwise give the
estimate. Restoring drift by Hölder raises the bound to $1-1/g$
and costs a factor $\exp((g-1)C^2t)\le e$. By (AT), under
$H_C^a H_C^a$ the moments of $|z|/\sqrt a$ through order two
are bounded by $(1+C)^{O(1)}/a$. Thus the power term integrates
to at most
$$
 a^{-1}(1+C)^{O(1)}g^2\,2^{-g\nu/2}.
$$
The exponential term is smaller for a sufficiently large fixed
$D$. This proves (WA).

Take $\eta=D_0\log L/g$ with a sufficiently large fixed $D_0$.
Since $\nu-1\ge\eta/(2\pi)$, (WA) and the other arm masses cost
$O(L^{-P})$ per index vector after volume cancellation. The
conditions in (WA) involve only deterministic signs and $\eta$.
There is no conditioning on a chosen pair of slopes.

**Small jumps forced by the changes.** Record
$$
 g_j=\max(0,m_j-m_{j-1},m_{j+1}-m_{j+2})\qquad (0\le j\le n),
$$
omitting undefined terms. Outside events of total cost $O(L^{-P})$
per index vector, every witnessing pair of outside cuts must have
$$
 |J_j|\le b_j=2C D_0\log L/g_j\quad\text{when }g_j\ge G .
$$
Indeed use the comparison giving that change and bound the other
jump by $2C$. The possible bad events are covered by the finitely
many arm tests (WA), even if different pairs witness different
ratios.

We can also exclude consecutive jumps both at most
$\tau=\kappa/\sqrt{\log L}$ in magnitude at the same cost, for
a sufficiently small fixed $\kappa>0$. On their triple all three
slopes differ by at most $2\tau$, so the score above one bin is
at most $24\tau^2$. The two-bin test by completing the square
requires $Y$ within $6\tau$ of the outside chord throughout the
middle bin. The interval from $1/4$ to $3/4$ into that bin is
deterministic given $x$ and clear of all arms. In disjoint intervals
of length $4096\tau^2$ there the midpoint deviations from their
own chords are independent normals of variance $1024\tau^2$ with
deterministic means. Each must be within $12\tau$ of zero, of
probability below $1/2$. This costs $O(e^{-c/\tau^2})$ before
the other arm factors. This reasoning applies also at either
outer triple, since its middle bin is still known.

For $L$ large the bounds $b_j$ above are below $\tau/2$. Thus no
two consecutive $g_j$ are at least $G$, and neither endpoint can
have $g_j\ge G$. Indeed $g_0\le m_1\le g_1$ and
$g_n\le m_n\le g_{n-1}$. Mark each $j$ with $g_j\ge2G$. Then
$$
 1\le j<n,\qquad m_j,m_{j+1}\ge g_j/2.
$$
For example if $g_j=m_j-m_{j-1}$, then $m_j\ge g_j$ and
$m_j-m_{j+1}\le g_{j-1}<G$. The other case is symmetric.

**Two more moves per mark.** Merge bins $j,j+1$ meeting at $x_j$.
The score cost is at most $J_j^2$ by the weighted variance formula
and the upper width bound. The merged fitted slope differs from
either old slope by at most $b_j$. Move the cut at $x_{j-1}$
right into the merged bin by any distance up to $1/8$, as a
two-bin competitor on the triple ending at $x_{j+1}$. The new
jump before moving has the old sign and magnitude at least
$\tau/2$, since $|J_{j-1}|>\tau$. Applying (CS) to these trial
slopes forces $V_{j-1}^+(t)\ge-b_j^2/\tau$ through $1/8$.
The triple starting at $x_{j-1}$ likewise forces
$V_{j+1}^-(t)\ge-b_j^2/\tau$ on the other side. The new arms
extend the old ones facing gaps $j,j+1$. They stay disjoint over
all marks since the pairs of gaps are disjoint.

For one such arm with old length $a\le r2^{-g_j/2}$, conditional
on its end value $z$, the chance of the continuation is at most
$K(1+C)(z+b_j^2/\tau)$. Indeed survival for time $t$ from $u>0$
with drift $C$ equals
$\Phi((u+Ct)/\sqrt t)-e^{-2Cu}\Phi((Ct-u)/\sqrt t)$, here with
$t\ge1/16$. By (AT) this gives at most
$a^{-1/2}(\log L)^{O(1)}/g_j^2$ on each extended arm.
Finally condition on all these pieces and expose the rest except
the central half unit of gap $j$ for each mark. Each marked $J_j$
depends on its own missing increment with coefficient at least
$1/2$ in magnitude, and on no other missing increment. Independent
normal densities give a further factor at most $K b_j$ per mark.
The small jump restrictions are imposed **after** using their
deterministic upper bounds for the continuation tolerances.
Combining the estimates after volume cancellation costs at most
$$
 O(L^{-P})+(\log L)^{O(1)}\prod_{j\ {\rm marked}} g_j^{-5}
$$
per index vector.

**Summing the indices.** For a marked $j$ let $w_j$ be the least
power of two at least $g_j$, and give every unmarked position
$w_j=2G$. There are $(\log L)^{O(1)}$ choices of marks and
$w$'s. Each positive difference $m_i-m_{i-1}$ is bounded by $w_i$,
and each negative one in absolute value by $w_{i-2}$. Thus each
$w_j$ bounds at most two differences once their signs are fixed.
The differences over $1\le i\le n+1$ sum to zero. One positive
difference is at least $L/n$, so specify its position and recover
it from the others. This gives at most
$K L^{-1}\prod_j w_j^2$ index vectors for each choice. At least
one marked $w_j$ is at least $L/n$. Summing, the expected count
in this dyadic range of $\max m_i$ is at most
$L^{-4}(\log L)^{O(1)}$. Summation over dyadic $L$ proves (IC).

#### Projecting a list onto one cut

**Corollary (Paper).** For $v$ fixed let $E_v$ be the event
that some radius-six list passing both tests has $C_d\le v$.
Fix $0<\rho\le1$ and distinguish the bins of width at least
$1+\rho$ in floor units. Call $E_v^0$ the event that such a
list exists with at most one distinguished bin. On each qualifying
list with at least two distinguished bins select the cut nearest
zero between the first and last of them, including the right end
of the first and the left end of the last. Take the leftmost in
a tie. Let $M_v$ count distinct selected points over all such lists.
Then
$$
 \Pr(E_v)\le\Pr(E_v^0)+E M_v,\qquad E M_v<\infty.
$$
Only one location and its two arms are needed in (CI) for the
second term. The indicator still has to check existence of an
entire list. No numerical upper bound on this integral is claimed.
This deduction awaits independent AI review. No human has read this.

**Proof.** Two consecutive distinguished bins give just one
intervening cut with support on both sides through distance $\rho$.
For these cuts the one-point version of (CI) with fixed positive
arms gives finite expectation by (AT), summing the same bands of
$\Lambda$. Otherwise keep all the cuts between the two distinguished
bins. They form a tuple in (IC), counting the two distinguished
bins as its outer bins. Sum (IC) over the finitely many possible
tuple sizes. This bounds the number of distinct selected points
even with arbitrarily small slack next to them. Every selected
point has positive slack on both sides by the two-record argument.
For the one-point integral use equal arms of lengths $2^{-j}$
for $j$ sufficiently large, with the event that a list selecting
this point has at least this much slack on both sides. Take
the increasing limit of these counts. Existence for each $j$
is measurable by the same compact projection, using closed
exhaustions also for ordering and tie breaking. This proves the
claim by monotone convergence.

**Passing to small outside slacks (Paper).** At any fixed $v$,
one can also dispense with the exceptional term in a limit.
For $j=1,2,\ldots$ let $A_j$ require a list with $C_d\le v$
and **all** widths in $[1+2^{-j},2]$ in floor units. Then
$$
 \Pr(Q_{23}\le v)=\lim_{j\to\infty}\Pr(A_j).
$$
Indeed the events increase. Almost surely $Q_{23}<v$ whenever
$Q_{23}\le v$, by [absence of atoms](#strict-levels-also-converge).
The [density argument](#removing-the-tolerance-for-joint-triples)
then supplies a list with positive slack in every bin.

For a one-point formula at finite $j$, take the nearest-to-zero
interior cut of each eligible list, breaking ties to the left.
Of the possible points take the leftmost. There are finitely many
almost surely by the preceding argument. This selection is measurable
by the same compact exhaustions, testing existence also to the left
of rational thresholds. Apply (CI) to the selected point with arms
$2^{-j}$, summing signs and bands as before. The count is now
exactly $1_{A_j}$. Omitting the leftmost selection gives an upper
bound. Passing to the limit would require control of those upper
bounds as the slacks shrink. This formula still tests for the
existence of a completion. The argument awaits independent AI
review. No human has read this.


### When the two tests require different cuts

**Theorem (Paper).** At zero price, radius $6d$ and central half-width
$d$, use [the local minima](#testing-every-triple). Let
$Q_3$ impose just the three-bin replacements and let
$S=\max(Q_2,Q_3)$. The two minima in $S$ may use different lists on
the same path. Let $J$ impose all three-to-two replacements and allow
any **single** cut to move between its neighbours, meaning that the
list must also win every two-to-two comparison. Then
$$
 Q_2\le J\le Q_{23},\qquad S\le Q_{23}.
$$
At $d=1.9$ and zero price,
$$
 \Pr\{S<0.71,\ J>0.92\}>0.
$$
Thus even the decisions at $r_*$ can differ. The strict mean gain
$E(Q_{23}-S)>0$ holds at **every** floor by the
[large peak comparison](#the-gain-from-applying-both-tests).
This proof has had no independent AI review. No human has read this.

In floor units put $T=d^{3/2}$, $A=T^2/12$ and
$Y=B+Tx^2/2$, with $B$ standard Brownian motion. A bin of width $l$
with mean data slope $v$ and midpoint $m$ has scaled loss density
$A l^2+(v-Tm)^2$. All local tests use chord scores $l v^2$.
The inequalities follow by inclusion, since every pair belongs
to a triple. The compactness proof for $Q_{23}$ applies to $J,Q_3$ too.

**Forcing the central cuts.** Consider a deterministic cumulative
data path with $Y(0)=0$ and slopes
$$
 -e,\quad -p,\quad p,\quad e
 \qquad\text{between the breaks }-1,0,1,\qquad 0\le e<p.
$$
Every list passing the tests for $J$ has cuts at all three breaks.
In fact there is a quantitative version. Let $D$ be the squared
$L^2$ error of averaging this slope on a candidate list. Some
allowed comparison gains at least $cD$ in score, for a constant
$c>0$ depending on the slopes. This remains true when the four slopes
are perturbed slightly with the breaks fixed and the exterior slopes
constant on each side. An unchanged cut is allowed. A score gain is
exactly the decrease in squared error.

Call bins meeting $[-1,1]$ in positive length active. There are
inactive neighbours on both sides. One active bin must equal
$[-1,1]$. Replacing it and its two neighbours by a split at zero
strictly improves the score, since its error $2p^2$ exceeds that of
the two mixed bins, each costing less than $(p-e)^2$.

For two active bins write the cuts as $-1-\alpha,y,1+\beta$,
reflecting so $y\ge0$. Sliding $y$ to zero strictly improves the
score if $y>0$. Indeed on moving the cut from zero towards $y$, the
left mean $v_L$ is nonpositive and the right mean $v_R$ is in $(0,p]$.
The derivative of the sum of scores is
$(v_L-v_R)(2p-v_L-v_R)<0$. With $y=0$ any excess on either outside
bin can be trimmed by moving its outer cut to the break, expanding
the inactive neighbour. This strictly improves the score.

For three active bins write the inside cuts as $-x,y$ with
$0<y\le x<1$, $x+y\ge1$. Put $s=1-x$, $t=1-y$ and let
$\alpha,\beta$ be the lengths outside $[-1,1]$ on the two ends.
The three errors sum to
$$
 D=(p-e)^2\left(\frac{s\alpha}{s+\alpha}
                +\frac{t\beta}{t+\beta}\right)
     +4p^2\frac{xy}{x+y}.
$$
If a split at zero does not improve this, then
$$
 \frac{4xy}{x+y}\le k^2\left(
 \frac{x\alpha^2}{(1+\alpha)(s+\alpha)}
 +\frac{y\beta^2}{(1+\beta)(t+\beta)}\right)
 \le\frac23 k^2(x+y),\qquad k=1-e/p.
$$
Indeed the split has error $(p-e)^2[\alpha/(1+\alpha)+
\beta/(1+\beta)]$, and $\alpha,\beta\le2$.
Consequently $y/x\le2-\sqrt3$, so $s\le y<0.27$.
Now replace the first two active bins and the preceding inactive
one by a split at $-1$. The score gain is
$$
 s\left((p-e)^2\frac{\alpha}{s+\alpha}
        -4p^2\frac{y^2}{(x+y)(1+y)}\right).
$$
Here $\alpha/(s+\alpha)\ge1-s>0.73$. The preceding inequality gives
$y/(x+y)\le k^2/3$ since $x/(x+y)\ge1/2$. Hence
$4y^2/((x+y)(1+y))\le4k^2 y/3<0.36k^2$, as required.

**Uniformity near the breaks.** If the ratio of the
maximum gain to $D>0$ tended to zero along lists with slopes tending
to the displayed ones, every limit list would pass both tests, by
continuity. Thus it would contain the three breaks. Pass to a fixed
number of active bins and a fixed orientation. With two active bins
we have $y,\alpha,\beta\to0$. Sliding $y$ to zero, trimming the left
end to $-1$ and trimming the right end to $1+y$ give separate gains
bounded below by positive constants times $y,\alpha,\beta-y$
respectively. These are comparisons with the original list. The
derivatives per unit moved tend to $4p^2,(p-e)^2,(p-e)^2$.
The error is $O(y+\alpha+\beta)$.

With three active bins we have $s,y,\beta\to0$. The comparison at
$-1$ gains at least a constant times $s$. Moving $y$ to $s$
gains at least a constant times $y-s$, and trimming the last end
to $1+y$ gains at least a constant times $\beta-y$. The limiting
rates are $(p-e)^2,4p^2,(p-e)^2$ respectively. In the first comparison
the two scores coincide at $s=0$ for all the perturbed slopes, since
the two exterior bins then have the same slope. In all these moves
the rates follow by differentiating squared increments divided by
length on the indicated pieces, with denominators bounded away from
zero. The error is $O(s+y+\beta)$. Both cases contradict a ratio
tending to zero, proving the quantitative assertion.

**A crossing at ordinary heights.** Set $d=1.9$, $p=2.4$, $e=0.4$.
For this path all lists passing the joint tests have
$$
 J=Q_{23}=\frac{A+(p-T/2)^2}{d}>0.926.
$$
The unit lattice with cuts at half integers passes the three-to-three
test, since every triple is rigid. It gives
$$
 Q_3\le\frac{A+((p+e)/2-T)^2/2}{d}<0.693.
$$
Use endpoints $-4.5,4.5$ for this lattice.

For $Q_2$, fix a cut at $-s$, $s=1/16$, and take exact unpriced
winners separately on $[-5,-s]$ and $[-s,5]$, choosing the largest
count in a tie to ensure widths at most two. The last left bin
has width one. Its error is minimised uniquely at that width by
the formula for mixing two slopes, and the remaining bins are pure.
The first right bin ends at 1. To see this, let its end be $v$.
For $v>1$ mixing in the exterior strictly increases the error, since
$e\ne p(1-s)/(1+s)$. For $1-s\le v<1$ the saving in this bin over
ending at 1 is
$$
 \frac{4p^2s^2(1-v)}{(s+v)(s+1)}.
$$
The next bin loses at least $(p-e)^2(1-v)(1-s)$, which is larger.
All other bins can be pure when $v=1$.

The two bins meeting at $-s$ have total error
$$
 (p-e)^2s(1-s)+4p^2s/(1+s)<(p-e)^2/2 .
$$
Each triple straddling this cut contains either $[-2,1]$ or
$[-1,2]$. On either subinterval even an unrestricted single cut
leaves error at least $(p-e)^2/2$. Indeed the chord score is convex
between breaks as a function of the cut, so test the two breaks
and no cut. Restriction to the subinterval can only reduce the error
after refitting. Thus both straddling triples win strictly, and the
other triples pass by construction. The two central overlaps are
$1-s,1+s$. With $w=T(1/2+s)-p(1-s)-es$ and
$z=p(1-s)/(1+s)-T(1-s)/2$ we get
$$
 Q_2\le\frac{(1-s)(A+w^2)+(1+s)(A(1+s)^2+z^2)}{2d}<0.703 .
$$
The displayed numerical comparisons follow from $2.6189<T<2.619$.

These bounds persist with the slack in the theorem on a uniform
neighbourhood of the cumulative data. Indeed every limit of passing
lists still passes, so $J$ cannot jump down. The rigid lattice is
always available for $Q_3$. For $Q_2$ the separate winners have
only winning limits at their fixed endpoints and hence the same two
central bins in the limit. The strict straddling inequalities persist
uniformly by compactness. Brownian motion has full support on the
continuous paths pinned at zero, giving positive probability.

### Sharing two bins between neighbouring triples

**Theorem (Paper).** In the [radius-six window](#testing-every-triple)
at price zero, agreement on the cut nearest zero need not suffice.
At $d=1.9$, requiring agreement on **both bins** meeting there can
reverse the decision at $r_*$. This holds for continuous cuts.

Work in floor units. Mark a cut $t$ nearest zero, allowing either
choice at a tie. Write the five consecutive cuts around it as
$a,i,t,k,b'$. Thus $i+t\le0\le t+k$. There are always two bins
on each side since $|t|\le1$ and the endpoint strips start at
distance four. The left and right triples are
$$
 (a,i,t,k),\qquad(i,t,k,b').
$$
A tested triple must beat or tie every two-bin and every three-bin
replacement at its own endpoints. Use the usual loss $C_d$ on
$[-1,1]$ in floor units. Define the following minima on one path.

* $D_{\rm sep}$ takes the larger of two minima, one testing just
  the left triple and one just the right. Each chooses a full list.
* $D_{\rm cut}$ minimises the larger of the two losses over such
  pairs of lists with a common marked $t$.
* $H_j$ minimises over one list. Test the first $j$ triples on
  each side, starting with the displayed triples and moving out
  one bin at a time. Stop at the end of the list if reached sooner.
  Write $H_1^{(2)}$ for $H_1$ with only the two-bin challengers.
* $D_{\rm omit}$ takes the larger of two minima, each testing
  **every** triple except one of the two displayed triples,
  omitting the left in one list and the right in the other.

For every $d>0$ with $b=d^2/12$,
$$
 \begin{aligned}
 b\le U\le D_{\rm sep}\le D_{\rm cut}\le H_1\le H_2\le H_3\le H_4=Q_{23},\\
 D_{\rm sep}\le D_{\rm omit}\le Q_{23},\qquad
 \Pr\{D_{\rm omit}<b+\epsilon,\ H_1^{(2)}>3b-\epsilon\}>0
 \quad(\epsilon>0).
 \end{aligned}
$$
At $d=1.9$ put $V(M)=2d(M-b)$. For every fixed $v\ge1/4$,
$$
 \Pr\{V(D_{\rm cut})<v-0.01,\ V(H_1)>v+0.01\}>0. \tag{SC}
$$
Thus **each** of the [32 levels](#how-much-do-crossings-contribute)
$v=j/4$ has a strictly higher crossing probability for $H_1$ than
for $D_{\rm cut}$. The paths may depend on the level. At the
equal-bin benchmark we also have the wider separation
$\Pr\{D_{\rm cut}<0.81,\ H_1>0.88\}>0$. This proof has had no
independent AI review. No human has read this.

**Joining the lists.** Given $i,t,k$, minimise the cost strictly
to the left of $i$ subject to the required left tests. Do the same
on the right of $k$ with the right tests. Add these two minima and
the two central bin costs, then minimise over $i,t,k$ satisfying
the width and nearest-cut conditions. This gives $H_j$ exactly.
The two extensions can be joined because no left test uses a cut
beyond $k$, and no right test uses one before $i$. The extensions
can therefore be optimised separately only **after** fixing these
three cuts. The four displayed bins cover the loss interval, so
more distant bins affect only feasibility.

All minima exist by the [compactness argument](#testing-every-triple),
since the marked-cut constraints are closed. The inequalities follow
by inclusion. For $H_4=Q_{23}$ trim each end as soon as it reaches
its strip. This preserves the loss and the mark and only drops
tests. On either side five bins from $t$ already reach distance
at least four from zero, leaving at most four triples on that side.
On the side opposite the sign of $t$ four bins suffice, so only
one fourth test can ever be needed.

**Omitting either triple.** Put $T=d^{3/2}$ and $A=T^2/12$.
Consider cumulative data $Y(x)=T|x|$. If $t\ge0$, the left triple
can split at zero since $a\le t-2\le-1$ and $k\ge1$. This fits
the two slopes perfectly. Unless $t=0$, some old bin mixes the
two slopes, so the split wins strictly. Reflect for $t\le0$.
Thus $H_1^{(2)}$ forces $t=0$. Each of the two central bins
of width $l$ has scaled loss density
$$
 A l^2+(T-Tl/2)^2=T^2[1/4+(l-3/2)^2/3].
$$
Consequently $H_1^{(2)}\ge T^2/(4d)=3b$. The bound with any
positive slack persists under small uniform perturbations of $Y$,
by taking convergent subsequences of minimisers.

Use the unit lattice from $-4.5$ to $4.5$. Its loss is $b$ since
the three central noise increments vanish. Marking $t=.5$ and
omitting the left triple, or marking $t=-.5$ and omitting the
right, removes the same triple $(-1.5,-.5,.5,1.5)$. To make
the other wins strict against two bins, increase the slope on
the positive side by a small $\eta>0$ at each of $1.5,2.5,3.5$
and reflect the path evenly. Every tested triple outside the
central flat-chord bin has three distinct consecutive slopes
and zero fitting error. On $[-.5,2.5]$ the feasible split runs
from $.5$ to $1.5$. Its score is convex between those endpoints
since each chord energy is a squared affine function divided by
a positive affine length. Either endpoint merges two bins with
different mean slopes, losing strictly. Reflect on the left.
All three-bin tests are rigid. For small enough $\eta$ these
two witnesses even allow small opposite translations of the
lattice, giving unique nearest cuts just inside $\pm.5$.
The strict wins and the loss bounds persist in a uniform
neighbourhood, which has positive probability by Brownian support.

**Even with the same marked cut.** At $d=1.9$ take the even
cumulative data path with slopes $p=T/2+q$ on $(0,1)$ and
$e=p-\delta$ further right, where $q>0$ and $0<\delta<p$.
Write $C=T+\delta$. The proof compares a single list with two
lists that can choose different outer ends of the central pair.

**What a single list must pay.** Reflect to take $t\ge0$ and
write $i=-x$, so $x\ge t$. The left triple can slide $t$ back to
$\max(0,1-x)$, keeping $i,k$ fixed. This strictly improves the
score if the cut moves. Indeed the left mean slope is nonpositive
and the right one belongs to $(0,p]$ along the slide, so the
[derivative with respect to the cut](#when-the-two-tests-require-different-cuts)
is negative. Thus either $t=0$ or $x=1-t$ with $0<t\le1/2$.

The right triple forces $k=1+t$. Any extra width mixes more of
the exterior slope into the bin $[t,k]$. Trimming it and expanding
the pure exterior bin reduces the fitting error strictly. At
$t=0$ the left triple similarly forces $x=1$. The two central
bins therefore have unit width and overlaps $1,1-t$. Their
fitted slopes are $p(2t-1)$ and $p-\delta t$. Subtracting the
signal at each midpoint gives squared noise slopes
$q^2(1-2t)^2$ and $(q-Ct)^2$.

Splitting the left triple at zero is feasible and costs at most
$2\delta^2$ in squared fitting error, by fitting slopes $\pm e$.
The mixed bin alone costs $4p^2t(1-t)\ge2p^2t$. Hence
$t\le\delta^2/p^2$. Dropping the cost of the left neighbour gives
$$
 V(H_1)\ \ge\ 2q^2-(5q^2+2qC)\delta^2/p^2. \tag{SC1}
$$
Indeed the two central terms sum to at least
$2q^2-(5q^2+2qC)t$ for every admissible list.

**The remaining overlap.** For small $q$ we need the left
neighbour as well. It covers the remaining length $t$ of $[-1,1]$.
If its width is $l\ge1$, the difference between the magnitudes
of the signal and fitted slopes is
$$
 T(1-t+l/2)-e-\delta t/l\ \ge\ C(1-t)-q .
$$
For $q<0.7$ and $\delta=1.5$ this is positive. Ignoring the
nonnegative excess width cost, the scaled loss above $b$ is at least
$$
 \begin{aligned}
 &q^2(1-2t)^2+(1-t)(q-Ct)^2+t\{q-C(1-t)\}^2\\
 &\qquad =2q^2+t(1-t)(C^2-4Cq-4q^2)\ \ge\ 2q^2 ,
 \end{aligned}
$$
since $C>4$. This bound uses the same $t$ in all three terms.

**What the two lists can save.** Move the outer breaks to
$\pm c$ with $c>1$ sufficiently close to one. Any strict lower
bound just obtained for $H_1$ persists for all paths sufficiently
close to the original path by compactness and closedness of the
tests. Fix $1<w\le1.4$ and take $c<\min(w,1.1)$. For the left test
prescribe the span $[-2.1,w]$. Its unique best three-bin split
has cuts $-c,0$.

Indeed the first cut lies in $[-1.1,-.6]$ and the second,
say $y$, in $[-.1,.4]$. For $y<0$ the last bin adds a different
slope to $[0,w]$, increasing its error. For $y>0$ the last bin
saves at most $\delta^2 y$ by the two-slope mixing formula, while
the middle bin loses at least $4p^2(.6)y/(.6+y)$ on $[-.6,y]$.
For $y=0$ the first two bins fit exactly only at $-c$. A two-bin
split at any feasible $y\in[-1.1,.4]$ loses strictly by the same
argument, with an error on the left even at $y=0$.
Reflect for the right test. These triples extend to full lists
by adding unit bins until the endpoint strips. They agree at
zero. Their scaled excesses tend, as $c\downarrow1$, to
$$
 q^2+A(w^2-1)+(q-\rho)^2,\qquad
 \rho=(w-1)(T/2+\delta/w).
$$

**Choosing the slopes.** Given $v\ge1/4$ set $2q^2=v+0.011$,
so $q>0.36$. Take $w=1.05$. Use $\delta=1.5$ for $q<0.7$
and $\delta=0.01$ otherwise. The single-list bound in the first
case is $2q^2$. In the second, (SC1) loses at most $5\delta^2$
since $2C<5T$. Both bounds exceed $v+0.01$.

For the two lists the saving from $2q^2$ exceeds $0.021$ in
both cases. Indeed $2.6189<T<2.619$, $A<0.572$ and
$\rho=T/40+\delta/21$. With $q\ge q_-$ and $\rho_-<\rho<\rho_+$
the last column is $2q_-\rho_- - \rho_+^2-0.572(0.1025)$.

| $\delta$ | $q_-$ | $\rho_-$ | $\rho_+$ | Lower bound on saving |
|---:|---:|---:|---:|---:|
| 1.5 | 0.36 | 0.1368 | 0.137 | 0.021097 |
| 0.01 | 0.7 | 0.065 | 0.066 | 0.028014 |

Thus the two excesses are below $v-0.01$ for $c$ sufficiently
close to one. For the wider separation at $r_*$ take $p=2.37$,
$\delta=0.1$, $w=1.4$. Then (SC1) gives $H_1>0.886$, and
the limiting loss of either list is below $0.810$.
The [rational checker](../sim/homogeneous/check-local-groups.py)
also checks the arithmetic of these bounds.

**Keeping the mark common under perturbations.** Fix such a $c$.
On nearby paths every three-bin maximiser on either span is
close to the indicated unique one. Its widths remain strictly
between one and two, and it beats all two-bin replacements.
To align the two middle cuts require a point $t$ close to zero
with
$$
 Y(y)-Y(t)\ge |y-t|\qquad (|y|\le .1).
$$
For either maximiser replace its near-zero cut $y$ by $t$,
holding the other cut fixed. This is feasible by the strict
width margins. Along the line segment between the two cut
locations and heights the adjacent chord slopes $v_L,v_R$
satisfy $v_L<v_R$ and $|v_L+v_R|<1$ by proximity to the model.
Indeed at the model split the absolute sum is $\delta(1-c/w)<1$.
If $y\ne t$, the score derivative from $t$ towards $y$ in
the segment parameter is
$$
 (v_L-v_R)[2(Y(y)-Y(t))-(v_L+v_R)(y-t)]<0 .
$$
This contradicts maximality, so both lists use $t$, uniquely
nearest zero. Their other cuts need not agree.

The extra condition has positive probability in arbitrarily
small uniform neighbourhoods of the model. On $[-.1,.1]$
subtract the value at the left end. The smooth signal drift
does not affect null sets by Cameron–Martin. For Brownian
motion the time of the minimum has positive density near zero.
Given that time the two rises from the minimum are independent
meanders, equivalent in law to three-dimensional Bessel
processes on the corresponding lengths, by the
[decomposition at an extremum](limit-constants.md#7-the-structure-of-the-free-optimum).
Each can stay above $s$ and arbitrarily close to $ps$ at all
elapsed times $s$. Indeed for a three-dimensional Brownian
motion $Z$, $|Z(s)|/s\to\infty$ almost surely at zero by time
inversion and transience. On a sufficiently short initial
interval the two requirements therefore hold with positive
probability, with strict margins at its end. From there use
Brownian support around a radial path interpolating to $ps$
inside the allowed band. Take the minimum time sufficiently
near zero, undo the recentering by pinning at zero, and
extend on both sides by independent increments with full
support. This proves the common-cut assertion. In particular
(SC) gives a strict gain in expected level count by summing the
32 probability differences. For a quantitative bound at the first
level we use different paths.

#### An explicit crossing at the first level

**Proposition (Computer-assisted).** In the same continuous window
at $d=1.9$ and zero price,
$$
 \Pr\{V(D_{\rm cut})<0.24,\ V(H_1)>0.26\}>3.4\cdot10^{-45}.
$$
The [checker](../sim/homogeneous/check-local-sharing.py) uses rational
inequalities and lower sums. The bound measures one restrictive family
of paths. It is much too small to explain the [sample frequencies](#testing-three-consecutive-bins-against-two-on-the-lattice).
There has been no independent AI review. No human has read this.

The two sides have low noise near distance one from a central
minimum, then rise sharply. A list passing both tests must use
two low endpoints. Each list testing just one triple can use the
rise on the opposite side to save enough loss.

**The path event.** Let $s$ minimise the Brownian noise $B$ on
$[-0.21,0.21]$ and require $|s|\le\epsilon=0.001$. Translate by $s$
and subtract the affine signal at $s$. This leaves all fitting
comparisons unchanged, and the loss interval becomes $[-1-s,1-s]$.
In the new coordinates write
$$
 X(z)=B(s+z)-B(s),\qquad Y(z)=X(z)+Tz^2/2 .
$$
On each side impose the same walls on $X(\pm r)$, $r\ge0$. Up to
$h=0.002$ use $[1.4r,0.7+1.4r]$. Then use the table `walls` in the
checker, with times and heights in thousandths. Each row ends a
closed interval beginning at the previous end. Impose also `ends`,
the endpoint restrictions at $h$, $c=1+h$ and $w=1.02$.
In particular
$$
 \begin{aligned}
 X(\pm r)&\ge 1.4r &&(0\le r\le0.21),\\
 X(\pm r)&\le-0.365 &&(0.997\le r\le c),\\
 X(\pm c)&\le-0.44,\qquad |X(\pm w)|\le0.08,\\
 1.8\le X(\pm r)&\le3.6 &&(1.499\le r\le3.23).
 \end{aligned}
$$

**Excluding one common list.** Suppose $V\le0.26$. Reflect to
put the marked cut at $t\ge0$ relative to $s$. Write $-x$ for the
previous cut and $p=x+t$. The mark is nearest to the *original*
origin, so $x\ge t-2\epsilon$ and $x\ge0.499$. The bin overlaps
the loss interval by at least $1-\epsilon$. Hence $p<1.21$.

First take $x<1$. We show $t<h$. For each row of the first table
in `geometry` use the indicated upper end $u$ of a panel for $x$,
starting at $0.499$. The walls give $X(-x)\le M$. The preceding bin
has width $l\in[1,2]$ and noise increment of magnitude at least
$1.8-M$. Its contribution to $V$ is at least
$$
 (1-\epsilon-u)_+\{2\sqrt A(1.8-M)-A\}
$$
by minimising $A(l^2-1)+(1.8-M)^2/l^2$. This suffices through
$u=0.78$. Thereafter $\max(h,1-u)\le t\le0.43$ if $t\ge h$.
Thus $X(t)\ge m$ from the same table. Set $g=\min(0.515,m-M)$.
The middle bin adds at least $(1-\epsilon)g^2$ since
$A(p^2-1)+g^2/p^2\ge g^2$. In every row the sum exceeds $0.26$.

For $x\ge1$, $t<0.21$ and the right bin has width below $1.26$.
The noise slopes on the two bins have absolute values below $0.52$
and $0.58$ by their overlaps. Thus their fitted slopes $v_L,v_R$
satisfy $v_L<v_R$ and $v_L+v_R<2.8$. Moving the mark to zero
would gain at least
$$
 (v_R-v_L)\{2Y(t)-(v_L+v_R)t\}
$$
in score. Indeed a chord of increment $z$ and length $l$ scores
$\max_v(2vz-lv^2)$, so the old slopes give a lower bound on the new
score. This move is feasible and wins strictly if $t>0$.

We now have $t<h$. Each incident bin overlaps by at least $0.997$,
has width below $1.21$ and has noise slope of magnitude below $0.52$.
Orient either side outwards, reflecting the coordinates if needed.
The bin starts at $m=\pm t$ and ends at $z\in[0.998,1.22]$. We
claim $X(z)\le-0.365$. Otherwise $z>c$. Write $l$ for the width
of the next bin and $u,v$ for the two noise slopes in this order.
Since $X(z)\le0.8+1.21(0.52)<1.8$, the next fitted slope is higher.
The three-bin test allows moving $z$ back to $c$. By the same
old-slope bound this wins if
$$
 2(X(z)-X(c))>(z-c)
 \{T[(z-m+l)/2-(c-m)]+u+v\}.
$$
The braces are below five by $v\le3.965/l$ and convexity of the
upper bound in $1\le l\le2$. The left side exceeds $5(z-c)$,
using $X(z)>-0.365$ up to $w$, then the two lower walls $-0.16$
and $0.12$ up to $1.11$ and $1.22$. This proves the claim.
Since $X(t)\ge0$, each incident bin now costs at least
$0.997(0.365)^2$ by the same width minimisation. Twice this
exceeds $0.26$.

**Allowing two lists.** For the left test maximise the three-bin
score on $[-L,w]$, $L=2+h$. Write the cuts as $-r,y$. Thus
$0.98\le r\le c$, $-h\le y\le0.02$. Put
$Z=Y(-L)$, $P=Y(-r)$, $D=Y(w)$ and $z=Y(y)$. The walls imply
$$
 7.04<Z<8.86,\quad 0.80<P<0.96,\quad
 1.26<D<1.45,\quad 1.4|y|\le z<0.81 .
$$
If $r\le1+\epsilon$, move $r$ to $c$. The outer slope in the
outward direction exceeds $(7.04-0.96)/(L-0.98)>2Tc$,
the inner one lies between $-0.01$ and $0.96$, and
$X(-r)\ge-0.44\ge X(-c)$. Thus the sum of slopes exceeds $2Tc$,
whereas $2(Y(-c)-Y(-r))\le2Tc(c-r)$. The old-slope bound gives
strict improvement. So $r>1+\epsilon$ and moving $y$ to zero
is feasible. On the two inner bins this gains at least
$$
 \frac{z(2P+2D-2z)}{1.022}-1.45^2|y|
$$
by expanding the two squares. This is positive for $y\ne0$.

It remains to beat every two-bin split. If either new width is at
least two, split it again. Otherwise the split is at $-a$ with
$h<a<0.98$. Compare to the candidate $r=c,y=0$. With $J=Y(-a)$
the gain is
$$
 (Z-P)^2+P^2/c+D^2/w-(Z-J)^2/(L-a)-(D-J)^2/(w+a).
$$
Use $P=0.875$ as an upper bound at $c$ and $D=1.26$ as a lower
bound. The gain decreases in $P$ and increases in $D$ and $J$
on these ranges, since $0\le J<2$. On each interval of length
$0.001$ bound $J$ below by $\max(0,2.6189a^2/2-0.56)$ at the
left endpoint. Use the smaller denominator for each subtracted
term. The checker verifies positivity of the tangent in $Z$ at
$7.04$ throughout the range, which suffices by convexity.

Reflect for the right test. Both lists extend by unit bins to the
endpoint strips. The mark at $s$ is nearest zero and the two inner
bins cover the whole loss interval. Since $|X(-r)|\le0.455$,
each list satisfies
$$
 V\le(1+\epsilon)\{A(c^2+w^2-2)+0.455^2+0.08^2\}<0.24 .
$$

**Probability of the event.** Let $M$ be the right derivative at
starting height zero of the probability that one ordinary Brownian
motion stays within the given walls and meets the endpoint conditions.
The probability required is $\epsilon M^2$. Indeed, given $s$, the two
sides up to the ends of $[-0.21,0.21]$ are independent meanders
of lengths $a_\pm=0.21\mp s$ by [Denisov's decomposition](limit-constants.md#7-the-structure-of-the-free-optimum).
Independent increments continue them. The walls already ensure
positivity on both meander segments. On a meander side of length
$a$, the wall event therefore has probability $\sqrt{\pi a/2}\,M$.

For detail, impose the walls only from time $u\in(0,h)$ onwards.
The density entering at $x>0$ is $\sqrt{\pi a/2}\,(2x/u)\phi_u(x)$,
followed by ordinary Brownian transitions with positivity imposed
until time $a$. This follows by reflection in the meander limit
from a positive starting point, with $\phi_u$ the centred Gaussian
density of variance $u$. Let $u$ decrease to zero. The continuation
probability from $x$ is $(x-1.4u)_+(M+o(1))$ near $(0,0)$.
Indeed after subtracting the initial linear wall the killed kernel
on a fixed strip has continuous first derivative up to the boundary
for durations near $h$, by its sine series. The remaining endpoint
weight is bounded. Now $\int_0^\infty (2x/u)\phi_u(x)x\,dx=1$,
the $1.4u$ shift costs $O(\sqrt u)$ and the tail away from zero
vanishes. The events decrease to the required event.

The two factors cancel the arcsine density
$1/(\pi\sqrt{a_+a_-})$ up to a factor $1/2$. Integrate over
$[-\epsilon,\epsilon]$.

At time $h$ and height $y\in[0.15,0.30]$ the derivative density
for the lower wall alone is $2(y-1.4h)\phi_h(y)/h$, where $\phi_h$
is the centred normal density of variance $h$. Keep $99\%$ of it
for both walls. To see this, subtract the linear drift. The drift
change multiplies the two densities by the same endpoint factor.
For a flat strip starting at $x>0$ the chance of hitting $0.7$
before zero is $x/0.7$. From that hit, the free density at
$y-1.4h$ at time $h$ is bounded by
$\phi_h(0.4)$, uniformly in the hitting time. Thus the derivative
loss before the drift change is at most $\phi_h(0.4)/0.7$, less
than $1\%$ of $2(y-1.4h)\phi_h(y-1.4h)/h$.

For each later interval of length $a$ multiply by a lower transition
density and the destination cell width. For wide strips use the free
density at the largest distance, subtracting from one the bridge
hitting probabilities for the two walls. For distances $x,y$ from
one wall this probability is $\exp(-2xy/a)$. Use the smallest
distances and truncate the remaining probability at zero.
For strip width $D$ with $a/D^2\ge0.16$ use the Dirichlet heat
kernel on an interval. For normalised positions $x,y$ in the strip
and $\lambda=\pi^2a/(2D^2)$ multiply its first sine term by
$$
 1+4\cos(\pi x)\cos(\pi y)e^{-3\lambda}-10e^{-8\lambda}.
$$
This is a lower bound. The second term is exact relative to the
first and $|\sin(nu)|\le n\sin u$ for $0\le u\le\pi$. Thus the
omitted relative terms are bounded by $n^2e^{-(n^2-1)\lambda}$
starting at $n=3$ with successive ratios below $1/10$.
For normalised distance $z\le1/2$ to the nearer wall use
$\sin(\pi z)\ge 3z-4z^3$ by $3\arcsin z\le\pi z$. Also
$1-2z\le\cos(\pi z)\le1-4z^2$ by concavity of cosine and
$\sin(\pi z/2)\ge\sqrt2 z$. Reflect for the other half and
use the least product over the two cosine ranges.

The checker rounds masses down in units of $10^{-60}$, uses
$3.141592<\pi<3.141593$ and encloses $e^{-x}$ between
$(1-x/n)^n$ and $(1+x/n)^{-n}$ with $n=2^{22}$ and outward
rounding. The lower sum for $\epsilon M^2$ exceeds the stated
bound. This gives no estimate of how much probability the walls
discard.

#### The second triple can change all 32 decisions at once

**Theorem (Paper).** In the [continuous radius-six window](#sharing-two-bins-between-neighbouring-triples)
at $d=1.9$ and zero price, write $H_2^{(2)}$ for the minimum
with up to two triples tested on each side, using only two-bin
challengers. With $V(M)=2d(M-d^2/12)$,
$$
 \Pr\{V(H_1)<0.24,\ V(H_2^{(2)})>8.14\}
 > \exp(-4\cdot10^{14}). \tag{D2}
$$
Thus the maximum possible gain $N(H_2)-N(H_1)=32$ has positive
probability. On these same paths $H_1<r_*<Q_2$, since
$H_2^{(2)}\le Q_2$ as well as $H_2^{(2)}\le H_2$.
This probability bound comes from a very narrow uniform tube.
It says little about the frequency of smaller gains. This proof
has had no independent AI review. No human has read this.

**A change of slope just before two.** In floor units put
$T=d^{3/2}$, $A=T^2/12$ and $Y(r)=B(r)+Tr^2/2$ for two-sided
standard Brownian motion $B$. Suppose that throughout $[-6,6]$
$$
 |Y(r)-F(r)|<\epsilon=2\cdot10^{-7},\qquad
 F(r)=|r|-\tfrac14(|r|-c)_+,\quad c=1.98 .
$$
The nearest triples can use unit widths. When the next triples
are tested, a split at distance $c$ can fit the two outward slopes.
Both bins at the mark will have to reach almost that far.

On $F$, maximising the sum of squared increments divided by widths
is equivalent to minimising the integrated squared error of the bin
averages of $F'$. Mixing slopes differing by $s$ over lengths $u,w$
costs $s^2uw/(u+w)$. An error on part of a bin is a lower bound
if we fit that part by its own best constant. Going from $F$ to $Y$
changes each chord score by at most $4\epsilon+4\epsilon^2$ since
the old slopes have magnitude at most one and widths are at least
one. A three-bin versus two-bin score difference changes by less
than $\eta=5\cdot10^{-6}$.

**One triple on either side.** Mark zero on the integer lattice from
$-4$ to $4$. Each three-bin test is rigid. On $[-1,2]$ a two-bin
split ranges over $[0,1]$, where its score on $F$ is convex as a
sum of squares of affine functions divided by positive affine
functions. The splits at zero and one lose by $(2-c)^2/32$ and
$2$ respectively, by merging two unit bins. Both losses exceed
$\eta$. Reflect for the other triple. On $Y$ this list still passes
and has $V\le 2(T/2-1+2\epsilon)^2<0.24$.

**Two triples on either side.** Take any passing list for
$H_2^{(2)}$. Reflect to put its mark at $t\ge0$. Label the cuts
$$
 -z,\ -x,\ t,\ k,\ b' .
$$
We have $t\le1$, $x\ge t$, $x+t\ge1$, $z\le4$ and $k\le2+t$.
The first left triple can split at zero. This costs at most
$[(z-c)_++(k-c)_+]/16$ on $F$ by fitting slopes $-1,1$.
The old mixed bin alone costs at least $2t$ by retaining just
$[-\min(x,c),t]$. Hence with $h=(z-c)_+$,
$$
 31t\le h+0.02+16\eta .
$$
Since $h\le2.02$, we have $t<0.07$. Also $h\ge0.015$.
Otherwise $t<0.002$ and $z\ge2-t$ would give $h>0.018$.
Thus $t<0.08h$.

We claim $k,x\ge1.96$. If $k<1.96$ then $b'<3.96$ so the list
has another bin on the right. Its end is at least $3+t$. On
this second right triple splitting at $c$ is feasible and fits
$F'$ exactly. The old bin $[k,b']$ alone costs at least
$(c-k)(b'-c)/32\ge0.02^2/32>\eta$, a contradiction.

If $x<1.96$, then $z<3.96$ and again there is another bin.
Its outer end has distance at least $z+1>c+1$ from zero.
The second left triple can split at $-c$. The old bin $[-z,-x]$
costs at least $(c-x)h/32$. Enlarging the mixed bin from $[-x,t]$
to $[-c,t]$ increases its error by only
$$
 \frac{4t^2(c-x)}{(x+t)(c+t)}\le 2.1t^2(c-x).
$$
The net gain exceeds
$(c-x)h(1/32-2.1\cdot0.07\cdot0.08)>\eta$.
This proves the claim, including lists that stop in a strip
before a second triple can be tested.

**Loss of the two long bins.** They cover $[-1,1]$ with normalised
weights $(1+t)/2,(1-t)/2$. Their weighted mean width is at least
$1.96+t^2$. Orient both chords outwards from $t$. The signal slopes
are $T(x-t)/2$ and $T(k+t)/2$. The corresponding slopes of $F$
are at most $1-2t/(x+t)\le1-t$ and $1$. Hence the weighted mean
of signal slope minus data slope on $Y$ is at least
$$
 T(1.96-t^2)/2-1+(1+t)t/2-2\epsilon
 \ge 1.309\cdot1.96-1-2\epsilon .
$$
Use $t<0.07$ and $2.618<T<2.619$. By Jensen on widths and on
noise slopes, every such list has
$$
 V\ge 2\{0.571(1.96^2-1)+(1.309\cdot1.96-1-2\epsilon)^2\}>8.14 .
$$

**Tube probability.** The shift $F(r)-Tr^2/2$ vanishes at zero
and has half the squared Cameron–Martin norm at most
$6(1+6T)^2<1800$. By symmetry of the centred tube, averaging
the two opposite shift densities costs at most this in the
negative log probability, since $\cosh u\ge1$. On either side
the centred survival probability to time six is
$$
 \frac4\pi\sum_{j\ge0}\frac{(-1)^j}{2j+1}
 e^{-(2j+1)^2L},\qquad L=\frac{6\pi^2}{8\epsilon^2},
$$
by integrating the killed heat kernel on $(-\epsilon,\epsilon)$
from its midpoint. The first two terms give more than $e^{-L}$.
Independence of the halves and $1800+2L<4\cdot10^{14}$ give (D2).

The [rational checker](../sim/homogeneous/check-local-sharing.py)
also checks the elementary inequalities in this proof.

#### A first-level crossing from a dip between possible cuts

**Proposition (Computer-assisted).** In the [continuous radius-six window](#sharing-two-bins-between-neighbouring-triples)
at $d=1.9$ and price zero, with $V(M)=2d(M-d^2/12)$,
$$
 \Pr\{V(H_1)<0.24,\ V(H_2)>0.26\}>3.92\cdot10^{-8}. \tag{D1}
$$
The [checker](../sim/homogeneous/check-local-sharing.py) uses rational
score comparisons and integer lower sums. There has been no independent
AI review. No human has read this.

A dip on **one side** suffices. The first two tests can pass on the
shifted unit lattice because alternative splits stay within one unit
of the mark. A dip just beyond that range gives a better split once the next
triples are tested. A cheap list might lean away from the dip.
In that case we move out by one bin to find the triple that uses it.

**Conditions for ruling out cheap lists.** Work in floor units with
$T=d^{3/2}$, $A=T^2/12$ and $Y(r)=B(r)+Tr^2/2$ as in
[(D2)](#the-second-triple-can-change-all-32-decisions-at-once).
Here $B$ may differ from standard two-sided Brownian motion $W$
by a path-dependent additive constant. This leaves all increments
unchanged. Put $D=1.50$. Let $u$ be the first time after 1 that
$B$ hits $-D$. Require $1.21\le u\le1.50$, $B(u+1)\le0.42$ and
$$
 \begin{array}{c|rr}
 r&\text{lower bound on }B(r)&\text{upper bound on }B(r)\\\hline
 {[0,0.50]}&-0.14&1.50\\
 {[0.50,0.70]}&-0.16&1.50\\
 {[0.70,1]}&-0.40&1.50\\
 {[1.70,2]}&-0.76&1.50\\
 {[2,u+1]}&-0.35&1.50\\
 {[u+1,3.50]}&-1.50&1.50\\
 {[3.50,4.50]}&-1.50&2.60
 \end{array}
$$
On the left require $-0.27\le B(-r)\le1.50$ up to $r=0.21$.
We will also exclude a left dip by keeping $B(-r)>-D$ on $[1,1.50]$.
This makes the reflected event disjoint.

**Which triple sees the dip?** Suppose a list has $V\le v=0.26$.
A bin of width $l$ contributes its overlap with $[-1,1]$ times
$A(l^2-1)+(\Delta B/l)^2$. The bin containing zero has overlap at
least one, so its width is below $1.21$. Call its right end $x_0$,
taking $x_0=0$ if zero is a cut. Thus $0\le x_0<u$.

Let $x$ be the last cut at or before $u$ and name four consecutive
cuts $m,x,z,r$. They exist since $z\le u+2\le3.50$ falls short of
the endpoint strip. There are two possibilities.

* If $x=x_0$, then $m\le0$. The mark is either $x$ or $m$, so this
  is the first or second right triple respectively.
* Otherwise there is only one further cut by $u$, since widths are
  at least one. Then $m=x_0\le0.50$ and the bin $[m,x]$ has overlap
  at least $0.50$. Its squared increment is at most $2v$ since
  $p^2[2v-A(p^2-1)]$ decreases for $p\ge1$. Thus $x=u$ is
  impossible by $B(m)\ge-0.14$. Now $m<0.50$ is the unique nearest
  cut and this is the second right triple.

Write $p=x-m$, $e=u-x$, $f=z-u$, $a=e+f$, $b=r-z$. Replace the
internal cuts as follows, keeping $m,r$ fixed.

| Case | Condition | New internal cuts | New widths |
|:--|:--|:--|:--|
| Move | $f\ge1$ | $u,z$ | $p+e,f,b$ |
| Merge | $f<1,\ b+f\le2$ | $u$ | $p+e,b+f$ |
| Three | $f<1,\ b+f>2$ | $u,u+1$ | $p+e,1,b+f-1$ |

Each width is at least one. The [challengers](#testing-every-triple)
have no upper width limit.

**Bounds on the old heights.** Write $H,X,Z,R$ for the Brownian
heights at $m,x,z,r$ and put $h=H-X$, $J=B(u+1)$. For $m\le0$,
set $w=(1-x)_+$, $v'=v-0.571(p^2-1)$. The first two bins give
$$
 v'\ge0.571w(a^2-1),\qquad |h|\le\min(0.51,p\sqrt{v'}).
$$
Indeed $p^2v'$ decreases and $v<0.51^2$. Use three cases here.

* For $z\le1.70$ we have $x\le0.70$ and $X\in[-0.16,1.50]$.
  The dip can make $Z$ hard to bound directly. Use $q=v'/w$ and
  $$
   (Z-X)^2\le a^2[q-0.571(a^2-1)]
        \le q+(q-0.571)_+^2/(4\cdot0.571).
  $$
* For $z\ge1.70$, $x\le1$ use $X\in[-0.40,1.50]$.
* For $x\ge1$ use $H\in[-0.27,1.50]$ since $m\ge-0.21$.

In the remaining case $m=x_0\ge0$ use $H\in[-0.14,1.50]$,
$p<1.39$ and $h^2\le v/(1-m)$ from the overlap $1-m\ge0.50$.

For a move use $-1.50\le Z\le1.50$. Otherwise $z\le u+1$
so when $z\ge1.70$ use $-0.76\le Z\le1.50$, raising the lower
bound to $-0.35$ whenever $z\ge2$ is known. For a merge
$r\le u+2$, giving $R\in[-1.50,1.50]$. In the three-bin case
$r\le u+3$, giving $R\in[-1.50,2.60]$.

**Score comparison.** Up to telescoping terms a bin $[i,j]$ of
width $l$ scores $-Al^3-Tl(B(i)+B(j))+(B(j)-B(i))^2/l$.
All three gains start with
$$
 3A[aef-pe(p+e)]+\frac{(D+H)^2}{p+e}-\frac{h^2}{p}.
$$
For a move add
$$
 T[(p+a)(D+X)+e(Z-H)]+\frac{(Z+D)^2}{f}-\frac{(Z-X)^2}{a}.
$$
For either other case add
$$
 T[p(D+X)+fX+e(D-h)+aZ]-\frac{(Z-X)^2}{a}
$$
and the following last term for the respective case.
$$
 \begin{aligned}
 \text{Merge}\quad
 &-3Abf(b+f)+T[b(Z+D)+f(D-R)]
   +\frac{(R+D)^2}{b+f}-\frac{(R-Z)^2}{b},\\
 \text{Three}\quad
 &3A(b-1)(1-f)(b+f)+T[bZ+(1-f)R+D-(b+f)J]\\
 &\hspace{18mm}+(D+J)^2+\frac{(R-J)^2}{b+f-1}-\frac{(R-Z)^2}{b}.
 \end{aligned}
$$

For a move increase the denominator $f$ to $a$ in the positive
square. In the last row increase $b+f-1$ to $b$. The latter makes
the expression affine in $R$ for fixed $J$. The merge row is
concave in $R$. Try both endpoints. In the last row evaluate at
$J=0.42$ and subtract
$$
 [D+0.42+(0.42-R)_+-2.618]_+^2 .
$$
This covers every $J\le0.42$. The quadratic coefficient is at
least one and half the derivative at the cap is at most the
quantity inside the brackets, since $b+f\ge2$ and $b\ge1$.

Hold fixed the bounded coordinate $X$ or $H$ specified above, and
$Z$ (or $Z-X$ for $z\le1.70$). The expression is concave in $h$,
since the positive square in $H$ has coefficient at most $1/p$.
Try both endpoints of $h$. Now replace $(D+H)^2$ by its tangent
at the least $H$ for that endpoint. The remaining expression is
separately concave in the two height coordinates. For instance the
move has square difference $(D+X)(D-X+2Z)/a$. Thus endpoint
checks suffice for the heights.

The function `dip_box` bounds these expressions on boxes of
$p,e,f,b$ with endpoints in thousandths. It intersects the width
ranges with $1\le a\le2$ and the case constraints, rounding height
bounds outwards. Use the least possible value of each signed product
in the displayed grouping, $2.6189<T<2.619$ and round gains down
in billionths. Bisect the longest width range whenever this fails
to give strict positivity. Every box is excluded or proves positive
gain. Thus no list with $V\le0.26$ passes $H_2$.

**A unit lattice centred at a minimum.** For (D1) take $t$ to be
the time of the minimum of the original Brownian path $W$ over
$[-0.11,0.09]$. Keep $0\le t\le0.09$ or $-0.11\le t\le-0.002$.
These are disjoint by uniqueness of the minimum. Write
$B(r)=W(r)-W(t)$ in the preceding conditions. Mark $t$ on the
unit lattice from $t-5$ to $t+4$ for positive shifts, or $t-4$
to $t+5$ for negative shifts. In coordinates about this mark put
$$
 X_\pm(r)=B(t\pm r),\qquad F(y)=B(t+y)+Ty^2/2.
$$
Subtracting the affine part of the signal leaves all comparisons
at fixed endpoints unchanged.

On both sides keep $X_\pm$ between zero and $1.50$ until distance
$0.20$. Keep the upper wall to distance one and require
$X_\pm(1)\in[-0.40,0.45]$. Use the lower walls in `BANDS` of the
[checker](../sim/homogeneous/check-local-sharing.py) on
$[0.20,0.70]$ and $[0.70,1]$. Each row gives the upper edge of
a band of width $0.05$ for $X_\pm(1)$ and the two lower walls,
all in thousandths. On the first of these intervals raise the
lower wall to at least $-0.14$ on the right and $-0.27$ on the left.
For $t<0$ also raise the right lower wall to at least
$-0.16$ on $[0.70,0.81]$ and keep the right path between
$-0.40$ and $1.50$ from distance one to $1-t$. This covers the
wall at original time $0.70$ even at the most negative shift.
The bounds imply all required walls about zero through time
$1$ on the right and $0.21$ on the left. In particular $B>-D$
up to time $1+\max(t,0)$ on the right.

Keep $X_-$ above $-D$ between distances one and two and require
$X_-(2)\in[-0.35,1.50]$. Require the same interval for $X_+(2)$.
For $t\ge0$ this already follows from $2\le2+t<u+1$. For
$t<0$ it is an extra condition at $2+t$. With
$L=X_-(1)$ and $R_0=X_+(1)$ require the exact lattice loss
$$
 V=\begin{cases}
 t(X_-(2)-L)^2+L^2+(1-t)R_0^2,& t\ge0,\\
 (1-r)L^2+R_0^2+r(X_+(2)-R_0)^2,& t=-r<0
 \end{cases}
 \quad <0.24 .
$$
The third bin overlaps the left edge for a positive shift and
the right edge for a negative shift.

Three-bin replacements are rigid. On $[-1,2]$ about the mark write
$P=F(-1)$, $R=F(1)$, $Z=F(2)$ and $J=F(y)$ for a split at
$y\in[0,1]$. The two-bin score deficit is
$$
 P^2+R^2+(Z-R)^2-\frac{(P-J)^2}{1+y}-\frac{(Z-J)^2}{2-y}.
$$
Use $P\in[0.909,1.760]$, $Z\in[4.886,6.740]$ and set $R$ to
$1.310$ plus the band upper edge, since $2R<Z$ throughout.
On each panel $[i,j]$ of length $0.002$ take the smaller
denominators. For $J$ try both endpoints by concavity, using the
lower wall plus $1.309i^2$ and the upper wall plus $1.310j^2$,
rounded outwards to thousandths. What remains is a sum of two
convex quadratics in $P,Z$. Minimise each on its interval,
including the linear cases. The function `unit_lattice` verifies
strict positivity throughout. Reflect for the left triple.

**Two disjoint additions for the count.** First use the dip conditions
with $B=W$ and drop all conditions for passing the first tests.
Impose
$$
 -0.40\le B(1)\le0.55,\qquad |B(0.50)-B(-0.50)|<0.50 .
$$
On the left take $B(-0.50)\in[-0.64,2]$, $B(-1.50)\in[-1.50,3.50]$
and stay above $-D$ between them. This gives $V(H_2)>0.26$.
Second, for this separate addition take the minimum on
$[0,0.20]$, use the positive-shift conditions above and keep
$t\ge0.04$ and $X_->0.14$ over $[0.04,0.20]$. Then $W(t)=-X_-(t)<-0.14$,
excluded by the first event on $[0,0.50]$.

In either construction the minimum of $W$ over $[1,1.50]$ is
strictly lower than the minimum over $[-1.50,-1]$. Indeed the right
side reaches $-D$ relative to the chosen height and the left stays
above it. This makes both events disjoint from either reflection
even if the two marks differ.

**Probability calculation.** The function `dip_masses` uses the
[transition bounds](#an-explicit-crossing-at-the-first-level)
with height cells of width at most $0.01$, rounding masses down in
units of $10^{-60}$. For the unshifted addition join the two halves
at distance $0.50$, keeping only cell pairs entirely within the
allowed difference up to null boundaries.

For the shifted lattice decompose at the minimum as in the
[earlier crossing](#an-explicit-crossing-at-the-first-level).
The two meanders have lengths $0.11+t,0.09-t$ for (D1) and
$t,0.20-t$ for the separate addition. In either case the
walls enforce positivity over both these lengths, so the joint weight is
$dt/2$ times the product of the two entrance derivatives, followed
by ordinary Brownian transitions. This remains true for joint
constraints on the two sides by integration over endpoint cells.

For entrance into the strip $(0,1.50)$ at elapsed time $a=0.20$
or $0.04$, differentiate the image formula at zero. At $0<y<1.50$
the derivative density is at least
$$
 \frac{2}{a}\{y\phi_a(y)-(3-y)\phi_a(3-y)\}.
$$
The omitted terms pair $3k+y$ against $3(k+1)-y$ for $k\ge1$,
and $z\phi_a(z)$ decreases there. Take the lesser endpoint for
the first term and the smaller distance for the subtracted term.
For the disjoint subset enter at $0.04$ and use the raised wall
from there to $0.20$.

Use shift panels of width $0.01$ for positive shifts and $0.006$
for negative shifts. Check the lattice loss at both ends since it
is affine in $t$ on either side of zero. Use the largest possible absolute
increments on each triple of cells. For each $L$ cell the function
`shifted_prefixes` sorts the $K$ cells by the bound on $(K-L)^2$
and takes prefix sums. Then each $R_0$ cell and shift panel
determines how many of these terms to keep.

On the right put $s=u-1$, $x=B(1+t)$ and $y=B(1.70)$, taking
$t=0$ for the unshifted addition. For $t<0$ instead start the
passage at $x=B(1)$ and use $t=0$ in the passage formula, having
already imposed the extra wall up to one. Given the path so far the joint
density of $s,y$ is
$$
 \frac{x+D}{s-t}\phi_{s-t}(x+D)\,\phi_{0.70-s}(y+D)
$$
by the first passage formula and the strong Markov property.
Use panels of length $0.002$ for $0.21\le s\le0.50$. Each
factor separately has its minimum at a corner of its duration and
height rectangle by unimodality in each variable. For the negative
shift use panels of length at most $0.006$ instead. In particular
$s-t\ge0.01$. Multiply the lower bounds and integrate over the
panels and height cells.

Work backwards from $4.50$ through $3.50,u+1,2,1.70$ for the
remaining weights. Group the $s$ panels into intervals of length
at most $0.03$. The two durations adjacent to $u+1$ are $s$ and
$1.50-s$. Use the smaller free density at the two extreme durations
and the bridge losses at the longest duration. For a sine bound
use the leading term at the longest duration, the smaller signed
correction at the two extremes and the error at the shortest.
For $t=-r<0$ split the transition from $1.70$ to 2 at $2-r$.
Keep the same lower wall $-0.76$ on both pieces and the stricter
height range at the inserted point. The function `negative_dip`
uses the same bounds over varying durations $0.30-r,r$ here
and $r$ between $1-r$ and one. Join the cells at $1-r$ and
$2-r$ by summing over all allowed $L$ cells, including their
continuations to $X_-(2)$. The cap on $L^2$ uses both endpoints
of the shift panel.

Finally double for the disjoint reflection. The positive and
negative parts of (D1) give at least $19490$ and $19726$
trillionths. On the separate interval $[0,0.20]$ the positive
shifts give $27270$ trillionths before the extra wall. The
unshifted addition and the disjoint subset give $500$ and $8$
billionths. Use these last two only in the half-unit sum below.

### Testing three consecutive bins against two on the lattice

**Simulation.** Use the [same paths](#how-large-a-window-at-zero-price)
at $d=1.9$, price zero and radius $6d$. Impose the [local tests](#testing-every-triple)
on the grid with zero tolerance. Minimise $C_d$ over a single
list with both endpoints free in the strips and all widths in $[d,2d]$.
Each $i\to j$ test requires **every** run of $i$ consecutive bins to
beat or tie every $j$-bin replacement between the same outer cuts.
The replacement widths are at least $d$ with no upper bound. Thus
$3\to2$ allows the new cut to be anywhere feasible, including between
the two old interior cuts. The final column tests all counts over the
whole list. Parentheses show Monte Carlo standard errors.

| Steps per $d$ | Paths | No test | $3\to2$ | $3\to2$ and $2\to2$ | $3\to2$ and $3\to3$ | Full |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 1024 | 0.456 (0.006) | 0.630 (0.009) | 0.823 (0.013) | 0.880 (0.014) | 0.939 (0.015) |
| 16 | 1024 | 0.436 (0.005) | 0.619 (0.008) | 0.849 (0.014) | 0.918 (0.016) | 0.983 (0.017) |
| 32 | 384 | 0.418 (0.008) | 0.597 (0.013) | 0.819 (0.022) | 0.888 (0.024) | 0.968 (0.026) |
| 64 | 192 | 0.423 (0.012) | 0.599 (0.021) | 0.829 (0.034) | 0.902 (0.034) | 0.986 (0.039) |

At 16 steps the $3\to2$ test alone raises the minimum by more than
$10^{-10}$ on $96\%$ of paths. The mean increase is $0.182$ over **all** paths (paired standard
error $0.005$). The mean after this test stays below $r_*$ at all four resolutions.
The $3\to3$ test alone gives $0.486$ at 16 steps. Combining the
two local tests raises the sample mean above $r_*$ at every resolution.
At 16 steps the combined mean is $0.064$ below that of full winners
(paired standard error $0.006$).

**Sensitivity to the score tolerance (Simulation).** For the two
tests together, allow each replacement to improve the score by at
most $c n^{-1/3}$, for $n$ steps per floor. Use the same paths.

| $n$ | $c=0.1$ | $c=1$ |
|---:|---:|---:|
| 8 | 0.871 (0.014) | 0.813 (0.013) |
| 16 | 0.911 (0.015) | 0.853 (0.014) |
| 32 | 0.882 (0.023) | 0.833 (0.022) |
| 64 | 0.899 (0.034) | 0.854 (0.031) |

With $c=1$ the coarsest grid falls below $r_*$. The [limit](#testing-every-triple)
is the same for both positive constants. The proof gives no error
estimate at these resolutions.

**Requiring the same cuts (Simulation).** On each path compare the
[joint and separate tests](#when-the-two-tests-require-different-cuts).
Here $S$ takes the larger of the two minima on that path, before
averaging. The gain column uses paired standard errors. The last two
columns count paths with $S\le r_*$ but no list of cost at most $r_*$
passing both tests. The last column gives the joint test tolerance
$n^{-1/3}$ while keeping the separate tests exact.

| $n$ | $S$ | $Q_{23}-S$ | Crossings | With tolerance |
|---:|---:|---:|---:|---:|
| 8 | 0.638 (0.009) | 0.242 (0.008) | 279/1024 | 203/1024 |
| 16 | 0.625 (0.008) | 0.293 (0.011) | 319/1024 | 251/1024 |
| 32 | 0.604 (0.014) | 0.284 (0.015) | 110/384 | 95/384 |
| 64 | 0.601 (0.021) | 0.301 (0.020) | 60/192 | 52/192 |

At 64 steps $Q_{23}-S>10^{-10}$ on 190 of 192 paths.
Most of the mean gain is already present when only single cuts can
move in the same-count test. Allowing both cuts to move together
adds $0.073$ (paired standard error $0.009$) above that weaker
joint test. Even allowing the larger tolerance for both tests, the
sample mean gain over separate minima is at least $0.253$ to three
decimals (paired standard error $0.016$). For this last estimate
take the positive part of the relaxed joint cost minus the exact
$S$ on each path. This bounds the gain from below since both
separate minima can only decrease with tolerance.

The [full check](#how-to-recheck-the-calculation) compares all three tables.
To run only the [lattice program](../sim/homogeneous/local-triples.cpp),
start in the [simulation directory](../sim/homogeneous/) and save the
results in a fresh directory.

```sh
out=$(mktemp -d) &&
c++ -O3 -std=c++17 local-triples.cpp -o "$out/local-triples" &&
"$out/local-triples" --levels "$out/local-levels.csv" >"$out/local-triples.csv"
```

For $3\to2$, tabulate the best split of each possible triple span.
Keep the cheapest prefix for each last two bins. Appending a bin
requires testing only the newly completed triple. For $2\to2$ the
best split fixes the shared cut of the last two bins. For $3\to3$ at
zero tolerance one can try just the highest-scoring three-bin split on each span,
since distinct lists at the same endpoints tie with probability zero.
Each of its two overlapping pairs must also be optimal.
With positive tolerance keep **all** admissible pairs of last bins,
testing the newest triple against the larger of $F_2$ and $F_3$.
Discard a pair already losing more than the tolerance to a single
moved cut, since this also improves any triple containing the pair.

The [CSV](../sim/homogeneous/local-triples.csv) includes a test against
all challengers with at least the count of the candidate (`more`),
and that test combined with $3\to2$ (`both`). For these columns use the
best score at each count and fixed endpoints, then compare to all higher
counts. In this step restricting widths to $2d$ loses nothing since
a wider bin admits an improving split almost surely.

The program checks exhaustive enumeration on tiny grids, reflection
and nesting of the tests. The full means agree with the earlier
radius-six table to six decimals. The calculations use floating point.
Sampling errors cover neither arithmetic nor the passage to continuous
cuts, and none of the lattice means certifies the continuum comparison.
No human has read this.

**How many overlapping triples? (Simulation)** Use the same samples
and both kinds of challenger. Mark a nearest cut, allowing either
mark at a tie, and use the [two shared bins](#sharing-two-bins-between-neighbouring-triples).
First allow separate lists for the two nearest triples, then match
their marked cut, then require the same two bins. Continue outwards
to $j$ triples on each side. Here are the mean losses with zero
tolerance. Parentheses give standard errors.

| $n$ | $D_{\rm sep}$ | $D_{\rm cut}$ | $H_1$ | $H_2$ | $H_3$ | $H_4=Q_{23}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0.622 (0.010) | 0.664 (0.010) | 0.669 (0.011) | 0.824 (0.014) | 0.875 (0.014) | 0.880 (0.014) |
| 16 | 0.603 (0.009) | 0.649 (0.010) | 0.654 (0.010) | 0.850 (0.015) | 0.914 (0.016) | 0.918 (0.016) |
| 32 | 0.586 (0.015) | 0.628 (0.016) | 0.638 (0.016) | 0.817 (0.023) | 0.883 (0.024) | 0.888 (0.024) |
| 64 | 0.577 (0.021) | 0.614 (0.022) | 0.627 (0.023) | 0.818 (0.034) | 0.886 (0.034) | 0.902 (0.034) |

At 64 steps, using the same bins raises the mean by $0.051$
(paired standard error $0.008$) over separate lists and by
$0.013$ ($0.004$) over matching the mark alone. On 10 of 192
paths $D_{\rm sep}\le r_*<H_1$. One of those also has
$D_{\rm cut}\le r_*$. Even testing all other triples while
omitting one of the two nearest gives $D_{\rm omit}\le r_*<H_1$
on two paths. Over all paths the mean of $Q_{23}-D_{\rm omit}$
is $0.056$ ($0.011$).

The largest increase comes from the second triple on each side.
For the [32-level count](#how-much-do-crossings-contribute), three
per side clear eight levels on average at all four resolutions at
zero tolerance. At tolerance $n^{-1/3}$ all four averages are below
eight, even with every triple. These comparisons are exploratory.

| $n$ | $H_1$ levels | $H_2$ levels | $H_3$ levels | $H_3$ levels with tolerance |
|---:|---:|---:|---:|---:|
| 8 | 5.08 (0.16) | 7.34 (0.19) | 8.10 (0.19) | 7.16 (0.18) |
| 16 | 4.88 (0.15) | 7.71 (0.20) | 8.62 (0.21) | 7.69 (0.20) |
| 32 | 4.61 (0.24) | 7.20 (0.32) | 8.20 (0.34) | 7.44 (0.32) |
| 64 | 4.45 (0.34) | 7.26 (0.48) | 8.25 (0.47) | 7.70 (0.47) |

**How often do the shared bins change a level? (Simulation)**
On each path count the thresholds $v=j/4$, $1\le j\le32$, with
$V(D_{\rm cut})\le v<V(H_1)$. This is exactly $N(H_1)-N(D_{\rm cut})$.
Count again with the strict $0.01$ margin on each side in
[(SC)](#sharing-two-bins-between-neighbouring-triples). The table
uses zero tolerance. Each mean includes paths with no changes,
and each standard error uses the paired count per path.

| $n$ | Paths with any change | Paths changing level 1 | Mean levels gained | Mean with margin |
|---:|---:|---:|---:|---:|
| 8 | 43/1024 | 0 | 0.076 (0.014) | 0.074 (0.014) |
| 16 | 57/1024 | 6 | 0.090 (0.015) | 0.079 (0.015) |
| 32 | 35/384 | 2 | 0.154 (0.037) | 0.148 (0.037) |
| 64 | 24/192 | 2 | 0.208 (0.055) | 0.198 (0.054) |

At 64 steps the 24 paths give 40 crossings at 18 distinct thresholds.
Of these, 38 crossings on 22 paths retain the margin, including both
first-level crossings. With tolerance $n^{-1/3}$ the same sample gives
31 crossings, 30 with margin. The gain from agreeing on both bins
is small compared with the increase from testing a second triple
on each side. These frequencies give no certified probability for
continuous cuts.

**Adding the next triple (Simulation).** On the same paths measure
$N(H_j)-N(H_{j-1})$ for each $j$ from two to four. The first
three columns of results are mean numbers of levels gained with
paired standard errors, including zeros. The remaining columns
count paths for the second triple alone. The benchmark column
requires $H_1\le r_*<H_2$. All tests here use zero tolerance.

| $n$ | Second | Third | Fourth | Any level, second | Level one, second | Benchmark, second |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 2.254 (0.100) | 0.760 (0.049) | 0.064 (0.014) | 621/1024 | 75 | 162 |
| 16 | 2.827 (0.126) | 0.906 (0.056) | 0.063 (0.016) | 697/1024 | 85 | 183 |
| 32 | 2.591 (0.195) | 1.000 (0.105) | 0.081 (0.032) | 258/384 | 39 | 72 |
| 64 | 2.802 (0.261) | 0.995 (0.118) | 0.240 (0.082) | 141/192 | 25 | 37 |

At 64 steps, the second triple adds 538 crossings. Requiring the
$0.01$ margin on both sides leaves 522 crossings on 136 paths.
At tolerance $n^{-1/3}$ the respective counts are 482 and 466,
with 130 paths retaining a crossing with margin. For each grid
and tolerance all 32 levels occur with margin across the sample.
No single sampled path crosses all 32 with margin at this step.
These results concern finite grids only.

In the same shell, run the overlap calculation with

```sh
"$out/local-triples" --overlap >"$out/local-overlap.csv"
```

The [output](../sim/homogeneous/local-overlap.csv) uses tolerance
factors zero and one. `crosses`, `shared`, `missed` and `both` count
crossings of $r_*$ from $D_{\rm sep}$ to $H_1$, $D_{\rm cut}$ to
$H_1$, $D_{\rm omit}$ to $H_4$ and $D_{\rm omit}$ to $H_1$
respectively. For the 32 thresholds, `added_` uses the ordinary
crossing and `margin_` uses (SC). The suffixes `levels`, `paths`,
`first` and `thresholds` give the mean gain, number of paths with
any crossing, number crossing level one and number of distinct
thresholds crossed. The columns starting with `step2_`, `step3_`
and `step4_` use the same comparisons from one depth to the next.
There `levels` and `margin` give the two mean counts, `margin_all`
counts paths crossing every level with margin, and `benchmark`
counts crossings of $r_*$.

For a given $i,t,k$ store the cheapest extension left of $i$
with up to $j$ successive triples tested. At $j=0$ use an
unrestricted prefix. At $j>0$ try each preceding cut $a$,
check the triple $(a,i,t,k)$ and add the cost of $(a,i)$ to
the stored value at $(a,i,t)$ with $j-1$ tests. Stopping in
a strip costs zero. Run the same recursion backwards from the
right. For $D_{\rm omit}$ skip only the first comparison on
the relevant side. If this leaves a single exterior bin before
the strip, that untested pair need not be an optimal split.

For $H_j$ join the two extensions at the same $i,t,k$.
For a one-sided test use an unrestricted extension on the
other side. Minimise each one-sided cost at fixed $t$ before
taking the maximum for $D_{\rm cut}$, or minimise over $t$
as well before taking the maximum for $D_{\rm sep}$. The code
checks all minima by enumeration on tiny grids, including
reflection and both tolerances. For every sampled path at zero
tolerance it checks $H_4$ against the full forward recursion.
No human has read this.

### How much do crossings contribute?

**Simulation.** On the [same grids](#testing-three-consecutive-bins-against-two-on-the-lattice)
let $D=Q_{23}-S$ and $F=\{S\le r_*<Q_{23}\}$. Credit the **whole**
gain on every crossing, including the part below $r_*$. This gives
sample means below $r_*$ at all four resolutions. Each gain column
averages over all paths, assigning zero outside its event. Parentheses
are paired standard errors.

| $n$ | $D$ on $Q_{23}\le r_*$ | $D$ on $F$ | $D$ on $S>r_*$ | $S+D1_F$ |
|---:|---:|---:|---:|---:|
| 8 | 0.068 (0.003) | 0.107 (0.006) | 0.067 (0.007) | 0.744 (0.011) |
| 16 | 0.071 (0.003) | 0.137 (0.009) | 0.086 (0.009) | 0.762 (0.012) |
| 32 | 0.082 (0.005) | 0.132 (0.014) | 0.069 (0.011) | 0.737 (0.020) |
| 64 | 0.086 (0.008) | 0.132 (0.016) | 0.082 (0.019) | 0.733 (0.027) |

Crossings account for $44$ to $47\%$ of the sample gain. At 64 steps
either of the other columns alone almost fills the remaining shortfall.
These comparisons use zero tolerance. No human has read this.

**A sufficient sum of probabilities (Paper).** At $d=1.9$ and price
zero set $b=d^2/12$, $v=d(Q_{23}-b)$ for the continuous window, and
$$
 N=\sum_{j=1}^{32}1_{\{8v>j\}} .
$$
If $\sum_{j=1}^{32}\Pr(8v>j)\ge8$, then $R(1.9,0)>r_*$.
Indeed $N\le 8v$ on every path. By [restriction](#testing-every-triple),
$$
 R(1.9,0)\ge E Q_{23}\ge b+\frac{E N}{8d}
 \ge b+\frac1d>0.8271>r_* .
$$
This discards excess above four in scaled units. The eighth level
is just above $r_*$. The [height box recursion](#bounding-the-joint-minimum-on-a-height-box)
can bound all 32 probabilities at once. Credit each box its lower
mass times the number of levels strictly below its lower cost bound
in the same units. The resulting sums converge to $E N$ under the
refinement there. Indeed the lower costs converge from below on
the admitted paths, so even at a tie the strict indicator is eventually
correct. The counts are bounded and the discarded probability tends to
zero. There is no need for an assumption on atoms. This argument
has had no independent AI review. No human has read this.

**Simulation.** The [counts at each level](../sim/homogeneous/local-levels.csv)
give these sample means of $N$ using the grid version of $Q_{23}$.
The tolerance is $c n^{-1/3}$ in the score test. Compute standard
errors from the count per path, since the 32 events are nested.

| $n$ | $c=0$ | $c=0.1$ | $c=1$ |
|---:|---:|---:|---:|
| 8 | 8.16 (0.19) | 8.04 (0.19) | 7.20 (0.18) |
| 16 | 8.68 (0.21) | 8.57 (0.21) | 7.74 (0.20) |
| 32 | 8.28 (0.34) | 8.20 (0.33) | 7.51 (0.32) |
| 64 | 8.49 (0.48) | 8.43 (0.48) | 7.89 (0.47) |

At 64 steps and zero tolerance the four successive groups of eight
levels contribute $5.81,1.90,0.56,0.22$. The first sixteen alone
fall short at every resolution. The larger tolerance leaves even
the full sum below eight on all grids. We chose the levels after
exploring the samples. The small margins, sampling error and unknown
grid error leave the continuous sum open. No human has read this.

### Refining only triples with a continuation

**Proposition (Paper).** At $d=1.9$ and zero price in the continuous
radius-six window, suppose each cut cell has an enclosure for its
whole Brownian path and enclosures for two points actually attained
in it. The following adaptive search returns a lower bound on the
[32-level count](#how-much-do-crossings-contribute) of $Q_{23}$ on
every such path. The enclosures may be chosen after observing the
path. This argument has had no independent AI review. No human has
read this.

The main saving comes from sharing cuts. Keep a vertex for three
consecutive cut cells. A link to the next vertex shares the last
two cells and tests one more bin. Retain only vertices and links
with a continuation to both ends. On refinement, one link has at
most sixteen children. We can skip every descendant of a discarded
link.

**Geometry.** Work in floor units, with $T=d^{3/2}$, $A=T^2/12$
and $Y(t)=B(t)+Tt^2/2$. Anchor the Brownian path at $-6$, harmless
since all tests use increments. For $m$ cells per unit assign $t$
to cell $\lfloor m(t+6)\rfloor$, using a singleton at $6$.
Trim the left end to the last cut at or below $-4$ and the right
end to the first cut at or above $4$. This preserves the loss and
can only drop tests. Thus in a vertex $(i,j,k)$ we need
$2m\le j<10m$ and both gaps in $[m,2m]$. A list may start when
$i\le2m$ and end when $k\ge10m$. These conditions include cells
straddling the allowed limits.

On each vertex try a better split of the two bins at their outside
cuts. This is also a three-bin move by keeping an adjacent bin.
On each link try two and three bins with the same ends. A trial
uses observed points in the intervening cells. We check widths
at least one for **all** positions in the stated enclosures.
Heuristic choices of trials can only affect the strength of the
bound. In particular a missed improvement leaves that link in place.

**Bounding a comparison.** For each old or new edge choose a slope
$s$ using its nominal endpoints. With width $l$ its exact score is
$$
 2s\Delta Y-s^2 l+(\Delta Y-sl)^2/l .
$$
For the challenger drop the last term. For the old edge upper bound
it by the largest possible squared residual since $l\ge1$.
When summing the affine terms, keep a shared endpoint only once.
In particular, if the two scores incident at a point use slopes
$s,t$ with opposite signs in the sum, the error in their combined
contribution is at most
$$
 2|s-t|\,\sup|\delta Y-(s+t)\delta x/2|.
$$
At the two outside cuts these are the old and new slopes. This
cancellation also applies when the endpoints have wide height ranges.
Discard only with a strict win after all errors.

Use the least overlap with $[-1,1]$ times
$0.571(l_{\min}^2-1)+(\inf|\Delta B|/l_{\max})^2$ for a lower
bound on the bin's $V$ contribution. The width interval is
intersected with $[1,2]$. Use the cheapest prefix at each vertex
and add only the last edge on extension. Remove vertices with no
suffix by a backward pass. At twice the resolution the assignment
to parent cells is exact by integer division by two. Every
qualifying list survives inductively, with prefix cost no greater
than its own. Rounding down and capping costs at 64 preserve the
lower count, even if a prefix reaching the cap is discarded.
Credit only levels strictly below the computed minimum. If the
storage limit is reached, use the largest count from completed
resolutions.

#### What the adaptive search converges to

**Proposition (Paper).** In the preceding setting, on any continuous
path with a qualifying list, consider the search in exact arithmetic
without storage limits or cost caps. Use $A$ itself in the loss bound.
Suppose the maximum width $w$ of the noise enclosures tends to zero
with the cut-cell mesh $\delta=1/m$. Suppose also that the number
of panels used to nominate each kind of challenger tends to
infinity, with the nomination rule below. Intersect each witness
enclosure with its cell enclosure and use the centres for nominal
times and noise heights.
Then the computed minimum of $V$ converges to $V(Q_{23})$. In
particular the lower level counts converge pathwise and in mean.
No rate of decay for the measure of near ties is required.
This argument has had no independent AI review. No human has read this.

Here is a quantitative version. At each step use the nominal chord
slopes, with exact time and noise radii as in the [integer
comparison](#a-statistical-test-for-continuous-cuts) before rounding.
Let $P\ge2$ be the smaller number of trial panels. Take
$$
 R=1+\max(\|B\|_\infty,\|Y\|_\infty),\quad
 e=4\delta+8/P,\qquad
 D=w+6T\delta+\omega_Y(e)+4Re ,
$$
where $T=d^{3/2}$ and $\omega_Y$ is the uniform modulus of
continuity. Assume $w\le1$, $\delta\le1/8$. Write $V_\epsilon$
for the minimum on the same continuous window allowing the challenger
to win by at most $\epsilon$ on each triple. If $L_m$ is the
computed lower cost, then
$$
 V_{192RD+12D^2}-(88A+128R^2)\delta-16Rw
 \le L_m\le V(Q_{23}).
$$

**Rounding the old list.** Choose a minimising chain of surviving
links and place every cut at its cell's left edge. The integer
gap bounds give widths in $[1,2]$ and the terminal conditions give
the correct endpoint strips. In each bin the overlap can exceed
its lower bound by at most $2\delta$. Use $3A+4R^2$ for the
largest loss rate above baseline. The width bounds miss the true
width by at most $2\delta$, and the lower absolute increment misses
by at most $2w$. Thus the rate error is at most
$8A\delta+8Rw+16R^2\delta$, using $|(1/l^2)'|\le2$.
There are at most twelve bins and the overlaps sum to two, giving
the stated loss error.

**Covering the challengers.** For outside cuts $a,b$ on this
rounded list and $q=2$ or 3 new bins, put $s=b-a-q$. The inside
cuts are $a+i+u_i$, with ordered offsets in $[0,s]$. For two new
bins the slack is at least one. For three, if $s\le3\delta$ the
old cuts are already within $3\delta$ of every possible new cut
at the same index. Otherwise divide $[\delta,s]$ into the trial
panels, rounding division points down to cell boundaries and
skipping empty panels. The maximum panel length is at most
$4/P+\delta$. For three bins use the same panels for both
offsets. Retain at least one witness per nonempty panel for each
offset and try all strictly ordered panel pairs. If both desired
offsets would use the same panel, take a neighbouring panel as
well. At least two nonempty panels exist in this case. Hence
there is a trial within $e$ of every desired replacement, allowing
also for clipping offsets below $\delta$. Its widths are legal
throughout the enclosures. Only the outside cut at $a$ needs the
extra offset $\delta$ since the outside cut at $b$ can only move
right.

**Error in the score.** Use the maximum nominal score for each
kind of replacement before charging its uncertainties. The same
bound holds if the winner between the two kinds is chosen after
charging the internal points. Nominal ordinates have absolute
value at most $R$ and nominal widths are at least $1/2$. Thus
absolute slopes are at most $4R$. At a shared point the error
inside the supremum in the [comparison](#refining-only-triples-with-a-continuation)
is at most $D$. There are at most six points in the difference,
so charge $96RD$ for affine terms and $12D^2$ for the three
old squared residuals. A surviving link admits no greater nominal
gain. Moving from nominal positions to the rounded old list and
the desired replacement costs at most another $96RD$. Indeed
each of at most six chords changes by at most $16RD$ by taking
the difference of squares and then of reciprocal widths. This
also covers the case with three nearly rigid widths by comparing
directly to the old list. This proves the inequality.

For the latter estimate, use the actual width in the term
from changing the numerator, costing at most $8RD$. The change
in reciprocal widths costs at most $16R^2e$ after multiplication
by the nominal squared increment.

As $\epsilon\downarrow0$, compactness and continuity of the triple
maxima give $V_\epsilon\uparrow V(Q_{23})$. The strict level
indicators converge even at equality by the one-sided bound.
Apply bounded convergence to the count. The finite experiments
below fix the trial counts and stop at budgets, so this argument
does not give them a bound on the missing credit.

#### A statistical test for continuous cuts

**Simulation.** This is a one-sided confidence procedure for the
continuous count. Its sampling assumption is independent uniform
seed words in $\{0,\ldots,p-1\}$, $p=2^{31}-1$. It does not prove
a deterministic bound on the integral. The proof of the error
guarantee and both programs await independent review. No human
has read this.

**Fixed protocol.** Before drawing the seed, fix $M=12288$ paths,
one-sided error $\alpha=10^{-12}$, offset 80, and nine dyadic
resolutions $m=8,\ldots,2048$. Use the [path calculation](../sim/homogeneous/local-continuous.cpp)
and [driver](../sim/homogeneous/local-continuous.py). Take one sample
of $D+4(M-1)$ field elements by masking independent 32-bit words
to 31 bits and rejecting $p$. Use every row, with zero for failed
draws. Do not stop early or select a seed by its result.

**Covering the bridges.** Take $n=65536$ per unit and $D=24n$.
Each path uses $12n$ normal increments with variance $1/n$ and
one further uniform per fine interval. Complete each field word
$j$ to a uniform on $[j/p,(j+1)/p]$. Conditional on the grid and
the first set of words, on a bridge with endpoints $x,y$ the
minimum and maximum have the respective marginal laws
$$
 \tfrac12\big(x+y\mp\sqrt{(x-y)^2+2E/n}\big),\qquad
 E=-\log U ,
$$
by reflection. Choose **one** extremum to sample per bridge using
only the first set of words. Prefer the minimum when the endpoint
average is below the midrange in the finest cut cell. Keep the
opposite bound with $E=26$. The probability of any missed
excursion is at most $12n e^{-26}<5\cdot10^{-6}$ by a union bound.
No independence between a bridge's two extrema is used.
This gives both an enclosure and actual challenger points.
If $C$ is the credited count, allowing 32 on failure gives
$$
 E C\le E N(Q_{23})+32\cdot5\cdot10^{-6}.
$$

**Short seed.** Start with a uniform vector in $\mathbb F_p^D$.
Between consecutive rows add two independent vectors of the form
$a(1,b,\ldots,b^{D-1})$ with $a,b$ uniform independent field
elements. Every row is marginally uniform. On any nonconstant
Fourier character, averaging over $a$ leaves only roots $b$ of
the nonzero polynomial of degree at most $D-1$ given by the
character's coefficients. Thus for the two-step transition $P$
and averaging projection $\Pi$,
$\|P-\Pi\|_{2\to2}\le\eta=((D-1)/p)^2$.

Write $f=80+C$ and let $G$ multiply by $\sqrt f$. Then
$\|G P G\|\le E f+112\eta$ by the rank-one term $G\Pi G$.
The expected product of the $M$ observed $f$ values is
$\langle\sqrt f,(G P G)^{M-1}\sqrt f\rangle\le(E f+112\eta)^M$.
Markov's inequality therefore gives a lower confidence endpoint
$$
 \left(\alpha\prod_{i=1}^M(80+C_i)\right)^{1/M}
 -80-112\eta-32\cdot5\cdot10^{-6}.
$$
The driver rounds down using integer powers. Only the finest
cumulative credit on each path enters this test. Replaying the
seed repeats the same sample.

**Arithmetic of the enclosures.** The following checks justify the
padding used by the driver. Assume binary64 arithmetic rounded to
nearest, including square root, with contraction and fast math off.
For each dyadic band $[a,2a]$ from $2^{-31}$ upwards, tabulate
4096 secants of $-\log q$ and, up to $1/2$, the upper normal
quantile $z(q)$. The driver uses Arb to check every tabulated
ordinate to $2^{-44}$. For $z\ge0$ the Mills ratio
$M(z)=\int_0^\infty\exp(-zt-t^2/2)\,dt$ satisfies $zM(z)\le1$
and $M(z)<2$. Hence
$$
 0\le z''(q)=z M(z)^2/q^2\le 2/a^2 .
$$
This bound works for both functions. Secant error is at most
$1/(4\cdot4096^2)$. Indices and fractions are exact dyadics.
The table values have magnitude below 22, so subtraction,
multiplication by a fraction in $[0,1]$ and addition together
with the table errors cost less than $2^{-39}$. Total error is
below $2\cdot10^{-8}$.

Each word interval lies in $[j,j+2]/2^{31}$. Reflect the normal
word to $w=\min(j,p-1-j)$, dropping $w=0$. Use the midpoint of
the two interpolants at $w,w+2$ in these units and charge half
their difference plus $2\cdot10^{-8}$. At the central word use
zero with error $10^{-7}$. Divide by 256 for the grid increments.
Reject if computed grid heights exceed 28 in magnitude or if
the total error charge exceeds $0.00015$. Summing fewer than
$2^{20}$ terms with partial sums bounded by 32 for the path and
one for the scaled charges adds less than $10^{-7}$ in rounding
error, including forming midpoints and charges. Thus endpoints
are correct to $0.000151$.

For the exponential use the interpolant at $j/2^{31}$, dropping
$j<4$. The error is at most $2/j+2\cdot10^{-8}$. For $j<2^{16}$
both exponentials exceed 10, so the extremum error from this
source is below $0.500001/(2\sqrt{20n})<0.000219$. Otherwise
it is at most $\sqrt{(2/65536+2\cdot10^{-8})/(2n)}<0.000016$.
The extrema are increasing in both endpoints and shift by a
common translation, so add just one endpoint error. With
$|x|,|y|\le28$ the radicand is below 3137 and the rounding
error in forming it is below $10^{-10}$. Taking the square
root, forming the final height and truncating to units of
$2^{-20}$ adds less than $0.000007$ in total. The padding
$512\cdot2^{-20}$ covers all these errors, including on the
side using the constant 26. Witness times include the closed
fine interval containing the sampled extremum.

**Integer comparisons.** Time, height and slope are in units of
$1/U,1/H,1/S$ for $U=2^{17},H=2^{20},S=2^{12}$. Use
$\lfloor 2^{29}T\rfloor$ (checked by squaring). At $|x|\le6$
the computed nominal ordinate and trend $Tx$ each have error
below two height units. With integer time and noise radii
$r,e$ and integer slopes $a,b$, an upper bound on the shared
endpoint error inside the supremum above, in height units, is
$$
 e+2+\left\lceil (|\mathrm{trend}-128(a+b)|+2+12r)r/U\right\rceil .
$$
Indeed $TH/(2U)<12$ bounds the quadratic term. Round the
absolute nominal residual up before adding both radii. Scores
use units $2^{-41}$ and costs round down in units $1/U$, with
the lower noise difference capped at 16 before squaring.

For size checks, nominal noise and its radius are bounded by 32
and 64 respectively in unscaled units. Nominal data lie between
$-32$ and 80, nominal edge widths between $15/16$ and 7, and
absolute slopes are below 120. Thus the last displayed radius
is below 74 unscaled, a residual is below 149 and one endpoint
change below 35520. Even bounding the affine terms separately
gives $2\cdot120\cdot112+120^2\cdot7<128000$ per edge.
Three terms with their residuals and four changes fit in signed
64 bits at score scale. The quadratic signal numerator uses
128 bits. Each resolution allows $2^{18}$ vertices and $2^{20}$
links.

**Replay.** The protocol and programs are in commit `f7bb5f57`.
The [single seed](../sim/homogeneous/local-continuous-seed.bin)
in `64f263d8` was drawn from the system random source and stored
as little-endian 32-bit words. Run from the repository root with
`uv run oracle/sim/homogeneous/local-continuous.py`. Append
`--check` for just the tables and small cases with undefined
behaviour checks. These compare the first two refinements with
a direct enumeration on five paths, check 30000 comparisons
against chord scores and losses, and test modular arithmetic
and rejection. The current checker also compares both recurrences
at eight cells per unit on the zero path and on
$B(x)=5\min(2|x|,1)$. These give zero and all 32 levels respectively.
The latter is an exact example of the [plateau event](#a-single-split-can-cross-all-32-levels).
Neither replay nor these checks supply an independent sample.

**Result (Simulation).** The fixed run credited 92707 levels
over 12288 paths, for a sample mean of $7.544515$ rounded to six
places. The lower confidence endpoint for the continuous $E N$ is
$7.130661$ at one-sided error $10^{-12}$ under the assumptions
above. Via the [level inequality](#how-much-do-crossings-contribute)
this gives a lower confidence endpoint of $0.76995$ for
$R(1.9,0)$. It falls short of $r_*$. The deterministic integral
remains open.

| Cells per unit | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 2048 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Cumulative credit | 4494 | 18152 | 37934 | 56330 | 69912 | 79724 | 85847 | 89922 | 92707 |

The totals include 95 dropped rows with zero credit and 59 more
rows ending below 32 before the last resolution, carrying forward
their previous credit. The last doubling added $2785/12288$
levels per path. This is a gain in a lower bound on the same paths.
It does not estimate the remaining error by itself.

#### Using both extrema and the unrounded loss

**Simulation.** A separate one-sided test targets both $E N$ and
$E[4V(Q_{23})]$, where $V(C)=2d(C-b)$. Eight suffices for either.
The second statistic keeps the fractional part of each level and
more of the upper tail. To reduce the error between grid times,
use a [joint table](../sim/homogeneous/local-extrema.hpp) for the
minimum and maximum of a Brownian bridge. This test uses the
same independent uniform seed word assumption as the first.
There has been no independent AI review. No human has read this.

**Fixed protocol.** Use the same [driver](../sim/homogeneous/local-continuous.py)
with `--joint`. The protocol is in `1ab60f5a` and the [second seed](../sim/homogeneous/local-joint-seed.bin)
in `cbcf25a8`. Set $n=16384$, $D=36n$, $M=10240$, and take a
fresh seed of $D+4(M-1)$ words by the same rejection rule and
the same walk. No pooling, seed selection or early stopping of
the sample. On each row, take the largest credit at any completed
dyadic resolution $m=8,16,\ldots,8192$, with the same graph budgets
and with eight trial panels for two bins and five for three. Stop
refining after a loss credit of 48, after more than 30000 surviving
vertices at 2048 or more than 12000 at 4096. Keep zero on dropped
rows. Let $C$ be either the level count or the lower bound on
$4V$ capped at 48. Both are computed on the same paths.

**Bridge table.** Rescale each fine interval to unit time. In
units of $1/64$ in the rescaled height, take endpoints 0 and $h$
with $h$ a nonnegative integer. The table treats the lower endpoint
as first, using time reversal when needed. Let $u,v$ bound the
excursions below 0 and above $h$. With $r=h+u+v$ and
$K(i)=\exp[-i(i+h)/2048]$ the probability of staying inside is
$$
 F(u,v)=1-K(u)-K(v)+\sum_{j=r,2r,\ldots}
 [K(j)+K(j-h)-K(j+u)-K(j+v)] .
$$
Indeed divide the killed heat kernel on $(-u,h+v)$ by the free
density. The two families of images at displacements $h+2kr$
and $h+2u+2kr$ give the displayed terms after pairing positive and
negative indices. Use zero if either excursion bound is zero.
By reflection the lower excursion alone has CDF $1-K(u)$.
Conditional on that excursion in $(u-1,u]$ the other has CDF
$$
 \frac{F(u,v)-F(u-1,v)}{K(u-1)-K(u)} .
$$
Thus two uniforms suffice. After selecting the bands one can
complete the bridge by its conditional law in those bands.

Compute $K$ by a table of floors in units $2^{-60}$ checked by
Arb, using zero past exponent 48. Each error is below one unit.
For $u,v\ge1$ there are at most 157 groups with $j(j-h)\le
48\cdot2048$, since $(j-r)j\le j(j-h)$ and $r\ge2$.
The following groups have absolute sum at most $4e^{-48}/(1-e^{-1/2})$.
Indeed $2j-h>2\sqrt{48\cdot2048}$ beyond the cutoff so the
exponent of even the largest term grows by more than $1/2$ per
group. This proves the allowance of 2048 units per $F$. Each
group is nonnegative even after flooring by monotonicity. Partial
sums start above $-1$ and stay below $1+2048\cdot2^{-60}$.
Use 4096 units for a difference of two $F$ values and one unit
for a difference of two $K$ values. Clip probability bounds to
$[0,1]$ and round outwards in units $1/p$.

For word $j$ find a lower endpoint with CDF at most $j/p$ and
an upper endpoint with CDF at least $(j+1)/p$. Take the union
enclosure over every possible first band for the second lookup.
Use $h\le448$ and look up bands through 256, dropping the row
if the table cannot enclose the draw. The `--joint --check`
command also compares 600 values of $F$ and the conditional
bounds to the sine series of the killed kernel in Arb, with the
tail bounded by the first omitted exponential times a geometric
sum.

Apply the [grid arithmetic](#a-statistical-test-for-continuous-cuts)
with divisor 128 and error charge cutoff $0.00010$. Truncated
endpoints are correct to $112/H$, $H=2^{20}$. A table unit in
original heights is $128/H$. Keep the lower nominal endpoint
fixed and round the gap to the nearest table unit. Couple the two
bridges by the same centred bridge, adding different linear
interpolations of the endpoints. Hence a padding of $192/H$
covers the endpoint error and $64/H$ gap rounding in addition
to the half-width of the selected enclosure. Both extrema supply
witnesses with time radius half a fine interval. There is no
additional probability of missing an excursion.

**A control variate.** Define
$$
 Z=\sum_{j=1}^3 [B(j/2)-B(-j/2)]/\sqrt{14}.
$$
This is standard normal by independent increments, with squared
weights $1,4,9$ on each side in intervals of length one half.
For $a=\sqrt{12}$ the Mills lower bound
$\bar\Phi(a)\ge a\phi(a)/(1+a^2)$ gives
$$
 E(Z^2-12)_+=2[a\phi(a)+(1-a^2)\bar\Phi(a)]
 \le 4a\phi(a)/(1+a^2)<0.002 .
$$
Use an upper bound $J$ on $\min(12,Z^2)$ from the six grid
heights, rounding its square up in units of $1/U$, $U=2^{17}$,
and taking 12 if the grid fails. Thus $E J\ge0.998$ even on
including dropped rows. For each credit with cap $L=32$ or 48
use $f=96+C-3J$, which stays between 60 and $96+L$. By the
[product bound](#a-statistical-test-for-continuous-cuts) with
$\eta=((D-1)/p)^2$, the lower endpoint is
$$
 \left(10^{-12}\prod_i f_i\right)^{1/M}
 -96+3\cdot0.998-(96+L)\eta .
$$
The endpoints have error at most $10^{-12}$ each. At the specific
null mean at most eight the driver also gives the least power
of ten above the p-value bound
$\min(1,(104-3\cdot0.998+(96+L)\eta)^M/\prod_i f_i)$.

**Result (Simulation).** The fixed sample gave the following
credits. Each endpoint uses the planned one-sided error of
$10^{-12}$. Both fall short of eight. A union bound for these two
and the [first sample](#a-statistical-test-for-continuous-cuts)
costs at most $3\cdot10^{-12}$ under the stated assumptions.

| Quantity | Total credit | Mean credit | Lower endpoint |
|:--|--:|--:|--:|
| $N(Q_{23})$ | 79193 | 7.733691 | 7.107761 |
| $4V(Q_{23})$ | $11265302572/131072$ | 8.393304 | 7.735609 |

The 11 cumulative count totals, from 8 to 8192 cells per unit,
were
$$
 4039,15865,32477,47534,58892,66772,72096,75626,78070,79185,79193.
$$
There were 35 dropped rows. Of the others, 2683 reached exactly
nine completed resolutions, 7318 reached ten and 92 reached eleven.
The final doubling added just eight levels across the sample.
Only a small fraction of paths reached that resolution, so the
increment says little about the error on the others. At the
planned error the larger lower endpoint translates to $0.80975$
for $R(1.9,0)$ by $R\ge E Q_{23}=b+E[4V(Q_{23})]/(8d)$.
The power-of-ten p-value bounds at eight both rounded up to one.

#### What the loss sample says about equal bins

**Secondary analysis (Simulation).** At this one width and price
the unrounded statistic gives evidence against $R(1.9,0)\le r_*$.
The one-sided p-value bound is below $0.0347$ with the original
control allowance and below $0.01436$ after tightening it as
described below. These bounds use **one and the same product**.
This analysis was done after seeing the result. Neither p-value
is adjusted for selection among questions. It does not establish
the planned bound at eight, a deterministic risk comparison or a
uniform gap. There has been no independent AI review. No human
has read this.

**Using a rejected grid.** The [joint sampler](../sim/homogeneous/local-extrema.hpp)
leaves $J=12$ if any of the $m=12n$ Gaussian words is either
extreme word. Let $F_i$ denote that event for word $i$, and
$q=2/p$. On their union the improvement over the lower bound
$\min(12,Z^2)$ is at least $12-Z^2$. For a single row the
words are independent. Also $Z$ is a linear combination of
independent standard normals with squared coefficients at most
$9/(14n)$. Given $F_i$, only one normal is restricted, to two
tails with cutoff $a<7$ by $\bar\Phi(7)<1/p$. Its conditional
second moment $1+a\phi(a)/\bar\Phi(a)$ is at most $2+a^2<51$
by the Mills lower bound. Thus
$$
 E J\ge 0.9989+12\left(mq-\binom m2 q^2\right)
       -mq\left(1+\frac{9\cdot51}{14n}\right)>1.0009.
$$
Here the first term uses the same clipped-normal estimate, with
$4\sqrt{12}\phi(\sqrt{12})/13<0.0011$. The last term bounds
$E[Z^2 1_{\cup_i F_i}]$ by summing over the individual events.
This correction uses the law of a fresh row, independent of
the observed number of rejections. It adds $0.0087$ to the
unrounded loss endpoint at the same error, giving $7.744309$,
or $0.810327$ in risk units.

**Inverting the printed endpoint.** Set $c=96-3\cdot0.998+144\eta$
and $l=7.735609$. Rounding down gives
$10^{-12}\prod_i f_i\ge(c+l)^M$. For a null $E[4V]\le u$
the product test therefore gives the upper p-value bound
$$
 \min\left\{1,10^{-12}\left(\frac{c+u-g}{c+l}\right)^M\right\},
$$
where $g=0$ or $0.0087$ respectively. Equal bins require testing
$u=8d(r_*-b)<7.974657$. Use the latter rational upper bound,
checked by cubing. At $u=8$ even the improved formula gives
about $0.188$. At a one-sided error of $0.05$ it gives an exploratory
lower endpoint $7.986963$, or $0.826291$ in risk units. This
last comparison is marginal and uses a much larger error than
the planned test.

**Where the loss test falls short.** The arithmetic mean credit
exceeds eight, but the product test uses a geometric mean. Let
$G=(\prod_i f_i)^{1/M}$. The two floors in the driver cost less
than two millionths together, so
$$
 (l+c)10^{12/M}\le G < (l+c+0.000002)10^{12/M}.
$$
Thus $8.007811<G-c<8.007814$. Before tightening the control
allowance, about $0.38549$ of the difference from the raw mean
comes from using the controlled geometric mean and its error
allowances, and about $0.27220$ from the planned error rate.
The endpoint therefore loses more before the final confidence
correction than in that correction itself.

**Planning a separate test.** At the same geometric mean a fresh
sample of 70000 paths would suffice for the equal-bin comparison
with the improved control bound at error $10^{-12}$. For an
unrounded mean above eight, 170000 would suffice. Indeed for these
two choices of $u$ and sample size $m'$,
$$
 m'\left(1-\frac{c+u-0.0087}{c+8.007811}\right)>27.64>
 12\log 10 .
$$
The product estimate also holds for independent batches by
multiplication. Two batches of 35000 or five of 34000 stay
within the binary's row limit. These are planning calculations
conditional on the same geometric mean. They give no assurance
that a new sample will attain it. Neither addresses the stricter
count target. Fix the statistic, sampling protocol and error
before any new draws.

Run `uv run oracle/sim/homogeneous/local-continuous.py --joint`
to reproduce the entire sample. Adding `--check` verifies the
small cases, the bridge tables and the secondary calculations
**assuming** the printed endpoint. Only the long run recomputes
that endpoint.

#### Refine only the affordable continuations

**Simulation. Fixed protocol.** At $d=1.9$, price zero and radius
six, use one new sample for two lower endpoints, one for $E N(Q_{23})$
and one for $E[4V(Q_{23})]$. Report both at one-sided error $10^{-12}$
each and at $10^{-6}$ each. Also report upper p-value bounds at
eight and at $7.974657$ from the same two products. A test of the
latter threshold suffices for the [equal-bin comparison](#what-the-loss-sample-says-about-equal-bins).
Use the [driver](../sim/homogeneous/local-continuous.py) with
`--refine`. A separate AI agent reviewed the argument and checked
the calculation as described [below](#independent-checks-of-the-refinement-sample).
No human has read this.

Use $M=14336$, $n=16384$, $D=36n$ and one fresh seed of
$D+4(M-1)$ independent uniform field elements from the same
mask-and-reject procedure as [before](#a-statistical-test-for-continuous-cuts).
Use the same two-step walk and [joint bridge sampler](#using-both-extrema-and-the-unrounded-loss).
Include every row with zero credit on failure. No early stopping
of the sample, seed selection or pooling. The preceding sample was
used to develop the settings. All path budgets, trial panels and
resolutions are as in the joint test except as follows.

**Pruning by loss.** At either stop for too many surviving vertices
($30000$ at $2048$, $12000$ at $4096$), try to continue with a
smaller graph. Let $v$ be the current lower bound on $V$ at this
resolution and $L$ the least bound saved from previous removals,
initially $64$. In turn try cost caps
$$
 c=\min(12,L,v+i/64),\qquad i=16,8,4,2,1 .
$$
Stop pruning at $12000$ or fewer surviving vertices. If more than
$18000$ remain after the last pass, stop refining this path.

The [reverse pass](../sim/homogeneous/local-continuous.cpp) starts
with the prefix costs from the forward pass, including both bins of
the vertex. Give terminal vertices suffix cost zero. In reverse
order remove links to deleted vertices. For a link to a retained
vertex add the source prefix, the cost of the new bin and the
destination suffix. Remove the link if the result exceeds $c$,
lowering $L$ to the result if smaller. Keep the minimum suffix
through the remaining links, charging just the new bin and the
destination suffix. Remove a vertex with no continuation or whose
prefix plus suffix exceeds $c$, saving the latter bound as well.

Every previously surviving list either survives the pass or costs
at least the updated $L$. Follow the list **backwards** until its
first removal. Its actual suffix still occurs in the suffix
calculation there and its prefix costs at least the stored minimum,
even if that minimum used a link removed in a prior pass. Costs
from the coarser graph remain lower bounds on the actual list.
Cap each later resolution's credit for $V$ by $L$, taking the best
completed credit as before. Stop if the accumulated credit reaches
$L$ or 12. The check mode also computes the cheapest original path
touching a removed vertex or link on small unpruned graphs and
checks the saved bound at five budgets.

**Grid and controls.** For total Gaussian error charge between
$0.00010$ and $0.001$ retain the row and raise the grid allowance
from 112 to 1120 height units and the bridge padding from 192 to
1200. Indeed $2^{20}(0.001+10^{-7})+1<1120$ and the extra
80 units still cover endpoint-gap rounding. Reject larger errors.
In addition to $Z$ from the joint test, use
$$
 Y=\frac{1}{\sqrt6}\left(
 \sum_{s=\pm1}[B(1.5s)+B(s)-B(0.5s)]-2B(0)\right).
$$
The outward half-unit increments have coefficients $1,2,1$ on
each side before normalisation. Thus $Y$ is standard normal.
Form upper bounds $J,J_2$ on the squares of $Z,Y$ clipped at
12, adding respectively six and eight grid allowances to the
absolute unnormalised numerators before squaring and rounding
up. Use 12 for both on grid failure. The [normal tail bound](#what-the-loss-sample-says-about-equal-bins)
gives $E J,E J_2\ge0.9989$.

**Two products.** Let $C$ be the count credit or the unrounded
loss credit for $4V$ capped at 48, with respective caps $b'=32,48$.
Use
$$
 f=96+C-3J-1.5J_2,\qquad
 a=96-4.5(0.9989)+(96+b')((D-1)/p)^2.
$$
Since $42\le f\le96+b'$, the [product bound](#a-statistical-test-for-continuous-cuts)
gives the lower endpoint $(\alpha\prod_i f_i)^{1/M}-a$ at error
$\alpha$. Round the root and the negative offset down separately
in millionths. For a null mean at most $u$ round the upper p-value
bound $\min(1,(a+u)^M/\prod_i f_i)$ up to a power of ten.
The two endpoints at any one error rate have combined error at
most twice that rate. All error guarantees assume uniform independent
seed words and the stated arithmetic enclosures.

**Result (Simulation).** The fixed loss endpoint clears the equal-bin
benchmark. The count endpoint falls short of eight. Under the assumptions
above, the one-sided lower endpoint for $R(1.9,0)$ is **0.839520** at
error $10^{-12}$. Indeed
$$
 R(1.9,0)\ge E Q_{23}=361/1200+E[4V(Q_{23})]/15.2 .
$$
At error $10^{-6}$ the corresponding lower endpoint is $0.845843$.
The two levels of confidence use the same paths. This evidence
concerns one width and one price. A deterministic proof for the
integral and a uniform gap are both open.

| Quantity | Total credit | Mean credit | Lower at $10^{-12}$ | Lower at $10^{-6}$ |
|:--|--:|--:|--:|--:|
| $N(Q_{23})$ | 113581 | 7.922782 | 7.542201 | 7.637698 |
| $4V(Q_{23})$ | $16154638500/131072$ | 8.597245 | 8.188038 | 8.284157 |

The planned upper p-value bounds for loss are $10^{-23}$ at
eight and $10^{-25}$ at $7.974657$. For the count both upper
bounds round to one. The count discards $924055120/131072$ from
rounding the capped credits to whole levels and $343294548/131072$
from capping at 32 instead of 48. Per path these are about $0.491768$
and $0.182696$. Even before the confidence correction the raw
count credit averages below eight. The credits are lower bounds
and do not give an upper bound on the true count.

**Gains from replacing three bins by two (Simulation).**
Combine the count endpoint at error $10^{-12}$ with the
[four-phase upper bounds](#how-high-the-score-tests-must-reach).
On the same confidence event,
$$
 E[N(Q_{23})-N(Q_3)]\ge7.542201-3.461727=4.080474,
 \qquad \Pr(Q_{23}>Q_3)>0.1275 .
$$
The second statement divides the first bound by 32. Even when the
first six levels get full credit, the remaining comparisons contribute
at least $7.542201-6.871727=0.670474$ expected levels. Hence the
probability of at least one crossing $N(Q_3)<j\le N(Q_{23})$
with $7\le j\le32$ is greater than $0.0257$, by division by 26.
These are implications of the one count endpoint under the same
assumptions, with no extra sampling or confidence charge. The
[paired comparison](#comparing-the-two-tests-on-each-path)
gives larger estimates in a secondary analysis of the same paths.

**Replay.** The 11 cumulative count totals from 8 through 8192 cells per unit are
$$
 5356,21817,45404,67311,83568,94751,102401,107531,110717,112715,113581 .
$$
Five paths were dropped, 9615 completed all resolutions, and
the sum of $2J+J_2$ in units of $1/131072$ was $5718766202$.
The [protocol and code](../sim/homogeneous/local-continuous.py)
were fixed in `105c841e` before the [single seed](../sim/homogeneous/local-refined-seed.bin)
in `7bc42435`. The [credits](../sim/homogeneous/local-refined-credits.csv)
give the number of completed resolutions ($-1$ for a dropped path),
$2J+J_2$ and loss in units of $1/131072$, then the 11 count credits.
Both products were also checked by summing logarithms to 60 decimal
digits. The reported endpoints use integer powers.

Run `uv run oracle/sim/homogeneous/local-continuous.py --refine`
to recompute all paths and compare to the saved rows. Adding
`--check` runs the small tests, replays the first eight paths
under UBSan and recomputes the statistics from the saved rows.
A separate check advanced the walk by direct modular division and
replayed the solver under UBSan at zero-based indices $79+224i$,
$0\le i<64$, and at the last path. All 65 rows agreed. This
checks the walk update while sharing the solver and enclosures.

##### Independent checks of the refinement sample

A separate AI agent replayed all 14336 rows from the saved seed
using direct modular reduction, recomputed the Gaussian controls
and checked the integer powers for both endpoints and the reported
p-value bounds. All controls and conclusions agreed. The check
used the saved optimisation credits for the full sample. It did
not independently establish the origin of the seed.

The agent also compared the bridge thresholds to a separate
fixed-point image sum, checked 80000 score comparisons with exact
quadratic-field arithmetic and replayed 17 solver summaries. To
check pruning, a forward calculation kept separate minima for
paths still present and paths that had touched a removed link
or vertex. It checked 467 reverse passes, including 370 passes
on already pruned graphs. These are implementation checks.
The [statistical assumptions](#a-statistical-test-for-continuous-cuts)
still apply.

#### Comparing the two tests on each path

**Secondary analysis (Simulation).** The [refinement sample](#refine-only-the-affordable-continuations)
shows that the two-bin rivals frequently change the count. Write
$N_3=N(Q_3)$ and $N=N(Q_{23})$. At the same width, price and
radius, the one-sided lower endpoints for $E(N-N_3)$ and
$\Pr(N>N_3)$ are **5.641279** and **0.9253**. The latter is
also a lower endpoint for $\Pr(Q_{23}>Q_3)$. At level seven alone
the lower endpoint for $\Pr(N_3<7\le N)$ is **0.3686**.

The analysis uses the same 14336 paths and was designed after
the original test. For the specified family of 128 statistics
held fixed, the bounds below have combined error at most $10^{-12}$
under the same arithmetic and uniform seed assumptions. This
allows selection among the 128 results. It makes no allowance
for choosing the family after seeing the sample. The two original
endpoints have their own error allowances. The [independent AI
review](#independent-checks-of-the-refinement-sample) also checked
the rigid counts and the paired table. No human has read this.

**Matching a rigid list to the joint minimum.** Take the saved
lower count $C\le N$. For an upper count $U_3\ge N_3$, replay
just the Gaussian grid with $n=16384$ cells per unit. On grid
failure use 32. Otherwise take the unit lattices of all $n$
phases $i/n$ with the [same endpoints and overlaps](#how-high-the-score-tests-must-reach)
as in the mixture calculation. The three bins starting at
$-2+i/n,-1+i/n,i/n$ have respective window lengths
$i/n,1,(n-i)/n$. With integer endpoint heights in units of
$2^{-20}$, let $a,b,c$ be the absolute increments plus twice
the grid error allowance. Then
$$
 4V(Q_3)\le\frac{4(ia^2+nb^2+(n-i)c^2)}{n\cdot2^{40}} .
$$
Count the integers from 1 to 32 strictly below this rational
number and minimise over phases. Rigidity makes each lattice
admissible for $Q_3$. The numerator uses signed 128-bit integers,
with each increment below $57\cdot2^{20}$. Recompute the two
controls and check their combined integer value on every row.
The upper counts sum to 26025. As a cross-check, a second loop
computed the lengths by intersecting the actual bin intervals
with the window. It tested the inequalities by multiplication
instead of division. Under UBSan, both the controls and upper
counts agreed on all 14336 paths. This check shares the Gaussian
grid and walk.

For each $j=1,\ldots,32$, use three indicators and one count
$$
 \begin{aligned}
 I_j&=1_{\{U_3<j\le C\}},&
 A_j&=1_{\{C\ge j,\ C>U_3\}},\\
 B_j&=1_{\{C-U_3\ge j\}},&
 L_j&=(C-\max(j-1,U_3))_+ .
 \end{aligned}
$$
These lower-bound a crossing at $j$, any crossing at or above
$j$, a gain of at least $j$ levels and the number of crossings
at or above $j$, respectively. In particular $L_j$ gives credit
for a whole interval of crossings on the same path.

| $j$ | $\sum I_j$ | $\sum A_j$ | $\sum B_j$ | $\sum L_j$ | Lower mean number from $j$ |
|--:|--:|--:|--:|--:|--:|
| 1 | 7084 | 13755 | 13755 | 87729 | 5.641279 |
| 3 | 8559 | 11779 | 10976 | 72247 | 4.582525 |
| 7 | 5774 | 6797 | 5092 | 41340 | 2.467665 |
| 8 | 5001 | 5780 | 4121 | 35566 | 2.072255 |
| 12 | 2621 | 2909 | 1612 | 19560 | 0.971625 |
| 16 | 1415 | 1530 | 730 | 11186 | 0.389530 |

At least one crossing at level eight or higher has lower
probability endpoint $5780/14336-0.0341>0.3690$. The
[necessary gain above level seven](#how-high-the-score-tests-must-reach)
is much smaller than the statistical estimate. These lower
bounds on **differences** cannot be added to an upper bound
on $E N_3$ to prove the target for $E N$.

**Where the crossings occur (Simulation).** Under the same
assumptions and error allowance, the [tilted wall bounds](#letting-the-path-choose-a-slope)
localise part of this gain. At levels three and eight the lower
probability endpoints for a crossing outside $\mathcal A_j$ are
$0.45366$ and $0.27059$. Subtract $0.0341$ and the respective wall
bound from $8559/14336$ and $5001/14336$. For the **number** of
crossings outside their own walls the lower mean endpoints are
$5.641279-0.896683=4.744596$ over all levels and
$2.072255-0.220585=1.851670$ starting at eight. Even excluding
every path in $\mathcal A_1$, the lower endpoint for any crossing
is above $0.9253-0.150285>0.7750$. These deductions use no
additional sampled statistics. The [direct lower bounds](#crossings-outside-all-the-tilted-walls)
are much smaller.

**Crossing three through eight together (Simulation).** The
replay gives 3055 of 14336 paths with $U_3<3$ and $C\ge8$.
These paths are counted at all six levels. This is an exploratory
frequency of $21.31\%$ for a sufficient event, outside the family
of 128 bounds. The [deterministic calculation](#crossing-several-levels-with-one-dip)
uses none of these observations.

**Simultaneous error.** For each $L_j$ use the [count product](#refine-only-the-affordable-continuations)
with $L_j$ in place of $C$, cap $33-j$ and
$\alpha=10^{-12}/128$. For any one indicator $I$, subtract
$0.0341$ from its sample frequency and truncate at zero.
Indeed take $t=1/8$, $f=\exp(tI)$ and write $p_I=E I$.
Then $\log E f\le tp_I+t^2/8$ since the second derivative
in $t$ is a Bernoulli variance, at most $1/4$. With the
[walk error](#a-statistical-test-for-continuous-cuts) $\eta$,
the log of the expected product is at most
$M(tp_I+t^2/8+2\eta)$, using $1\le f\le2$.
By Markov the required deduction is at most
$$
 t/8+2\eta/t+\log(128\cdot10^{12})/(Mt)
 <1/64+16\eta+264/M<0.0341,
$$
since $(1+33/4096)^{4096}>128\cdot10^{12}$. Apply the union
bound over all four statistics at all 32 levels.

Run `uv run oracle/sim/homogeneous/local-continuous.py --crossings`
to recompute the rigid lists and the four columns of credits at
every level, including the integer products. Use `--refine` separately
to regenerate the lower counts. Both commands replay the saved seed.

#### How much path information the coarse search uses

**Simulation.** Keeping only the range in each of 32 cells per
floor gives 6042 level credits against 6394 for the original
search on the first 2048 paths of the [refinement sample](#refine-only-the-affordable-continuations).
This diagnostic was chosen after looking at that sample. It
carries no confidence guarantee. No human has read this.

Use the same graph and stop after resolutions 8, 16 and 32.
In every row enclose all possible old cuts by the cell ranges.
The first row still uses the fine search for rival cuts, with
8192 bands per floor. In all other rows combine every 256 bands
into one, and use the last range to enclose the right endpoint.
The second row nominates only cell endpoints as rival cuts. The
remaining rows use each cell's low and high as attainable values
somewhere in the cell, allowing the whole cell for their times.
Heights are in floor units. The last three rows round both ends
of each extremum enclosure out to the indicated grid.

| Information for rivals | Total count | Mean count | Paths reaching level four |
|:--|--:|--:|--:|
| Original | 6394 | 3.122 | 668 |
| Cell endpoints | 4082 | 1.993 | 389 |
| Cell extrema | 6042 | 2.950 | 631 |
| Extrema rounded to $1/64$ | 5376 | 2.625 | 563 |
| Extrema rounded to $1/32$ | 4755 | 2.322 | 487 |
| Extrema rounded to $1/16$ | 3736 | 1.824 | 353 |

A probability of at least $1/4$ of reaching level four would
imply $E N\ge1$. The $1/64$ row reaches it on $563/2048$ paths.
Replacing the set of nominated challengers need not preserve
individual credits. All six runs use the same fine Brownian
generator. In particular the endpoint row still uses extrema
to enclose old cuts. Omitting interior excursions from those
bounds could give false credits.

Run `uv run oracle/sim/homogeneous/local-continuous.py --coarse`.
With `--check` it replays eight paths. The [driver](../sim/homogeneous/local-continuous.py)
checks the original column against the saved counts. On the
first path the [coarse search](../sim/homogeneous/local-coarse.hpp)
also compares the first two graph resolutions in every row
with the direct recurrence.

#### Charging a pair or triple for surviving a comparison

**Proposition (Paper).** The [coarse search](#how-much-path-information-the-coarse-search-uses)
can charge extra loss even when a challenger fails to discard a link.
Apply this to two or three consecutive bins of a passing list.
Write $S$ for their old score and $C$ for their contribution to $V$.
For each endpoint define
$D_f=2f(Y-Y_0)-f^2(x-x_0)$ relative to its nominal point.
Use the same trial as in the [score test](#refining-only-triples-with-a-continuation).
Let $R$ be its lower score after accounting for its internal
uncertainties, with nominal outside points. If $f,g$ are the
first and last trial slopes then
$$
 S\ge R-D_f(\mathrm{left})+D_g(\mathrm{right}).
$$
Thus for $r\ge0$, an upper bound $M_r$ on
$S-r C +D_f(\mathrm{left})-D_g(\mathrm{right})$ implies
$r C\ge R-M_r$. A strict gap at zero discards the pair or triple.
At positive $r$ use $(R-M_r)/r$ as an extra lower bound.

**Four choices per cut.** In floor units with $Y=B+d^{3/2}x^2/2$,
$d=1.9$ and $A=d^3/12$, at mesh $1/m$ linearly interpolate
the quadratic signal to obtain $L$. Set $z=Y-L$ and
$\epsilon=3/(8m^2)$ so $0\le B-z\le\epsilon$.
Extend each noise interval down by $\epsilon$ to enclose $z$.
On each old edge take the least overlap $\omega$ with $[-1,1]$
and width interval $[l_-,l_+]$ intersected with $[1,2]$.
A lower cost on this edge is
$$
 c=\omega\left[A(l_-^2-1)+
 \frac{(|\Delta z|-\epsilon)_+^2}{l_+^2}\right].
$$
Replace $C$ by the sum of these costs. Round all times to
$\lfloor mx+u\rfloor/m$ for **one** uniform $u\in[0,1)$,
keeping $z$ fixed. The widths stay legal and all cuts remain
in their closed cells. The expression is convex in the times
there, since $c$ is unchanged, each shift is affine and each
score is a quadratic perspective. Its expectation can only rise.

At fixed rounded times, round each $z$ independently to one end
of its extended interval preserving the mean. Use the same draw on
both edges meeting there. On an edge of rounded width $l$ write
$v$ for the sum of its two endpoint variances. Score increases
in expectation by $v/l$ and $c$ by at most $\omega v/l_+^2$,
since $(|t|-\epsilon)_+^2-t^2$ is concave. Shifts are affine.
Thus for endpoint interval lengths $a,b$, add to this edge
$$
 P_r=\left(\frac{r\omega}{l_+^2}-\frac1{l_+}\right)_+
                 \frac{a^2+b^2}{4}.
$$
Now the expected rounded expression dominates the original.
Take $M_r$ by maximising over the four time and height corners
at each cut, using edge scores minus $r c$ plus $P_r$ and
the two outside shifts. This is a longest path on four choices
per cut.

**Joining the bounds.** At vertex $(i,j,k)$ store lower bounds
$F_i,F_j,F_k$ for the three prefixes ending at these cuts.
On starting, use zero, the single edge cost, and the greater
of the two edge costs summed and the pair bound. On appending
$l$ the new prefix bounds are
$$
 F_j,\quad F_k,\quad
 \max(F_k+c_{kl},\ F_j+q_{jkl},\ F_i+q_{ijkl}),
$$
where $c_{kl}$ is the original single edge bound and $q$
the new pair or triple bound. Each sum covers disjoint parts
of the prefix. Take minima componentwise over predecessors.
Induction along any passing list gives lower bounds at every
step. The same backward trimming and refinement are valid.

**Arithmetic.** The [implementation](../sim/homogeneous/local-charge.hpp)
at floor $1.9$ and zero bin price
uses multipliers $r=0,1,2,4,8$ and the same [integer units](#a-statistical-test-for-continuous-cuts).
Round $\epsilon$ up. Allow four height units in $|\Delta Y|$,
and two at each shifted ordinate. Round scores and penalties up,
costs down, in units of $2^{-41}$. The final charges round down
in units of $2^{-17}$ and are capped at 64. Restrict the noise
intervals to lie within $[-32,32]$, dropping other inputs.
Then $|z|\le33$, $|\Delta Y|\le114$ at the corners, $r c<70000$
and $P_r<35000$. Shifts have magnitude below 30000 by the
slope bound 120 and time radius at most $1/16$. Even allowing
a score of $-2^{18}$ for an illegal rounded width, three edges,
the shifts and subtraction from $R$ fit in signed 64 bits at
score scale. Large numerators use 128 bits. An independent AI agent
checked this argument and the rounding. No human has read this.

**Diagnostic (Simulation).** On each of 192 cells of duration
$1/16$ retain just the lower and upper multiples $a,b$ of $1/8$
enclosing the cell range. Allow the full time cell for both
witnesses with heights respectively in
$[a,\min(a+e,b)]$ and $[\max(a,b-e),b]$, $e=1/8+1/256$.
For true rounded extrema, $1/8$ already suffices. For the replay
round the refined path enclosures out and check that both
witnesses are guaranteed in these enlarged bands. Credit zero
if this check fails. Rounding uncertain extrema may select
different labels from rounding the path itself.

Run `uv run oracle/sim/homogeneous/local-continuous.py --charge`
on the first 256 paths of the [refinement sample](#refine-only-the-affordable-continuations).
Append `--check` for eight paths with undefined behaviour checks.
The driver checks the original counts against the saved values
at both resolutions and verifies that charges never lose a level
against the same labels. On the first path it also checks each
multiplier against chord scores and costs at sampled points inside
the old rectangles, skipping infeasible widths.

| Method | Total at 8 | Cumulative at 16 | Paths reaching one | Paths reaching four |
|:--|--:|--:|--:|--:|
| Original | 75 | 372 | 128 | 36 |
| Rounded labels | 36 | 101 | 44 | 9 |
| Same labels with charges | 168 | 376 | 124 | 33 |

All 256 paths were usable. Charges gained levels on 119 paths.
The last sample mean is $376/256=1.46875$. These data helped
select the diagnostic. There is no new confidence guarantee.
No human has read this.

**Quadrature (Paper).** For true extrema the
[positive quadrature](#integrating-rounded-extrema) applies to
this label grid too, with $n=192$, $h=1/16$, $u=1/8$, $D=18$,
$M=171$ and 15 nodes per height interval. The range cutoff
costs at most $8n\overline\Phi(8.5)<2\cdot10^{-14}$ by Mills'
bound and $e^6>400$. On the same disk of radius $1/2$ the product
bound is $19^2 e^8$. Thus the error per integration is at most
$$
 2(4.5)(2.25)171^2\,19^2\,3000\,8^{-30}/(1-1/8)
 <6\cdot10^{-16}.
$$
As before the absolute error for any $[0,1]$ label statistic
in exact arithmetic is below $10^{-12}$. Each full sequence
has mass at most $(1/\sqrt{2\pi})^{192}<(2/5)^{192}$ by
reflection. Even at 32 levels per sequence one expected level
still needs over $10^{74}$ sequences. Computing the expectation
needs a way to group paths. An independent AI agent checked
the error constants. No human has read this.

#### Integrating rounded extrema

**Proposition (Paper).** Divide the twelve floor units into
$n=384$ cells of duration $h=1/32$. Anchor the noise at the left
endpoint. Label each cell by the two height intervals of width
$1/m$ on the grid $m^{-1}\mathbb Z$ containing its true Brownian
minimum and maximum, for $m=16,32,64$. For **any** function of
the labels taking values in $[0,1]$, the positive quadrature
below approximates its expectation to absolute error below
$10^{-12}$ in exact arithmetic. Each cell boundary needs just 14
nodes per height interval. An independent AI agent checked
this argument. No human has read this.

The function may for example test whether a level is certified
from the labels. For an old cut take the whole height span.
For a challenger use either labelled interval and the whole
time cell. One may also try outward enlargements and take
the greatest valid credit. This last convention covers rounded
enclosures that straddle a grid boundary in the diagnostic,
since each contains the whole true label almost surely when
the input enclosures are valid. The table alone gives no
evaluation of the integral.

**Size of the sum.** Any one complete label sequence has mass
at most $(8/(m\sqrt\pi))^{384}$. Given the past, the next minimum
relative to the current height has the negative half-normal law
of scale $\sqrt h$ by reflection. Bound its density at zero and
iterate. Even at $m=16$, crediting up to 32 for each complete
sequence and zero elsewhere needs more than $10^{207}$ sequences
to reach one in expectation, since $8/(16\sqrt\pi)<2/7$ and
$(7/2)^{384}>32\cdot10^{207}$. A calculation must group paths
to be practical.

**Transition weights.** Write $u=1/m$. A label $(i,j)$, $i\le j$,
means the minimum lies in $[iu,(i+1)u]$ and the maximum in
$[ju,(j+1)u]$. Ties at grid boundaries have zero probability.
Drop cells with $j-i+1>D=3m/2$, assigning zero to the whole
sequence if one occurs. Their range exceeds $(D-1)u\ge23/16$.
By the [range estimate](#cost-of-the-direct-calculation-at-radius-six)
the total mass lost is at most
$$
 8n\overline\Phi((23/16)/\sqrt h)<8\cdot10^{-13}.
$$
Indeed the normal argument times $\sqrt{2\pi}$ exceeds 20 and
half its square exceeds 33. Use Mills' bound and $e^{33}>2\cdot10^{14}$
from the Taylor sum through degree 50.

Let $p_{a,b}(x,y)$ be the time-$h$ Brownian transition density
killed on leaving $(au,bu)$, zero for an empty interval or either
argument outside. The transition density for a label is
$$
 K_{ij}=p_{i,j+1}-p_{i+1,j+1}-p_{i,j}+p_{i+1,j}.
$$
Multiply these nonnegative kernels from the initial point zero,
integrating each shared endpoint once, including the last endpoint.
For the approximation use 14-point Gauss–Legendre quadrature on
each height interval for each integration. Thus if a rule reads
one label at a time and updates a state, histories with the same
state and endpoint node can be added before taking the next step.
The bound does not control the number of states needed for the
score tests.

**Error at a shared endpoint.** With one real argument fixed and
the other in a single open height interval, each killed density
has an entire continuation in the second argument. Use zero for
a piece outside its domain. For strip width $w$ the sine expansion
at imaginary part $v$ gives the bound
$$
 \frac2w \sum_{k\ge1}\exp\big(-h(k\pi/w)^2/2+|v|k\pi/w\big)
 \le \frac{2e^{v^2/h}}{\sqrt{\pi h}} .
$$
Complete the square leaving $-h(k\pi/w)^2/4$ and bound the
decreasing sum by the integral from zero. This holds in either
argument. Thus a product $K_{ij}(x,y)K_{kl}(y,z)$ with real
$x,z$ is bounded by $27^2 e^{16}$ on the complex disk of radius
$1/2$ about the middle of the $y$ interval. The same bound
covers a single kernel. The continuation agrees up to the
endpoints by killing at the boundary.

Taylor approximation through degree 27 on that interval has
uniform error at most $27^2 e^{16}m^{-28}/(1-1/m)$ by Cauchy's
estimate. The rule integrates that polynomial exactly, and its
positive weights sum to the interval length. Multiply the error
by twice that length for the integral. At fixed $x$ there are
at most $M=D(D+1)/2$ possible labels for the first cell.
For each open $y$ interval at most $M$ are possible for the
second. The $y$ range has length at most $2Du=3$, and for each
second label the $z$ range has length at most $Du$. Hence
the error summed over both labels and integrated over $z$ is
bounded by
$$
 \epsilon=18 M^2\,27^2\,10^7\,m^{-28}/(1-1/m)<3\cdot10^{-18}.
$$
The bound is largest at $m=16$. Here $e^{16}<10^7$ follows
from $e<2.72$. The same estimate bounds the error in integrating
one transition and summing labels.

Replace integrations by quadrature from left to right. At each
replacement the mass of approximate prefixes of length $k$ is
at most $(1+\epsilon)^k$ by the one-transition estimate. Keeping
the two adjacent labels and the following endpoint fixed, the
remaining exact continuation, including the chosen function,
takes values in $[0,1]$ and does not depend on the shared height.
Thus the absolute error at this step is at most
$(1+\epsilon)^k\epsilon$, using the single transition at the
last step. Summing gives less than $2\cdot10^{-15}$. Together
with the range cutoff this proves the claim. An implementation
would also need to enclose the nodes, weights and kernel values.

#### Certificates that leave one phase unobserved

**Proposition (Paper).** Fix $d=1.9$, $T=d^{3/2}$ and price
zero in the [32-level test](#how-much-do-crossings-contribute).
Use $m$ time cells per floor and
height intervals of width $1/g$ for the two [true extremum labels](#integrating-rounded-extrema).
A cylinder fixes one pair of labels in each of a subset of
time cells, with no condition on the rest. In particular a
range cutoff in unobserved cells is extra information.
Give
each a constant lower bound on $N(Q_{23})$ valid almost surely
there, taking the maximum on overlaps and zero elsewhere.
This includes the leaves of adaptive label queries. For any $M$
such cylinders the expected credit is at most
$$
 0.005+32 M p^m ,
$$
where $p$ bounds the probability of one label pair given any
starting height. Only cylinders touching every time slot modulo
one floor need enter $M$. This does not bound the size of a
recursion that sums many cylinders at once. An independent AI agent
checked this argument. No human has read this.

**Proof.** Suppose the Brownian range on $[-1,1]$ is at
most $5.85$. A cylinder containing this path may leave a slot
unobserved, meaning that for some $0<\theta<1$ strictly inside a
mesh cell, all ten cuts $\theta+i$, $-5\le i\le4$, lie in
unobserved cells. We claim that such a cylinder gets no credit.
Use $V=2d(Q_{23}-d^2/12)$ for the minimum and the same
units for an individual list.

Put $H=\min_{[-1,1]} B+0.24$. Change the noise heights at these
cuts, in order, to
$$
 L,\ -L,\ L,\ H,\ H,\ H,\ H,\ L,\ -L,\ L
$$
for a large positive $L$. Use continuous convex blends with
these constants, constant on small fixed neighbourhoods of the
cuts and supported strictly inside their respective cells.
The anchored value at $-6$ and all observed closed cells stay
unchanged. The unit lattice starts at $\theta-5\in(-5,-4)$ and
ends at $\theta+4\in(4,5)$. The four central cuts enclose
$[-1,1]$ and give $V=0$. The three-bin replacements are frozen.

Every two-bin split of a triple is at distance $s\in[1,2]$ from
the left cut. First take the central triple. The split point $t$
lies in $[\theta-1,\theta]\subset[-1,1]$. Write $B'$ for the
modified noise and $w=s(3-s)$. After subtracting the outside
chord score the old score is $2T^2$ and the split score is
$$
 \frac3w\left(B'(t)-H-\frac T2w\right)^2 .
$$
The residual $B'(t)-H$ lies in $[-0.24,5.61]$. Throughout
$2\le w\le9/4$ this lies strictly between
$T(w/2\pm\sqrt{2w/3})$, by monotonicity of both endpoints.

For the other triples use full scores divided by $L^2$.
Up to reversal their limiting ordinates after dividing by
$L$ are $(1,-1,1,0)$, $(-1,1,0,0)$ or $(1,0,0,0)$.
For the first two the old scores converge respectively to
nine and five. The split score is bounded above by
$4/s+1/(3-s)+o(1)\le4.5+o(1)$ uniformly, since every possible
normalised ordinate has absolute value at most $1+o(1)$.

For $(1,0,0,0)$, the split can range only between the two
interior $H$ cuts, where the path is independent of $L$.
The old score tends to one and the split score tends uniformly
to $1/s$. Near $s=1$ the convergence also holds for the first
derivative, since the noise is constant there on a fixed interval.
Thus the split score is decreasing on that interval for large
$L$. At $s=1$ it loses exactly $T^2/2$ before normalisation by
merging two unit bins with equal noise heights at all three cuts.
On the rest of the split interval the limiting gap is uniformly
positive. Hence for large $L$ every possible split strictly loses.

Almost surely no observed extremum is a label boundary. Then
the labels, strict wins and $4V<1$ on this fixed list persist
in an open uniform neighbourhood of the modified path, by
compactness of the split intervals. Brownian motion from the
left endpoint charges that neighbourhood. Indeed approximate
by a fine polygon, require each grid value sufficiently close,
then require all the independent bridges uniformly small.
Both events have positive probability. Hence the cylinder
cannot have positive almost-sure credit.

By the [range estimate](#cost-of-the-direct-calculation-at-radius-six)
all cylinders leaving a slot unobserved together contribute
at most $32\cdot8\overline\Phi(5.85/\sqrt2)<0.005$. Use Mills'
bound, $\pi>3.14$ and $e^{8.55}>5100$ by Taylor through degree 18.
Each remaining cylinder fixes at least $m$ cell labels. In
chronological order its probability is at most $p^m$ by the
Markov property, even if the cylinder arose from queries in
another order. The union bound proves the assertion.

**How many cylinders (Computer-assisted).** These bounds use
only the two *values* of the extremum labels in each queried
cell, allowing the whole cell for their locations. To reach one
in expectation requires strictly more than the last column.

| $m$ | $g$ | Upper $p$ | Cylinder count |
|--:|--:|--:|--:|
| 16 | 8 | 0.1711 | $5\cdot10^{10}$ |
| 32 | 16 | 0.0987 | $4\cdot10^{30}$ |
| 32 | 32 | 0.0282 | $10^{48}$ |
| 32 | 64 | 0.0085 | $5\cdot10^{64}$ |

Rescale one cell to unit time. From any starting value, a
specified pair of labels puts the downward and upward excursions
in intervals of length at most $d=\sqrt m/g$ each. If either
lower endpoint is at least $5/2$, reflection gives
probability at most $2d\varphi(5/2)<d/25$. Otherwise clip at
zero and round each lower endpoint down to the grid $1/G$,
$G=128$. Use width $(1+\lceil Gd\rceil)/G$ for both intervals.

Run `python3 oracle/sim/homogeneous/check-local-cylinders.py`.
The [checker](../sim/homogeneous/check-local-cylinders.py)
takes the largest double difference of the probability of
staying in $(-a,b)$, for these rounded rectangles. For $a,b>0$
that probability is
$$
 1-\sum_{j\ge0}(-1)^j
 [Q(a+j(a+b))+Q(b+j(a+b))],\qquad Q(x)=2\overline\Phi(x).
$$
Indeed the two terms give the probabilities of $j+1$ successive
alternating hits starting on the left or right, by reflection.
If there are $k\ge1$ alternating hits from the side hit first,
there are $k-1$ from the other side, so their alternating sums
give exactly one. Both series converge absolutely. If either
endpoint is zero use probability zero.

Work in units $10^{-12}$. For $0\le x\le8$ integrate the Taylor
expansion of $e^{-t^2/2}$ through power 128 in $-t^2/2$.
The alternating remainder costs less than one unit since
$8\cdot32^{129}<10^{-12}\cdot129!$. Use a common denominator
for exact evaluation. The result lies in $[0,2]$ on the grid.
Enclosing $\sqrt{2/\pi}$ to two units and rounding once thus
costs at most six units in total for $Q$. Truncate each series
after arguments at most eight. Each alternating remainder is
below one unit by Mills' inequality. Hence 13000 units cover
at most $2\cdot1025$ terms and the two remainders. Use four
such errors in the double difference. The code also checks the
tail case $d/25$ and the cylinder counts.
An independent AI agent checked the constants and the
integer calculation. No human has read this.

#### Merging paths on a binary walk

**Finite comparison (Computer-assisted).** At $d=1.9$ and price
zero, put $m$ lattice steps in a minimum width. Use the
[joint triple test](#testing-every-triple) with every cut and
replacement on the lattice. Give each of the $12m$ noise increments
the two values $\pm\sqrt{d/m}$ with equal probabilities independently.
Keep ties. The mean minimum central loss in this discrete experiment
exceeds $r_*$ on all four meshes below. The first table rounds means to
nine places. These walks have the right increment variances.
There is no error estimate for replacing Brownian paths or
continuous cuts by them. A second AI agent checked the calculation, supplied
the separate list check and reran all four meshes. No human has read this.

| $m$ | Mean | States at centre | Peak states | Nodes constructed |
|--:|--:|--:|--:|--:|
| 1 | 0.827149123 | 1 | 1 | 284 |
| 2 | 0.909593537 | 11 | 15 | 9904 |
| 3 | 0.899915133 | 241 | 1041 | 168398 |
| 4 | 0.906255368 | 4370 | 98286 | 2569861 |

**Grouping rule (Paper).** For a function of a finite word of signs,
reveal the signs from right to left. At a fixed depth two observed
words can share a state, with separate additive offsets, exactly when
their remaining functions differ by a constant. For partially defined
costs require also the same set of feasible completions. Indeed a
common state must give the same future answers after removing the
past offsets. Conversely, subtract the minimum finite cost and store
the resulting function, with a separate symbol for no completion.
Its restriction to each next sign again has a minimum and a normalised
function, or no completion. Thus it suffices to add the successive
minima as the word is read. This also proves minimality of the state
counts for this order and additive convention. An independent AI agent
checked the proof. No human has read this.

Use a decision diagram. A nonconstant normalised function is
identified by its first relevant sign, the two normalised children
and the difference of their offsets. At least one finite child
offset is zero. With an infeasible child the other offset is zero.
Skip a sign if the children and offsets agree. These rules identify
all equal functions inductively. The widths in the table count all
distinct reachable functions, including zero, at the stated depth
or the widest depth. The last column includes intermediate diagrams,
the zero node and the diagrams testing individual triples.

**Construction.** Form a function with values zero and infinity
testing each triple on its own signs. Its score comparison depends
only on those signs, since adding an affine function to cumulative
data changes all scores with fixed ends by the same amount. Generate
the passing words by requiring both adjacent pairs to be optimal at
fixed count. Among those survivors require the old score to reach
the maximum over all two- and three-bin replacements with lengths
at least $m$ steps. The first tests cannot remove a passing triple
since one can retain the third bin.

For each pair of consecutive bins keep the minimum cost of a prefix
ending with that pair. Use the two costs alone if its left cut is
in the starting strip. Otherwise add the triple test to each preceding
prefix, minimise, and add the new bin cost. Stop at the first cut
in the right strip, then minimise over all such ends. Trimming to
these strips preserves central costs and removes only constraints.
Apply addition and minimum to diagrams recursively on the first
sign used by either operand. This implements the list recursion
on all words simultaneously. Sum both branches, counting skipped
signs with their full multiplicity.

**Exact calculation.** Write $M=\operatorname{lcm}(1,\ldots,6m)$,
$L=\operatorname{lcm}(1,\ldots,2m)$ and $D=361\cdot1200m^2L^2(2m)$.
Within a comparison spanning $l$ steps, subtract the affine part
of the signal to centre the quadratic at $l/2$. For an edge from $i$
to $j$, write $g=j-i$, $p=i+j-l$ and $z$ for the sum of signs on
the edge. Its score multiplied by $4000m^3 M$ is
$$
 6859 M g p^2 + 4000m^3 z^2 M/g
 + 4 M p z \sqrt{6859\cdot1000m^3}.
$$
The radicand has odd exponent at 19. Compare opposite signs by
squaring. Since $\sum g\le24$, $|z|\le g$ and $|p|\le23$, the two
integer coefficients of a total score are bounded in magnitude by
$5.1\cdot10^{17}$ and $1.2\cdot10^{13}$ respectively. The coefficients
fit signed 64 bits and both squares for a difference, including the
radicand factor, fit signed 128 bits.

For a retained edge with $o$ steps overlapping the central interval,
$D$ times its loss is
$$
 o\{361^2g^2L^2 + 228000 m^3 z^2(L/g)^2\}.
$$
Here $m\le g\le 2m$, $L\le840$, and overlaps sum to at most eight.
Thus the costs are below $2^{48}$ and sums over up to $2^{48}$ words
fit in 128 bits. The [checker](../sim/homogeneous/local-diagram.cpp)
prints the integer numerator and denominator for each mean. The
decimal output and the separate floating-point controls do not enter
the integer calculation. The controls enumerate lists by raw chord
scores on all 4096 words for $m=1$ and 5000 sampled words per larger
mesh.

**Discarding continuations (Computer-assisted).** Given the exact
diagram, keep all offsets already earned. When more than $K$
nonconstant states remain at a layer, keep the $K$ largest products
of incoming multiplicity and sum of future normalised costs. Credit
zero further cost on the other paths. A zero remainder completes a
path for free. This is a lower bound since every remainder is
nonnegative. For a single pruning at the centre this choice is best
among subsets of $K$ existing states with this zero fallback. Repeated
pruning after each sign need not be optimal. The procedure uses the
full diagram to decide what to keep, so it measures loss of accuracy
without establishing any saving during construction. An independent AI agent
checked this arithmetic. No human has read this.

The following entries are rounded to six places. They keep full
precision until the final division. The mass column counts the paths
on which no nonconstant remainder has been discarded.

| $m$ | $K$ | Mean, centre only | Mass | Mean, repeated | Mass |
|--:|--:|--:|--:|--:|--:|
| 2 | 4 | 0.819091 | 0.734375 | 0.664068 | 0.331055 |
| 2 | 8 | 0.898887 | 0.968750 | 0.884051 | 0.875000 |
| 3 | 32 | 0.778428 | 0.599213 | 0.570465 | 0.063198 |
| 3 | 64 | 0.832086 | 0.770889 | 0.728564 | 0.368282 |
| 3 | 128 | 0.879100 | 0.925583 | 0.846761 | 0.662760 |
| 4 | 512 | 0.795418 | 0.726160 | 0.498887 | 0.140875 |
| 4 | 1024 | 0.844930 | 0.847741 | 0.647351 | 0.321683 |
| 4 | 2048 | 0.886908 | 0.951644 | 0.814103 | 0.586378 |
| 4 | 4096 | 0.906112 | 0.999642 | 0.888811 | 0.785194 |

Run in the simulation directory with
~~~sh
g++ -O2 -std=c++17 local-diagram.cpp -o /tmp/local-diagram
/tmp/local-diagram
~~~
Append `--small` to stop at three steps per minimum width.

**Which limit the walks compute (Paper).** As $m$ tends to
infinity the exact binary-walk means converge to $E Q_{23}$.
The individual losses converge in distribution. The same holds
for any fixed standardised increment law of mean zero, variance
one and finite fourth moment, scaled by $\sqrt{d/m}$ and used
independently. No rate or one-sided inequality follows for a
fixed $m$. An independent AI agent checked the proof.
No human has read this.

In floor units, linearly interpolate the walk with step variance
$1/m$. By the functional central limit theorem and the Skorokhod
representation theorem we can realise convergence to Brownian
motion uniformly almost surely. The [zero-tolerance proof](#passing-to-the-grids)
still works with changing input paths. Along converging cut
lists all costs and scores converge, and the grid optima over
replacement cuts converge by compactness and density. For
density with varying endpoints, round the proportions of
spare length to allocations of the available integer steps,
with position error tending to zero. For the reverse inequality
start with any strict approximant on the limiting path. The
maximiser in its small cut box on the changing grids converges
to that same unique maximiser. An improving challenger escaping
the box would contradict strict victory on the limiting path.
This sandwiches the grid minima even if the walk admits ties.
The loss is bounded by a constant times one plus the squared
supremum of the scaled walk. The fourth moments of the suprema
are bounded by the martingale maximal inequality and the fourth
moment formula for sums of independent increments.

**A restriction on local credits (Paper).** For the binary
walks at $d=1.9$, suppose a sum of arbitrary functions of
consecutive signs is bounded above by the lattice minimum on
every word. If each term uses at most
$\lceil (1+1/2000)m\rceil$ signs, the upper limit of its
mean is at most $0.824$. An independent AI agent checked the
proof. No human has read this.

Repeat a single independent sign word of exactly that length
periodically. Every term retains its true law. By the same
invariance principle, the coupled paths converge in distribution
to the [positive periodic construction for triples](#a-longer-period-for-the-triple-tests).
Realise uniform convergence after scaling one period to the
fixed limiting length, then extend by repeated increments.
On the success event there, move the chosen unit lattice to
the nearest phase below it on the grid. The outer endpoints
stay in their strips. Three-bin challengers are still frozen, and every
two-bin competitor still loses by compactness and the strict
score gap. On failure use a lattice winner, splitting
wide bins if necessary. The same fourth moment bound gives
uniform integrability since there are only a bounded number
of periods. The estimate for the upper mean therefore carries
over. In particular, convergence of the full calculation does
not give convergence of certificates with this memory to the
same number if $E Q_{23}>r_*$.

#### Paying for a path one observation at a time

**Proposition (Paper).** Suppose a finite layered graph reads
a word of observations and the least cost of a complete path
reading the word is $f$. There can be many paths for the
same word. Independently of this minimisation, maintain an
observable record of the past, for instance the last few
letters. Suppose the true mass $\mu_t(o,e,o')$ of each
transition from record $o$ to record $o'$ reading $e$ is
available at each time $t$. Use a layered graph for the
records too, so a sequence of compatible transitions determines
an allowed observation history. The laws may be unnormalised.
An independent AI agent checked this proof. No human
has read this.

For a certificate choose real potentials $\psi_t(o,i)$ on
record and cost-graph vertex pairs, zero at both ends.
For every record transition and every cost-graph edge
$i\to j$ reading the same letter with cost $c$, impose
$$
 r_t(o,e,o')\le c+\psi_t(o',j)-\psi_{t-1}(o,i).
$$
Maximise $\sum_{t,o,e,o'}\mu_t(o,e,o') r_t(o,e,o')$.
The result is a lower bound on the integral of $f$.
Indeed the potentials telescope on every complete path.
It suffices to include compatible pairs of transitions,
keeping the allowed initial and terminal vertices.

The optimum is exactly the least integral of $f$ over all
laws on allowed histories with the given one-step masses,
provided at least one such law exists and $f$ is finite
on the allowed histories. To see this, take the dual linear
program. It assigns nonnegative flow to pairs of edges.
The constraints for $r$ fix the record transition masses
and those for $\psi$ conserve flow at each interior pair
of vertices. Decomposing a flow into complete paths gives
a law with the required masses and cost at least its
integral of $f$. Conversely send each history's mass
along one cheapest path. Thus the optimum is also the
best integral obtainable by a sum of credits on these
record transitions bounded by $f$ on every allowed path.
Full records of the past give the exact answer. A shorter
record can permit an adverse dependence between different
parts of the word.

For the [positive quadrature](#integrating-rounded-extrema),
let each observable record include the current endpoint node.
Multiply the forward prefix weights at the record by the
transition weights and the backward sum of all suffix weights
at the destination to get the full transition masses. If $0\le f\le C$ is a function
of the labels alone lower bounding $V$, subtract $C$ times
the quadrature error for $[0,1]$ functions. This uses the
error bound on $f$ itself. Individual credits may be signed
and depend on the quadrature nodes. To retain only a subset
of words, adjust the transition masses to that subset first
and use zero cost on omitted words.

**Consecutive signs.** For independent fair signs use the
previous $k-1$ signs as the record, keeping the full prefix
until available. The edge masses from step $k$ onward are
exactly $2^{-k}$ per length-$k$ word, and the earlier masses
are determined by these. The optimum therefore tests the
best sum of functions of $k$ consecutive signs. For any trial
credits, subtracting them from the cost edges and finding
the cheapest complete path gives a correction to add to their
integral on the probability scale. This preserves the lower
direction. For an upper bound take a nonnegative weighted
collection of whole words using no more than the available
mass of each length-$k$ block at each step. The residual
block masses have equal overlapping marginals at each join.
So one can complete them to a probability law, for instance
by dividing each outgoing mass by the remaining mass at
the common record when positive. Charge any uniform upper
bound on $f$ to the added mass.

**Threshold on the binary walks (Computer-assisted).** Use the
[variance-matched walks](#merging-paths-on-a-binary-walk) and let
$A_k$ be the best mean of an additive lower bound on the loss
whose summands use at most $k$ consecutive signs. Each summand may
use a different interval. The least $k$ with $A_k>r_*$ is four
at $m=2$ and eight at $m=3$. This concerns the finite walks only.
An independent AI agent checked the calculation. No human has
read this.

| $m$ | $k$ | Decision nodes with memory, summed over layers before the sink | $10^6 A_k$ between |
|--:|--:|--:|--:|
| 2 | 3 | 175 | 788007 and 788008 |
| 2 | 4 | 250 | 860874 and 860875 |
| 3 | 6 | 11305 | 788010 and 788011 |
| 3 | 7 | 12453 | 812877 and 812878 |
| 3 | 8 | 14580 | 827065 and 827066 |

Run `uv run oracle/sim/homogeneous/check-local-context.py`.
The [checker](../sim/homogeneous/check-local-context.py)
attaches the last $k-1$ signs to each reachable diagram node
and uses the transition flow calculation above. At each step
require equal total positive and negative flow after each observed
context, summing over the hidden nodes. Induction gives uniform
block frequencies, and conversely those frequencies imply the
equalities. The optimiser proposes certificates in both directions.
Verification uses integers.

For the lower bound, use signed credits equal to the new sign
times a price for its context, rounded to units of $1/(2^{20}D)$.
Their means vanish. Subtract them from the edges and compute the
least remaining cost with the initial offset included. For the
upper bound request total flow $2^k$ and round down to nonnegative
capacities in units of $2^{-36}$. Forward, pass no more than the
flow available at each vertex. Backwards from the sink, keep only
flow that reached it. The retained integer flow decomposes into
complete paths. Let $B$ be the larger of $2^{36}$ and the
maximum retained multiplicity of any $k$-sign word at any step.
Complete to total $2^k B$ by the residual construction. Every
added path costs at most $1.9^2/3+m/1.9<3$, using the two-width
ceiling and the bound on the average noise from a single step.
Finally $A_k$ is nondecreasing and $r_*^3=9/16$.

**Cost graphs for continuous cuts (Paper).** With $m$ time cells
per floor and $G$ height strips, use the [geometry of the
adaptive search](#refining-only-triples-with-a-continuation)
and a finite menu of $J$ pairs $(z,p)$ of separator and slope.
There is a graph of width $O((mG^2)^{6+3J})$ at fixed $J$
giving a lower bound on $V$. This bound on width can still
be very large. The construction checks all single-witness
comparisons and the following subset of two-witness ones.
It admits convergent refinements. An independent AI agent checked
this proof. No human has read this.

Use the full cell interval for every old cut and enclose its
noise height between the outside label boundaries. At the
right endpoint use a singleton time with the last
cell's height enclosure. A witness is an attained extremum,
enclosed by its time cell and its own height strip. Use
closed rectangles. On each old edge take an upper bound on
its score $F_1$ and a lower bound on its contribution to $V$
by the supremum and infimum on the rectangle pair restricted
to legal widths. Empty pairs are forbidden. Write $U$ for
the sum of the score upper bounds on the old pair or triple.
Inspect every witness strictly between outside cuts $a,b$
whose two gaps are at least one on the whole rectangles.
Reject if a lower bound for the score of the resulting split
exceeds $U$, using the sum of the two infima.

For three bins try also the following comparisons against
the old triple. For each $(z,p)$ retain the largest
$$
 A=\inf\{ F_1(a,u)-2pY(u)+p^2u\}
$$
over witnesses $u$ with $a+1\le u\le z$ throughout the
rectangles. On each later witness $v$ with $z+1\le v\le b-1$
throughout, reject if
$$
 A+\inf\{ F_1(v,b)+2pY(v)-p^2v\}>U .
$$
Take both infima over the indicated rectangles, and the
empty maximum as $-\infty$. Here $Y=B+d^{3/2}x^2/2$.
The two terms use the supporting affine lower bound for
the middle score
$F_1(u,v)\ge2p(Y(v)-Y(u))-p^2(v-u)$.
The gap in the separator ensures that every retained first
witness is compatible with every tested second witness.
Thus these checks can never reject a passing list.

Guess the next three cut cells and their full labels when
a triple starts, and require the guesses to match the
letters when read. Guess shared cuts only once, stopping
at the first cut in the right strip. The current triple
checks start at its first cut. Keep the two pair comparisons
as well. There are at most three unfinished triples, spanning
at most six cuts after a cell is processed. Each cut record
has $O(mG^2)$ possibilities. At fixed cuts and menu entry
the stored maximum is one of $O(mG^2)$ values, since a
witness is specified by one cell and its label pair.
This proves the width estimate. Charge each completed bin
its lower cost once. Minimising over complete paths then
gives the claimed lower bound.

For convergence let the time and height meshes tend to
zero, expanding the height range to infinity, and let the
menus approximate every fixed separator and slope.
For any fixed continuous path with a passing list, extract
a subsequence of cheapest surviving lists with fixed count
and converging cuts. Their edge extrema converge to the
scores and costs of the limiting list by uniform continuity.
Any strict improvement at the limit can be made with widths
strictly above one by mixing with equal widths. The only
possible exception, three new bins on a span of three,
cannot give a strict improvement. Approximate each new
cut by a witness in the containing cell. For three bins
choose a separator strictly between the first new cut
and the second minus one and take the actual middle
slope. A nearby menu entry and sufficiently fine cells
then give a rejection, a contradiction. The graph minima
therefore converge to $V$ on such paths, and in mean for
Brownian motion by the integrable bound from the path
range, using zero outside the height cutoff. This convergence
concerns the graph minima before limiting the observable
records.

#### Learning which signs to remember

**Proposition (Paper).** A record need not keep a fixed
number of recent signs. For any deterministic diagram with
fair independent signs, the following backward calculation
constructs a lower certificate with at most $K$ records per
layer. Its error in **mean** is exactly a sum of nonnegative
local errors, weighted by the original probabilities of
visiting diagram vertices. It uses the diagram during both
construction and verification. An independent AI agent checked the proof. No human has read this.

Separate the initial offset. A record specifies a stake $a$
before the next sign $s\in\{-1,1\}$ and a new record $j_s$
for each possible sign. The state may depend on the time.
The signed credit $sa$ has zero expectation given the whole
observed past. For each diagram vertex $v$ and record $i$
let $H_t(v,i)$ be the least remaining cost minus all future
signed credits over possible continuations. At the terminal
layer it is zero. At step $t$ write $c_s(v)$ for the edge
cost, $v_s$ for the successor and put
$$
 H_t(v,i)=\min_s\{c_s(v)+H_{t+1}(v_s,j_s)-sa\},\qquad
 M_t(v)=\max_i H_t(v,i).
$$
Use a record attaining $M_0$ at the root. Thereafter the
record follows its own transitions, without reading $v$.
Therefore $M_0$ plus the offset is a lower bound on the mean.

For a particular $v$, using the existing future records,
put $x_s=c_s(v)+M_{t+1}(v_s)$. The best new record for
that vertex goes to a maximising future record on each sign
and uses $a=(x_+-x_-)/2$. This gives
$B_t(v)=(x_++x_-)/2$. It follows that for any common set
of records at this layer, $B_t-M_t\ge0$. Taking expectations
and telescoping yields
$$
 E[\text{cost}]-\text{offset}-M_0
 =\sum_t E[B_t(v_t)-M_t(v_t)] .
$$
In particular one can compare errors on different layers
without counting completions on which each bet loses.

For any finite innovation law the same proof works with
one credit per outcome, centred at its conditional average.
In a deterministic diagram with probabilities depending
on another observed state, include that state in the
record and vertex. For a chosen starting vertex give each
outcome $s$ credit $x_s-E x_s$. For graphs with several
possible hidden successors per observation, the zero-mean
certificate remains valid by minimising over those successors
too. The error identity above uses deterministic vertices.

**Construction.** For the [binary walks](#merging-paths-on-a-binary-walk)
use integer score units $1/D$ and round each proposed stake
towards zero. For the first record of a layer try the eight
most frequently visited vertices or all if fewer. For each
later choice order vertices by visit probability times
the additional credit their own proposed record would earn
over their best current one. Try the first eight with positive
gain, or all such vertices if fewer. Each time keep the proposal
giving the largest increase in the visit-weighted mean of the
current maxima. Stop after $K$ choices or when no vertex could
improve. The selection rule affects the size of the bound.
A separate forward pass verifies it by finding the cheapest
path after subtracting the credits on the graph of reachable
pairs of diagram vertex and record.

**Finite calculation (Computer-assisted).** At $m=4$ already
256 records suffice for a lower bound above $r_*$, using all
$2^{48}$ sign words. This is a comparison for binary walks.
The checker still constructs all 98,286 states of the largest
exact layer. The smaller numbers describe the memory of the
certificate. An independent AI agent checked the code and replayed the calculation.
No human has read this.

| $m$ | $K$ | Reachable pairs summed over layers before the sink | Mean lower bound rounded down |
|--:|--:|--:|--:|
| 2 | 3 | 129 | 0.835290 |
| 3 | 22 | 10945 | 0.825537 |
| 3 | 24 | 10970 | 0.835492 |
| 3 | 32 | 11248 | 0.859471 |
| 4 | 128 | 1076206 | 0.774591 |
| 4 | 256 | 1157185 | 0.841600 |

Build [the checker](../sim/homogeneous/local-predict.cpp)
in the simulation directory with
~~~sh
g++ -O3 -std=c++17 local-predict.cpp -o /tmp/predict
/tmp/predict
~~~
Append `--small` to skip the last mesh. The checker verifies
the error identity against the forward minima, and checks
the table's truncated lower bounds by integer division.
It checks $D<2^{47}$, nonnegative diagram costs below $4D$
and stored remainders within $\pm1024D$. This puts all
one-step arithmetic within signed 64 bits. Weighted sums
over at most 48 layers and $2^{48}$ words use signed
128 bits.

**Two records (Computer-assisted).** On the binary walk with
$m=2$, every additive lower bound using at most two records
has mean at most $0.804532<r_*$. The records are read in
the order used by the diagram. At each sign the transition
and the credit are arbitrary deterministic functions of the
layer, the current record and the sign. This allows arbitrary
real credits, a constant offset and a final payment depending
on the last record. Together with the calculation above this
gives a sharp memory threshold of three records in this class
at $m=2$. An independent AI agent checked the proof and replayed the calculation.
No human has read this.

The checker verifies that the first five signs do not affect
the cost. Condition on any one of these five-sign prefixes.
The initial record for the remaining signs is then fixed.
For any proposed record dynamics construct an adverse law
on the remaining signs, giving equal total mass to the two
signs out of each record at each layer. The record transition
masses are then the true conditional ones by induction.
Thus any additive credit has its true conditional expectation
under this law. It remains to make the mean loss sufficiently
small, and the conclusion follows for every initial prefix.

At each layer keep the mass of every (diagram vertex, record)
pair and the mean cost under the current prefix law followed
by fair independent signs. Within each record sort vertices
by increasing difference of their expected costs given a
positive sign minus the corresponding costs given a negative
sign, with all following signs fair. Assign the positive sign
to the first half of the record mass, splitting a vertex
if necessary. This minimises the mean with fair completion
over all balanced assignments at this step, so cannot raise
it.

Test all transitions to at most two new records. The four
bundles defined by old record and sign can be assigned in
at most eight ways after permuting names. For duplicate
pairs of mass vectors keep only the larger partial mean,
since future changes in that mean use only those vectors.
It is safe to stop branching at or below the target and
use a fair completion. The numbers of mass pairs considered
before signs 6 through 17 are
$$
 1,\ 2,\ 8,\ 34,\ 140,\ 542,\ 2239,\ 2136,\ 822,\ 312,\ 24,\ 8 .
$$
None of the last eight stays above the target. The same
checker runs this test with or without `--small`. Masses after
$t$ signs have denominator $2^t$ by induction on the half
split. Mean costs have denominator $D\,2^{24}$. There are
at most 25 terms of size below four including the offset,
with $D<10^9$, so cost numerators fit in signed 64 bits.
The final comparisons use signed 128 bits.

**How many signs per term (Computer-assisted).** On the
$m=2$ walk, three signs per term are necessary and sufficient
to exceed $r_*$ with an additive lower bound. Here each term
can use its own deterministic subset of signs, however far
apart. At $m=3$ even three signs per term fail. This is also
a statement about polynomial degree, since each function on
a set of signs is a multilinear polynomial in those signs.
It concerns the binary walks. An independent AI agent checked the
calculation. No human has read this.

The [same checker](../sim/homogeneous/local-predict.cpp)
uses small explicit distributions on sign words. Read in
the diagram order, take six independent fair bits and form
each output bit by parity on the subset specified by the
absolute value of a signed mask, flipping the result for
a negative mask. The nonempty subsets are distinct, hence
every two outputs are independent and fair. At $m=3$ also
add a common independent seventh bit modulo two. Every three
outputs then have the correct joint law, since the new
binary vectors have final coordinate one, so no odd number
can sum to zero. Under the masks in the checker the mean
costs are below $0.785926$ and $0.776945$ respectively.
These also bound the means of the stated additive certificates,
since the alternative distribution preserves each term's mean.

For sufficiency at $m=2$ the checker exhibits a polynomial
with constant term $0.8269$ on the middle eight signs. Each
other monomial uses at most three distinct signs lying within
four consecutive positions, so its mean vanishes. The checker
tests the inequality on all $2^{14}$ relevant words after
checking irrelevance of the five signs at each end.
Both tests run with `--small` too. The parity sums use at most
$128\cdot37$ integer scores below $4D$ each, fitting signed
64 bits. Comparisons after rescaling use signed 128 bits.

#### The number of histories needed for exact grouping

**Theorem (Paper).** At $d=1.9$ and zero price use $m\ge4$
time cells per floor and the [extremum labels](#integrating-rounded-extrema)
of width $h=1/g$. Let $D$ be the essential infimum of
$V=2d(Q_{23}-d^2/12)$ conditional on a full label sequence.
Read the labels from left to right, splitting at time $-1$.
Put
$$
 \delta=1/m,\quad
 \tau=\delta\min(\delta,h^2)/64,\quad
 N=(p+1)^{\lfloor(m-1)/2\rfloor},
 \qquad p\ge1\text{ integral},\quad (2p-1)h<0.19 .
$$
There are $N$ prefixes and $N$ suffixes, all combinations
of positive probability, on which the matrix of $D$ is upper
triangular with diagonal at least $\tau$ in the order below. Thus an exact linear transfer of the
label statistic, even with signed coefficients, needs dimension
at least $N$ at this split. The same holds for
$\min(D,\tau)$ and for any nonnegative lower bound on $D$ giving
positive credit on each diagonal. Exact grouping by common
continuations needs at least $N$ states even allowing a running
additive cost. For $m=32,g=64,p=6$ this is $7^{15}>4.7\cdot10^{12}$.
An independent AI agent checked the proof. No human has read this.

This is a worst-case obstruction. The diagonal may carry
negligible probability. A lower bound may forfeit these histories,
and the result does not bound the work of computing the
expectation directly.

**The words.** Number the slots in each floor from $0$ to $m-1$.
Let $J$ consist of the odd indices $1\le j\le m-2$. Use words
$a,b\in\{0,\ldots,p\}^J$. Take $H_0$ just below $h$ and $H_i$
just above $2ih$ for $1\le i\le p$, so $H_p-H_0<0.19$
and all heights lie strictly inside their labels.
Use polygonal paths constant at $H_0$ before $-1$ except as
follows. In the very first cell go from zero through a small
negative height to $H_0$, to keep both extrema inside their labels.
In slot $j\in J$ of $[-2,-1]$ rise to $H_{a_j}$ and return to
$H_0$. The resulting **labels** form prefix $a$.

Suffix $b$ queries the slots $j$ with $b_j<p$, at height
$H_{b_j+1}$. In $[-1,0]$ use baseline $H_0$ with a peak to
the queried height at the centre of each queried slot.
In $[0,1]$ rise from $H_0$ to $H_p$ in the first slot, then
stay at $H_p$ except for dips to the queried heights at the
same phases. In $[1,2]$ repeat those dips from baseline $H_p$,
then stay at $H_p$ to the end. Every peak and dip returns to
baseline by the end of its slot. All label events have positive
probability by uniform support of Brownian paths.
At the grid sizes of the two quadratures above these labels
obey the stated range cutoffs.
They also admit a common quadrature node at $-1$. Indeed the
last prefix cell and first suffix cell are in height strip zero.
Choose interior nodes in each boundary's prescribed strip and
interpolate through the required extrema within each cell.
Brownian bridge support gives strictly positive transition
weights. Multiplying the entries by positive weights preserves
the triangular rank argument.

**A hit.** If $a_j>b_j$, the prefix can attain the queried
height at the centre of slot $j$ while keeping its prescribed
extrema, by adding vertices in this slot. With that phase
$\theta$, take unit bins between the cuts
$\theta+i$, $-5\le i\le4$. The four central heights agree,
so $V=0$ on the list. The first cell near $-6$ lies outside
this span. Every triple passes strictly against
two bins and has no other three-bin replacement. In fact
write $T=d^{3/2}$ and let $w$ denote the oscillation of the
noise on a triple. Comparing with a split at distance
$s\in[1,2]$ from the left cut, the old score minus the new one is
at least
$$
 (2-3s(3-s)/4)T^2 -4Tw-\tfrac32w^2>0
 \qquad (w\le0.19).
$$
After subtracting the outside chord score the linear part is
$T[(s-1)B_0+(2-s)B_3-2B_1-2B_2+3B_s]$
in local coordinates. The old pure noise score is nonnegative
and the new one is at most $3w^2/[s(3-s)]$. The strict wins
and arbitrarily small loss persist in open sets preserving
all labels. Hence $D=0$.

**A miss.** Suppose $a_j\le b_j$ throughout. On any list of
excess less than $\tau$, a bin of positive central overlap
$\omega$ and width $l$ contributes
$$
 \omega\left[\frac{d^3}{12}(l^2-1)+(\Delta B/l)^2\right].
$$
Thus $l-1<\tau/\omega$. On any run of up to three such bins
with all overlaps at least $\delta/2$, all endpoint heights
differ by less than $h$ by Cauchy–Schwarz, since
$\sum l^2/\omega\le24/\delta$.

There are at most three positive overlaps, and one alone
would require width at least two. With two, one overlap is
at least one so the other exceeds $1-\tau$. The total
overhang is less than $4\tau<\delta$, placing the first and
last cuts in the final slot before $-1$ and the first slot
at or after $1$, including boundaries. Their heights differ
by at least $h$.

With three, write the middle bin as $[-1+s,1-r]$, with edge
overlaps $s,r>0$. Then $0\le1-r-s<\tau$. If $r<\delta/2$
both middle endpoints are in the final slots of their floors
and differ in height by at least $h$. Otherwise the last cut
has phase $1-r+(l_{\rm last}-1)$ in $[1,2]$, between $s$ and
$s+\tau+2\tau/\delta$, strictly below one. Its height is at
least $2h$, so the cut at $-1+s$ must be inside a queried
slot $j$. In particular $s\ge\delta$. The last cut lies in
slot $j$ or the following unqueried slot, hence has height
at least $2(b_j+1)h$. The first cut has phase
$s-(l_{\rm first}-1)$ in $[-2,-1]$, in slot $j$ or the
preceding unqueried slot. Its height is at most
$(2a_j+1)h$. This again contradicts the height bound.
Consequently $D\ge\tau$.

**Transfer.** Order the words by increasing digit sum.
For words strictly below the diagonal in that order
there is a hit. A transfer through $k$ coordinates of the
form $\sum_{i=1}^k P_i(a)S_i(b)$ has rank at most $k$.
For grouping with a running additive cost, append one
further suffix constant at $H_0$. Every prefix admits zero
loss on this suffix using the first slot. Thus two prefixes
sharing a state must have the same additive cost and the
same row, which is impossible. The same argument excludes
uniform errors less than $\tau/4$ for an additive grouping
of $D$, by comparing the common suffix and a distinguishing
diagonal column.

**Full score (Paper).** Under the stronger restriction
$(2p-1)h<0.032$, the same conclusions hold with $Z_{6d,d}$ or
$Z^{\rm ex}_{6d,d}$ in place of $Q_{23}$. This includes $p=1$
at $g=32,64$. An independent AI agent checked the proof.
No human has read this.

Take $H_p-H_0<0.032$ in the construction. For a hit or the common zero suffix the nine
unit bins are the unique feasible list of that count. Any other
list has $k\le8$ bins of widths $l_i$. By Jensen, on any path
of oscillation $w\le0.032$ between the fixed endpoints, the old
score minus its rival's is at least
$$
 \frac{T^2}{12}\left(\frac{9^3}{8^2}-9\right)-16Tw-8w^2>0 .
$$
Indeed the linear part divided by $2T$ has coefficients $-1$
at the eight old interior cuts, $(l_i+l_{i+1})/2$ at new
interior cuts and $(l_1-1)/2,(l_k-1)/2$ at the endpoints.
The latter nonnegative coefficients sum with the new interior
ones to eight. The rival's pure noise score is at most
$\sum_i w^2/l_i$. The miss argument used only the width and
loss conditions.

#### Uniform grouping on a positive mass of prefixes

**Theorem (Paper).** Use the [sharp label bound](#the-number-of-histories-needed-for-exact-grouping)
$D$ for $Q_{23}$, in units of $V=2d(Q_{23}-d^2/12)$. Even if the path up to $-4$ and its endpoint
$z=B(-4)$ are fully observed, a uniform approximation retaining a
fixed positive probability of prefixes requires at least
$$
 \exp\{c\min(m,g^2)\}
$$
states at the split at $-4$, for some $c>0$ and all sufficiently
large $m,g$. More precisely, allow the output on each retained
prefix $P$ and every compatible suffix label string $S$ to be
$$
 a(P)+b(z,\sigma(P),S),
$$
where $\sigma$ has at most $k$ possible values for each $z$.
Here the target $D$ depends on the prefix only through its
labels. Access to $P$ and $z$ is a concession to the algorithm.
If this differs from $D$ by less than $0.005$ for every
such completion and the retained probability is at least
$\rho>0$, then $k\ge\exp\{c\min(m,g^2)\}$ with $c$ depending
only on $\rho$. One can restrict all label spans to at most
$3/2$ and require only suffixes of positive conditional
probability given $z$. All rules are measurable. An independent AI agent checked
the proof. No human has read this.

The prefix mass here is Brownian probability. Distinguishing
two prefixes may still use an extremely rare suffix. Thus the
result leaves open approximating the expectation by losing
credit on rare **completions** of common prefixes.

**Probing one height.** Write $\delta=1/m$, $h=1/g$ as before.
Restrict to prefixes of absolute value at most $M$ and cell
oscillations below one, avoiding the null events of boundary
extrema and endpoint. Fix a cell centre $q=-5+\theta$,
$1/4\le\theta\le3/8$, and a threshold $u\in[-M-1,M]$.
For some constants $C,K$ depending only on $M$, and all
sufficiently small $\delta,h$, there is a suffix depending
only on $z,q,u$ with the following implications for its
concatenation with the prefix's labels.
$$
 \begin{split}
 B(q)>u+C(\delta+h) &\quad\Longrightarrow\quad D=0,\\
 \sup_{|x-q|\le K\delta}B(x)<u-C(\delta+h)
   &\quad\Longrightarrow\quad D\ge0.02 .
 \end{split}                                                    \tag{P}
$$
All constants and smallness conditions in this construction are
uniform over the indicated ranges. We give the construction in
detail because the prefix may have arbitrary fluctuations.

Put $t_i=q+i$. The intended cuts are $t_0,\ldots,t_9$.
Use noise level $H=-M-4$ at $t_1,\ldots,t_9$.
For the first triple write $v=B(t_0)-H$. With the outside
chord score removed the old score is
$$
 S(v)=2T^2+2Tv+2v^2/3,\qquad T=d^{3/2}.
$$
A split at $t_0+s$ with noise $H-P$ scores
$$
 F(s,v,P)=
 \frac{3}{s(3-s)}
 \left(P+(1-s/3)v+\frac T2 s(3-s)\right)^2 .
$$
At $P=0$, $S-F=(1-1/s)v^2+(s-1)Tv+(2-3s(3-s)/4)T^2$
is uniformly positive for $1\le s\le2$, $0\le v\le2M+5$.
At $s=3/2$, the two scores agree for the positive dip
$$
 P_*(v)=\sqrt{3S(v)/4}-v/2-9T/8 .
$$
Its derivative is bounded below by $\sqrt{3/8}-1/2>0$
for $v\ge0$ since $\sqrt S$ is convex. Thus at the prescribed
dip $P_*(u-H)$ the gap $S-F$ has the sign of $B(t_0)-u$
and magnitude at least a fixed positive multiple of
$|B(t_0)-u|$ on the given compact ranges.

**A suffix.** Use straight segments between specified points.
Choose a small fixed $0<\eta<0.04$ such that the preceding
strict inequality at $P=0$ still holds for $|P|\le2\eta$.

* On $[-1,0]$ use $H-0.25$, except for a peak to $H$ in the
  cell centred at $t_4$ and a dip to $H-0.255$ in the cell
  centred at $t_4-2\delta$. On $[0,1]$ go from $H-0.25$
  through $H$ at $t_5$ to $H+1$. On $[1,2]$ use $H+1$ except
  for a dip to $H$ in the cell centred at $t_6$. Return to
  $H$ by $t_7$ and stay there. Each peak or dip specified
  within a cell returns to baseline at the cell boundaries.
* From $t_1$ through $t_3$ use $H$, except for the prescribed
  dip of depth $P_*(u-H)$ at $t_0+3/2$, a dip of depth $\eta$
  in the cell centred at $t_2-9\delta$, and two excursions to
  $H\pm\eta$ in the two cells centred at $t_3-6\delta$ and
  $t_3-5\delta$. The prescribed dip may extend across a
  fixed number of cells on either side so that each cell
  oscillation is below $1/2$. Keep $H$ until $t_3+2\delta$
  and then descend to $H-0.25$ by $-1$.
* On $[-4,t_1]$ descend from $z$ to $H$ over the first half,
  then stay at $H$ except for one peak to $H+U$ at
  $t_1-L\delta$, with $U=4M+40$. Use an integer $L>11+3U$
  and give the peak radius $(L-11)\delta$. Its cell oscillations
  are below $1/2$.

Use the resulting extremum labels. To ensure all extrema are
strictly inside their labels one can perturb the interior
heights by less than $h$, keeping each repeated height the
same throughout. Indeed on each cell the extrema are among
the vertices and cell boundary values. Avoid finitely many
proper affine hyperplanes in the heights, keeping $z$ fixed.
All strict uniform margins still hold for small $h$, and
the prescribed comparison incurs only $O_M(h)$ error.
Brownian support gives positive probability for these labels
also given $z$.

For the first implication of (P), concatenate the actual prefix
and this suffix. In the first triple all splits lose. On the
prescribed dip their score is at most the score at its centre
plus $O_M(\delta+h)$ by monotonicity in dip depth and smoothness
in $s$. Take $C$ large enough. Elsewhere use the strict margins
at small depths. All other triples have equal cut heights,
and split heights between $H-0.255$ and $H+1$ up to $O(h)$.
Indeed the split range for the second triple starts at $t_2$.
For $-1\le P\le0.255$,
$$
 S(0)-F(s,0,P)\ge
 5T^2/16-3T(0.255)-\tfrac32(0.255)^2>0
$$
since $F$ increases in $P$ here. Three-bin replacements are
frozen, and the central heights agree. The strict wins and
arbitrarily small loss persist on open sets with the same
labels, proving $D=0$.

**Forcing the earlier cuts.** On any path with these labels
suppose a passing list has excess less than $0.02$. Again
$l-1<0.02/\omega$ for each bin of positive overlap $\omega$.
One bin cannot cover the central interval. If two do, the
overlaps both exceed $0.98$ and the total overhang is less
than $0.05$. The left cut has noise at most $H+O(h)$ and the
right one at least $H+1-O(h)$ since $\theta\ge1/4$.
Cauchy–Schwarz with $\sum l^2/\omega<3$ rules this out.

Write the four cuts of the three overlapping bins as
$x_3,\ldots,x_6$, with $x_4=-1+s$, $x_5=1-r$. Then
$0\le1-r-s<0.02$. If $r<0.55$, $s>0.43$ puts $x_4$
after the peak, with noise at most $H-0.25+O(h)$.
The noise at $x_5>0.45$ exceeds $H$ by the labels on
$[0,1]$. This contradicts the middle bin's noise difference
being at most $1.02\sqrt{0.02}$. For $r\ge0.55$, on the
middle and right bins
$$
 \sum l^2/\omega\le1.02^2+(1+0.02/0.55)^2/0.55<3.
$$
The noise heights at $x_4$ and $x_6$ thus differ by less than
$\sqrt{0.06}<0.245$. Since $x_6\ge1$ its noise is at least
$H-O(h)$. Hence $|x_4-t_4|\le\delta/2$.

Each pair of consecutive bins must beat every feasible change
of its internal cut by the three-bin test. At fixed outer cuts
the score as a function of the middle noise height is quadratic
with leading coefficient $1/l+1/r'$ for adjacent widths $l,r'$,
minimised when the data value lies on the outside chord.
Shifts of position by $O_M(\delta)$ and height by $O_M(h)$
cost $O_M(\delta+h)$ in score on the compact ranges used here.

1. Suppose $x_3\le t_3-3\delta$. Since $s\ge1/4-\delta/2$
   we still have $x_3\ge t_3-0.1$ for small meshes.
   Its noise is at least $H-0.04-O(h)$, and that at $x_5$
   is at least $H-0.25-O(h)$. Thus $Y(x_4)$ is below its
   outside chord by at least $T/2-0.25-O(h)$, using widths
   at least one. The noise at $x_4$ is at least $H-0.25-O(h)$,
   so the dip to $H-0.255$ just before $t_4$ could replace
   $x_4$ with a strict gain. The dip is feasible since
   $x_5-1\ge x_4$. Consequently $t_3-3\delta<x_3\le
   t_3+\delta/2$, with noise $H+O(h)$.

There are at least two predecessors $x_2,x_1$ since $x_3-2>-4$.

2. If $x_2\le t_2-7\delta$, both excursions just before $t_3$
   could replace $x_3$. Their heights are $H\pm\eta+O(h)$.
   At $x_3$ itself the average of the two replacement scores
   exceeds the old one by $(1/l+1/r')\eta^2+O_M(h)$.
   Moving them to the two witnesses preserves the strict gain
   for small meshes. So $t_2-7\delta<x_2\le t_2+\delta/2$,
   with noise $H+O(h)$.
3. If $x_1\le t_1-10\delta$, the dip just before $t_2$ could
   replace $x_2$. The noise at $x_1$ is at least $H-O(h)$
   since $x_1\le x_2-1\le t_1+\delta/2$.
   Thus $Y(x_2)$ is below its outside chord by at least
   $T/2-O(h)$ from the quadratic signal alone.
   Lowering its noise by $\eta$ increases the score by a
   uniform positive amount, still a gain at the dip.
   Hence $t_1-10\delta<x_1\le t_1+\delta/2$ and the noise
   there is $H+O(h)$.
4. Now $x_1>-4$ forces a predecessor $x_0$. It lies in
   the prefix since $x_0\le t_0+\delta/2$. If
   $x_0\le t_0-(L+1)\delta$, the tall peak could replace
   $x_1$. The old deviation from its outside chord has
   magnitude at most $2M+5+2T+O(h)$, using the prefix
   labels and widths at most two. Raising by $U$ therefore
   increases the absolute deviation by a uniform positive
   amount even after the position error. This proves
   $t_0-(L+1)\delta<x_0\le t_0+\delta/2$.

Lastly the two-bin split at the prescribed dip is strictly
feasible in $[x_0,x_3]$. An attested minimum in a cell
containing its centre has the required depth up to $O(h)$.
Write $v$ for the noise height at $x_0$ minus $H$.
The old score and the split score after chord removal must
satisfy
$$
 S(v)-F(3/2,v,P_*(u-H))\ge -O_M(\delta+h).
$$
Therefore the height at $x_0$ is at least $u-O_M(\delta+h)$.
Its label gives the second implication in (P) on taking
$K=L+3$ and increasing $C$ if necessary.

**Cost in states.** All these prefixes have a common zero
suffix at each fixed $z$, using $u=-M-1$. Thus running costs
of prefixes sharing a state differ by less than $0.01$.
The sharp statistics for every common suffix must then
differ by less than $0.02$. The same conclusion holds even
at error less than $0.02$ for a nonnegative lower bound,
since its running costs must agree. For $B_1,B_2$ sharing a
state and endpoint, (P) implies, in both directions,
$$
 B_1(q)\le \sup_{|x-q|\le K\delta}B_2(x)+2C(\delta+h).
$$
Otherwise take $u$ halfway between the two sides before
adding the error.

First take two independent Brownian motions on $[-6,-4]$.
Set $w=\max(\delta,h^2)$ and choose cell centres separated
by at least $Aw$ and at most $2Aw$ in the allowed eighth of a unit,
for a sufficiently large constant $A>2K$. Their number is at
least $1/(20Aw)$ for all small meshes. Given both paths through
the previous interval, their difference at the next left
endpoint $q-K\delta$ has density bounded by
$1/\sqrt{4\pi(A-2K)w}$. The increments in the new interval
are independent of this difference. Conditional on them, the
two inequalities allow an interval of differences of length
$$
 4C(\delta+h)+\sum_{i=1,2}
 \left(\sup_{|x-q|\le K\delta}B_i(x)-B_i(q)\right).
$$
Its expected length is $O_M(\sqrt w)$ by reflection.
Taking $A$ large makes the conditional probability before
the new interval at most $1/2$. Iteration costs
$\exp(-c_M/w)$.

For both paths conditioned to end at the same $z$ with
$|z|\le M$, this bound grows by at most a constant depending
on $M$. Indeed all tests stop by $-4-1/8$ for small meshes.
For each path the density ratio there is bounded by the
maximum transition density over time $1/8$ divided by the
time-two density at $z$. Thus if $p_i(z)$ is the conditional
probability of a retained, restricted prefix in state $i$,
$$
 \left(\sum_i p_i(z)\right)^2
 \le k\sum_i p_i(z)^2\le k\,O_M(1)e^{-c_M/w}.
$$
Take $M$ large so the path bound discards less than $\rho/4$,
and take the mesh fine enough that the oscillation restriction
discards less than $\rho/4$, by almost sure continuity.
Integrating the last inequality, or its square root, gives
the asserted exponential growth.

#### What half a floor of increments can certify

**Theorem (Paper).** At $d=1.9$ and zero price use floor
units and $b=d^2/12$. Let $F$ be a finite sum of integrable
functions, each using only the Brownian increments on an
interval of length at most $1/2$. The intervals are deterministic,
may overlap and can cover the whole window. If $F\le Q_{23}$
almost surely, then
$$
 EF\le b+10^{-12}.
$$
Even allowing $F\le Z^{\rm ex}_{6d,d}$ instead gives
$EF<0.335$. A summand can also use the separate increments
on several intervals whose interiors project to disjoint arcs
modulo $1/2$, each interval of length at most $1/2$. This does
not allow the increments in the intervening gaps. The result
concerns additive certificates. A path-dependent maximum of
the sums or a term depending on a distant initial height need
not satisfy it. An independent AI agent checked the proof.
No human has read this.

**Coupling.** Take Brownian motion $X$ on $[0,1/2]$ and
repeat periodically the path
$$
 B(t)=X(t),\qquad B(t+1/2)=X(1/2)-X(t)
 \quad(0\le t\le1/2).
$$
On each set of intervals used by a summand, the increments
have their true joint law. To transfer almost-sure inequalities,
mesh the half period including all interval endpoints modulo
$1/2$, copy the mesh throughout the window and refine it.
Multiply every copied increment by $\sqrt{1-\epsilon^2}$
and add $\epsilon$ times an independent Brownian increment
of the same duration, independently at every copy. Fill in
independent standard bridges of the indicated lengths.
After anchoring at $-6$ this law is absolutely continuous
with respect to Brownian motion since its mesh increments
have a nonsingular Gaussian density. It still gives each
summand its exact law. Let $\epsilon\downarrow0$ with the
mesh size. The paths converge uniformly in probability to
$B$ with uniformly bounded fourth moments of the supremum,
by continuity of $X$ and by using a single independent Brownian
motion for the fresh increments and bridge residuals.

**The cheap lattice.** The oscillation in one period is
$R=\sup_{0\le t\le1/2}|2X(t)-X(1/2)|$. At $R\le5.8$, take
unit bins with cuts of phase $\theta$ where the noise equals
$H=\min B+\min(0.24,R)$. Use $\theta+i$, $-5\le i\le4$,
$0\le\theta<1$. Then the central cost is $b$. Every triple
passes strictly against two bins, since $-0.24\le B(t)-H\le5.56$
lies strictly between $T(w/2\pm\sqrt{2w/3})$ for
$T=d^{3/2}$ and $2\le w\le9/4$, as in the
[unobserved phase argument](#certificates-that-leave-one-phase-unobserved).
Three-bin replacements are frozen. Compactness of the split
intervals keeps all wins strict on sufficiently close paths.

For the full score, on $R\le2.618<T$ use a phase at the
minimum. For any rival width $l\ge1$ with endpoint noise
heights $r,s\in[0,R]$ relative to this minimum,
$$
 (r-s)^2/l\le R(r+s)/l\le Tl(r+s).
$$
Summed over the competing list this bounds its pure noise
gain by its linear loss, by summation by parts. Its deterministic
score loss is at least $T^2(9^3/8^2-9)/12$ for at most eight
bins. Nine bins are frozen. Hence the same list still maximises
the full score at its endpoints on sufficiently close paths.

**Tails.** For any oscillation $R$ the upper cost
$4b+R^2/d$ holds for every list with widths in $[1,2]$.
An exact optimum with these widths exists by splitting
overlong bins. Thus, taking an almost surely convergent
subsequence of the regularisations and using uniform
integrability, the excess over $b$ in the expectation
is at most
$$
 E[(3b+R^2/d)\,1_{\{R>r\}}]
 \le \frac8{\sqrt\pi}
 \int_r^\infty (3b z^2+z^4/d)e^{-z^2}\,dz
$$
at $r=5.8$ and $r=2.618$ respectively. Indeed
$2\max X-X(1/2)$ has density $4z^2e^{-z^2}/\sqrt\pi$
for $z>0$. Integrate the reflection density of the maximum
and endpoint over the possible maxima from zero to $z$.
Use both signs. The integrals of $z^2,z^4$ against this
exponential are at most
$(r/2+1/(4r))e^{-r^2}$ and
$(r^3/2+3r/4+3/(8r))e^{-r^2}$ by parts. The stated bounds
follow from $\sqrt\pi>1.77$ and $e^{r^2}>3\cdot10^{14},945$
respectively, for instance by the Taylor sum through degree 50.

**One global endpoint (Paper).** Each summand in the half-floor
theorem may additionally use the full-window increment
$G=B(6)-B(-6)$, with the same restrictions on the local arcs.
Then the corresponding upper bounds are
$$
 EF\le b+1/(12d)+10^{-7}\quad\text{for }Q_{23},
 \qquad EF<0.75\quad\text{for }Z^{\rm ex}_{6d,d}.
$$
This allows arbitrary dependence of each local function on
$G$, even with an almost sure lower-bound convention.
An independent AI agent checked the proof and numerical bounds.
No human has read this.

In the preceding construction write $A$ for the antiperiodic
path. Independently take a standard Brownian bridge on
$[0,1/2]$ and repeat it periodically to obtain $C$. Take
$G\sim N(0,12)$ independent of both. Use the anchored path
$$
 W(t)=P(t)+(t+6)G/12,\qquad
 P=\sqrt{23/24}\,A+\sqrt{1/24}\,C .
$$
Both $A,C$ vanish at $-6,6$. On any disjoint projected arcs
the increments of $A$ are Brownian. Those of $C$ have the
Brownian covariance minus twice the product of the lengths
of the two increments. Thus $P$ has the local covariance
conditional on $G$, and $W$ gives exactly the required joint
law. For the regularisation use the same mesh proof as before
applied to $W$, adding scaled independent Brownian motion
with its own full increment. Each local function and the
endpoint still have their correct joint law, since the
independent bridges used to fill each cell are independent
of the whole increment under the true law.

Let $R,R_A,R_C$ be the oscillations of $P,A,C$. On
$R_A,R_C\le r$ we have $R<1.184r$. For $Q_{23}$ take $r=4.89$,
and for the exact score take $r=2.2$. In either case the
preceding lattice still works, since adding an affine function
preserves all comparisons. Its cost is $b+U^2/d$, $U=G/12$.
On the exceptional event $E$ the limiting upper cost is
at most
$$
 4b+(R+|U|)^2/d\le4b+(5R^2/4+5U^2)/d .
$$
As in the original proof these are upper limits along
uniformly convergent regularisations. Thus the excess of the
mean above $b+1/(12d)$ is at most
$$
 (3b+1/(3d))\Pr(E)+\frac5{4d} E[R^2 1_E].
$$
Here $R^2\le R_A^2+R_C^2$. By the reflection density above,
$\Pr(R_A>r)$ and $E[R_A^2 1_{\{R_A>r\}}]$ are bounded by the
same two tail integrals for $z^2,z^4$, including the factor
$8/\sqrt\pi$. For $R_C$ use $\Pr(R_C>r)\le2e^{-r^2}$ by the
two one-sided bridge tails at $r/2$, giving a second-moment
tail at most $2(r^2+1)e^{-r^2}$. Also $E R_A^2\le3$ and
$E R_C^2\le2$. By independence, at $r=2.2$ we obtain
$\Pr(E)<0.061$ and
$E[R^2 1_E]<0.5$, and at $r=4.89$ these bounds become
$10^{-9},2\cdot10^{-8}$. For example use $\sqrt\pi>1.77$
and $e^{r^2}>125,2\cdot10^{10}$ respectively by the Taylor
sum through degree 50.

#### A full floor of increments still falls short

**Theorem (Paper).** At $d=1.9$ and zero price let
$P=1+1/60000$ in floor units. Allow a finite sum $F$ of integrable
functions of the increments, each on a deterministic interval
of length at most $P$, with arbitrary overlaps. Even for the
[exact minimum at unknown endpoints](#finite-windows-with-unknown-endpoints),
$$
 F\le Z^{\rm ex}_{6d,d}\text{ almost surely}
 \quad\Longrightarrow\quad
 E F<0.8252<r_* .
$$
In particular this applies to lower bounds on $Q_{23}$. For
intervals of length at most $P$, the same holds for an integral
of such local terms with integrable absolute values in the
product measure. An independent AI agent checked the proof.
No human has read this.

**Why the extra fraction matters.** Repeat the **increments**
of a Brownian motion of duration $P$, using the positive sign
in each copy. As in the [half-floor construction](#what-half-a-floor-of-increments-can-certify),
the approximating laws preserve every marginal in the sum.
To preserve all these laws at once, use periods
$P_n=P(1+1/n)$ consisting of $n+1$ cells of length $P/n$,
extending the path to a union of whole periods before
restriction. An interval of length $P$ meets at most $n+1$
consecutive cells in positive length. Those mesh increments
are independent, and the fresh bridges are independent too.
Fubini applies under every approximating law. To see convergence,
use Brownian scaling of a single path on $[0,P]$ for the
first period of each mesh, then use uniform continuity.
We bound the limiting upper mean of the exact minimum
under these laws.

Write $e=P-1$, $T=d^{3/2}$, $A=d^3/12$. In floor units the
repeated path has a linear drift of slope $N(0,1/P)$ plus
a periodic Brownian bridge independent of that slope. Reflect
time through the origin for a negative slope. This preserves
all score comparisons and the central loss, reversing the
endpoint strips. The resulting slope $D$ is half-normal. It
is independent of the oriented bridge, whose law is unchanged.
The drift drops out of comparisons at fixed ends.

Subtract the bridge minimum. Reading cyclically from this
minimum gives an excursion $E$ of duration $P$, independent
of the uniform phase of the minimum. It has the law of the
length of a three-dimensional Brownian bridge. Indeed apply
the [two sides of a minimum](critical-curve.md#2-two-sides-of-a-brownian-minimum)
with both endpoints zero. Integrating the joint density
$2H_s(a)H_{P-s}(a)/\varphi_P(0)$ in the depth $a$ gives $1/P$.
Conditionally on time $s$ the depth has the Maxwell distribution
of the radius at time $P-s$. The two radial bridges, joined at
that radius, have the claimed law by rotation invariance.

**Orienting the unit lattice.** Let $1+\theta$ be the first
minimum at or after $1$, so $\theta$ is uniform on $[0,P)$.
For $0\le\theta<1$ use cuts $\theta+i$, $-5\le i\le4$.
Their bridge heights are
$$
 E_n=E(ne\bmod P),\qquad n=1-i,\quad -3\le n\le6,
$$
since a step backwards by one advances the phase by $e$.
In particular $E_0=0$. Moving to the right on the three central
bins, the noise increments are $D+E_n-E_{n+1}$ for $n=2,1,0$.
The cost multiplied by $d$ is
$$
 A+\tfrac12\sum_{n=0}^2 w_n(D+E_n-E_{n+1})^2,\qquad
 (w_0,w_1,w_2)=(1-\theta,1,\theta).
$$
Retain this whole nonnegative expression when $\theta<1$,
including on failures of the score test. Its mean, with zero
on $\theta\ge1$, is at most
$$
 A+1/P+3e-\frac{\sqrt{2/(\pi P)}}{2P}
       (m_2+m_3-m_1),\qquad
 m_j=2\sqrt{2je(1-je/P)/\pi}.
$$
Indeed $m_j=\mathbb E[E_j]$ for $j=1,2,3$. The squared radial increments
have expectation at most $3e$ by the reverse triangle inequality
and the vector bridge variance. The subtracted term exceeds
$0.00555$. This gain is of order $\sqrt e$, whereas the mean
squared increment cost is of order $e$.

**Keeping the lattice optimal.** Require also $M=\max E\le T$
and $E_n\le5.7\sqrt{|n|e}$ at the nine nonzero indices.
The eight interior heights sum to at most
$5.7\sqrt e(1+\sqrt2+\sum_{j=1}^5\sqrt j)<0.252$.
An alternative with at most eight bins loses at least
$T^2(9^3/8^2-9)/12>1.366$ in pure signal score. Write $r,s$
for the bridge heights on an edge of length $l$. Up to
a common term the rest of its score is
$$
 (r-s)^2/l-Tl(r+s).
$$
The rival's contribution is nonpositive since $0\le r,s\le T$
and $l\ge1$. On the lattice the loss is at most $T$ times
twice the interior sum plus $T$ times the two end heights.
We can omit the end heights here at a cost of at most their
**squares**. Indeed leave the two terms $-Tr$ at the ends
in both scores and bound each rival edge square by
$(r-s)^2/l\le(r^2+s^2)/l$. The remaining interior terms
are nonpositive. Thus it suffices that
$$
 2T(0.252)+9(5.7)^2 e<1.366 .
$$
Nine bins are frozen. This gives strict victory also on
sufficiently close paths.

**Failure cost.** Denote the union of the phase, height and
maximum failures by $G$. At a nonzero index the Maxwell
tail is at most
$\sqrt{2/\pi}(5.7+1/5.7)\exp(-5.7^2/2)<4.2\cdot10^{-7}$.
For $x\ge T$, the bridge range has tail
$$
 \Pr(M>x)=2\sum_{j\ge1}(4j^2 x^2/P-1)\exp(-2j^2 x^2/P).
$$
Indeed integrate the probability of staying in $[-a,x-a]$
over $0\le a\le x$. The image formula for the killed bridge
gives
$E[(x-M)_+]=x\sum_{j\in\mathbb Z}\exp(-2j^2 x^2/P)
-\sqrt{\pi P/2}$, since the reflected terms tile the line
on integration. Differentiate on compact subintervals of
$x>0$. With $v=T^2/P$ this gives
$$
 \Pr(M>T)<0.000059,\qquad
 E[(M^2-T^2)_+]=
 2P\sum_{j\ge1}(2v+1/(2j^2))\exp(-2j^2v)<0.000032 .
$$
For example $6.8588<v<6.859$. Bound the exponentials by
$(1.104\cdot10^{-6})^{j^2}$ and sum from $j=2$ by a geometric
bound. The exponential comparisons here and in the Maxwell
tail follow by Taylor sums through degree 60 for the positive
exponents, using $3.14159<\pi<3.14160$.

Every list with widths in $[1,2]$ has cost times $d$ bounded
by $4A+2D^2+2M^2$. On paths converging uniformly to this one
the same bound holds up to a vanishing error, using the
increments over lengths at least one. An exact winner in
this width range exists by splitting. Pass to an almost surely
convergent subsequence as in the half-floor proof.
Since $G$ is independent of $D$, its extra cost in the upper
mean is bounded by
$$
 (4A+2+2T^2)\left(e+9(4.2\cdot10^{-7})+0.000059\right)
 +2(0.000032)<0.00151.
$$
Consequently $d E F\le A+1/P+3e-0.00555+0.00151<1.9(0.8252)$.

#### A longer period for the triple tests

**Corollary (Paper).** For a finite sum $F$ of integrable
functions of increments on deterministic intervals of length
at most $1+1/2000$ in floor units, at $d=1.9$ and zero price,
$$
 F\le Q_{23}\text{ almost surely}\quad\Longrightarrow\quad
 E F<0.824 .
$$
The conclusion holds also for integrals of local terms
under the same absolute integrability assumption as above.
An independent AI agent checked the proof and the numerical
bounds. No human has read this.

Use the [positive periodic construction](#a-full-floor-of-increments-still-falls-short)
with $e=1/2000$ and $P=1+e$. Keep its notation, orientation,
lattice and phase restriction $\theta<1$. Only triples now
need checking. Require $M\le T$ and
$$
 E_j\le
 \begin{cases}
 0.5 & j=-3,6,\\
 0.216 & -2\le j\le5,\quad j\text{ odd},\\
 0.192 & -2\le j\le5,\quad j\text{ even}.
 \end{cases}
$$
For three unit bins, a two-bin replacement of widths $l,3-l$
loses pure signal score
$$
 A\{3.75+9(l-1.5)^2\},\qquad 1\le l\le2 .
$$
The penalty from the two interior old heights is at most
$2T(0.216+0.192)<2.138<3.75 A$. If $a,b$ are the outer
heights, the remaining advantage of the old list is at least
$$
 T(l-1)a+T(2-l)b-a^2/l-b^2/(3-l).
$$
Indeed drop all old squared increments. In the new bins the
terms at the shared cut of height $x$ contribute at most
$2x^2-3Tx\le0$. The display is nonnegative for $1.2\le l\le1.8$
since $0.2 T>0.5$. Otherwise one endpoint still gives a
nonnegative term and $9A(0.3)^2>0.25$ covers the other.
Thus all comparisons hold strictly or are frozen. They persist
on sufficiently close paths.

The old mean estimate multiplied by $d$, including all paths
with $\theta<1$, is below $1.5422$ since the subtracted term
exceeds $0.0304$. The Maxwell tail bounds at $j=4,5$ are
respectively below $0.000360$ and $0.000322$, and every other
one is below $10^{-6}$. Here use standardised thresholds at
least $4.293,4.32,5.577$ respectively. With $T^2/P>6.855$
the range estimate gives $\Pr(M>T)<0.000060$ and
$E[(M^2-T^2)_+]<0.000033$. These decimals follow from
the same Taylor bounds as for the shorter period. Including
phase failure the upper mean times $d$ is less than
$$
 1.5422+18.005(0.0005+0.000689+0.000060)+0.000066
 < 1.9(0.824).
$$
Use the same absolutely continuous approximations and the
same failure bound for a winner at fixed ends.

#### How far a sum of local credits can go

**Theorem (Paper).** Work at $d=1.9$, zero price, in floor
units. Anchor $B$ at $-6$. Write $V=2d(Q_{23}-b)$ with
$b=d^2/12$. Fix $0<H\le12$. Let $\mathcal P_H$ contain all
laws of continuous anchored paths whose increments on each
deterministic interval of length at most $H$ have the full
Brownian law there. We do not impose independence between
separated intervals. Put
$$
 M(H)=\inf_{\nu\in\mathcal P_H}\int V\,d\nu .
$$
This infimum is attained. It equals the supremum of the
Brownian means of finite sums of bounded measurable functions
of increments on such intervals, subject to the sum being
at most $V$ on **every** continuous path.
The finite linear programs below converge from below to $M(H)$,
without a rate or a monotonicity claim. An independent AI agent
checked the proof. No human has read this.

The length matters. The [periodic example](#a-longer-period-for-the-triple-tests)
gives $b+M(1+1/2000)/(2d)<0.824$. At the other end,
$M(12)=E V$. In fact $M$ is nondecreasing and left continuous
on $(0,12]$. Thus if $E Q_{23}>r_*$, some strictly shorter
observation length than the whole window suffices for a finite
certificate. For a given length the theorem also accounts for
singular alternative laws, so the every-path convention matters.

**Compactness.** At all lengths bounded below away from zero,
the laws are tight in uniform norm. Cover the interval by
finitely many consecutive subintervals of a smaller fixed
length and use tightness on each. Concatenation of their
reanchored paths is continuous. Under weak convergence as
$H_j\uparrow H$ the limit belongs to $\mathcal P_H$, by first
testing shorter intervals and then using continuity.
The function $V$ is nonnegative and lower semicontinuous by
compactness of cut lists and the closed [triple tests](#testing-every-triple).
Every continuous path admits a list, by maximising over all
counts at fixed outer ends and splitting wide bins. The
lower semicontinuity inequality for expectations proves
attainment and left continuity. Any admissible sum has the
same expectation under every law in $\mathcal P_H$, proving
one side of the formula.

**Rounding without accumulating errors.** Use $m$ cells per
floor, $n=12m$ cells overall, $k=\lfloor mH\rfloor\ge1$ and
a positive integer $g$. At $t_i=-6+i/m$ form the integers
$$
 R_i=\lfloor g B(t_i)+U\rfloor,\qquad
 e_i=R_i-R_{i-1},
$$
with **one** independent uniform $U$ in $[0,1)$. Thus
$R_0=0$ and $|R_i/g-B(t_i)|\le1/g$ for every $i$.
Using independent rounded increments could cost $n/g$.
For a block starting at $t_i$ the fractional part of
$gB(t_i)+U$ is uniform independently of the entire path.
Consequently the probability of every length-$k$ word $v$
in this block is known under every law in $\mathcal P_H$.
Writing $\varphi_s$ for a centred normal density of variance
$s$, it is
$$
 p(v)=\int_{[0,1]^{k+1}}\prod_{j=1}^k
 \varphi_{g^2/m}(v_j+x_j-x_{j-1})\,dx_0\cdots dx_k .
$$
This follows by using successive fractional parts as variables.

Require $\sup_{t_{i-1}\le t\le t_i}|B(t)-B(t_{i-1})|\le1/g$
in each cell, and at most $K$ nonzero letters, $1\le K\le n$.
On success every letter is in $\{-1,0,1\}$. Discard the
**whole** path otherwise. The failure probability is bounded by
$$
 \delta=4n\overline\Phi(\sqrt m/g)
 +{\bf1}_{K<n}\,\frac{ng}{K}\sqrt{2/(\pi m)} .
$$
Use reflection on each cell for the first charge. For the
second, given an increment $z$ the probability of a nonzero
letter is $\min(1,g|z|)$. Apply Markov's inequality to the
number of nonzero letters.

**A lower cost for a word.** For a retained ternary word $e$,
let $f_m(e)$ be the following lower bound on $V$. In its
$i$-th time cell the noise is enclosed by $R_{i-1}/g\pm2/g$,
and at a grid point by $R_i/g\pm1/g$. Assign every old cut to
the left grid point of its cell, keeping the final point itself
if necessary. Widths stay in $[1,2]$, endpoints in their strips.
Minimise over all these grid lists. For a bin take the least
possible overlap with $[-1,1]$ times
$$
 (d^3/12)(l_-^2-1)+z_-^2/l_+^2 ,
$$
where $l_-,l_+$ are the lower and upper widths from the two
cells intersected with $[1,2]$, and $z_-$ is the least absolute
noise increment allowed by their enclosures. Sum these costs.
For every triple bound its old score above by summing upper
bounds on $(\Delta Y)^2/l$ from the same rectangles, with
$Y=B+d^{3/2}t^2/2$. Test all two- and three-bin replacements
with internal grid cuts and widths guaranteed at least one
throughout the outside cells. Use the grid point enclosures
at the new cuts. Reject the triple if the sum of lower score
bounds exceeds the old upper bound. Here one may use ordinary
interval arithmetic on each edge. The score bounds must tend
to the exact values when the rectangles shrink to points.

No passing list is lost. Even for an arbitrary ternary word
the piecewise linear interpolation of $R_i/g$ lies in the
enclosures, so the grid search is nonempty. Whenever these
interpolations converge uniformly to a continuous path $w$,
with $m,g\to\infty$, we have
$$
 \liminf f_m(e)\ge V(w).
$$
Indeed extract converging minimising lists along a subsequence
attaining the lower limit. A strict improvement on a limiting
triple can be made with spare width in every new bin, by
mixing with equal widths. Three new bins on a span of three
could not give a strict improvement. Nearby grid cuts then
force rejection for all sufficiently large $m,g$. The limiting
list passes, and the bin costs converge to its costs.

**Finite program.** Use one nonnegative mass $a_e$ per ternary
word of length $n$ with at most $K$ nonzero letters. Minimise
$\sum_e a_e f_m(e)$ subject to
$$
 \sum_e a_e\ge1-\delta,\qquad
 \sum_{e:\ e_{i+1:i+k}=v}a_e\le p(v)
 \quad(0\le i\le n-k).
$$
Use only words $v$ that occur. Every law in $\mathcal P_H$
supplies feasible masses from its successful paths. Thus the
optimum is at most $M(H)$.

The dual uses $\lambda\ge0$ and debits $u_{iv}\ge0$ satisfying
$$
 \lambda-\sum_i u_{i,e_{i+1:i+k}}\le f_m(e)
$$
on all retained words. Missing debits are zero. To construct
a sum valid on every path, take the left side even on failures.
Deduct $\lambda$ for every failed cell supremum test, and if
$K<n$ deduct $\lambda/K$ for every nonzero letter. This makes
the expression nonpositive on failures. Average over $U$ at
fixed path. Each averaged debit is a function of just its own
block of increments by the uniform fractional part property.
The deductions use at most one cell apiece. The resulting
sum is bounded by $V$ and has Brownian mean at least
$\lambda(1-\delta)-\sum_{i,v}p(v)u_{iv}$, the dual objective.
The cell suprema in these deductions matter in view of the
[linear observation obstruction](#what-finite-linear-observations-can-certify).

**Convergence.** Choose $g,K$ with $g\to\infty$ and
$\delta\to0$. For a sequence of optimal primal solutions,
put the masses on the interpolations above. Their total mass
lies in $[1-\delta,1]$ by the block constraints. Add any
missing mass at the zero path. On each grid block of length
$k$, the distribution of the letters differs in total
variation by at most $\delta$ from the true rounded Brownian
distribution. Indeed the subprobability is dominated by the
latter and lacks at most this much mass. On any shorter fixed
interval the reanchored interpolations therefore converge
in law to Brownian motion. Such an interval eventually lies
in a grid block, and reanchored rounded Brownian interpolations
converge uniformly under the original law by the error $2/g$
and uniform continuity. The compactness argument above now
gives subsequential limits in $\mathcal P_H$. The indicator of added mass
converges in probability to zero, so the joint laws converge
along that subsequence. Use the Skorokhod representation on
the product space to get almost sure uniform convergence
and an indicator eventually zero almost surely. The lower limit inequality and Fatou give
a limiting lower bound of $M(H)$ for the primal values.
Finite linear programming duality proves the assertion.

**Size.** For instance take $g=\lceil\log_2 m\rceil$,
$K=\min(n,\lceil\sqrt m\,g^2\rceil)$, $m\ge2$. There are
$\exp(O(\sqrt m\log^3 m))$ retained words by the binomial
bound, with at most $n$ times as many constraints. This
counts words against the **time** resolution. The height
resolution improves only logarithmically. No useful cost
bound at a given accuracy follows.

Rational upper bounds for $\delta,p(v)$ suffice. The same limit
holds if the extra allowance in $\delta$ and the sum of the
capacity errors at each position tend to zero. Indeed truncate
the subprobability at each block to the exact capacities when
checking its marginal convergence, losing only this extra mass
there. The total can be taken at most one by scaling down.
For $p(v)$ one can integrate a positive polynomial upper
approximation one variable at a time. The exponent in a density
factor has magnitude at most $2m$ on the integration cube.
The even Taylor polynomial for $\exp(-x)$ through degree $32m$
overestimates it with error below $2^{-70m}$ on $[0,2m]$ by
the factorial bound. Round the prefactor up within the same
tolerance. Each one-step integral has norm at most one before
approximation, so the error for one word is at most
$(1+(\sqrt m+2)2^{-70m})^{12m}-1$. This tends to zero even
after summing over all $3^{12m}$ words.

**Relation to binary calculations (Paper).** Let $A_{k,m}$
be the [best additive mean](#paying-for-a-path-one-observation-at-a-time)
on the binary walk with $m$ steps per floor and $k$ consecutive
signs per term. Write $M_{\rm ac}(H)$ for the same infimum
as $M(H)$, restricted to laws absolutely continuous with
respect to Brownian motion. If $k/m\to H$, then
$$
 M(H)\le\liminf 2d(A_{k,m}-b)
 \le\limsup 2d(A_{k,m}-b)\le M_{\rm ac}(H).
$$
An independent AI agent checked the proof. No human has read this.

The flow dual minimises over laws with all $k$-sign blocks
uniform. Their interpolations are tight by the invariance
principle on every fixed shorter interval. At the two ends
one can round the interval out to grid points. Every limit
belongs to $\mathcal P_H$. Along uniformly convergent paths the
grid minima have lower limit at least the continuous minimum
by compactness and approximation of strictly better challengers,
even if the limiting law is singular. This proves the first
inequality by the same Fatou argument.

For the last inequality take an absolutely continuous
competitor. If $H<12$, first stretch time by $a>1$ close to
one, mapping the path to
$\sqrt a\,B(-6+(t+6)/a)$ on the same interval.
This preserves absolute continuity by Brownian scaling and
gives the Brownian law on intervals of length up to $aH$.
Divide the window at grid points into a fixed sufficiently
large number of approximately equal pieces. Any run of $k$
steps meets only pieces whose combined length is below $aH$
for large $m$.

Independently on each piece use a conditional coupling from
its Brownian increments to fair signs, so the linearly
interpolated walk converges uniformly in probability to those
increments. Such kernels follow by disintegration of the
Skorokhod coupling on the unit interval, rescaling to the
piece length. Each run therefore has exactly the required law,
since the pieces it uses are jointly Brownian. The total error
tends to zero in probability by the fixed number of pieces.
At almost every stretched path the [grid argument](#passing-to-the-grids)
gives convergence of the minima. The fourth moments of the walk
suprema stay bounded by summing the bounds over pieces. Hence
the upper limit is at most the stretched mean. Let $a$ decrease
to one. The same strict box argument works for continuously
variable cuts under uniform path perturbations. It gives
almost sure convergence of the stretched minima, dominated
by the squared range bound plus a constant, integrable by
covering with finitely many Brownian intervals. For $H=12$
use the original Brownian law and independent signs for the
upper bound.

#### How many words to enclose the path

**Proposition (Paper).** In the [local credit problem](#how-far-a-sum-of-local-credits-can-go)
at fixed $H>0$, the lower programs can use $\exp(O(g^2))$
words to enclose successful paths uniformly to $3/g$ and
converge to $M(H)$. The discarded probability is exponentially
small in $g^2$. Conversely any code giving that uniform
accuracy on a set of Brownian probability bounded away from
zero needs $\exp(\Omega(g^2))$ words. This is a statement
about recording the **path**, which need not be necessary
for estimating its loss. It gives no convergence rate for
the lower bound. An independent AI agent
checked this proof. No human has read this.

**Trees.** Put $m=g^2$ and use the same $n,k,U$ as in the
rounding program. In each cell bisect recursively whenever
the path on a piece differs from its value at the left
endpoint by more than $1/g$ somewhere. Uniform continuity
makes each tree finite. Record the tree and, at the leaves
in time order, the changes of $\lfloor gB+U\rfloor$.
Every change is ternary. The polygonal path through the
rounded leaf endpoints divided by $g$ differs from $B$
by at most $3/g$. The code of any block of $k$ cells has
a known distribution, since bisection uses only increments
and the incoming fractional part is uniform independently
of the path.

The number $S$ of splits per cell has
$\log E\exp(S/8)<2$. Indeed it is at most the sum over
depths $j\ge0$ of the numbers $N_j$ of bad dyadic pieces
at that depth, counting even pieces whose ancestors stopped.
At fixed $j$ these counts are binomial with $2^j$ trials and
probability at most $2\exp(-2^j/2)$ by reflection and the
Gaussian tail bound. Use Hölder with weights $w_j=2^{-j-1}$,
then monotone convergence, to get
$$
 \log E e^{S/8}
 \le\sum_j w_j\log E e^{N_j/(8w_j)}
 \le\sum_{j\ge0} e^{-2^j/4}<2 .
$$
For the last step sum through $j=3$ and bound the rest by
$e^{-4}/(1-e^{-4})$.

Divide the $n$ cells into $q=\lceil n/k\rceil$ consecutive
groups of nearly equal size. In a group of $s\le k$ cells
require at most $24s$ splits. Under each admissible law the
counts in the group are independent. Thus the group fails
with probability at most $e^{-s}$ by the exponential bound.
This gives the failure charge
$\delta=q\exp(-\lfloor n/q\rfloor)$. A retained word has at
most $24n$ splits overall. Writing one bit per tree vertex in
preorder and a ternary letter per leaf gives at most
$\sum_{j=0}^{24n} 2^{2j+n}3^{j+n}<12^{25n}$ words.

**Program.** Use these words with the same block capacities,
now for tree codes. A tree and its leaf letters here form one
cell symbol. In the lower cost use the original uniform time
cells. Enclose the noise on each by the range of the coded
polygon there enlarged by $3/g$ in either direction, and at
each grid point by the polygon value with the same allowance.
All other bounds and tests are unchanged. In the dual, deduct
$\lambda$ per failed group, with missing debits set to zero.
Group tests are local. Averaging in $U$ makes each debit local
as before. This gives the same convergence argument. The lower
limit inequality uses the shrinking cell enclosures along
uniformly convergent polygons, and on a block the reanchored
polygon differs from the true reanchored path by at most $6/g$.

For the converse, a single polygon, or any fixed reconstruction,
covers Brownian probability at most $\Pr(|N(0,1)|\le3)^n$ at
this accuracy. Indeed at each of the $n$ right cell endpoints
conditional on the past through the cell's start, the chance
of fitting within $3/g$ is at most this one-step probability.
A union bound suffices even for randomised encoders with
a fixed finite set of reconstructions.

**Computability.** To bound a block probability, integrate
over the initial uniform and the noise heights at all leaf
endpoints, anchoring at zero. Require the given rounded
increments and all leaf stays within $1/g$ of the left height.
Expand the internal nonstay tests by inclusion and exclusion.
Each term adds stay tests at some ancestors. On a leaf take
the intersection of all required bands covering that leaf.
Their centres are among the integration variables. The
density factor is the Brownian transition density killed
at the ends of that intersection, or zero for an empty
intersection. This follows by conditioning on the endpoints
and using independent bridges. Touching a specified band
boundary without crossing can be ignored because each node's
maximum displacement from its own start has no atom there.

The domain is bounded since each leaf increment has magnitude
at most $1/g$. For a leaf of length $t$ and an intersection
$(a,a+L)$ use the usual killed kernel
$$
 \frac2L\sum_{j\ge1}
 e^{-\pi^2j^2 t/(2L^2)}
 \sin(\pi j(x-a)/L)\sin(\pi j(y-a)/L)
$$
inside the interval, extended by zero outside. It admits
uniform truncation at fixed $t>0$, $0<L\le2/g$, and tends
uniformly to zero with $L$.
Indeed $L^{-1}\exp(-\pi^2j^2t/(4L^2))\le 1/\sqrt t$ and
the remaining exponential is at most
$\exp(-\pi^2j^2tg^2/16)$. Hence ordinary box enclosures
give arbitrarily small rational errors, with only finitely
many rounding hyperplanes as discontinuities. This estimates
word count. The cost of integrating one probability is separate.

#### Lower bounds that may fail on null sets

**Theorem (Paper).** Keep the [local observation problem](#how-far-a-sum-of-local-credits-can-go).
Write $D(H)$ for the supremum of the Brownian means of finite
sums of bounded measurable functions of increments on deterministic
intervals of length at most $H$, now imposing the inequality
against $V$ only almost surely under Brownian motion. Then
$$
 M(H)\le D(H)\le M_{\rm ac}(H)=D(H+) \qquad (0<H<12).
$$
Here the last term is the limit from larger lengths. In particular
the middle inequality is an equality except possibly at countably
many lengths. It is also an equality at $12$. We do not conclude
that $M$ and $M_{\rm ac}$ agree. An independent AI agent
checked the proof. No human has read this.

**Fixed blocks.** Divide the interval into $n$ equal cells
and impose the Brownian marginal on each of the $n-k+1$
blocks of $k$ consecutive cells, $1\le k\le n$. Among
absolutely continuous laws with these marginals the infimum
of the mean of $V$ equals the best almost sure additive bound
using these blocks. A block observes the entire reanchored
path on it. The result is the same for $C=\min(V,A)$,
$0<A<\infty$, and in this bounded case a best sum exists
with each term in $[-A,A]$.

To prove the bounded case use the product of the Brownian
laws on individual cells. Take increasing finite partitions
of each cell path space generating its Borel sets, ignoring
null atoms. On the product of the finite alphabets use as
cost the conditional mean of $C$ given the word. Minimise
over probability tables with every block marginal equal to
the true product marginal. Lifting any table by independently
filling in each cell from its conditional law gives an
absolutely continuous path law with exactly the required
block marginals. Its mean cost equals the objective. Hence
each minimum bounds the continuous infimum from above.
Refining the alphabets can only decrease the minimum, by
the same independent filling argument.

Finite linear programming duality gives an optimal sum of
block functions below the conditional cost. We can keep its
terms bounded uniformly. In order from the last block back
to the second, subtract from its function the maximum over
its last letter, transferring that amount to the preceding
block. This is possible because the remaining letters are
shared. Thus each such term has maximum zero given all but
its last letter. The first term is at most $A$ everywhere
since one can extend any first word making all later terms
zero in turn. Raise the first term to zero wherever negative,
then raise each later term to $-A$ wherever smaller.
The sum is still feasible, since after any such change it is
at most zero on the affected words. Optimality is preserved.

Take a weakly convergent subsequence in the product of
the block $L^2$ spaces. Each limit is a function of its block
in the same bounds. The conditional costs converge in $L^2$
to $C$ by martingale convergence. The inequality passes to
the limit by testing against nonnegative bounded functions
of the whole path, and the means converge by testing against
one. This proves the bounded assertion since every eligible
law preserves the expectation of each term and respects
Brownian almost sure inequalities.

Let $A\to\infty$. The clipping error is uniformly small under
the block constraints, since $V$ is at most a constant times
one plus the squared path range. Its second moment is bounded
uniformly by the fourth moments of the ranges on individual
cells. This proves the fixed-block equality for $V$.

**Lengths.** The first two inequalities follow by inclusion
and absolute continuity. With cell length $h=12/n$ and
$k=\lceil H/h\rceil+1\le n$, each interval of length $H$
lies in a whole block. The infimum with the fixed blocks
is therefore at least $M_{\rm ac}(H)$ and at most $D(kh)$
by the fixed-block result. Conversely $M_{\rm ac}$ is right
continuous by the time stretch in the [binary comparison](#how-far-a-sum-of-local-credits-can-go).
Indeed stretch any one nearly optimal absolutely continuous
law, then take the stretch factor down to one. This proves
the equality with $D(H+)$, and monotonicity gives the countable
exception. At $12$ use the whole path and let the clipping
level increase.

**A single sequence from above (Paper).** Use the same $h,k$.
For each $n$, on each cell observe just the increment divided
by $\sqrt h$, rounded down to multiples of $1/n$ inside
$[-n,n]$, with two overflow symbols. In the finite program
use conditional means of $V$ itself. The minima converge to
$M_{\rm ac}(H)$ from above, with no monotonicity claim.
For $H=12$ take $k=n$. An independent AI agent
checked the proof. No human has read this.

Independent conditional filling again proves the upper bound.
For the opposite limit take any absolutely continuous competitor
at length $H$. Stretch it first by a fixed factor greater than
one if $H<12$. Its word table satisfies all block constraints
eventually. Fill that table as before. On the original Brownian
law the filled path converges in probability in uniform distance
to the input. Indeed overflow has probability at most
$2n\overline\Phi(n)$, and without overflow the accumulated
endpoint error is at most $n\sqrt h/n$. Both paths are then
controlled between endpoints by their moduli of continuity,
since each unconditionally has the Brownian law. Convergence
in probability transfers to the fixed stretched law by absolute
continuity, using the same conditional sampling kernel.
At almost every input under this law $V$ is continuous by
the [strict cut approximation](#passing-to-the-grids).
The second moments of $V$ for the filled laws are uniformly
bounded by covering the window with a fixed number of intervals
of length $H$. Thus their means converge to the stretched mean.
Let the stretch tend to one and take the infimum.

These upper programs still require conditional Brownian
integrals. Substituting the loss of the polygonal path could
destroy the upper bound. In contrast, the [lower programs](#how-far-a-sum-of-local-credits-can-go)
only use word probabilities and outward enclosures.

#### When long observations give the same answer

**Theorem (Paper).** For $11\le H\le12$, the function $V$
is continuous in uniform norm almost surely under **every**
law in $\mathcal P_H$, including singular ones. Consequently
$$
 M(H)=D(H)=M_{\rm ac}(H)
       =\lim_{k/m\to H,\ m\to\infty}2d(A_{k,m}-b).
$$
In particular $M$ is continuous on $[11,12]$. An independent AI agent
checked this proof. No human has read this.

We use just the Brownian increment marginals on $[-6,5]$
and $[-5,6]$. Almost surely every trimmed passing list is
a limit of passing lists with strict wins, rational outside
cuts and all widths in $(1,2)$, as in
[the proof for Brownian paths](#removing-the-tolerance-for-joint-triples).
This already follows on either window for lists lying
in its interior. Indeed extend each window to a
Brownian path on the full interval by independent increments.
The same list passes for that extension because its comparisons
use only increments inside the window, and sufficiently close
approximants also stay inside. For each realised window with a
good extension this holds simultaneously for all such lists.
Recall that trimming and the width bound give
$$
 -6<x_0\le-4<x_1,\qquad x_{m-1}<4\le x_m<6 .
$$
Here $m$ denotes the number of bins.

It remains to handle trimmed lists reaching both outside
portions, with $x_0\le-5$ and $x_m\ge5$. Both terminal widths
are then strictly above one. If there were any unit bin,
a maximal unit run would lie between two slacks. Its two
end supports are impossible since the internal cuts all lie
in $(-4,4)$ with jointly Brownian increments there. Likewise
there is no internal width two. Thus each internal cut has
two-sided support, nonzero jump and sharp contact. It is the
unique maximum or minimum of the noise on some short rational
panel in $(-4,4)$ containing it in its interior. Use disjoint
panels. This gives countably many specifications of the inner
cuts visible in **both** windows.

For each panel specification fix the labels of the cuts
by those extrema, breaking ties to the left.
On the left window consider the event
that a specified nonterminal triple wins strictly against
all different challengers. For the initial triple instead
ask that there exist a rational initial endpoint in a given
open rational neighbourhood, in its strip and giving a first
width in $(1,2)$, for which that triple wins strictly.
Use the corresponding event on the right window for the
last triple. These are separate Borel tests, by the compact
challenger checks in the original proof. Each depends only
on its own increment marginal.

We claim that each test holds at the cut specification of
the passing list, using any stated neighbourhood containing
the corresponding endpoint. Apply the
[countable line argument](#changing-the-data-on-a-countable-family-of-lines)
on the test's window. Indeed the event can be attained for
all sufficiently small positive perturbations along a single
rational piecewise linear direction in that window. Use a
direction with derivative close in $L^1$ to the fitted step
function on the triple, bounded as in the original proof.
All specified extrema stay at exactly the original points
under small Lipschitz perturbations, by sharp contact nearby
and uniqueness on the rest of each panel. For nearby different
challengers the strict single-cut decrease applies one cut at
a time, uniformly over small perturbations and small changes
in a terminal endpoint. This uses the nonzero jumps and
sharp contact with both adjacent widths above one. For far
challengers, including all two-bin proposals, the derivative
test with the fitted step function makes the wins strict at
the original endpoints. For any such fixed perturbation this
persists on moving a terminal endpoint sufficiently little
by compactness. A rational choice is possible even from
width two, by moving the initial endpoint right or the
final endpoint left. There is room because $x_0\le-5$
or $x_m\ge5$ on the corresponding side.

Thus no test required by a passing list fails outside a
countable union of null sets for the two marginals. The two endpoint choices combine
because no triple uses both endpoints and the inner cuts
are unchanged. This includes equality at $-5$ or $5$.
The resulting strict approximants give continuity at the
original path. Indeed for any uniformly convergent perturbation
maximise over the internal cuts in a small closed box as in
[the grid argument](#passing-to-the-grids), now without the
grid constraint. The maximisers converge to the given strict
approximant by uniqueness, and pass eventually by compactness
of the challenger sets. This proves the upper limit inequality,
and lower semicontinuity gives the reverse.

For $H<12$ take any law in $\mathcal P_H$ and stretch it
by factors $a\downarrow1$ as in the binary comparison.
On cells of length $h=12/n$ with $2h<(a-1)H$, round each
increment divided by $\sqrt h$ down to a multiple of $1/n$.
Refill independently from the Brownian law in each cell
conditioned on its rounded increment. The result is absolutely
continuous as a countable mixture of conditional product laws.
Every interval of length at most $H$ is covered by whole
cells of total length below $aH$, so has its exact Brownian
increment law. As $a\downarrow1$ the filled paths converge
in probability uniformly to the original path. Endpoint errors
sum to at most $\sqrt h$, while both stretched and filled
laws have tight moduli of continuity. By the continuity
just proved and the uniform second-moment bound, the mean
cost converges to the original mean. This gives $M_{\rm ac}=M$.
At $12$ the equality is immediate. The conclusions follow
from the two comparisons above and the one-sided continuity
statements.

#### Every shorter observation length has a strict cost

**Theorem (Paper).** Fix $d>0$ and price zero. For every
$0<H<12$ there is a law $\nu\in\mathcal P_H$ with density
between $1/2$ and $3/2$ relative to Brownian law $\mu$ such that
$$
 \int U\,d\nu<\int U\,d\mu,\qquad
 U=Q_{23},\ Z_{6d,d},\ Z^{\rm ex}_{6d,d}.
$$
The same law works for all three choices. At $d=1.9$ in particular,
$M_{\rm ac}(H)<E V$. Even the best almost sure additive bound
using intervals of length at most $H$ leaves a strict gap.
There is no uniform gap as $H$ increases to twelve, by left
continuity of $M$. This gives no useful lower estimate on
the gap at a specified length and need not prevent a
certificate above $r_*$. An independent AI agent checked the
proof. No human has read this.

**Two candidate lists.** In floor units write
$T=d^{3/2}$, $b=d^2/12$, $Y(t)=Tt^2/2+B(t)$.
Take $0<p<1/10$ so small that $12-6p>H$. Set
$$
 y=-4+p,\qquad a=-6+3p,\qquad L=y-a=2-2p.
$$
Use the left list $a,y,y+1,\ldots,y+8$ and its reflection.
These have nine bins. Their central bins are all of unit
width. We construct four noise paths, each having noise
height zero at $y+i$ and $-y-i$ for $0\le i\le8$.
Either list, when admissible, therefore costs $b$.

Choose disjoint closed panels around $a,-a$ at distance
greater than $H$, lying strictly inside $[y-2,y-1]$ and
its reflection. On the left, in the bad case prescribe
$$
 B(y-v)=-T v(v+1)/2,\qquad 1\le v\le2 .
$$
Thus $Y$ lies on the extension of the chord from $y$ to
$y+1$ there. In the good case change only the interior of
the panel to give $B(a)=-T$, using a continuous bump.
Use the reflected prescription independently on the right.
The panels may be arbitrarily small. All paths can be
anchored at $-6$ since adding a constant has no effect.

**The common interior.** Work on $[a+1,-a-1]$, which lies
strictly between the two prescribed intervals. Extend by
linear interpolation on unused gaps. On the common interior
use the sum of the following terms.

* Put a small nonnegative cusp immediately to the left of
  $y$, equal to $\lambda(y-t)^{1/4}$ near $y$, tapering to
  zero within distance $p/2$. Add its reflection on the right.
* Add $\epsilon w$ where $w$ is a fixed Hölder-$1/3$ path
  vanishing at the eighteen specified points and the ends
  of the common interior. At all eighteen points it oscillates
  above and below every line through its value arbitrarily
  close on either side.

Also require that the heights of $w$ at $-1,0,1$ are not
all equal, and for every $s\in(0,1)$ except $p,1-p$ the
four heights at $s-2,s-1,s,s+1$ are not all equal.
Such a path exists by taking independent Brownian bridges
pinned at zero on consecutive gaps. For the last assertion,
on compact phase intervals avoiding $p,1-p$ the four points
lie in distinct gaps and the independent normal heights have
variances bounded below. Their three successive differences
have uniformly bounded density. Use the
[mesh argument for pinned paths](#which-very-cheap-lists-pass-both-tests)
with Hölder exponent $2/5$ before retaining exponent $1/3$.
The other assertions follow from fixed-time oscillation on
each side of the pinned points and the density at integer
positions.

**A good panel makes its list optimal.** Consider the left
list at its fixed ends with the good choice on the left.
Every possible interior cut lies in $[a+1,y+7]$, away from
the right cusp and both prescribed endpoint intervals.
First set $\lambda=\epsilon=0$ in the common interior.
Divide the fixed-end score by $T^2$ and remove common
terms. For a list of $k\le9$ bins with first width $l$
the score is
$$
 1/l+l-\sum_i l_i^3/12
 \ \le\ J(l)-(8+L)/4+(k-1)/6,\qquad
 J(l)=1/l+5l/4-l^3/12 .
$$
Indeed only the first endpoint has nonzero noise, and
$v^3\ge3v-2$ for each later width. Equality holds for
the proposed list. On $[1,\infty)$ the derivative
$(l^2-1)(4-l^2)/(4l^2)$ of $J$ changes sign at two.
For $k\le8$ even $J(2)-J(1)=1/6$ cannot compensate for
the loss of a bin since $L>1$. For $k=9$ we have $l\le L<2$,
with equality in length forcing the proposed list.
So the optimum is unique.

We verify that the two small perturbations preserve uniqueness.
In a nine-bin challenger write $\delta=L-l$. The first inner
cut moves left by $\delta$ and all later cuts move left by at
most $\delta$, since the eight later widths are at least one.
In the score before division by $T^2$ the derivative with
respect to the noise at the first inner cut, at the proposed
list with unperturbed heights, is
$$
 T(2/L-L-1)<0 .
$$
Thus for small displacements and small height perturbations
this derivative is at most $-c$ with $c>0$, and the other
height derivatives are uniformly bounded. Choose a fixed
small displacement range where the cusp formula applies at
the first cut and no other cut meets a cusp. By compactness
the strict gap outside this range and for all smaller counts
survives sufficiently small $\lambda,\epsilon$. Fix such a
positive $\lambda$. In the small range, adding the cusp costs
the challenger at least $c\lambda\delta^{1/4}$ in score, while
adding $\epsilon w$ can recover at most
$C\epsilon\delta^{1/3}$ by the pinned heights. Take $\epsilon$
positive and sufficiently small for both lists. This proves
uniqueness in the good case. Hence nearby paths have exact
winning lists at those ends of cost arbitrarily close to $b$,
by compactness and continuity. Their widths are below two
for sufficiently close paths.

**Two bad panels rule out the floor.** Suppose a list passing
both triple tests has cost $b$. All bins of positive central
overlap must have width one with equal noise heights at their
ends. The restrictions on $w$ leave only the phases $p,1-p$.
For phase $p$, the cuts must continue at unit spacing to $y$
on the left. Indeed if the next outward bin has slack, moving
the shared cut a little to the left improves the two incident
bins by oscillation there. For unequal fitted slopes use the
linear term of the gain, and for equal slopes move off the
common chord. This is also a three-bin improvement. All shared
cuts needed here lie away from the cusps. This is the same
[propagation argument](#which-very-cheap-lists-pass-both-tests)
as for the pinned law.

As $y>-4$ there must be another bin on the left, with outside
cut in $[y-2,y-1]$. Its data slope equals the slope on
$[y,y+1]$ by the bad prescription. Merge the two bins, then
move the split at $y+1$ slightly left. This is feasible and
strictly improves the triple by oscillation at $y+1$.
Reflection excludes the other phase. Thus $Q_{23}>b$ by
compactness. Every relaxed winner in (W) passes the triple
tests, since an improving replacement could be made with
slack by mixing widths, except for a frozen triple of unit
bins. Consequently $b\le Q_{23}\le Z_{6d,d}\le Z^{\rm ex}_{6d,d}$.

**Changing the joint law.** Use index 1 for a bad panel and
0 for a good one. Write $w_{ij}$ for the resulting four paths.
By lower semicontinuity of $Q_{23}$ choose
$e>0$ so $Q_{23}>b+3e$ near $w_{11}$. Around
the other three paths take neighbourhoods where
$Z^{\rm ex}_{6d,d}<b+e$. Take independent Brownian
increment paths on the panels and their complementary pieces.
Choose open balls $A_i,B_j$ around the corresponding increments
on the two panels and a common product $C$ of balls on all
other pieces, sufficiently small that concatenation puts every
$A_i B_j C$ into its stated neighbourhood. Each has positive
probability. With $a_i=1_{A_i}/\mu(A_i)$ and
$b_j=1_{B_j}/\mu(B_j)$ take the density
$$
 1-\delta\,1_C(a_1-a_0)(b_1-b_0)
$$
for sufficiently small $\delta>0$. This stays between $1/2$
and $3/2$ and preserves the law on every eligible interval,
since such an interval misses at least one panel. For each
statistic $U$, its conditional means on the four products
satisfy $U_{11}+U_{00}>U_{01}+U_{10}$. Hence the perturbation
strictly reduces all three expectations.

#### Choosing signs after seeing a Brownian period

**Proposition (Paper).** In floor units take $P=13/8$, $H=3/2$,
$d=1.9$ and zero price. For a finite sum $F$ of integrable
functions of increments on deterministic intervals of length
at most $H$, there is a strict improvement over the upper
bound from repeating a Brownian path with alternating signs.
The strict improvement by itself need not cross $r_*$.
An independent AI agent checked the proof. No human has read this.

Here are the two versions. Write $Q=Q_{23}$ in cost units and
$Q^+(B)=\limsup_{B'\to B}Q(B')$ in uniform norm, including the
path itself. Let $X$ be Brownian motion on one period. Starting
at $-6$, fill $[-6,6]$ by copying the increments of $X$ with
sign $(-1)^j$ on period $j=0,\ldots,7$, stopping at $6$.
Call the result $A_X$. Split $X$ into thirteen blocks of length
$1/8$. Mark the block with largest absolute increment. For
$\sigma\in\{-1,1\}^8$, multiply the increments of the marked
block on each copy by the further sign $\sigma_j$, and denote
the resulting continuous path by $A_X^\sigma$. Define
$$
 L(U)=E_X\min_\sigma\tfrac12
 \left[U(A_X^\sigma)+U(A_X^{-\sigma})\right].
$$
Then
$$
 \begin{array}{ll}
 F\le Q\text{ on every path} &\Longrightarrow
 E F\le L(Q)<E Q(A_X),\\
 F\le Q\text{ almost surely} &\Longrightarrow
 E F\le L(Q^+)<E Q^+(A_X).
 \end{array}
$$

**Why selection is allowed.** Negating all increments on the
marked block preserves the law of $X$ and its mark. Indeed
every fixed block reflection preserves Brownian law and the
event on which that block is marked. Hence using the constant
signs already gives the original expectation. On each realised
$X$ choose a minimising sign vector measurably and toss one
fair coin between it and its negative. Every interval of length
at most $H$ sees increments from at most one marked copy, since
the gap between copies is $P-1/8=H$. Conditional on $X$ the
interval therefore sees the very same pair of possibilities
as with the two constant signs, each with probability $1/2$.
Unconditionally its increment law is Brownian, since on the
original alternating path it uses disjoint portions of $X$. This proves the
weak inequalities for every-path bounds. The same construction
works with any $P>H$ and a fixed finite partition of the period
into blocks of length at most $P-H$, using any marking rule
invariant under reflection on the selected block.

For almost-sure bounds, first dilate the resulting law in time by
$1+\epsilon$ about zero, multiplying heights by
$\sqrt{1+\epsilon}$ and anchoring at $-6$. The local Brownian
property now holds to $(1+\epsilon)H$. Take a mesh of width less
than $\epsilon H/2$, so even the union of cells hit by a test
interval lies in that range. Mix the mesh increments with fresh
independent Brownian increments with respective factors
$\sqrt{1-\epsilon^2},\epsilon$, then fill independent bridges.
Each test retains its law and the full law is absolutely
continuous by the nonsingular fresh density. Use a single fresh
Brownian path for the increments and bridge residuals as the
mesh shrinks. The paths converge uniformly almost surely, with
suprema bounded by a fixed multiple of the fresh Brownian
supremum and the supremum of $X$.
The bound $Q\le4b+\operatorname{osc}(B)^2/d$ gives domination.
Taking upper limits proves the claim with $Q^+$.

**A strict gain.** Take a pulse of height $R=2.5$ at
$\tau=1/2000$ with half-width $\eta=1/10000$, linear on each
side and zero elsewhere. Place a copy at each $\tau+jP$ in
the horizon. The copy at $\tau$ lies strictly inside one block
because zero is a block boundary. Consider four paths, with
pulse signs alternating in either order or all the same in
either order. Write $T=d^{3/2}$ and $A=T^2/12$.

On the all-positive path, unit cuts at $\tau+1/16+i$,
$-5\le i\le4$, avoid the pulses. Thus $Q^+=b$.
On the all-negative path, take seven cuts at the pulse centres
$\tau+jP$, $-3\le j\le3$. Then $Q^+\le bP^2<0.795$.
Indeed in each case shift the noise vertically to be zero at
all cuts and between zero and $R$ elsewhere. In the chord score
with fixed-end terms removed, each bin of width $l$ with noise
heights $x,y$ contributes
$$
 (y-x)^2/l-A l^3-Tl(x+y)\le-A l^3
$$
since $R<T$ and $l\ge1$. Equal widths maximise the deterministic
part uniquely at a fixed count. Two-bin challengers to each triple
lose strictly. On nearby paths keep the unit lattice in the
first case. In the second case maximise over six bins at the
given outer endpoints with widths at least one. By compactness
and uniqueness these widths tend to $P$, hence stay below two.
This gives the three-bin comparisons by optimality and keeps
the strict two-bin wins by compactness.

It remains to prove $Q>0.8$ when the central pulse is negative.
The opposite alternating path has $Q\ge b$. These bounds persist
in the required directions on a sufficiently small uniform
neighbourhood, by lower semicontinuity of $Q$ and upper
semicontinuity of $Q^+$. Thus the two constant signs are strictly
worse together than the two choices giving pulses all of one
sign. This occurs with positive probability for $X$. Start with
the pulse on its marked phase and zero elsewhere. Give that
block a sufficiently small nonzero net increment by adding a
short ramp and continuing at the new level. A whole open ball
now has that mark and gives the strict gain, by continuity of
copying with fixed signs and full Brownian support.

**The negative central pulse.** Suppose a passing list costs at
most $0.8$. Translate the time origin to $\tau$, leaving the
cost window shifted accordingly. Choose a bin $[-s,t]$ covering
zero, of length $l=s+t$, with neighbouring widths $p,q$.
Write $a,c$ for the noise values at $-p-s,t+q$. We show that
splitting these three bins into two at zero beats them. The
split is feasible since $p+s,t+q\ge1$.

If an old inner height is negative, say $-z$ at $-s$, then
$s\le\eta$. Its two neighbours have nonnegative heights and
the two incident bins cover at least $2-\tau-\eta$ of the cost
window. Each incident bin of width $w$ costs at least
$(A w^2+z^2/w^2)/(2d)\ge\sqrt A z/d$ per unit of overlap.
Thus $z\le0.8d/((2-\tau-\eta)\sqrt A)<1.01$.
The same bound applies on the other side.

Replacing a positive old inner height by zero can only raise
the old score for this comparison. To see this at $-s$,
$s\ge P-\eta$, hence $l\ge P-\eta$. Dividing the score gain
from using the positive height instead of zero by that height
gives at most
$$
 R(1/p+1/l)+2R\,1_{\{a<0\}}/p+2.02/l-T(p+l).
$$
If $a<0$ then $p\ge P-2\eta$. The display is negative both with
this bound when $a<0$ and with $p\ge1$ otherwise. The case
at $t$ is symmetric. Both inner heights cannot be positive.

With zero inner heights, the score advantage of the split is
$$
 \begin{aligned}
 D={}&TR(p+q+l)-3A\big[p s(p+s)+q t(q+t)-lst\big]\\
    &+G(p,s,a)+G(q,t,c),\\
 G(r,u,h)={}&(R+h)^2/(r+u)-h^2/r-Tuh.
 \end{aligned}
$$
Both $G$ terms are nonnegative. By concavity in $h$ it suffices
to check zero and the extreme of the relevant sign. For a
negative height one has $r+u\ge2P-\eta$, hence
$G(r,u,-R)\ge TR(2P-\eta-2)-R^2>0$. For a positive height,
$r+u\le4<3P-\eta$ forces $r+u\le P+\eta$, so
$G(r,u,R)\ge4R^2/(P+\eta)-R^2-TR(P+\eta-1)>0$.
Also
$$
 p s(p+s)+q t(q+t)\le4\max(p+s,q+t)\le16(p+q+l)/5.
$$
This gives $D\ge (TR-0.8T^2)(p+q+l)>0$, settling the case
without a negative inner height.

Finally take the negative inner height $-z$ at $-s$, reversing
sides if needed. Then $a\ge0$. The additional old score is
$$
 z^2(1/p+1/l)+2za/p+Tz(p+l).
$$
Here $G(p,s,a)-2za/p\ge R^2/(p+s)$ since
$(2R-2z)/p-(2R+a)s/(p(p+s))-Ts>0$. Using $s\le\eta$, $t\le l$
and the arithmetic-geometric mean inequality for
$T(R-z)(p+s)+R^2/(p+s)$, the new advantage is at least
$$
 \begin{aligned}
 &2R\sqrt{T(R-z)}-TR\eta-6A\eta(2+\eta)\\
 &\qquad+TR(q+l)-3Aql(q+l)-2z^2-Tzl.
 \end{aligned}
$$
The first line exceeds $9.86$. The second exceeds $-8.60$ by
substituting $z=1.01$ and checking $q,l\in\{1,2\}$ by separate
concavity, using $2.618<T<2.620$. This proves the strict win
and the claimed improvement.

**Full scores (Paper).** Both conclusions remain true replacing $Q$
throughout by either $Z_{6d,d}$ or $Z^{\rm ex}_{6d,d}$ from
[the unknown-endpoint window](#finite-windows-with-unknown-endpoints).
The measurable infima there have the same oscillation bound,
using an exact fixed-end winner split at any width above two.
An independent AI agent checked the proof. No human has read this.
The lower estimates on the alternating paths already follow
from $Q_{23}\le Z_{6d,d}\le Z^{\rm ex}_{6d,d}$.

For the upper estimates the two proposed lists are unique
full-score winners at their respective fixed endpoints. For
the all-positive pulses, at most nine bins are possible, so
the deterministic comparison suffices. For the all-negative
pulses the same argument treats up to six bins on the span
$6P$. With more bins, some two consecutive cuts must both be
off the pulses. Indeed otherwise successive cuts on pulses,
including the two fixed endpoints, delimit at most two bins.
If their pulse centres are only one period apart they delimit
just one bin since $P+2\eta<2$. Distinct cuts on pulses use
distinct pulses. Summing gives at most six bins. But an edge
with both shifted heights equal to $R$ loses at least $2TR>13$
in addition to its deterministic cost in the score. The
possible gain in the deterministic part over the whole span is
at most $6PA(P^2-1)<10$, since each width is at least one.
At fixed endpoints the feasible lists form a compact set over
finitely many counts. On nearby paths the exact winners thus
converge to the indicated lists, with widths below two,
giving the required upper limits.

**Simulation.** [The lattice check](../sim/homogeneous/local-antiphase.cpp)
uses the same $P,H$ on the $m=8$ grid. Restrict the minimum
to eight sign vectors and their complements. Start with three
positive multipliers, allow any choices on copies $3,4,5$ and
repeat the last choice on copies $6,7$. To break score ties,
add the same independent walk times $10^{-6}$ throughout a
trial, leaving the variance factor $1+10^{-12}$ uncorrected.
The mean of the two constant choices was $0.779826$ over
384 trials. The mean after selection was $0.728130$,
a paired reduction of $0.051696$ with descriptive standard
error $0.006629$. These are lattice diagnostics without
a continuous error bound or confidence claim. No human has read this.

#### Trying the pooled loss against unknown endpoints

**Proposition (Paper).** At zero price use the lists passing
[both triple tests](#testing-every-triple) in the radius-six
window. At $a\in[-d,d]$ evaluate the [lowest-cut test](knot-stein.md#a-local-test-using-the-lowest-selected-cut)
$r_{2d}(a)$ on that list in original units. For each interior
cut $x_i$ let $X_i$ be the left fitted height minus the right
one, with incident lengths $l_i,l_{i+1}$. Put
$$
 F=\frac1{2d}\left(\int_{-d}^d r_{2d}(a)\,da+
       \sum_{|x_i|<d,\ X_i>0}(1+l_i l_{i+1}X_i/2)\right).
$$
If $C_d$ is the original central loss of the same list, then
for each fixed $0\le z\le1$,
$$
 R(d,0)\ge E\min_{\rm passing\ lists}[(1-z) C_d+z F].
$$
This proof has had no independent AI review. No human has read this.

Indeed translate the window to each centre at least $6d$
from the two ends of a finite fit and restrict the actual
winner to the cuts in that window. It gives a passing list.
The short search uses only cuts within $3d$ of the centre.
Subtracting the linear term from the translation of the signal
preserves both the search and the drops in fitted height.
Integrating over centres counts each contribution to either
the original loss or (LC) with weight at most one. Take
expectations, divide by $L$ and let $L$ tend to infinity.
The weight $z$ must be fixed in this argument, since (LC)
holds in expectation. The minimum exists and is measurable.
The integral is continuous in the path and cuts by bounded
convergence away from finitely many slopes of ties and window
entries. Each jump charge is lower semicontinuous, since both
inequalities in its test are strict. Use compactness of the
cut simplices and the closed score conditions.

**Four consecutive cuts suffice.** For $a$ between $j$ and $k$
in the triple of bins with cuts $i,j,k,l$, all other cuts
are more than $2d$ away apart from endpoints of measure zero.
To integrate over this bin, break at $i+2d$ and $l-2d$ if
interior. On each piece the set of eligible cuts is fixed.
For each such cut, intersect the piece with the linear
inequalities in $a$ for that cut to attain the minimum.
Integrate its squared distance over the resulting interval.
Add any drop charge at $j$. Each bin meeting the central
interval in positive length has both neighbours. Thus the
existing recursion on triples can assign this cost to the
middle bin without keeping an extra cut.

**Diagnostic (Simulation).** At $d=1.9$ the original loss gave
the largest sample mean of the five weights on the first three of the
[existing grid samples](#testing-three-consecutive-bins-against-two-on-the-lattice).
On the finest grid the quarter weight led by 0.001562,
less than half the standard error of the paired difference
(0.003597). The replay also prints paired differences from
the original loss at the quarter and full weights.
The mean at $z=1$ trailed $z=0$ but exceeded $r_*$ on all four. These
samples give no continuum error bound or confidence claim.
No human has read this.

| Steps per floor | Paths | $z=0$ | $1/4$ | $1/2$ | $3/4$ | $1$ | SE at $1$ |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 8 | 1024 | 0.879664 | 0.877605 | 0.873190 | 0.866722 | 0.857750 | 0.015100 |
| 16 | 1024 | 0.918256 | 0.916538 | 0.912274 | 0.905796 | 0.896767 | 0.016229 |
| 32 | 384 | 0.887851 | 0.886118 | 0.882010 | 0.874349 | 0.864497 | 0.025560 |
| 64 | 192 | 0.902021 | 0.903583 | 0.901721 | 0.896971 | 0.889633 | 0.036556 |

Build the [replay](../sim/homogeneous/local-pooling.cpp) in
the simulation directory with
~~~sh
g++ -O3 -std=c++17 local-pooling.cpp -o /tmp/local-pooling
/tmp/local-pooling --check
/tmp/local-pooling
~~~
The check compares all five weights on 500 small paths at one to
five steps per floor. It enumerates lists up to first entry into
the right strip, uses raw chord energies and integrates using every
cut in a list. Both the optimised and undefined behaviour sanitizer
builds passed. This checks the lattice algorithm only.

The main replay uses the unique best same-count triple on the grid for
each pair of outer cuts. It checks the original column against
the original recursion on every path, concavity in $z$, the
coverage of the slope intervals, and reflection on the first
five paths at each resolution.

### Cost of the direct calculation at radius six

**Proposition (Paper).** At $d=1.9$, $H=6d$, $u=d$, $\lambda=0$,
the Cartesian increment boxes in the [finite test](#a-finite-test-with-a-converse) face a size
obstruction. Take $m$ steps per floor, $h=d/m$. Suppose cut ordinates
are enclosed by cumulative interval addition, with the resulting
intervals used separately in the score and loss tests. In particular
these tests forget that two ordinates have the same uncertain prefix.
Even with exact cell probabilities and exact bridge probabilities,
a lower sum above $r_*$ needs more than
$$
 10^{-4}\left(\frac{2m\sqrt{2\pi h}}{14}\right)^{2m}
 \tag{B6}
$$
disjoint increment boxes. This exceeds $10^{24}$ at $m=32$ and
$10^{72}$ at $m=64$. The conclusion allows credit for $d^2/12$ on
every omitted path. It concerns this particular interval implementation.
It imposes no such count on methods retaining dependence or aggregating
many boxes at once. This argument awaits independent review.
No human has read this.

**Proof.** Let $A$ be the sum of the widths of the increment intervals
on the first $2m$ steps, up to $-4d$. Write $D_j$ for the range of
$W$ on $[-jd,jd]$. On a path in the box each mesh ordinate from
$-4d$ onwards has an enclosure containing its actual value plus
the **same** interval $[-s,A-s]$, with $0\le s\le A$. This is the
uncertainty in the initial sum relative to its realised value.
If $D_4\le A$, all the enclosures on $[-4d,4d]$ thus contain one
common height. The same holds for the enclosing mesh cells.
The independent bounds must allow a horizontal noise path on this
whole interval, even when no such path belongs to the increment box.

Use endpoints $-4d,4d$ and the eight bins of width $d$. On horizontal
noise this list maximises the chord score since it minimises
$\sum l^3/12$ at fixed total length. Hence no strict rival can discard
it using these enclosures. Its central cost is just $b=d^2/12$.
So an improvement on $b$ requires either $D_4>14$ or a box with
$A<14$.

Let $M$ be the number of boxes. The latter case has probability at
most
$$
 M\left(\frac{14}{2m\sqrt{2\pi h}}\right)^{2m}
$$
by bounding the first $2m$ densities at zero and using the
arithmetic-geometric mean inequality. The improvement on any path is
at most $d^2/4+D_3^2/d^2$, since all bins contributing positive length
to the central cost lie in $[-3d,3d]$.

For the Brownian range $D$ in time $T$, the maximum rise is the
supremum of Brownian motion reflected at its running minimum, hence
has the law of $\sup_{s\le T}|W(s)|$ by Lévy's identity. The same
holds for the maximum fall. Reflection and a union bound give
$P(D>x)\le8\overline\Phi(x/\sqrt T)$ and integration gives
$E D^4\le 12T^2$. Thus
$$
 \left\|d^2/4+D_3^2/d^2\right\|_2
 \le d^2/4+6\sqrt{12}/d < 12,
 \qquad P(D_4>14)<0.0015 .
$$
For the last inequality use Mills' bound
$8\sqrt{8d}\exp(-14^2/(16d))/(14\sqrt{2\pi})$.
If $M$ were at most (B6), Cauchy–Schwarz would bound the entire
lower sum by $b+12\sqrt{0.0015+0.0001}<0.781<r_*$.
The decimal comparisons follow with $\pi>3.14$ and the degree 16
lower Taylor sum for the positive exponential in the denominator.

### A limitation even with exact optimisation inside each box

**Proposition (Paper).** Keep the same radius, floor, price and test
interval. For each $m$ take at most $M_m$ disjoint Cartesian boxes in
the $12m$ independent increments. On each box, possibly restricted by
a positive bridge tube as in the finite test, credit any constant lower
bound valid almost surely for $Z_{6d,d}$. Credit $b=d^2/12$ elsewhere.
If $\log M_m=o(m\log m)$ the upper limit of the resulting lower sums
is at most $b$. This includes $M_m=C^m$ for any fixed $C$. The argument
allows the exact essential infimum on each event. It awaits independent
review. No human has read this.

**Proof.** First, for any $\epsilon>0$ there is $\rho>0$ such that
$Z_{6d,d}\le b+\epsilon$ whenever the noise stays within $\rho$ of
a constant on $[-4d,4d]$. With these two endpoints the eight-bin
equal list is the only feasible list of that count. At constant noise
it beats all lists of at most seven bins by a positive margin by
strict convexity of the cube. Compactness and continuity keep this
margin positive under sufficiently small uniform perturbations.
Its central cost is at most $b+4\rho^2/d^2$.

Divide each floor in $[-4d,4d]$ into $J$ consecutive groups of mesh
steps, with sizes differing by at most one. Fix $J$ before sending
$m$ to infinity. Outside an event of arbitrarily small probability,
the oscillation of the observed path on every group is below
$\rho/4$, by choosing $J$ large enough and then taking $m\ge J$.
This follows from uniform continuity on the whole compact interval,
since group lengths are at most $2d/J$.

In a box where the increment sum interval of every group contains
zero, start with any such small-oscillation observation. Adjust its
increments within their intervals to give each group sum zero.
Within a group all changes can have the same sign, so every partial
sum changes by at most $\rho/4$. The resulting mesh path, linearly
interpolated, stays within $\rho/2$ of its value at $-4d$ over the
whole inner window. Even if these increments lie on a box boundary,
nearby interior increments and bridges sufficiently close to their
chords have positive conditional probability in every positive-mass
box and tube. Hence its credit cannot exceed $b+\epsilon$.

If instead some group of $n$ steps has strictly positive lower sum,
the realised increments on that group have total slack above their
lower endpoints below $\rho/4$ on the small-oscillation event.
The probability in this box of that event is bounded by
$$
 \frac{(\rho/4)^n}{n!(2\pi h)^{n/2}}
 =\exp\{-\tfrac12 n\log m+O_J(n)\}
$$
using the volume of the simplex and the maximum normal density.
A negative upper sum gives the same bound by reflection. Take boxes
closed up to null faces. A union bound over boxes and $8J$ groups
tends to zero since $n=m/J+O(1)$. All credits above $b$ are dominated
by the same square-integrable range bound used in (B6).
Cauchy–Schwarz, followed by letting the exceptional probability
and $\epsilon$ go to zero, proves the assertion.

In particular a finer grid for the **cuts** need not mean a finer
product of increment intervals. One can keep a coarser random mesh
and refine the cut search inside each of its cells, enclosing the
path by the same coarse chord and bridge tube throughout. The
[continuous score test](#a-score-test-on-continuous-paths)
also admits this separation.

#### What finite linear observations can certify

**Theorem (Paper).** At any $d>0$ and zero price in the
[radius-six window](#finite-windows-with-unknown-endpoints),
put $b=d^2/12$. Observe any finite collection of deterministic
Wiener integrals of the noise, including, for example, every value
on a given finite grid. Even for the **exact** fit,
$$
 \mathop{\rm ess\,inf}(Z^{\rm ex}_{6d,d}\mid\mathcal F)
 =\mathop{\rm ess\,inf}(Q_{23}\mid\mathcal F)=b
 \qquad\text{almost surely}.
$$
Here $\mathcal F$ is the observation field. One can additionally
reveal the entire path except on the following ten open intervals
in floor units, for any $0<\eta<1/4$,
$$
 (i,i+\eta),\qquad -5\le i\le4,\quad i\in\mathbb Z .
$$
The same conclusion holds for adaptively reading an almost surely
finite number of integrals from a fixed countable family,
where stopping and the next choice depend only on observations
already revealed. An independent AI agent checked the proof.
No human has read this.

Thus a pathwise lower bound using the linear data alone can never
improve on $b$, however fine the grid. Conditional **means** are
different. For example, an integration which charges for unlikely
bridge excursions, or observes [extrema](#integrating-rounded-extrema),
is outside this obstruction.

**Conditional support.** Use $B(-6)=0$ and write
$Y(x)=B(x)+Tx^2/2$ with $T=d^{3/2}$. Let $E$ be the space of
continuous perturbations vanishing off the ten intervals, with
the uniform norm. For almost every realised path $w$ the
conditional support contains $w+E_0$ for some fixed closed
subspace $E_0\subset E$ of codimension at most the number of
extra integrals.

Indeed the Gaussian observations span a closed linear space of
kernels in $L^2$ after taking closure. The conditional law is the
conditional mean plus the independent residual obtained by
orthogonal projection off $G$. This follows first for
finitely many path evaluations by Gaussian independence and
then on a countable dense set, using the continuous conditional
mean of the integrable path in the uniform norm. For any $f$
orthogonal to the observations, the residual support is invariant
under adding $\int_{-6}^{\,\cdot} f$. For nonzero $f$, split off
the independent normal coordinate along $f$ to see this. A draw
belongs to its conditional support almost surely. Without the
extra integrals the available shifts include all polygonal
functions in $E$, dense there. Intersecting the space of shifts
with the kernels of the extra observations costs at most one
dimension per integral, also after taking closure, since a closed
subspace plus a finite-dimensional space is closed. Take this
closure as $E_0$.

**Changing ten heights.** Fix such a $w$ and use the lattice
$x_i=i+\theta$, $-5\le i\le4$, for small $\theta>0$.
Prescribe the noise heights in order as
$$
 -L,\ L,\ -L,\ L,\ H,\ H,\ H,\ L,\ -L,\ L,
 \qquad H=\min w-2.
$$
First take $L$ large, then $\theta$ small. Use continuous convex
blends with the prescribed constants, attaining them at $x_i$
and changing the path only within $\theta/3$ of each $x_i$.
At fixed $L$ these perturbations are uniformly bounded and
converge pointwise to zero as $\theta\downarrow0$. They therefore
tend weakly to zero by the measure representation of continuous
linear functionals. To make the perturbations belong to $E_0$,
subtract a correction of vanishing norm. Indeed the quotient
$E/E_0$ is finite dimensional and one can choose representatives
of a basis supported on compact subsets of the open intervals
by density. Their linear combination cancelling the quotient
tends uniformly to zero and misses the ten blends for small
$\theta$. Call the resulting path $w'$.
Outside the seven blends of height $\pm L$, its values are
between $H$ and $\|w\|_\infty+1$.

**All competing counts.** The lattice is the sole nine-bin fit
between $x_{-5}$ and $x_4$. We claim that for sufficiently large
$L$ and then sufficiently small $\theta$ it strictly beats every
shorter list. Otherwise take $L\to\infty$ and $\theta\to0$ with
a competitor of at most eight bins tying or winning.
Call a competitor cut high if it belongs to one of the seven
outer blends, including the endpoints. There is at most one per
blend by the minimum width. For the upper comparison at fixed
cut positions replace each internal high noise value by one of
$\pm L$ maximising score, possible by convexity. Pass to a
subsequence with fixed incidence and signs and convergent cut
positions.

Divide scores by $L^2$. The lattice tends to $22$. With $k$
high cuts the competing limit is at most
$$
 (2k-2)+2(k-2)\le22.
$$
Indeed each incidence of a high cut gives one unit, except
that a high-high edge on the same side can earn two additional
units. There are at most $k-2$ such edges. A high-high edge
across the centre has limiting length at least four, earning at
most one unit in total.

Equality forces all seven high cuts in consecutive runs on
each side with alternating signs fixed by the endpoints. Each
inner end of a run must have a low neighbour at limiting distance
one. These are distinct cuts, exhausting the eight-bin budget.
At these two low cuts decreasing the noise to $H$ can only
increase the score for large $L$. Each is incident to a positive
high cut, so its score derivative with respect to its noise
value is negative of order $L$, the other edge contributing
only a bounded derivative.

This leaves the eight-bin competitor with the lattice heights,
omitting $x_0$. The seven exterior widths are $1+u_j$ with
$u_j\ge0$, and the middle width is $2-U$ with $U=\sum u_j\to0$.
Every position differs from its lattice site by at most $U$,
by summing from the nearer fixed end. Relative to the same
eight bins on the lattice, the denominators alone on the
exterior edges lose at least $cL^2 U$ for some $c>0$, since
each exterior noise difference has magnitude at least $L-|H|$.
Shifting the signal ordinates changes the score by $O(LU)$,
and changing the central denominator costs at most $O(U)$.
So the competitor scores at most the eight-bin lattice score.
This loses exactly $T^2/2$ to the original lattice by merging
the two central unit bins. This proves the claim.

**Central cost.** Only a length $\theta$ of the left exterior
bin meets $[-1,1]$. Thus the exact lattice cost is
$$
 b+\theta(L-H)^2/(2d).
$$
At fixed large $L$ this can be made arbitrarily close to $b$.
Strict victory persists on an open uniform neighbourhood by
compactness of the shorter lists. So each prescribed positive
tolerance above $b$ is attained with positive conditional
probability. Use $b\le Q_{23}\le Z^{\rm ex}_{6d,d}$.
Finally, for adaptive choices split according to the countably
many possible finite sequences of queries. Each stopping event
is measurable in the corresponding fixed observations, giving
the same conclusion there.

### A score test on continuous paths

**Proposition (Paper).** At the same setting there is a convergent
lower bound that uses only the mesh increments from the first cut's
cell through the second cut's cell in each edge bound. It requires
no enumeration of candidate partitions.
It still needs integration over the noise. This proof awaits
independent review. No human has read this.

Use time coordinates starting at the left end of the window, so
the test interval runs from $5d$ to $7d$. The translation adds a
constant to the signal, harmless in score comparisons. Let $P$ be
a piecewise linear reference path on the mesh. For an increment box
we take the linear interpolation of the actual mesh observations.
For cuts $x,y$ use the edge reward
$$
 J(x,y)=\frac{(W(y)-W(x))^2}{l}-\frac{l^3}{12}
       +2\int_x^y P(z)\,dz-l(W(x)+W(y)),\qquad l=y-x.
$$
Indeed the uncentred chord score minus this reward equals
$$
 \int_x^y z^2\,dz+2yW(y)-2xW(x)-2\int_x^y P(z)\,dz .
$$
These terms cancel between paths with the same endpoints, including
when those endpoints vary within their cells.

Write $x=ih+r$, $y=jh+s$, $0\le r,s\le h$, and
$\Delta_i=P((i+1)h)-P(ih)$, using a dummy zero increment at the
final node. Write $v=W(x)-P(ih)$,
$w=W(y)-P(jh)$ and $D=\sum_{q=i}^{j-1}\Delta_q$.
The last two terms of $J$ are exactly
$$
 h\sum_{q=i}^{j-1}(i+j-1-2q)\Delta_q
 +(r+s)D+(s^2\Delta_j-r^2\Delta_i)/h-l(v+w).
$$
This follows by integrating each linear piece. The squared increment
in the first term is $(D+w-v)^2$. For the interpolation of
actual observations set the offset and relative noise at a fixed
mesh node to zero. Within a cell use
$\min(0,\Delta_i)-\eta\le v\le\max(0,\Delta_i)+\eta$
on the bridge tube. All terms now have interval bounds independent
of any uncertainty strictly to the left of $i$.

For an integer rate $q>0$ and cap $K$ use the following two longest
path calculations.

* For every pair of endpoint cells take a **lower** score bound on
  the best challenger with these same endpoints. Use interior mesh
  nodes and require gaps strictly above $d$ throughout the endpoint
  cells. This uses index gap at least $m+2$ for the first edge
  (including a direct edge) and $m+1$ afterwards. Maximise sums
  of lower rewards.
* Assign candidate cuts to their floor indices. Widths in $[d,2d]$
  give index gaps in $[m,2m]$. Include both boundary strips, with
  index $12m$ a singleton. For each edge bound its contribution
  $|[x,y]\cap[5d,7d]|(c([x,y])-d^2/12)/(2d)$ from below by a
  nonnegative number. Use the minimum overlap, the lower length
  for the bias and the square of the least absolute increment
  divided by the square of the upper length for the noise. Round down after multiplying by $q$.
  For each start and each ending index keep the greatest sum of
  **upper** rewards at each total integer cost below $K$. A cheaper
  state with at least as much reward dominates since extensions use
  only the last index. Independent interval choices at a shared
  knot enlarge the candidate bounds, which is safe here.

Retain a cost if the upper score can reach the challenger lower
bound for its endpoint cells. Let $k$ be the least retained cost,
or $K$ if none survives. Then
$$
 Z_{6d,d}\ \ge\ d^2/12+k/q
$$
on the entire box and tube. Every actual candidate of smaller cost
would pass the score test, even under the relaxed convention.
With $m$ steps per floor the operation count per box is
$O(m^3(K+1))$ using prefix sums. For the two interval prefix sums
subtract like endpoints to sum the lower and upper values on a range.

For convergence at fixed radius with increment boxes, take $q,K/q\to\infty$. There
are at most twelve bins. For a sequence of surviving paths, limit
positions along a subsequence give feasible widths and endpoints,
and the score bounds converge to the corresponding rewards on the
fixed continuous path. This uses $o(1/m)$ increment box widths
and $\eta\to0$ as in the [finite test](#a-finite-test-with-a-converse).
Any strict improvement would be detected by the mesh challengers.
The cost rounding loses at most $12/q$. Thus the same lower-sum
argument applies. In particular one can start with $d^2/12$ on all
paths and add the weighted $k/q$ on disjoint events. The calculation
is polynomial **per box**. It gives no polynomial bound on the
number of boxes.

### Integrating over heights instead of increments

**Proposition (Paper).** With $n=12m$ Brownian steps, at most $32^n$
boxes in the **mesh heights** suffice for lower sums converging to
$E Z_{6d,d}$. Each box weight admits a calculation with polynomially
many rational operations in $n$ at the precision needed below. This
avoids the [count obstruction for independent increments](#a-limitation-even-with-exact-optimisation-inside-each-box).
The count is still exponential. This proof awaits independent review.
No human has read this.

Set the noise at the left endpoint to zero. Round the other heights
to the nearest multiple of $\sigma=\sqrt h$, writing their indices
as $z_i$, with $z_0=0$. To keep $\sigma$ rational it suffices to take
$m=190t^2$ for integer $t\to\infty$. Keep only index paths with
$\sum_i|z_i-z_{i-1}|\le3n$. Their number is at most
$2^n\binom{4n}n\le32^n$ by counting absolute increments and signs.
Their mass tends to one since each absolute index difference is at
most one plus the absolute standardised increment. Use the law of
large numbers in probability.

Use the interpolated rounded heights for $P$. At a fixed observation
the noise relative to $P$ is within $\sigma/2$. Between observations
allow $\sigma/2+\eta$, including the bridge tube about the actual
chord. One can subdivide each observed step into $p$ equal parts for
the score test, using $pm$ in place of $m$ and the same linear $P$.
In particular a fixed challenger node **between** observations still
needs the full error $\sigma/2+\eta$. The index and length rules
apply on the finer mesh. There are no extra random coordinates and
no extra bridge factors. The score and cost bounds converge as above
even with $p=1$, since the reference ordinates converge uniformly
to the path and the reference increments are known exactly.
Use, for example, $q=m$, $K=m^2$ and a shrinking tube with
$n e^{-2\eta^2/h}\to0$.

For the mass, write the actual mesh height as
$\sigma(z_i+e_i)$, with $e_0=0$ and $e_i\in[-1/2,1/2]$ for $i>0$.
The integrand with respect to $de_1\cdots de_n$ is
$$
 \prod_{i=1}^n\varphi(z_i-z_{i-1}+e_i-e_{i-1}).
$$
Replace each factor by a nonnegative polynomial lower bound of
relative error at most $2^{-n}$ on $[-3n-1,3n+1]$. Integrate one
coordinate at a time from the left. After each integration only a
univariate polynomial in the next error remains, with degree at most
that of a single factor. The total relative loss is at most $n2^{-n}$
even before summing over all boxes.

For example put $T=(3n+1)^2/2$. Use the odd Taylor sum for
$\exp(-x)$ through degree $s-1$ at $x=y^2/2$, where $s$ is even
and at least $8(T+n+1)$. The relative error is bounded by
$e^T(eT/s)^s<2^{-n-1}$ by the Taylor remainder and
$s!\ge(s/e)^s$. Multiply by a rational lower approximation of
$\varphi(0)$ accurate to the same relative precision. One may use
the alternating arctangent series in Machin's formula and bisection.
This proves the operation bound. Include the common bridge factor as
in the finite test. Weight rounding errors vanish even for the
indicated growing cap.

### Checks on paths with a central peak

**Computer-assisted.** The [integer checker](../sim/homogeneous/check-local-score.js)
gives two examples at $d=1.9$, $H=6d$, $u=d$ and zero price.
Take nominal noise equal to a tent of height $A$ at the origin in
the original coordinates, zero off $[-d/2,d/2]$ and linear on both
halves. Use $\eta=0.6$ about the actual chords and $q=K=100$.
In both cases the bounds cover all continuous paths in the event.
No independent review has been made. No human has read this.

* With $m=4$ and $A=10$, allow all 48 increments to vary by $0.1$
  each. The checker gives $k=82$, so $Z_{6d,d}>1.12$.
* With $m=2$ and $A=8$, allow all 24 observed heights to vary by
  $0.1$ each, starting at zero. For $p=1,2,3,4$ subdivisions of
  each observation step the checker gives $k=0,0,20,90$ respectively.
  Thus $Z_{6d,d}\ge b+0.90>1.20$ on this one event. It also checks
  that the event has probability at least $4\cdot10^{-75}$.

For the second weight $h=19/20$. Write the errors as $0.1 e_i$ with
$e_i$ uniform integration variables in $[-1,1]$ and $e_0=0$. If
$A_i$ is a nominal increment and $v_i=e_i-e_{i-1}$, the weight apart
from the bridges is
$$
 \left(\frac{0.2}{\sqrt{2\pi h}}\right)^{24}
 e^{-1280/19}\int\prod_i
 \exp\left(-\frac{20A_i v_i+v_i^2}{190}\right)\,d\mu ,
$$
where $\mu$ is product uniform probability and the two nonzero
$A_i$ are $8,-8$. The checker integrates the degree 15 lower Taylor
sums in the exponents by the recursion above. They are positive
since the arguments have absolute value below two and
$e^2 2^{16}/16!<e^{-2}$. For each bridge use the first three
terms of the alternating two-sided crossing probability, giving
survival at least
$1-2e^{-72/95}+2e^{-288/95}-2e^{-648/95}>0.1569$.
All these scalar bounds use rational Taylor estimates and
$\pi<3.141593$.

Run the checker with Node.js. It compares both recursions to
exhaustive path enumeration at $m=2$, checks flat noise and
repeats the second example with the score test removed. The last
check gives zero excess. Indeed the equal list with cuts at
half-integer multiples of $d$ has nominal noise zero at every
knot. On the entire second event this list has central cost at
most $b+(0.2/d)^2$.

### Bounding the joint minimum on a height box

**Proposition (Paper).** With the same [height boxes](#integrating-over-heights-instead-of-increments)
one can form converging lower sums for $E Q_2$, $E J$ and $E Q_{23}$
at zero price and $d=1.9$. For $m$ cut steps per floor, each box
uses $O(m^4)$ operations and $O(m^3)$ storage, independent of the
number of cost levels in the [whole-list calculation](#a-score-test-on-continuous-paths).
This proof has had no independent AI review. No human has read this.

Use the same edge scores and integer costs as in that calculation.
For each pair of moving endpoint cells $i,l$, compute two lower
bounds on challenger scores. One allows two bins. The other takes
the maximum for two or three bins. Use fixed interior grid nodes,
requiring index gaps at least $m+1$ for the first edge and $m$
thereafter. Indeed only the left endpoint can move towards the first
interior cut. Equality at the floor is allowed in the local tests.
If there is no such split, skip that comparison. To compute the
three-bin bound, tabulate the two-bin lower scores with the right
endpoint at a fixed grid node, then maximise over the last interior
node. This takes $O(m^3)$ operations.

Keep the cheapest prefix for each triple of cut cells $i,j,k$ of
its last two bins. Start with all two-bin prefixes starting in the
left strip. Append a bin ending at $l$, using gaps from $m$ through
$2m$ for all candidate edges. Reject the extension if the sum of
the three upper edge scores is below the challenger bound for $i,l$.
Use the two-bin bound for $Q_2,J$ and the combined bound for $Q_{23}$.
For $J,Q_{23}$ also check every newly formed pair, including the
initial pair, against two bins. Retain the minimum cost at $j,k,l$.
End in the right strip and use the same cost cap and conversion
$b+k/q$ as before. There are $O(m^3)$ states with $O(m)$ extensions
each. This gives the asserted operation and storage bounds.

Every actual passing list survives in its floor cells, possibly
represented by a cheaper prefix. All future tests depend only on
the last two bins. In particular, having different possible heights
at a shared cut in the separate edge bounds is safe. Conversely,
on shrinking boxes and tubes the edge bounds along any converging
sequence of cuts tend to the true scores and costs. If a limiting
triple lost to some replacement, that replacement could be made
strict by mixing with equal widths. With zero spare length the only
possible equal-count replacement is the original one. The same
reasoning applies to pairs. The strict replacement would be detected
on all fine grids by rounding its internal cuts. Thus any limit list
passes the continuous tests. Use the same cost rounding, truncation,
box masses and domination as in the whole-list calculation.

**Checks (Computer-assisted).** The [integer program](../sim/homogeneous/check-local-score.js)
compares the three recursions with exhaustive list and replacement
enumeration on small grids. There has been no independent review.
No human has read this.

* On the [deterministic crossing path](#when-the-two-tests-require-different-cuts)
  use 16 steps per floor and restrict **all** cuts to nodes. No
  extra step is needed for the first gap. The grid minimum for
  $Q_2$ lies in $[0.701529,0.701536]$, and both $J,Q_{23}$ give
  values in $[0.926740,0.926746]$. Many splits tie on the linear
  pieces, so use the raw rational scores with common denominator
  after scaling, keeping all ties. The checker rounds edge costs
  outwards to millionths with $2.618969<T<2.618970$. This checks
  the construction on a grid. The continuous crossing follows from
  the separate argument above.
* On the preceding height box with peak 8, divide each observation
  step into nine cut steps. At $q=K=100$ the lower bounds above $b$
  are respectively $0.17,0.18,0.81$. Hence the joint test alone
  certifies $Q_{23}>1.11$ there. The differences of the lower bounds
  do not estimate the differences of the minima.
* To separate the minima themselves, use the same height errors
  and bridge tube with a tent of height 40 on $[-d,d]$. Take 16
  cut steps per observation step and $q=100,K=20000$. The joint
  test gives $Q_{23}\ge b+128.32$. On the entire box
  $S<113.12$, so $Q_{23}-S>15.5$. This is a check on a rare event,
  far too small to establish the mean target.

Here is the upper bound on $S$. In floor units take the four bins
with cuts $-4,-2,0,2,4$ for $Q_2$. The rescaled peak height is
$L=40/\sqrt d\in(29,29.1)$. On either triple write
$r=(x-a)(b'-x)$ for a trial cut $x$ between the endpoints $a,b'$.
Thus $5\le r\le9$. Up to sign, the normalised two-bin contrast is
$$
 \sqrt{6/r}\,[L f(x)-Tr/2+\xi],\qquad
 f(x)=(1-|x|)_+,\quad T=d^{3/2},\quad |\xi|\le0.8/\sqrt d .
$$
The error allows $0.7$ at the cut and $0.1$ at the outer chord in
original units. We have $f(x)/\sqrt r\le1/\sqrt8$ by concavity
of $\sqrt r$ on each half of the tent. The absolute contrast is
therefore at most
$$
 \max\{\sqrt{3/4}\,L-\sqrt{15/2}\,T,\ 3\sqrt{3/2}\,T\}
       +\sqrt{6/5}\,0.8/\sqrt d <19.
$$
In the old triple the split of the two bins on one side of zero
has absolute contrast at least $L/2+2T-0.2/\sqrt d>19$. Since
squared contrasts add under successive splits, the triple wins.
For $Q_3$ use the rigid half-integer lattice. Looking only at
observation nodes gives
$$
 Q_2\le 4b+(40.2/(2d))^2,\qquad
 Q_3\le b+(20.2^2+0.2^2)/(2d^2).
$$

The wide box with its tubes has mass above $10^{-412}$. In the
height integral use independent uniform errors on $[-0.1,0.1]$
with initial error zero. Their differences have mean zero and
expected sum of squares below $0.16$. Four nominal increments
have magnitude 20. By Jensen the integral of the exponential factor
is at least $\exp(-(1600+0.16)/1.9)>e^{-843}$. Multiply by
$(0.08186\cdot0.1569)^{24}$ as in the preceding check.

### Certifying an upper bound on the same box

**Proposition (Paper).** At $d=1.9$ and zero price the same
[height boxes](#integrating-over-heights-instead-of-increments)
give converging upper sums for $E Q_{23}$ and for the probabilities
of all strict level crossings. On each box with $m$ fine
cells per floor the extra work is $O(m^3\log m)$ operations and
$O(m^2)$ storage. Combining with the lower sums gives a stopping
test at any prescribed positive absolute error. These bounds
do not estimate the number of boxes needed for a useful accuracy.
An independent AI agent checked the argument. No human has read this.

Use floor units with $T=d^{3/2}$ and
$V=2d(Q_{23}-d^2/12)$. To use dyadic mesh sizes in the height
calculation, work with the rescaled standard Brownian motion $B$
in these units, taking $m$ a power of four, $h=1/m$ and
$\sigma=\sqrt h$. Now $\sigma$ is rational and the product of
standard normal densities in the box integral is unchanged.

The distinction from certifying one fixed list matters. Requiring
a prescribed cut to win against arbitrarily close moves would
almost surely fail at a prescribed interior position with slack.
Here the cuts can move inside their specified cells.

**The certificate.** Take any coarser dyadic partition with $k\le m$
cells per floor and assign each cut one closed coarse cell. Require
the two outer cells to lie inside their strips and all choices from
consecutive cells to give widths in $[1,2]$. On every four successive
cells $A,B,C,D$ require the following. For each choice of the two
outside positions in $A,D$, some split with interior cuts in $B,C$
beats all two-bin replacements and all three-bin replacements with
at least one interior cut outside its assigned cell. The inside split
can depend on the outside positions and the triple.

For every path satisfying this certificate, fix the outside ends
of the whole list anywhere in their cells and maximise total score
over the product of the internal cells. A triple challenger remaining
in the cells cannot win by optimality. Any other challenger loses
to some split within the cells, so cannot win either. Therefore an
upper bound on the cost of all lists in the cells bounds $Q_{23}$
from above. Sum upper bounds on the individual bin costs.

**Computing the transitions.** Call the coarse index of a fine
cell its label. At a shared endpoint a grid node can use either
incident label, chosen consistently when computing the scores below.
For moving endpoints in fine cells $i,l$ form the following bounds.

* Let $L$ be the maximum lower score for three bins using two
  fixed inner grid nodes feasible for all endpoint choices.
* Let $U_2$ be an upper score for all two-bin splits. Use a moving
  inner fine cell. For three-bin splits use two moving inner fine
  cells $j,k'$ and group their upper scores by the ordered pair of
  labels of $j,k'$. Keep the largest upper score in each group.

Use the sum of edge bounds as in the lower calculation, reversing
their roles. For upper scores allow every fine-cell gap where some
width at least one is possible. For example divide the maximum
squared data difference by the minimum possible width clipped
below at one. For lower scores use the minimum squared difference
and maximum width. For the candidate costs bound the bias,
squared noise divided by squared width and central overlap
separately from above. Let all rounding errors tend to zero.
Use $-\infty$ for a missing maximum.

Certify the best group if $L$ is finite and exceeds $U_2$ and
the runner-up score from a different group. Indeed the split
attaining $L$ is covered by the upper scores of its own group,
so it belongs to the unique winning group. To certify a transition
for coarse outside cells $A,D$, require that every fine endpoint
pair in them certifies the same group $B,C$. This is sufficient
even when an outside competitor touches a shared boundary, since
its fine cells can be taken on the side outside the assigned cell
if it actually leaves that cell.

Only the best two **different** labels are needed when maximising
the first two upper edges over $j$ at fixed $i,k'$. Adding the
last edge leaves their order unchanged at fixed $k'$. Thus
maximising over $k'$ with the best two distinct ordered pairs of
labels suffices. The two-bin and fixed-node calculations also
take $O(m^3)$ operations. For each coarse endpoint pair there
is at most one certified transition. Join $(A,B,C)$ to $(B,C,D)$
only for these transitions, enforcing the width bounds. Keep the
cheapest upper cost from a start in the left strip to each vertex,
charging the first two bins at a start and then one per transition.
End in the right strip. There are $O(k^2)$ edges and incident
vertices, sortable in increasing order of the last cut. All tables
fit in $O(m^2)$ storage. Take the best certificate over the dyadic
choices of $k$.

**Convergence.** Take any
[strict approximant](#removing-the-tolerance-for-joint-triples)
on the actual path. All its internal cuts are sharp extrema of the
noise, so almost surely none lies on a dyadic boundary. Choose
coarse cells containing the cuts, keeping the two outside ones in
their strips. For sufficiently large $k$ all choices respect the
width bounds. For a triple, even moving its outside positions
slightly keeps the old two interior positions optimal with strict
wins against all different challengers. For nearby movements use
the uniform single-cut sharpness argument in
[the grid proof](#passing-to-the-grids), and for distant movements
and two-bin challengers use compactness and strictness. Fix such a
$k$. There is a positive uniform score margin to all two-bin
challengers and to three-bin challengers with an inner cut outside
the **interior** of its assigned cell, by compactness over the
outside positions.

For $m\to\infty$ on shrinking path enclosures the fixed-node lower
scores can use nodes tending to the two old cuts, since there is
uniform slack. All upper competitors in other groups have limits
of the prohibited kind along converging subsequences. The positive
margin therefore certifies the entire chain. Its cost bound can
be made arbitrarily close to the approximant's cost by choosing
$k$ large and then $m$ large. The margin persists on a sufficiently
small uniform ball of paths, so this also proves almost sure
continuity of the minimum under uniform path perturbations. The
lower limit follows by closedness of the tests and compactness.

For a strict crossing probability use the lower masses of boxes
certifying cost below the threshold and subtract their sum from
one. The bound converges by [absence of atoms](#strict-levels-also-converge).
For a mean, first cap the scaled excess at $H$. Integrate a lower
bound on $H$ minus the capped excess using the same lower masses,
giving zero credit without a certificate. Subtract from $H$ and
add a tail bound tending to zero. For instance
$V\le 6(T^2/12)+8\sup|B|^2$, since some passing list always exists.
Indeed the cost density in excess of the floor bias is bounded
by $3T^2/12+4\sup|B|^2$ on widths in $[1,2]$, and its integral
uses a central interval of length two.
Use its squared upper bound in expectation divided by $H$, bounding
the fourth moment of the supremum by reflection. First choose
$H$ for the desired tail error, then refine the boxes with this
cap fixed.

#### Bracketing individual paths

**Diagnostic (Simulation).** The
[upper checker](../sim/homogeneous/local-upper.hpp) uses the
[refined path enclosures](#refine-only-the-affordable-continuations)
at $d=1.9$, zero price. It tries the same certificate on a smaller
set of proposed chains. It can miss a chain at any resolution.
An independent AI agent checked the argument and replayed the
calculation. No human has read this.

For each cut use a closed rectangle in time and noise height
containing a witnessed path point. The allowed positions on the
actual continuous path form a nonempty compact set. Check that
every consecutive pair of time ranges enforces widths in $[1,2]$,
and keep both end ranges inside their strips. For each triple
with moving outside cuts, compare all two-bin replacements against
the split at the two internal witnesses. For three-bin replacements
use the following comparisons.

* If both new cuts leave their respective rectangles, use the two
  internal witnesses.
* If only one leaves, replace it with its witness keeping the other
  cut. This uses just the corresponding two bins.
* If neither leaves, the constrained maximum inside the rectangles
  already covers the replacement.

Use the [integer score bounds](#a-statistical-test-for-continuous-cuts)
with the challenger cells in the role of the list to be beaten.
Start with 16 cells per floor and subdivide unresolved cases
through 8192. A challenger cell that meets an old rectangle can
supply an inside cut. For the outside part, if its time range is
contained in the old one, take the portions of its height range
above or below the old height range, rounding out. Otherwise
allow the whole cell outside. Failure to resolve any required
comparison rejects the proposed triple. Thus maximising total
score over the allowed cuts gives some passing list, without
requiring every witness to be a winning cut.

Use as proposals the two extrema witnesses on each of 32 cells
per floor. Compute the best two and three bins at nominal values
and retain triples winning on this grid, joining on the two
shared bins. Floating point and tie choices here can discard
proposals. For internal cuts take time radii $1/k$ for
$k=128,256,512,1024,2048$ and enlarge the witness height radius
by $1/256$. Use a common $k$ on each chain, leaving the two
outer witnesses unchanged. On certified transitions minimise the
sum of upper bin costs by the same prefix recursion. For each bin
round the scaled excess density up in units of $2^{-17}$, using
the greatest width for bias, least width and greatest absolute
noise difference for noise. Then charge the greatest overlap
and round up again. The noise square uses 128 bits.

**A fixed-end fallback.** If no proposed chain succeeds, use
all lists with widths in $[1,2]$ between $-6,6$. Write $S$ for
total score and $V$ for scaled excess. A global score maximiser
over widths at least one can always be chosen with widths at
most two by splitting. It passes all tests. Thus for $\theta>0$
$$
 V(Q_{23})\le
 \frac{\max(S+\theta V)-\max S}{\theta}.
$$
For a lower bound on $\max S$ try both extrema witnesses in each
of 128 cells per floor. Nominate a high scoring chain with widths
certainly at least one, then use trial heights with the shared
endpoint errors charged once. A zero lower bound is always valid.

For the other maximum use $m=256$ cells per floor. Put $h=1/m$,
$A=T^2/12$ and let $L$ be linear interpolation of the quadratic
signal on the mesh. On each cell $z=Y-L$ lies between the lower
noise bound minus $\epsilon=3h^2/8$ and the upper bound, since
$0\le B-z\le Th^2/8$. Assign each original cut a cell. For a bin
of length $l$ let $\alpha$ bound the overlap fraction with
$[-1,1]$ over its two cells. Bound the bin's contribution by
$$
 \frac{(\Delta z+\Delta L)^2}{l}
 +\theta\alpha\left[A(l^3-l)+
                 \frac{(|\Delta z|+\epsilon)^2}{l}\right].
$$
For fixed cells this is jointly convex in times and $z$'s.
The last quotient is the maximum of two quadratic perspectives.
Round all times $x$ to $h\lfloor x/h+u\rfloor$ using **one**
uniform $u\in[0,1)$. Both width bounds are preserved, each
time stays within its cell and its mean is unchanged. By Jensen
some such rounding gives at least the original sum of majorants.
At any rounded endpoints $a,b$ the original cell pair admits
the common fraction bound
$$
 \alpha\le\min\left(1,
 \frac{|[a-h,b+h]\cap[-1,1]|}{b-a-2h}\right),
$$
where one may take $\alpha$ to be the exact maximum fraction
on the original cells before rounding. Thus use the right side
on each resulting edge.

At an internal grid node allow the smallest lower and largest
upper $z$ bounds from its incident cells. Maximising over these
two values suffices by convexity. Use the endpoint noise bounds
at the fixed ends, where $z=B$. Compute the maximum by a longest
path recursion, once for each $\theta=2^{-k}$, $0\le k\le5$.
This takes $O(m^2)$ work at upper resolution $m$.
Round $\epsilon$ up to height units and allow four more height
units in $|\Delta z+\Delta L|$ for the two signal values. Use
upper rounding in units $2^{-26}$, rounding the lower score down
from $2^{-41}$. The cubic bias numerator uses 128 bits. All
$|z|\le32$ on the retained enclosures, so each score is at most
$113^2$ and each cost at most $3.5+65^2$ before rounding. Twelve
terms and even the factor 32 after subtraction fit below $2^{50}$
in score units. Round the resulting $V$ up in units $2^{-17}$.
Only an unusable path has to fall back to the caps $32$ on $N$
and $48$ on $4V$.

Run `uv run oracle/sim/homogeneous/local-continuous.py --upper`
for the first 256 refined-seed paths, or append `--check` for the
first eight with undefined behaviour checks. The small checks
include equal thirds on flat noise on a span $27/8$ and rejection
when a deep central dip is possible. For the fallback check
$B(t)=t+6$, whose exact full winner has twelve unit bins by
Jensen, score $12+143T^2$ and $V=2$. Compare with the saved lower
credits on the same rows. All 256 paths were usable.

| Subset | Paths | Lower count sum | Upper count sum | Exact counts | Width at most two | Total width for capped $4V$, in units of $2^{-17}$ |
|:--|--:|--:|--:|--:|--:|--:|
| All | 256 | 2006 | 2681 | 83 | 178 | 96691028 |
| Local | 216 | 1664 | 2093 | 82 | 164 | 60413980 |
| Fallback | 40 | 342 | 588 | 1 | 14 | 36277048 |

The fixed-end calculation on the 40 paths without local chains
reduced their upper count sum from the trivial 1280 to 588.
The total bracket width dropped from 1367 levels to 675.
These are exploratory brackets on the same paths, without a
new confidence claim.

### A benchmark without the score

**Proposition (Computer-assisted).** Let $G$ average over $[-d,d]$
the cheapest density $c(I)$ among **all** bins $I$ of length in
$[d,2d]$ containing the point, allowing a different bin at each
point. At $d=1.9$ we have
$$
 0.3049 < E G \le E Z_{6d,d}.
$$
This is a separate baseline for the local problem. The
[global risk bound](bin-response.md#using-the-score-of-a-split)
$R(1.9,0)>0.6517$ does not give the same lower bound for the smaller
local minimum. The [sharper upper bound below](#how-many-paths-must-the-score-comparison-cover)
uses different bins at each point. The computer-assisted lower bound
awaits independent review. No human has read this.

For the minimum over a single list $U$, see the [lower tail](#paths-close-to-the-minimum-loss),
the [pair bound](#pairing-points-one-bin-apart) and the
[upper bound using four lattices](#why-moving-the-cuts-alone-cannot-suffice).

**Lower bound for $E G$ (Computer-assisted).** Fix a point. In units of $d$, read independent
standard Brownian increments $B_1,B_2$ on the left and right,
oriented so their sum is the increment across the bin divided by
$\sqrt d$. For left and right lengths $s,t$, put $l=s+t$,
$A=d^3/12$. The density times $d$ is
$$
 A l^2+(B_1(s)+B_2(t))^2/l^2 .
$$
Choose $c,k>0$, let $g(s)=c\min(s,1)-k(s-1)_+$ and
$M_i=\sup_{s\ge0}(g(s)-B_i(s))$. For $1\le l\le2$,
$g(s)+g(t)\ge c-k(l-1)$. If $M_1+M_2\le a<c$, then the
scaled excess over $A$ for **every** bin at the point is at least
$$
 b(a)=\min_{1\le l\le2}
 \left[A(l^2-1)+(c-a-k(l-1))_+^2/l^2\right].
$$
Use also the reflected event with $-B_i$ in place of $B_i$.
The two events are disjoint since a bin of length one would require
opposite strict signs.

For $0\le x\le c$ the common distribution function of $M_i$ is
$$
 F(x)=\int_0^\infty \varphi(c-x+y)
          (1-e^{-2xy})(1-e^{-2ky})\,dy ,
$$
with $\varphi$ the standard normal density. Condition on the
clearance $y$ below $x$ at time one. The two factors are the
bridge survival probability and the probability of never hitting
the barrier afterwards with drift $-k$, respectively.

The [rational checker](../sim/homogeneous/check-local-geometry.js)
uses grid step $1/200$ in $x,y,a$ and truncates at $y=4$.
Take the normal density at the right endpoint and the survival
factors at the left. Exponentials at multiples of $1/80000$ are
enclosed by iterating the cubic and quadratic Taylor bounds at one
step with outward rounding to $10^{-12}$. Use
$\varphi(0)>0.398942$ and round the resulting distribution values
down. Taking cumulative maxima preserves the lower bounds.
These lower distribution values on the grid specify a stochastically
larger variable by placing leftover mass at infinity. Convolve two
independent copies for a lower bound on $P(M_1+M_2\le a)$.
For $b(a)$ use 2,000 equal width cells, the left endpoint for the
bias and the right for the noise, rounding both down to millionths.
At each excess level use the largest resulting probability bound
over the listed parameter choices. Integrate that step function
and use stationarity and Tonelli to obtain the claim. Run the
checker with Node.js.

**Combining the bounds.** For disjoint events $B$ with certified
probability lower bounds $p_B$, suppose the score test gives
$Z_{6d,d}\ge b+k_B/q$ and a trial list ignoring score has
cost at most $U_B$ on $B$. Since $G\le Z_{6d,d}$ everywhere and
$G\le U_B$ there,
$$
 E Z_{6d,d}\ge E G+\sum_B p_B(b+k_B/q-U_B)_+ .
$$
For the [height box](#checks-on-paths-with-a-central-peak) the
difference in parentheses exceeds $0.88$. Thus $E Z_{6d,d}>E G$
strictly, although this box alone contributes very little.
Even its probability is at most $(0.2/\sqrt{2\pi h})^{24}<10^{-25}$
by the peak transition density. Certifying the mean above $r_*$
still requires a bound over much more of the Brownian law.

### Grouping paths by height barriers

**Proposition (Computer-assisted).** At $d=1.9$ and price zero put
$Z=Z_{6d,d}$, $b=d^2/12$ and take $G$ from the
[benchmark without the score](#a-benchmark-without-the-score). Then
$$
 P(\mathrm{V})>0.0013,\qquad
 P(\mathrm{V}\text{ and }\mathrm{ZC})>10^{-8}.
$$
On the event (V) below $Z\ge b+1/190$. With (ZC) as well, $G=b$.
For larger gains see the [centred pair](#one-new-cut-in-place-of-two).
For a larger probability at a smaller gain see the
[lower tail](#paths-close-to-the-minimum-loss).
A common score comparison handles all
cut positions, and reflection integrates over the paths between
observations. An independent AI agent refereed the proof and the program,
recomputed both probabilities and found no error. No human has read this.

**One score comparison.** Measure distances in units of $d$. Write
$B(x)=(W(dx)-W(0))/\sqrt d$, $T=d^{3/2}$ and $A=T^2/12$. The
cumulative data in these units are $B(x)+Tx^2/2$. Write
$B_\pm(r)=B(\pm r)$ for $r\ge0$. Impose on each side only
$$
 B_\pm(r)\le0.48\quad(0\le r\le1/4),\qquad
 B_\pm(r)\ge0.65\quad(1\le r\le2).
 \tag{V}
$$
These barriers make a cut at the origin profitable whenever a
proposed fit has too little central loss.

Suppose a candidate has $d(C_d-b)<0.01$. A bin of rescaled width
$p$, noise increment $X$ and overlap $w$ with $[-1,1]$ spends
$w[A(p^2-1)+X^2/p^2]$ out of a total budget below $0.02$.
Take a bin $[-s,t]$ containing zero, choosing either incident bin
at a cut. Its width $\ell=s+t$ is below $1.02$ since its overlap
is at least one. Its neighbours exist because both outer endpoints
are at least four units from zero. Denote their widths by $a,c$,
and put $u=s+a$, $v=t+c$.

If $s\le1/4$, the left neighbour has overlap at least $3/4$,
so $a<1.08$ by the budget. Thus $1\le u<2$ and by (V) that
neighbour alone spends at least
$$
 \tfrac34[A(a^2-1)+0.17^2/a^2]\ge \tfrac34\,0.17^2>0.02,
$$
using $A>0.17^2$. The same applies on the right. Hence
$1/4<s,t<0.77$. The three overlaps are now $1-s,\ell,1-t$.
In particular
$$
 (a^2-1)+(c^2-1)<0.02/(0.23A)<1.08^2-1.
$$
So $1<u,v<2$. Replace the three bins by $[-u,0],[0,v]$.
Both new widths are strict. A strict improvement here would
exclude the candidate by [restriction](#finite-windows-with-unknown-endpoints),
even with the relaxed endpoint convention.

Set $U=B_-(u)$, $V=B_+(v)$,
$X=U-B_-(s)$, $Y=V-B_+(t)$ and $F=B_+(t)-B_-(s)$.
Expanding the squared chords, the new score minus the old is
$$
 U^2/u+V^2/v+T(uU+vV)-D-Q-TJ,
$$
where
$$
 \begin{aligned}
 D&=3A(sau+tcv-st\ell),\\
 Q&=X^2/a+F^2/\ell+Y^2/c,\\
 J&=(u+s)X+(t-s)F+(v+t)Y .
 \end{aligned}
$$
The first three terms sum to at least $4L^2/(u+v)+TL(u+v)>5.65$
with $L=0.65$, by (V) and monotonicity in $u+v\ge3$.
Here are bounds for the three deductions.

* Write $M=1.02$, $S=0.77$, $P=1.08$. At $a=c=1$ the expression
  $D/(3A)$ is $\ell+\ell^2-(2+\ell)st$. Since $st\ge3/16$,
  adding back the excess widths gives
  $D\le3A[M+M^2-9/16+S(1+S/2)(P^2-1)]<2.88$.
  Indeed $sa(s+a)-s(s+1)=s(a^2-1)(1+s/(a+1))$.
* The noise budget gives $Q<0.02\max(M,P/(1-S))<0.10$.
* By Cauchy–Schwarz with the same budget,
  $J^2\le0.02 K$. One of $s,t$ is at most $M/2$, so we can use
  $$
   K=\frac{[P(2S+P)]^2}{1-S}
     +\frac{[P(M+P)]^2}{1-M/2}
     +[(M-1/2)M]^2<46 .
  $$
  Thus $T|J|<2.52$.

The improvement is strict. This proves $Z\ge b+0.01/d$ throughout
(V), independently of every path value outside $[-2,2]$.

**A subset with $G=b$.** Take $h=0.48$ and require also
$$
 B_\pm(1+h)<B_\pm(h)<B_\mp(1-h).
 \tag{ZC}
$$
The function $B(x+1)-B(x)$ has opposite signs at the ends of each
of $[-1-h,-1]$, $[-1+h,-h]$ and $[0,h]$, by (V) and (ZC).
Choose a zero in each interval. Unit bins starting at these zeros
cover $[-1,1]$ since successive starts differ by at most one.
They give the pointwise minimum $b$ everywhere. Thus on this subset
the full $1/190$ counts towards $Z-G$.

**Integrating the groups.** The [integer checker](../sim/homogeneous/check-local-groups.py)
uses height cells of width $0.01$ with disjoint interiors. For (V)
integrate one side over the following times and ranges, dropping
all paths outside the ranges at the indicated times.

| Time | 0.25 | 1 | 2 |
|---|---:|---:|---:|
| Height | $[-2,0.48]$ | $[0.65,4]$ | $[0.65,6]$ |

Square this mass bound by independence. For the subset, insert
times $h,1-h,1+h$ with ranges $[0.65,2.5]$, $[0.65,4]$,
$[0.65,2.5]$. Let $p_{ij}$ bound from below the mass on one
side satisfying (V) with cell $i$ at $h$, a cell below $i$ at
$1+h$ and a cell above $j$ at $1-h$. Sum $p_{ij}p_{ji}$ over
ordered pairs. They are disjoint by the two cells at $h$.
The checker sums backwards from time two and uses cumulative sums
for the two cell inequalities. No grid for the cuts is needed.

For a step of duration $\tau$ use the centred normal density of
variance $\tau$ at the largest distance between the two cells.
On intervals with a barrier subtract the density at the smallest
distance after reflecting the destination across the barrier.
Take the positive part and multiply by the cell width. Reflection
and the Markov property give a lower transition mass uniform over
the starting cell. Use a singleton for the initial zero.
For time $t$ and distance $k$ in hundredths the free term including
cell width is $\exp(-k^2/(200t))/\sqrt{200\pi t}$. Bound it using
$3.141592<\pi<3.141593$, integer square roots, and the cubic and
quadratic Taylor bounds at $1/(200t)$ raised to the power $k^2$
with outward rounding to $10^{-18}$. Subsequent products and sums
are exact.

### How many paths must the score comparison cover?

**Proposition (Paper).** At zero price let $Z=Z_{6d,d}$ and $b=d^2/12$
for $d>0$. For the pointwise benchmark $G$,
$$
 E G\le b+\frac{1-3/\pi}{d}.
$$
At $d=1.9$ this is below $0.325$. For **every** path event $F$
of probability at most $0.075$,
$$
 E G+E[(Z-G)1_F]<0.82<r_* .
$$
Thus even exact evaluation on the most favourable $7.5\%$ of paths
cannot certify the comparison if one uses only $G$ on the rest.
This does not preclude using stronger bounds on those paths.
An independent AI agent checked these bounds. No human has read this.

**All translates of a unit bin.** In the units of the
[height barriers](#grouping-paths-by-height-barriers), fix a point $x$.
The noise increments
$X(s)=B(x+s)-B(x+s-1)$, $0\le s\le1$, have covariance $1-|s-t|$.
Given their two independent standard normal endpoints, this is a
linear interpolation plus a standard bridge multiplied by $\sqrt2$,
as follows by subtracting the endpoint covariances.
With $Q=\bar\Phi$ and $\varphi$ the standard normal density, reflection
on the bridge gives, for $y\ge0$,
$$
 \begin{aligned}
 \Pr\{\min_s X(s)>y\}
 &=Q(y)^2-\int_{a,b'>0}\varphi(y+a)\varphi(y+b')e^{-ab'}\,da\,db'\\
 &=Q(y)^2-\varphi(y)[\varphi(y)-yQ(y)] .
 \end{aligned}
$$
In the integral put $v=a+b'$ to get
$\varphi(y)\int_0^\infty v\varphi(y+v)\,dv$.
The probability for $\min_s|X(s)|>y$ is twice this by continuity
and symmetry. Integration by parts gives
$$
 \int_0^\infty yQ(y)^2\,dy
 =\int_0^\infty y^2\varphi(y)Q(y)\,dy
 =1/8-1/(4\pi),\qquad
 \int_0^\infty y\varphi(y)^2\,dy=1/(4\pi).
$$
Hence $E\min_s X(s)^2=1-3/\pi$. Every point may use its own
translate, giving the bound for $E G$ by integration.

**The cost on a rare event.** Still at a fixed point, let $H$
be the largest excess over $A$ of the scaled loss density among
bins containing that point of lengths $1\le l\le2$. For $v\ge10$
and $d=1.9$, a bin attaining $H>v$ must have
$$
 |\Delta B|>l\sqrt{v-A(l^2-1)}\ge \sqrt v\,(1+l)/2 .
$$
For the second inequality square both sides and use
$4A l^2(l+1)/(3l+1)\le 12A<10$.
For a positive increment the sum of two independent Brownian suprema
with drift $-\sqrt v/2$, one on each side, must therefore exceed
$\sqrt v/2$. Each is exponential of rate $\sqrt v$. Allowing both
signs gives $\Pr(H>v)\le2(1+v/2)e^{-v/2}$.
At every point pay 10 on $F$ and the excess over 10 everywhere.
Averaging and using $G\ge b$ gives
$$
 d E[(Z-G)1_F]\le 10\Pr(F)+28e^{-5}.
$$
Since $e^5>148$ by its Taylor sum through degree 12 and
$\pi<3.14160$, the two bounds give the claim.

### Paths close to the minimum loss

**Theorem (Paper).** At zero price take $d>0$, $b=d^2/12$ and
$Z=Z_{6d,d}$. Write $U$ for the minimum of $C_d$ in the same window
with the same endpoint strips and width bounds, dropping the score test.
Then $b\le G\le U\le Z\le Z^{\rm ex}_{6d,d}$. The distinction
between choosing each bin separately and choosing a common list
persists at every floor,
$$
 \Pr(G=b)\ge 1/2-1/\pi>0.1816,\qquad
 \Pr\{2d(U-b)\le v\}\asymp_d\sqrt v\quad(v\downarrow0).
$$
The same order holds with either version of $Z$ in place of $U$.
At $d=1.9$ we have
$$
 \Pr\{2d(U-b)\le v\}\le 17\sqrt v\quad(0<v\le1/8000),\qquad
 E(U-G)>1.8\cdot10^{-6}.
$$
In particular on more than $11\%$ of paths $G=b$ and
$2d(Z-b)>1/62500$. The improvement covers enough paths to pass
the [necessary probability test](#how-many-paths-must-the-score-comparison-cover),
but its guaranteed size is small. An independent AI agent checked the proof and constants.
No human has read this.

**Why the pointwise minimum has an atom.** Measure length in units
of $d$ and translate the central interval to $[0,2]$. For standard
Brownian motion $B$ in these units put $X(t)=B(t+1)-B(t)$.
At $x$ the cheapest density equals $b$ exactly when $X$ has a zero
on $[x-1,x]$. This uses compactness, and the minimum depends
continuously on $x$ by translating bins. Thus $G>b$ exactly when
some such interval is free of zeros.

Let $p(h)$ be the probability of no zero on $[0,h]$. For $0<h\le1$
the covariance $1-|s-t|$ gives a bridge of variance rate two given
the endpoints, now of correlation $1-h$. As in the
[unit-bin calculation](#how-many-paths-must-the-score-comparison-cover),
$$
 p(h)=\tfrac12+\frac{\arcsin(1-h)}\pi
          -\frac{\sqrt{h(2-h)}}\pi .
$$
Indeed the first two terms give the probability of like signs by
the normal angle formula. For positive endpoints $a,c$ the crossing
probability $e^{-ac/h}$ times their density is
$\exp[-(a+c)^2/(2h(2-h))]/(2\pi\sqrt{h(2-h)})$.
Integrate in $a+c$ and double for the two signs.

Test $x$ on a mesh $\eta=2/n$. The probability of any zero-free
window is bounded on this mesh by $p(1)+n[p(1)-p(1+\eta)]$,
counting the first window and transitions into a zero-free window.
But $p(1)-p(1+\eta)\le p(1-\eta)-p(1)$, since one may shorten
the required zero-free part from $[0,1]$ to $[\eta,1]$ while still
requiring a zero on $[1,1+\eta]$. A zero-free window persists
under small translations. Letting the mesh decrease to zero gives
$\Pr(G>b)\le p(1)-2p'(1-)=1/2+1/\pi$.

**Moving endpoints.** Put $A=d^3/12$, $h=1/(2A)$. If
$2d(C_d-b)\le v$, the widths $l_i$ and positive overlap lengths
$w_i$ with $[0,2]$ satisfy
$$
 \sum_i w_i[A(l_i^2-1)+(\Delta B_i/l_i)^2]\le v,\qquad
 l_i\le1+hv/w_i,\qquad |\Delta B_i|\le l_i\sqrt{v/w_i}.
$$
We use the following bound for $k$ consecutive bins. Suppose their
$k+1$ endpoints lie in ordered disjoint deterministic intervals of
lengths $v t_j$ with gaps at least $g>0$. The probability that all
increments can have absolute values at most $r_i\sqrt v$ is bounded by
$$
 \left(\frac v{2\pi g}\right)^{k/2}
 \det\left(\operatorname{diag}(2r_i)+D\operatorname{diag}(a_j)D^t\right),
 \qquad a_j=\sqrt{8t_j/\pi},
$$
where $D$ takes successive differences of $k+1$ coordinates.

To see this, expose the Brownian increments within the endpoint
intervals. The independent Gaussian increments in the gaps have
joint density bounded by $(2\pi g)^{-k/2}$. Their allowed region
is contained in a translate of the sum of a box of sides
$2r_i\sqrt v$ and segments along the columns of $D$, each scaled by
the corresponding Brownian range. The volume of a sum of segments
is the sum of absolute determinants of all choices of $k$ segments.
Indeed adding a segment increases volume by its length times the
perpendicular projected volume, giving the formula by induction.
Each range occurs at most once per term, so independence lets us
replace it by its mean $a_j\sqrt v$ by reflection. Every square
minor of $[I\ D]$ is $0$ or $\pm1$ by expansion along sparse columns
(if none, the rows sum to zero). Thus absolute minors equal their
squares and Cauchy–Binet gives the determinant. This also proves
monotonicity in all $r_i,a_j$.

**Covering the cuts.** For sufficiently small $v$ there are two or
three bins with positive overlap. A single bin would need width at least two,
and four bins would put two whole bins strictly inside the interval.
With two, one overlap is at least one, so the other is at least
$1-hv$. Both widths are at most $1+2hv$. The three endpoints are
within $O_d(v)$ of $0,1,2$. With three, reflect if necessary to
write the overlaps as $s,1+e,r$ with $s\le r$ and $0\le e\le hv$.
If $s\le12v$, the last two bins again have endpoints within $O_d(v)$
of $0,1,2$. These cases cost $O_d(v)$ in probability by the bound
with $k=2$.

Otherwise cover $s\le1/2$ by panels $[u,u+12v]$, $u=12jv$,
$j\ge1$. Put $r_0=(1-hv)/2\le r$. The four endpoint intervals are
$$
 \begin{aligned}
 &[u-1-hv/u,u-1+12v], &&[u,u+12v],\\
 &[u+1,u+1+(12+h)v], &&[u+2,u+2+(12+h+h/r_0)v].
 \end{aligned}
$$
Take $g=1-(12+h)v$ and
$(r_1,r_2,r_3)=((1+hv/u)/\sqrt u,1+hv,(1+hv/r_0)/\sqrt{r_0})$.
Only $r_1$ and $a_0$ can grow with $1/\sqrt u$. Both multiply the
same coordinate direction so they never occur together. This gives
$O_d(v^{3/2}/\sqrt u)$ per panel. Summing and allowing for reflection
gives $O_d(\sqrt v)$.

**Constants at $d=1.9$.** Here $h<0.875$ and $v\le1/8000$.
For the two-bin estimate above use $[-3v,12v]$, $[1-v,1+13v]$,
$[2,2+15v]$ and their reflections, since in the small-$s$ case
$r\ge1-13v$. Take $r_i=1.002$, $a_j\le6.2$, $g=1-14v$.
The determinant is at most $(2.004+12.4)^2-6.2^2<170$,
so these cases cost at most $55v\le0.62\sqrt v$.

On the remaining panels $r_0>0.499$, $(2\pi g)^{-3/2}<0.064$
and entrywise upper bounds are
$$
 (2r_i)\le(2.146/\sqrt u,2.001,2.837),\qquad
 (a_j)\le(5.53+1.494/\sqrt u,5.53,5.73,6.11).
$$
With $D_2=2.001+5.53+5.73$ and $D_3=2.837+5.73+6.11$, the
tridiagonal determinant is at most
$(11.06+3.64/\sqrt u)(D_2D_3-5.73^2)-5.53^2D_3$.
Since $12v\sum_{u\le1/2}u^{-1/2}\le\sqrt2$ the total coefficient of
$\sqrt v$ is at most
$$
 0.62+\frac{2(0.064)}{12}
 \left[(5.53+3.64\sqrt2)(D_2D_3-5.73^2)-5.53^2D_3/2\right]<17.
$$
Integrating $0.1816-17\sqrt v$ up to its zero and dividing by
$2d$ yields $E(U-G)\ge 0.1816^3/(6d\cdot17^2)$ by restricting
to $G=b$.

**Why the exponent is sharp even for exact winners.** Return to
$[-1,1]$. Try ten unit bins on $[-5+s,5+s]$, $1/4\le s\le3/4$.
For $\|B\|_{\infty,[-6,6]}\le c_d$ with $c_d>0$ sufficiently small
each list wins at its endpoints. Ten is the largest feasible count
and forces these cuts. At zero noise any lower count loses at least
$A(10^3/9^2-10)$ in score by convexity of the cubic. The score
perturbation is uniformly $O_d(c_d+c_d^2)$ since every width is at
least one.

Set $\epsilon=\sqrt{v/2}$ and let $Y$ be the length of phases $s$
where this small supremum condition holds and the three increments
meeting $[-1,1]$ have absolute values at most $\epsilon$.
Then $E Y\ge c\epsilon^3$ for small $\epsilon$, with $c>0$
depending on $d$. Indeed subtract the conditional mean path given
these three independent standard normals. It is the integral from
zero of their values on the corresponding unit intervals and zero
elsewhere. The residual is independent of the normals and has a
uniformly positive chance of supremum at most $c_d/2$, since this
holds whenever the original supremum is below $c_d/14$.

For phases distance $t\in(0,1/2]$ apart, condition on the first
three increments. The next three equal those increments plus
successive differences of four prefix increments of length $t$.
Conditionally the prefixes are independent with variances
$t(1-t),t(1-t),t(1-t),t$. The difference matrix has full row rank,
so the conditional density is bounded by a constant times $t^{-3/2}$.
Ignoring the supremum in this upper bound,
$$
 E Y^2\le C\epsilon^3\int_0^{1/2}\min(1,\epsilon^3 t^{-3/2})\,dt
 \le C'\epsilon^5.
$$
Thus $\Pr(Y>0)\ge(E Y)^2/E Y^2\ge c'\epsilon$. Each such path
admits an exact winner with total excess at most $2\epsilon^2=v$,
as required.

### Pairing points one bin apart

**Proposition (Computer-assisted).** At $d=1.9$ the
[common list minimum](#paths-close-to-the-minimum-loss) satisfies
$$
 E U>0.321047,\qquad \Pr\{U>r_*\}>0.000125.
$$
At zero price the same bounds hold for $Q_2,J,Q_{23},Z_{6d,d}$.
For stronger bounds on the mean and loss probabilities see
[two increments at a common cut](#two-increments-at-a-common-cut).
An independent AI agent checked the original pair and last-passage
arguments. The width charges, first-visit argument and revised
numerical bounds have had no independent review. No human has read this.

**The total increment.** In units of $d$ let $B$ be the rescaled
Brownian motion and $A=d^3/12$. Pair $x$ with $x+1$ for $-1<x<0$.
For any one list, away from its finitely many cuts the two points
are in the same bin or adjacent bins. Suppose their average scaled
excess over $A$ is at most $v$. The union of their bins must then
be $[x-s,x+1+t]$ with $s,t\in[0,L]$, where
$L=\min(2,\sqrt{1+2v/A})$. The total noise increment across this
span has magnitude at most
$$
 k=\begin{cases}2\sqrt v,&v\le A,\\(v+A)/\sqrt A,&v>A.\end{cases}
$$
Indeed put $e=\sum_i(l_i^2-1)$ for the two widths. Cauchy bounds
the squared sum of the increments by $(2+e)(2v-Ae)\le k^2$.
For a single bin count it twice, which even gives $k/2$.

Hence the following event excludes every such pair. The increment
$B(x+1)-B(x)$ exceeds $k$ plus the sum of the two suprema of
$B(x-s)-B(x)$ and $B(x+1)-B(x+1+t)$ for $s,t\in[0,L]$.
Use both signs, which are disjoint. By reflection and independence
on disjoint intervals their combined probability is
$$
 p(v)=2\Pr\{N>k+\sqrt L(|N_1|+|N_2|)\}
 =8\int_0^\infty(2\Phi(y)-1)\varphi(y)
            \bar\Phi(k+\sqrt{2L}y)\,dy
$$
for independent standard normals. The last step rotates $N_1,N_2$
through $45$ degrees to express their absolute sum as $\sqrt2$
times the larger rotated absolute value. Integrate these event
indicators over $x$ and the layers $v$ before minimising. This is a
simultaneous lower bound for every list, since the exceptional pairs
for each list have measure zero. Thus
$$
 E U\ge \frac{A+\int_0^\infty p(v)\,dv}{d}.
$$

**Using the minimum span.** We can also charge for the distance
between the two outer cuts. Let $M_i$ be the two suprema and $N$ the
unit increment in the preceding proof. For each outward Brownian
motion let $T_i(h)$ be the last time in $[0,L]$ at which it is
at least $M_i-h$. There is another disjoint event excluding cheap pairs,
$$
 h=k+M_1+M_2-N\in(0,k/2),\qquad T_1(h)+T_2(h)<1 .
$$
Indeed a single bin could contribute at most $k/2$ in absolute noise.
Adjacent bins require $s+t\ge1$, yet both outward paths must be
within $h$ of their maxima to keep the total noise at most $k$.
Again use both signs, disjoint since the displayed event forces $N>0$.

Write $\varphi_t$ for the centred normal density of variance $t$,
$Q=\bar\Phi$ and $g_z(t)=z\varphi_t(z)/t$ for the first passage
density at $z>0$. For fixed $h>0$, $m>0$ and $0<a<L$, reflection
up to $a$ and independence afterwards give
$$
 \begin{aligned}
 \Pr\{M\in dm,T(h)<a\}/dm
 &=2\int_h^\infty g_{m+w}(a)
       [2\Phi((w-h)/\sqrt{L-a})-1]dw\\
 &=4\varphi_L(m+h)Q((m+h)\sqrt{1/a-1/L}).
 \end{aligned}
$$
Here $w$ is the fall from the maximum at time $a$. The second step
integrates by parts and completes the square. Differentiating in $a$
gives joint density $\sqrt{2/\pi}\,g_{m+h}(a)/\sqrt{L-a}$ on
the open strip. Any atom at $L$ is irrelevant.

Integrate over $N$ first, substituting $h=k+M_1+M_2-N$.
Set $y=m_1+m_2$, $z=y+2h$ and $u=a_1+a_2$.
Use $\sqrt{(L-a_1)(L-a_2)}\le L-u/2$ and
$g_{m_1+h}*g_{m_2+h}=g_z$ by the strong Markov property.
Integrating $m_1$ over $[0,y]$ gives the following lower bound
on the additional probability including both signs,
$$
 \frac4\pi\int_0^{k/2}\int_0^\infty y\varphi(k+y-h)
   \int_0^1 \frac{g_z(u)}{L-u/2}\,du\,dy\,dh .
$$

**Charging for width on the two sides.** The following refinement
keeps the same two probability formulas but allows a shorter horizon
$L$ in both. Use $D$ for either outward Brownian motion. In place of
its ordinary maximum use
$$
 M=\sup_{r\ge0}\{D(r)-c(r-b_0)_+\},\qquad b_0\ge1,\quad c>0,
$$
and use the last passage of this penalised process in the second
event. Extend the Brownian paths independently if necessary.
To see how much we can charge, put
$$
 f_v(e)=\sqrt{(2+e)(2v-Ae)},\qquad
 g_v(e)= k-f_v(\max(e,v/A-1)),\qquad 0\le e\le2v/A .
$$
Then $g_v$ is convex, increasing in the weak sense and zero at zero.
It is therefore superadditive. For adjacent bins the extra lengths
$s,t$ beyond the two test points satisfy
$(s^2-1)_++(t^2-1)_+\le e$, since each extension is inside its
respective bin. Thus the sum of the two charges cannot exceed
$k-f_v(e)$ if
$$
 c(r-b_0)_+\le g_v((r^2-1)_+).
$$
A single bin has $s+t\le1$, so it incurs no charge. These properties
prove both exclusions as before. In the second event, each penalised
outward value must be within $h$ of its maximum if the pair is cheap.

The right hand side is convex in $r$. Take its tangent at any
$r>1$ with $z=r^2-1<2v/A$ and $Ar^2>v$. Its positive part gives
admissible parameters
$$
 c=2r(Ar^2-v)/f_v(z),\qquad b_0=r-(k-f_v(z))/c\ge1.
$$
One may also use parameters from a higher layer. For fixed $e$ the
function $g_v(e)$ decreases until it reaches zero, since where it
is positive $\partial_v f_v=(2+e)/f_v\ge dk/dv$.

**Why the horizon shortens.** Beyond $b_0$, the additional maximum
above $D(b_0)$ has exponential law of rate $2c$, independently of
the path so far. This follows by stopping the exponential martingale
at an upper level or a lower level and sending the lower one to
$-\infty$. It has the same law as the maximum of a fresh Brownian
motion up to an independent exponential time $V$ of rate $2c^2$,
by the Brownian hitting time transform. For the first event we need
only the maximum. For the second, we can discard the outcome as soon
as either last passage is at or beyond one. Consequently the path
up to $b_0$ and the additional maximum determine both event indicators.
We may replace each penalised process by an ordinary one over
$[0,b_0+V]$, using independent times on the two sides.

Condition on these horizons $L_i$. The first probability is twice
the expectation of $Q(k+\sqrt{L_1}|N_1|+\sqrt{L_2}|N_2|)$. This
is convex in the horizons since $Q$ is convex and decreasing on
the positive half-line. In the last-passage density the factors
$(L_i-a_i)^{-1/2}$ are convex as well. Apply Jensen separately
before convolving in $a_i$. Thus both lower bounds work with
$$
 L=b_0+1/(2c^2).
$$
Use the smaller of this and the original horizon by choosing the
corresponding test for the layer. This comparison concerns probabilities.
It does not require that the original endpoints lie in the shorter
interval.

**First visits that come too late.** There is a third disjoint
event. If both outward paths only approach their maxima late, the
bins would need too much width. We can still charge for the part
of each excursion beyond time one.

Use the same penalised maxima and $h=k+M_1+M_2-N$ as above. Write
$F_i(h)$ for the first time the corresponding path reaches $M_i-h$
or higher, stopped at time one. Put
$$
 e_*=v/A-1,\qquad
 D(h)=e_*+\sqrt{\min(e_*,0)^2+(2k-h)h/A},\qquad
 u(h)=2\sqrt{1+D(h)/2}-1 .
$$
Include both signs of the event
$$
 0<h<k/2,\qquad F_1(h)+F_2(h)>u(h).
$$
Here $u(h)\ge1$, so the event cannot occur with the last-passage
event. A single bin is excluded as before. For adjacent bins write
the widths as $s+y,t+1-y$, $0\le y\le1$. Put $s'=s\wedge1$,
$t'=t\wedge1$. Truncating $s,t$ and then using Cauchy gives
$$
 e\ge (s^2-1)_+ +(t^2-1)_+ +
        \left[(1+s'+t')^2/2-2\right]_+ .
$$
Indeed removing an extension beyond one reduces the squared
width by at least the corresponding difference of squares.
The truncated widths are still at least one each.

For a cheap pair the total increment over the span is at least
$k-h$ minus the two charges. Hence $g_v(e)$ is at most $h$ plus
those charges. By superadditivity the shortfall at the last term
in brackets is at most $h$. Solving $g_v(D)=h$ gives the displayed
$D(h)$, so $s'+t'\le u(h)$. Yet both visits must be within $h$ of
their maxima, implying $s'+t'\ge F_1(h)+F_2(h)$. This proves the
exclusion. The same reasoning works with the ordinary horizon and
no charges.

**Integrating the first visits.** It suffices to observe the paths
up to one and their full maxima. Thus the random horizon
representation applies again. Denote a single horizon by $\ell$,
with $\ell\ge B_0\ge1$ surely and $E\ell\le L$. For the ramp use
$B_0=b_0$ and for the ordinary test use the fixed horizon for both
bounds. For fixed $h>0$ write $M=z+h$. Both maxima must exceed $h$
on the event. Conditional on $\ell$, the joint density in $z>0$
and the **uncapped** first visit time $0<a<\ell$ is
$$
 g_z^{\rm hit}(a)\,2\varphi_{\ell-a}(h).
$$
Indeed, at fixed $z$ stop on first hitting $z$ and use reflection
for the further maximum. To evaluate at the moving level $M-h$,
one can first integrate this density up to time $t<\ell$.
It gives the density at $M=z+h$ with the maximum up to $t$ at least
$z$, by continuity of the joint density off the diagonal. This
also justifies substituting $h$ after integrating over $N$.

For $p=k+h$, the density of $N$ in this substitution is bounded by
$$
 \varphi(p+z_1+z_2)\ge
 \varphi(p)\prod_{i=1}^2\exp(-p z_i-z_i^2).
$$
Set $x=a/\ell$ and integrate each $z$ from zero to infinity. With
$z=\sqrt a\,r$, each side contributes
$$
 \frac{dx}{\pi\sqrt{x(1-x)}}\,
 \exp\left(-\frac{h^2}{2\ell(1-x)}\right) J_p(\ell x),
 \qquad J_p(t)=\int_0^\infty r e^{-r^2/2-p\sqrt t\,r-tr^2}\,dr .
$$
Keep only pairs with
$\min(1,B_0 x_1)+\min(1,B_0 x_2)>u(h)$ and replace $\ell$ in
the exponential by $B_0$. The function $J_p$ is decreasing and
convex by its integrand. Average over the independent horizons
using Jensen to replace each $J_p(\ell x)$ by $J_p(Lx)$ from below.
The integral of the product times $2\varphi(p)\,dh$ is now a lower
bound for the extra probability. Completing the square gives
$$
 J_p(t)=\frac{1-\beta Q(\beta)/\varphi(\beta)}{1+2t},\qquad
 \beta=p\sqrt{t/(1+2t)} .
$$
The numerator is decreasing since it equals
$\int_0^\infty r\exp(-r^2/2-\beta r)\,dr$.

**Computing the three integrals.** The
[integer checker](../sim/homogeneous/check-local-pairs.py) uses
$x=k/2$ on $[0,2]$ with step $1/n$, $n=600$. Here $v=x^2$ up to
$\sqrt A$ and $v=2\sqrt A\,x-A$ afterwards. Use the upper layer
of each panel to choose the tangent and bound the first probability
from below. Try fractions $0.69,0.73,\ldots,0.97$ of the distance
from one to the original horizon. Round $v$ up for tangent selection,
using $2x$ as a lower bound on the corresponding $k$ in $b_0$.
The first integral uses $0\le y\le3$, mesh $1/(4n)$, bounding each
factor at its worse endpoint.

For the second integral substitute $z=y+2h$, truncate at $z=3$
and take the same panels in $z$ as in $x$. Expand $1/(L-u/2)$
through the fifth power of $u/(2L)$. The required moments are
$$
 I_j(z)=\int_0^1 u^j g_z^{\rm hit}(u)\,du,\qquad
 I_0=2Q(z),\qquad
 I_j=\frac{2z\varphi(z)-z^2 I_{j-1}}{2j-1}\quad (j\ge1),
$$
where $g_z^{\rm hit}$ is the first passage density above. Integrate
by parts to get the recursion. Use the right endpoint for $I_0$
and for $I_j(z)/z$, both decreasing. For a rectangle with endpoints
$x_\pm,z_\pm$ integrate the remaining factors from $h=0$ through
$H=\min(x_-,z_-/2)$. With $a=2x_++z_+$ and $b'=a-3H$, a lower
bound is
$$
 \int_0^H (z_--2h)\varphi(a-3h)\,dh
 =\frac{(3z_--2a)(\Phi(a)-\Phi(b'))+
         2(\varphi(b')-\varphi(a))}{9}.
$$
This uses $2x+z-3h\ge0$ throughout the integration.

For the first visits use steps of $1/120$ in $h$ up to
$\min(1/2,x_-)$, where $x_-$ is the lower endpoint in $k/2$.
The required span $u(h)$ increases with $h$ and weakly with $v$
by the monotonicity of the shortfall. Round both up, along with
$p$. Use $x=i^2/[i^2+(m-i)^2]$ for the fractions of the horizon,
$m=128$ here, omitting the last panel. With $q_i=i^2+(m-i)^2$ the
arcsine mass on a panel is at least
$2m/(\pi\max(q_i,q_{i+1}))$ by differentiating the arctangent.
Use left endpoints for the visit times and right endpoints for
the decreasing factors. Sum the weights on the other side above
the required time by maintaining a suffix sum. The checker also
compares this step with direct summation on selected panels.

Normal densities are enclosed by raising $1-y/2^{42}$ and
$(1+y/2^{42})^{-1}$ to the power $2^{42}$ for $e^{-y}$.
Normal integrals use trapezoids with error at most
$w/(24(4n)^2)$ on $[0,w]$, since $|\varphi''|\le1/2$.
The checker rounds outwards at $10^{-12}$, using $10^{-24}$ for
the repeated squaring. The first event alone gives $E U>0.31455$.
With last passages the lower sum rounded down to millionths is
$0.320471$, rising to $0.321047$ with first visits as well.

**What the centred pair forces.** For $w=j/8$, $j=1,\ldots,8$, we
want to rule out $d(C_d-b)\le w$, where $b=d^2/12$. Use the points
$-1/2,1/2$ in floor units. At a cut use the bin towards the other
point. For two distinct bins the shared cut is between the points.
Both bins overlap $[-1,1]$ by at least $1/2$ and one by at least one,
according to the sign of the cut. Call the latter bin number two.
Writing $\alpha_i$ for the noise increments, a cheap list must have
$$
 \frac{\alpha_1^2}{l_1^2}+\frac{2\alpha_2^2}{l_2^2}\le4w-Ae,
 \qquad e=l_1^2+l_2^2-2.
$$
Thus for adjacent bins use
$$
 (\alpha_1+\alpha_2)^2\le (3/2+e)(4w-Ae)
 \le k^2=6w+(2w-3A/4)_+^2/A.
$$
Cauchy gives the first inequality since $l_1^2+l_2^2/2\le3/2+e$.
The second maximises the quadratic for $e\ge0$. All three probability
calculations use this $k$ and the cutoffs below. For the width
charge replace
$2+e$ by $3/2+e$ and $v$ by $2w$ in $f_v$. Its maximum occurs at
$(2w/A-3/4)_+$, so take the constant part of the shortfall up to
that point and the tangent as above on the decreasing side of $f_v$.

A single bin of width $l$ has overlap at least $\min(l,3/2)$.
Its squared noise increment is therefore at most
$$
 k_s^2=\max\left\{2w+\frac{(w-A)_+^2}{3A},
                       \frac{(2w/3+A/2)^2}{A}\right\}.
$$
Indeed for $l=1+t\le3/2$ it is bounded by
$l[2w-A(l^2-1)]\le 2w+2(w-A)t-3At^2$.
For $l\ge3/2$ maximise $l^2[4w/3-A(l^2-1)]$.
Consequently both passage tests can use $0<h<k-k_s$.
Use $e_*=2w/A-3/4$ for first visits, with $480$ panels for
the horizon fractions and step $1/600$ in $h$ up to
$\min(1/2,k-k_s)$.
The checker rounds both $k,k_s$ up to multiples of $1/2400$,
using their rounded difference for the cutoff. In either event even
after subtracting both outward maxima the remaining increment
exceeds the rounded $k_s$, excluding a single bin. For adjacent
bins the visits still have to be within $h$ of the maxima.

The resulting lower bounds on $\Pr\{d(U-b)>j/8\}$, in millionths
rounded down, are
$$
 60164,\quad27120,\quad12504,\quad5507,\quad2248,\quad921,\quad352,\quad125 .
$$
Their sum alone gives $E N>0.10894$ in the
[32-level test](#how-much-do-crossings-contribute) by $U\le Q_{23}$.
The last probability exceeds $125$ millionths before rounding, and
$b+1/d>r_*$. These are separate consequences of the pair test.
Adding them to the integrated pair bound would count paths twice.

### What the total increment can certify

**Proposition (Paper).** In the [pair calculation](#pairing-points-one-bin-apart)
suppose we try to exclude a cheap pair at $x,x+1$ using only the
outer cuts, widths, overlaps and **sum** of the two noise increments.
In particular, when testing two adjacent bins, allow any split of
that sum between them, and let other bins pay only the baseline.
This relaxation gives a ceiling on all three paired events above,
even if their passage tests are sharpened. It need not apply when
checking the noise height at the common cut, enforcing consistency
across pairs or [comparing scores](#one-new-cut-in-place-of-two).

In floor units put
$$
 X(a)=B(a+2)-B(a),\qquad
 V_x=\min_{x-1\le a\le x} X(a)^2/4,\qquad
 V_*=\max_{-1\le x\le0} V_x .
$$
The scaled excess one can certify this way at $x$ is at most $V_x$,
both for the average at the pair and for the central loss. In fact
$$
 E V_x=\frac12-\frac{3\sqrt3}{4\pi},\qquad
 E V_*=\frac13-\frac{\sqrt3}{4\pi}.
$$
Thus at $d=1.9$, integrating the pair bounds over $x$ can give at
most $b+E V_x/d<0.3464$. Even choosing the best pair for the
central loss on each path gives at most $b+E V_*/d<0.4038$.
This proof has had no independent AI review. No human has read this.

**Why two unit bins suffice for the ceiling.** Use
$[a,a+1],[a+1,a+2]$ with $x-1<a<x$. They cover the respective
points, and one can extend the unit lattice into both endpoint
strips. Allowing each increment to equal $X(a)/2$ gives the same
scaled excess at both points. The two central overlaps sum to at
most two, so their contribution to the central average is at most
that same excess. Take limits at the ends of the range for $a$.
The relaxed assignment may disagree with $B(a+1)$. Consequently
these ceilings only limit the proof method. The actual minima $U$
and $Q_{23}$ can exceed them.

**Moving the pair.** For $0<h\le2$ let $G(h)$ be the mean of the
minimum of $X^2/4$ on an interval of length $h$. Write $P_h(c)$
for the probability that $|X|>c$ throughout such an interval,
where $c\ge0$.
On a mesh of $n+1$ pair positions from $-1$ to zero, successful
positions at any given threshold are consecutive. Indeed any two
unit windows of starting points overlap or touch. Success on both
implies success on their union. Counting the first position and
transitions from failure to success gives
$$
 \Pr\{\max_{\rm mesh} V_x>c^2/4\}
 =P_1(c)+n[P_1(c)-P_{1+1/n}(c)] .
$$
The identical formula holds for the mean with $G$ in place of
$P$. Pass to dyadic refinements by continuity and monotone
convergence. Thus $E V_*=G(1)-G'(1)$ and the tail likewise uses
the value minus the derivative in $h$ at one.

**Computing the mean.** The covariance on $[0,h]$ is $2-|s-t|$.
Given endpoints $u+v,u-v$, the process is linear interpolation
plus a bridge of variance rate two, by subtracting covariances.
Here $u,v$ are independent centred normals of variances
$R=2-h/2$, $L=h/2$ respectively. By reflection, conditional survival
above $c$ has probability
$$
 1_{\{u>c+|v|\}}\left(1-e^{-((u-c)^2-v^2)/h}\right).
$$
Integrate against $c\,dc$ over $c>0$, accounting for both signs
and the factor $1/4$. For $\alpha=\arctan\sqrt{R/L}$, the first
term gives
$$
 \tfrac12 E(u-|v|)_+^2
 =\frac1\pi\int_0^\alpha
   (\sqrt R\cos t-\sqrt L\sin t)^2\,dt
 =\frac{\alpha-\sqrt{RL}/2}{\pi}
$$
in polar coordinates of the standardised variables.
In the subtracted term the factor in $v$ cancels its normal
exponential. Put $r=u-c$, integrate over $|v|<r$, then use polar
coordinates of $u/\sqrt R,r/\sqrt L$. This gives
$$
 \frac1{\pi\sqrt{RL}}\int_{u>r>0}(u-r)r
           e^{-u^2/(2R)-r^2/(2L)}\,du\,dr
 =\frac{\sqrt{RL}-L\alpha}{\pi}.
$$
Subtracting gives $G(h)=((1+L)\alpha-3\sqrt{RL}/2)/\pi$
and $G'(h)=(\alpha-\sqrt{R/L})/(2\pi)$.

**Consequences for the 32 levels (Computer-assisted).** For
$N(v)=\sum_{j=1}^{32}1_{\{8v>j\}}$ the [integer checker](../sim/homogeneous/check-local-pairs.py)
gives
$$
 0.5519<E N(V_x)<0.5531,\qquad
 1.3059<E N(V_*)<1.3093.
$$
So a [sum of eight](#how-much-do-crossings-contribute) requires
other information on more than $20.9\%$ of paths. Indeed if the
method credits at most $N(V_*)$ levels off an event $F$, its mean
credit is below $1.3093+32\Pr(F)$. This permits choosing a fresh
pair for each level. The calculation has had no independent AI
review. No human has read this.

To reproduce the bounds, write $\varphi,\Phi$ for the standard
normal density and distribution function. For independent standard
Brownian motions $W_1,W_2$, let
$$
 F(z)=\Pr\{\max_{0\le t\le1}(W_1(t)+W_2(1-t))\le z\}
 =\Phi(z)^2-\varphi(z)[\varphi(z)+z\Phi(z)] .
$$
Condition on the two independent endpoints and reflect the bridge
as in the [unit-bin formula](#how-many-paths-must-the-score-comparison-cover).
The common increment on $[h,2]$ has variance $2-h$. The remaining
parts have the law of the two motions in $F$ scaled by $\sqrt h$.
Thus
$$
 \begin{aligned}
 P_h(c)&=2\int_{\mathbb R}\varphi(y)
 F\left(\frac{\sqrt{2-h}\,y-c}{\sqrt h}\right)dy,\\
 \Pr\{V_*>c^2/4\}
 &=\int_{\mathbb R} y(2y-c)\varphi(y)F(y-c)\,dy .
 \end{aligned}
$$
For the second line differentiate in $h$ at one and integrate by
parts in $y$. The bounded derivative of $F$ gives Gaussian
domination in a neighbourhood of one.

Round each $c=\sqrt{j/2}$ either way on the grid of step $1/2400$,
using monotonicity of the probabilities. On $[-8,8]$ use this same
mesh for $y$. Enclose $F$ by its endpoint values, $\varphi$ by
distance from zero, and the quadratic by its endpoints and any
interior vertex. Reverse bounds on the positive factors for a
negative multiplier. The two omitted tails together cost at most
$41\varphi(8)$ per level by integration by parts. Use the normal
tables of the [paired integral](#pairing-points-one-bin-apart).

### Two increments at a common cut

**Proposition (Computer-assisted).** In the continuous radius-six
window at $d=1.9$ and zero price put $b=d^2/12$ and
$V(C)=2d(C-b)$. For the [local tests](#testing-every-triple) and
the [32 levels](#how-much-do-crossings-contribute),
$$
 \begin{aligned}
 E U&>0.3321334,& E N&>0.3682509,\\
 \Pr\{V(Q_2)>1/4\}&>0.1654206,&
 \Pr\{V(Q_2)>1/2\}&>0.0851668,\\
 \Pr\{U>r_*\}&\ge0.0032465.
 \end{aligned}
$$
The bounds on $U$ and $Q_2$ carry over to $Q_{23}$ and $Z_{6d,d}$.
Even after testing all three-bin replacements, a two-bin
challenger can move the minimum across the first level. With
$Q_3$ imposing only the three-bin tests,
$$
 \Pr\{V(Q_3)\le0.2048,\ V(Q_2)>1/4\}>2.52\cdot10^{-8}.
$$
A separate AI agent checked the neighbour and location arguments.
The whole calculation has not had independent review. No human has read this.

**Two ways to use the loss budget.** Work in floor units. For
the central test put $v=j/4$ and suppose $V(C_d)\le v$ for a
common list. For the mean, instead test a pair $x,x+1$,
$-1<x<0$, translated so the points become $-1/2,1/2$.
Let $v$ bound the **sum** of the two scaled pointwise excesses
over $A=d^3/12$. Each is $A(p^2-1)+(\Delta B/p)^2$ in a bin
of width $p$. Ignore pairs that meet a cut, a null set of $x$
for each list. In either test centre the rescaled Brownian
motion at the origin of the test and write $X(r)=-B(-r)$,
$Y(r)=B(r)$ for its independent halves.

Take a bin $[-s,t]$ containing zero, either one at a cut.
Its width $p=s+t$ is at least one. In the central test its
overlap with $[-1,1]$ is at least one. In the pair test it
contains at least one of the two points. Hence in both tests
$$
 \begin{aligned}
 p&\le H(v)=\min(2,\sqrt{1+v/A}),\\
 z^2&=(X(s)+Y(t))^2\le p^2[v-A(p^2-1)]\le k(v)^2
 =v+\frac{(v-A)_+^2}{4A}.
 \end{aligned}
$$
At least one endpoint has distance at least $1/2$ from zero.
If both do, replace $v$ here by $v_0$, equal to $v$ for the
central test and $v/2$ for the pair test. Indeed both points
then belong to this bin.

Suppose instead that $s$ is in a short panel
$[u,q]=[i/8,(i+1)/8]$, $i=0,1,2,3$, with $s<1/2$.
Now $t\ge1/2$. The left neighbour exists by the endpoint
strips. It has weight at least $w=1-q$ in the central test
by overlap, and $w=1$ in the pair test since it contains
$-1/2$. Its width $a$ is at most $H(v/w)$ and its noise increment
is $\alpha=X(s+a)-X(s)$. With $e=p^2-1+w(a^2-1)$, Cauchy gives
$$
 [X(s+a)+Y(t)]^2=(z+\alpha)^2
 \le(p^2+a^2/w)(v-Ae)
 \le(1+1/w+e/w^2)(v-Ae).
$$
At $r=s+a$ the neighbour must be wide enough to reach $r$.
Use $m=\max(1,\lfloor 8(r-q)\rfloor/8)$, so $e\ge w(m^2-1)$.
Let $K_i(r)^2$ be the larger of $k(v)^2$ and the maximum of the last
quadratic over this half-line. Evaluate the quadratic at
$$
 e=\max\{w(m^2-1),\ (v/A-w(w+1))/2\}.
$$
Interchange $X,Y$ when $t$ is short. In the pair test reflection
reverses the direction of the increments without affecting their
squared costs.

**Charging for the long endpoint.** We can lower both $k(v)$
and $K_i(r)$ by the same amount when $t>1$. Put
$$
 f(j)=\sqrt{(1+j)(v-Aj)},\qquad q_*=(v/A-1)_+/2 .
$$
For $n=\lfloor16t\rfloor/16>1$ and $q_0=n^2-1>q_*$ use the drop
$k(v)-f(q_0)$, and use zero otherwise. Indeed $p^2-1\ge q_0$.
For the bound on the sum of the increments keep $a$ fixed.
The first Cauchy bound has square root
$$
 g(j)=\sqrt{(1+j+a^2/w)[v-Aw(a^2-1)-Aj]},\qquad j=p^2-1 .
$$
In the interior, $g'\le f'$ because the derivative is
$(1/\sqrt R-A\sqrt R)/2$ for $R$ the ratio of the two factors,
and the ratio is larger for $g$. From $q_*$ to $j$ this costs
at least $f(q_*)-f(q_0)$. Also $g(q_*)\le K_i(r)$ by the same
quadratic bound. The derivative argument works as well for
$k(v_0)$ when both ends are long, since replacing $v$ by $v_0$
also increases the ratio. Take endpoint values by continuity.
At most one end can exceed one.

Round all horizons up in units of $1/64$. Write $k,k_0,K_i$
for the height caps rounded up in units of $\Delta=1/48$,
as integer indices. For a positive drop use
$\rho(t)=\max(0,k-1-\lceil f(q_0)/\Delta\rceil)$, otherwise zero.
This rounds the credit down. Use each step value on the closed
time segment where it applies, imposing both conditions at a jump.

**Splitting at three quarters.** On side $X$ let $A_X$ be the
floor of the minimum of $X/\Delta$ on $[1/2,3/4]$ and $L_X$ the
floor of the minimum of $X/\Delta+\rho$ on $[3/4,H(v)]$. Put
$$
 h_X=\min(A_X,L_X),\qquad
 d_X=\min(2,\lfloor(L_X-h_X)/12\rfloor).
$$
Use the same definitions for $Y$. If $s\le1/4$ then $t\ge3/4$,
so the last minimum alone suffices. For panel $i$ put
$y_i=h_Y+12d_Y$ if $i<2$, and $y_i=h_Y$ otherwise.
For each panel require at least one of
$$
 \begin{aligned}
 X(r)/\Delta+y_i&\ge k &&(u\le r\le q),\\
 X(r)/\Delta+y_i&\ge K_i(r) &&(1+u\le r\le H(v/w)+q).
 \end{aligned}
$$
Require the same after exchanging the halves. If $s$ is short
these tests contradict the central increment or the sum of the
two increments. The actual adjusted minimum on the opposite side
strictly exceeds its floor almost surely. Each minimum is taken
over finitely many intervals starting at positive times, with a
constant shift on each, so it has no atoms.

To exclude the case of two long ends put $c=h_X+h_Y$. If
$c\ge k_0$ this case is already impossible. Otherwise
use the following sufficient conditions.

* If $H(v_0)\le5/4$, both ends must lie in $[1/2,3/4]$.
  Require $A_X+h_Y\ge k_0$ or $A_Y+h_X\ge k_0$.
* If $5/4<H(v_0)\le3/2$, at least one end lies in that interval.
  Require both inequalities.
* For larger $H(v_0)$ discard $c<k_0$.

Include both signs of $(X,Y)$, disjoint by the sign of
$X(1/2)+Y(1/2)$. All these exclusions concern continuous cuts.
The time mesh only sets the barriers.

**Summing over minima.** Fix $h_X,h_Y,d_X,d_Y$. Shift $X/\Delta$
up by $h_Y$. The path starts at $h_Y$, the smaller of its two
minimum indices is $c$, and the barriers for the first two
panels are reduced by $12d_Y$. The analogous shift on the
other side is $h_X$. Multiply the two probabilities by independence
and sum over disjoint index choices. The
[checker](../sim/homogeneous/check-local-halves.cpp) keeps only
$-24\le c<287$ and shifted observation heights, including
starting points, in $[-96,288)$.

Mark the short panels where the near barrier fails. For each
of the 16 patterns take the maximum of the required far barriers
at every time. Work backwards from their last endpoint or $H(v)$,
whichever is later. For each possible shifted late index $m$,
impose also the barrier $m-\rho$ on $[3/4,H(v)]$. Keep two masses,
one for all surviving paths and one requiring a dip below
$m+1-\rho$ on that interval. If the far barrier reaches $m+1-\rho$,
propagate both with the far barrier. Otherwise either the step
contains a dip and allows all surviving continuations, or it
stays above $m+1-\rho$ and requires a dip later. This produces
tables for a late index at least $m$ and exactly $m$.

Combine with the step on $[1/2,3/4]$. Either the shifted late
index is $c$ and the early index at least $c$, or the early index
is $c$ and the late index is higher. Sum late indices in the
required class $d_X$, using the survival table for the last class.
Before $1/2$ sum over marks one panel at a time using the dip
transition on marked panels and survival on the others.

When $c<k_0$, a side whose shifted early index reaches $k_0$
has late index $c$ and offset zero. When just one such side is
required, count it on the left with the right unrestricted.
For the reverse order keep only paths with shifted early index
exactly $c$ on the left. This may discard paths but cannot count
any twice.

**Integrating between observations.** For duration $\tau$ let
$\phi$ be the centred Gaussian density of variance $\tau$. By
reflection the free density is $\phi(y-x)$ and, for heights $x,y$
relative to a barrier, the density for a dip is $\phi(x+y)$ if
both are positive and the free density otherwise. For survival
subtract the dip density from the free one. To require a minimum
in $[0,\Delta)$ use survival above zero if either endpoint is
below $\Delta$, and otherwise use
$\phi(x+y-2\Delta)-\phi(x+y)$.

Each box integral is at least its volume times the exponential
of the average log of the product of these densities. The average
uses independent uniforms in the height cells, with the initial
height fixed. The logs add even where consecutive steps share an
endpoint. This gives one factor per step by Jensen. The cells do
not straddle any barrier, so a density that vanishes in the
interior of a box vanishes throughout its interior. Drop such boxes.

* For a Gaussian factor use the density at the midpoints times
  $1-\Delta^2/(12\tau)$. Indeed taking the average log costs the
  variance of the argument divided by $2\tau$, and the variance
  is at most $\Delta^2/6$.
* A positive difference of densities is its first term times
  $1-e^{-z}$, with $z=2xy/\tau$ for survival or
  $2\Delta(x+y-\Delta)/\tau$ for the band with both endpoints
  above it. Since $\log((1-e^{-z})/z)=\log\int_0^1 e^{-tz}\,dt$
  is convex by Hölder and $E z$ is the midpoint value, use the
  midpoint difference with an extra factor for each variable
  distance in $z$. In detail the correction is bounded below by
  $\exp(E\log z)/E z$, which splits into one factor for each
  distance since the two endpoints are independent under the
  uniform box measure.
* For a distance $M+R$ with symmetric offset $|R|\le r<M$,
  averaging $\log(1-R^2/M^2)/2$ gives
  $\exp E\log(1+R/M)\ge1-E R^2/[2(M^2-r^2)]$.
  For $x$ or $y$ with midpoint $i\Delta/2$ use
  $1-1/[6(i^2-1)]$, except in the first cell where the exact
  factor $2/\mathrm e$ exceeds $0.735$. For $x+y-\Delta$ with
  midpoint $i\Delta/2$ use $1-1/[3(i^2-4)]$.

The checker includes one cell width per transition and rounds
weights and propagated masses down in billionths. It brackets
$\pi$ between $3.141592653589$ and $3.141592653590$, uses integer
square comparisons and encloses $e^{-x}$ between
$(1-x/2^{28})^{2^{28}}$ and $(1+x/2^{28})^{-2^{28}}$ with outward
rounding in units of $10^{-18}$. The lower base is nonnegative
throughout. The first eight lower bounds on $\Pr\{V(U)>j/4\}$,
in billionths, are
$$
 91009062,\quad44736549,\quad24808273,\quad13542972,\quad
 7257109,\quad3742537,\quad1879293,\quad899485.
$$
The eighth level exceeds $r_*$ in loss units. Including levels
9 through 18 gives a sum of at least $0.188597301$.

#### Charging the neighbour on each side

**Lemma (Computer-assisted).** For the same central test, the first
twenty probabilities for $U$ have lower bounds in billionths
$$
 \begin{array}{rrrrr}
 146558372 & 69764493 & 35632186 & 18653748 & 9984941 \\
 5282559 & 2770973 & 1449437 & 737045 & 368885 \\
 188391 & 93601 & 46350 & 22222 & 10411 \\
 4819 & 2129 & 919 & 370 & 138
 \end{array}
$$
This uses two independent **one-sided** random variables, each
including a charge for the loss in the neighbouring bin. Neither
the numerical transition sums nor their verification are formalised.
A separate AI agent checked the argument and the rounded barriers.
No human has read this.

Take $v=j/4$ or any of the intermediate budgets used for the mean.
Recall that $k(z)$ is the square root of
$z+(z-A)_+^2/(4A)$. It is concave, with
$k'(z)=1/(2\sqrt{\min(z,A)})$ for $z>0$. Charge each neighbour
by the reduction it could cause in this height allowance **on
its own**. For $0\le l\le v$ set
$$
 P_v(l)=k(v)-k(v-l).
$$
This is convex and vanishes at zero, so
$P_v(l)+P_v(l')\le P_v(l+l')$ whenever $l,l'\ge0$ and $l+l'\le v$.
For $1\le s\le H(v)$ set
$$
 D_v(s)=k(v)-\max_{p\ge s,\ A(p^2-1)\le v}p\sqrt{v-A(p^2-1)} .
$$
This is zero through $s_*=\sqrt{\max(1,(1+v/A)/2)}$. Beyond
$s_*$ the maximum is at $p=s$.

For the half path $X$ and $0\le s\le1$ put
$$
 L_X(s,a)=(1-s)\left[A(a^2-1)+
            \frac{(X(s+a)-X(s))^2}{a^2}\right] .
$$
Let $M_X$ be the infimum of the following two sets of values.

* $X(s)+P_v(L_X(s,a))$ for $0\le s\le1$, $1\le a\le2$ and
  $L_X(s,a)\le v$.
* $X(s)+D_v(s)$ for $1\le s\le H(v)$.

Define $M_Y$ in the same way. A list with $V\le v$ requires
$$
 M_X+M_Y\le k(v). \tag{LB}
$$
In fact take its bin $[-s,t]$ through zero, with $p=s+t$ and
$u=\min(1,s)+\min(1,t)$. Thus $p\ge u\ge1$. For $s\le1$
the preceding bin covers $[-1,-s]$, contributing exactly $L_X$.
Use zero on a side longer than one and do the same on the right.
Write $z=v-L_X-L_Y$. Then
$$
 X(s)+Y(t)\le F(p,u,z)=p\sqrt{z/u-A(p^2-1)} .
$$
With no long endpoint charge, $F\le k(z)$ suffices by the
inequality for $P_v$. For $s>s_*$ hold $t,u,z$ fixed. The derivative
of $F$ in $s$ is $b-Ap^2/b$ for $b=\sqrt{z/u-A(p^2-1)}$.
It is at most the derivative of $s\sqrt{v-A(s^2-1)}$, since
$p\ge s$ and $z/u\le v$. Thus $F+D_v(s)$ is no larger than
$F$ at $s=s_*$, with boundary values by continuity. The same
holds for $t>s_*$, and at most one endpoint needs this argument.
In particular the reduction to $F$ keeps $u$ unchanged.
In either orientation $M_X\le X(1)$, so the two signs are
disjoint by the sign of $X(1)+Y(1)$.

The charge $P_v$ is sharp for this separate use of the budget
when $v\le7A$. Indeed take $s=0$, $L_X=l$ on a unit left
neighbour, and $t=\sqrt{\max(1,(1+(v-l)/A)/2)}\le2$.
One can realise $Y(t)=k(v-l)$ at central cost $v-l$, and
$D_v(t)=0$. Extend by unit bins. Thus no larger function
of just $l$ works in the sum of the two expressions at
the chosen endpoints, with zero charge for zero loss.

**A lower survival function.** Put $n=64$ and give $0\le s<1$
index $i=\lfloor ns\rfloor$. Give $1\le s\le H(v)$ index $n$.
Use closed panels for barrier tests. Translate $X$ down by a
threshold $h$. On a near panel $[q_0,q]=[i/n,(i+1)/n]$ either
require positivity there or impose a far barrier. The latter
option requires $w=1-q>0$. For $r=s+a$ in
$[1+q_0,q+H(v/w)]$, $D=X(r)-X(s)$ and $L_X\le v$ use any
$\mu\ge1/(2\sqrt A)$. The tangent bound
$k(z)\le\mu z+1/(4\mu)$ gives
$$
 \begin{aligned}
 D-P_v(L_X)&\le \mu v+1/(4\mu)-k(v)
                 +D-\mu w[A(a^2-1)+D^2/a^2]\\
 &\le \mu v+1/(4\mu)-k(v)+a^2/(4\mu w)-\mu w A(a^2-1). \tag{FB}
 \end{aligned}
$$
Thus staying above the right side forces
$X(s)+P_v(L_X)>h$. The horizon uses $wA(a^2-1)\le v$.
For the late barrier on $[1,H(v)]$ an upper bound on $-D_v(r)$
is the minimum of zero and
$$
 \mu v+1/(4\mu)-k(v)-(\mu A-1/(4\mu))(r^2-1).
$$
Indeed apply the tangent bound to the square root at any
$p\ge r$ and use $\mu A\ge1/(4\mu)$.

The [checker](../sim/homogeneous/check-local-locations.hpp)
rounds horizons up in units of $1/n$. Over a time cell
$[r_0,r_0+1/n]$ use the late barrier at $r_0$. In (FB) use
$\max(1,r_0-q)$ when the coefficient of $a^2$ is nonpositive
and $\min(2,r_0+1/n-q_0)$ otherwise. Minimise both bounds over
$\mu=m/1000$, starting at $m=662$, incrementing by four below
2000 and by $\lfloor m/100\rfloor$ thereafter, through $m\le40000$.
Replace $k(v)$ in a subtracted term by
$(\lceil10^7 k(v)\rceil-1)/10^7$. Round barriers up to
multiples of $1/96$, raising any below $-2$ to $-2$.

**Only the last dip matters.** On the unshifted path write
$A_i$ for the near minimum on panel $i<n$. Let $C_i$ be the
minimum of height minus far barrier over **all** far panels
from zero through $i$, each on its own time interval. Use
$C_i=-\infty$ from index $l$ onwards, where $l$ is the first
index with a far barrier at least six, or $n-1$ if earlier. Larger entries may be capped since only
indices before $l$ use far barriers.
Thus $C_i$ is nonincreasing. Set
$$
 W_i=\max(A_i,C_i)\quad (i<n),\qquad W=\min_{0\le i\le n} W_i,
$$
where $W_n$ is the minimum of height minus late barrier. Then
$W\le M_X$. Equalities to fixed thresholds on nondegenerate
panels have probability zero by reflection, even at the origin.
The finite number of panels gives strict margins for the infima
when all tests pass.

For $W>h$ require $W_n>h$. If no near panel dips below $h$,
nothing else is needed. Otherwise take the **last** such panel
$i$. It must satisfy $i<l$ and $C_i>h$. These tests suffice
since they cover every earlier dip. For each $i$, work backwards
with the maximum of the late and prefix far barriers, then require
near survival after $i$, a dip on $i$ and no condition earlier.
Sum over the disjoint possibilities, including no dip. This uses
at most 64 cases per half and retains continuous cut positions.
Use the [same Gaussian transition bounds](#two-increments-at-a-common-cut)
with heights in $[-2,6)$ relative to $h$. On a free initial
step use the Gaussian at the midpoint difference with the same
variance correction as for two cells. This only overcharges the
variance since the initial height is fixed.

Use step $1/m$ for heights and starting thresholds, with $m=288$
in `dense` and $m=96$ in `dual` and `integral`. All three use
exactly the same barriers. For $h=i/m$ take the running maximum
of lower survival bounds as the starting height $-h$ increases.
Keep thresholds from $-6+1/m$ to $2-1/m$. The calculation at
$2$ enters only through the running maximum. Extend the table
$p_i$ by zero above the threshold range and by a constant below
it. Assign mass $p_i-p_{i+1}$ to $i$ and the remainder to
$-\infty$. This variable can be coupled below
$T^{(m)}=\lfloor mW\rfloor$ by allocating mass to the nested
survival events from highest to lowest threshold. Split ties
using auxiliary randomness if necessary. Apply this independently
on the two halves. With $K_m=\lceil m k(v)\rceil$, the two signs
give the lower bound
$$
 2\sum_i(p_i-p_{i+1})p_{K_m-i}
$$
on paths with $T_X^{(m)}+T_Y^{(m)}\ge K_m$ in at least one orientation.
This calculation needs only the survival bounds.

#### Where the two cheapest endpoints can lie

**Lemma (Computer-assisted).** In the same setting, the
[location calculation](../sim/homogeneous/check-local-locations.hpp)
adds further paths to the [neighbour bound](#charging-the-neighbour-on-each-side).
The tests keep three different upper bounds on where a low
endpoint can occur. A separate AI agent reviewed the argument and checked the width cutoffs. No human has read this.

**Disjoint gaps.** Write $T_i=\lfloor96W_i\rfloor$,
$T=\min_i T_i$ on each side, $K=K_{96}$ and
$g=K-T_X-T_Y$. The finer sum above requires
$T_X+T_Y\ge\lceil(K_{288}-4)/3\rceil$, since both residues
modulo three are at most two. Start the extra events at
$$
 g_0=1+K-\lceil(K_{288}-4)/3\rceil
$$
and group consecutive gaps up to $b=5,10,17,27,42,64$.
Here $b$ denotes the upper endpoint of the group. At height
increment $q$ call an index low if $T_i<T+q$. Both sides have
at least one low index for every $q\ge1$. A list with $V\le v$
must use two low indices at $q=b$. Otherwise the panel
thresholds sum to at least $K$, contradicting (LB) at those
endpoints.

**Endpoints too early.** Let $q_j=\lceil jb/3\rceil$ for
$j=1,2,3$ and $q_0=0$. Require $T_n\ge T+b$ on both sides.
On the first half mark the **last near dip** below $(T+q_j)/96$
for each $j$. Record the right end $r_j$ of its group of eight
panels, in panel units. There must be a dip since $W<T/96+1/96$
and the late test is high. Use all nondecreasing triples
$r_1,r_2,r_3$ in $8,16,\ldots,56$. On the other half require
no near dip below $(T+q_j)/96$ from index $n-r_{4-j}$ onwards.

A low index at increment $q_j$ on the first side must lie
strictly before $r_j$. Take the least such $j$ for the
chosen endpoint. Its threshold is at least $T_X+q_{j-1}$.
A low index on the other side at increment $q_{4-j}$ would
give $s+t<1$ by the half-open panel assignment. Otherwise the
two thresholds sum to at least $K$, since
$q_{j-1}+q_{4-j}\ge b$. Either way no cheap list is possible.

Enumerate the three last groups exactly on the first side.
If $r_j<r_{j+1}$, require the near minimum on the final eight
panels up to $r_{j+1}$ to lie in the band from $q_j$ to
$q_{j+1}$ relative to $T$, and impose $q_j$ on the rest of
$[r_j,r_{j+1}]$. Impose $b$ beyond $r_3$. The first recorded group
requires a dip below $q_1$ on $[r_1-8,r_1]$. On the other
half impose just the three successive lower barriers with
the complementary splits. Pair probabilities at
$T_X+T_Y=K-g$ independently and sum. Different triples are
disjoint on the first side.

**Endpoints too late.** With the [same overlap and budget](#charging-the-neighbour-on-each-side)
$u,z$, one needs $Au(u^2-1)\le z\le v$. The thresholds at
the chosen panels $i,l$ must obey
$$
 (T_i^X+T_l^Y)/96+G(u)< k(v),\qquad
 G(u)=k(z_0)-u\sqrt{z_0/u-A(u^2-1)},\quad z_0=\min(v,Au^3).
$$
Indeed the reduction to $s_*$ in (LB) preserves $u$ and leaves
$p\ge u$. By superadditivity the two neighbour charges sum to at
most $k(v)-k(z)$. Thus it suffices to bound $k(z)-F(p,u,z)$ below. If $z\le Au^3$, then $F$ is
maximal at $p=u$ by differentiating its square. The difference
$k(z)-F(u,u,z)$ decreases in $z$, since
$z/u-A(u^2-1)\le\min(z,A)$. For $z\ge Au^3$ use $\mu=1/(2\sqrt A)$.
Completing the square gives
$$
 F(p,u,z)\le\mu z-\mu Au(p^2-1)+p^2/(4\mu u).
$$
The right side is nonincreasing in $p$ and equals $F(u,u,Au^3)$
at $p=u,z=Au^3$. Its slope in $z$ agrees with that of $k$ on
this range. This proves the bound. Strictness comes from the
panel tests.

One can substitute any lower bound on $u$ in $[1,u]$ throughout
this argument, since $F$ decreases in $u$ at fixed $p,z$.
Let $R$ be the least $r\in\{65,\ldots,128\}$ with
$A(r/64)((r/64)^2-1)>v$ or a certified $96G(r/64)\ge b$,
using 129 if none. For the latter test round the first term
down by taking the integer square root rounded up after
flooring its square in millionth units, then subtracting
one unit. Round the second term up to a millionth.
Require all low panels at increment $b$ to be at or beyond
$a$ on one side, and $R-a$ on the other. This forces
$u\ge R/64$, which excludes a cheap bin by the width or
height bound. The cases of early and late endpoints are
disjoint. Apply both tests to indices attaining $T_X,T_Y$.
The late test puts their sum at least $R$, so the early
test would make their thresholds sum to at least $K$,
contrary to $g>0$.

For $R\le128$ use splits $a=64,56,48,\ldots$ down to
$R/2$, also $\lceil R/2\rceil$, and all their complements
$R-a$. Take distinct splits in decreasing order. On each side
group the near panels before $a$ into blocks of twelve, stopping
at $\min(a,l)$ and shortening the last block if needed. Take
the block containing the last dip before $a$ below $(T+b)/96$.
Require the far prefix up to its end $z$ at that same height,
that is $96 C_{z-1}\ge T+b$. Require a dip somewhere in the
block and no further such dip before $a$. Include also the
case of no dip with $z=0$ and no far requirement. Drops in
$[l,a)$ for $a>l$ cannot be covered and are discarded. These
choices give disjoint sufficient events for $T_i\ge T+b$
throughout $i<a$.

The desired restrictions on the low indices, at fixed $T$,
are nested as $a$ decreases. Take the running maximum of
their lower probability bounds, starting from zero. Allocate
each increase to disjoint mass on the first side, just as
for the scalar survival bounds. Multiply by the lower bound
at the complementary split on the other side, again pairing
$T_X+T_Y=K-g$. Sum over $T_X$, the splits and the exact gaps
in the group.

**Computing the mass at one threshold.** To get $T=h$
translate down by $h/96$. Use height units of $1/96$ below.
Call the panel range $[0,r_1)$ in the early calculation,
or $[a,n)$ in the late calculation, the remaining range.
The early case on the second half uses the corresponding
complementary first split. Outside this range the near panels
are already certified at one or higher. In the early case
also require $96W_n\ge b$ in shifted units. Inside the
remaining range use two disjoint possibilities.

1. Take the last near dip below zero, at index $i$. Require
   $i<l$, and let both its far prefix and the late test
   pass zero but at least one fail one. If there is no dip,
   test just the late minimum at zero and one. The no-dip
   contribution occurs only in the late calculation.
2. The same prefix and late test pass one. Take the first
   index $f$ of the remaining range where the far prefix
   fails one, automatically the first index at or beyond $l$
   if none fails earlier. If there is no such index, omit this
   term. Require the near minimum from $f$ to the end of the
   range in $[0,1)$. Earlier near values in the range need
   no restriction. Indeed all earlier far prefixes in the
   range pass one. The near band makes every later test pass
   zero and forces at least one failure at one.

The split follows because $C_i$ is nonincreasing. In the
first case a dip at $i$ witnesses failure at one when its far
prefix fails. In the second case the last near dip below zero,
if present, must precede $f$. This accounts for the exact
minimum threshold without subtracting probability bounds.

In the early calculation also require the first-side dip
below $q_1$ on $[x,r_1]$, $x=r_1-8$. If the witness $i$ or
$f$ is in that interval the restriction is automatic. For
$i<x$ require the minimum there in $[0,q_1)$. For $f<x$
either the same interval has minimum in $[0,1)$ and the
part from $f$ to $x$ stays above zero, or the last interval
has minimum in $[1,q_1)$ and the part from $f$ to $x$ has
minimum in $[0,1)$.

**Far transitions.** At every step use a lower wall $x$
for the required tests, taking their maximum. If a failure
is needed, form the higher wall $y$ by including the test
that must fail. In the first case include both tests at one
since failure of either suffices. Work backwards with two
masses, one staying above the lower wall and one also
dipping below the higher wall somewhere. For the latter,
either stay above $y$ now and require a later failure, or
have minimum in $[x,y)$ now and accept all lower-wall
continuations. For $y-x>8$ take only the top band of width
the largest power of two at most $y-x$. This saves transition
matrices and only discards paths. Use the [Gaussian bounds](#two-increments-at-a-common-cut)
for a minimum band of width $w$ by replacing $\Delta$ by $w$
in the reflected density. For the band $[0,w)$ with both endpoints
above it the distance in the log correction is $x+y-w$. With
$D=2(x+y-w)/\Delta$ at the midpoints the factor is at least
$1-1/[3(D^2-4)]$, since observation cells still have width
$\Delta=1/96$. Stop at the last active barrier.
Earlier missing barriers can be raised to the retained height
floor $-2$, keeping this floor distinct from an absent test.
All propagated probabilities are rounded down in billionths.

**Separation at time one.** Each event just counted implies
$W^X_0+W^Y_{64}\ge k(v)$ in physical height units and likewise
for $(64,0)$. Use each test's own threshold mesh. This follows
directly from the scalar test or the early test, and from
index zero being high on both halves in the late test. The
panel-64 threshold on $X$ is at most $X(1)$. On $Y$ the
panel-zero threshold is at most $\max(0,Y(1)-\beta)$ since
$Y(0)=0$, where $\beta$ is the far barrier at time one.
In (FB) the allowed width interval contains $a=1$ there and
$w\le1$. Thus
$$
 k(v)+\beta\ge\inf_{\mu>0}\{\mu v+1/(2\mu)\}=\sqrt{2v}.
$$
If either maximum uses its second entry then
$X(1)+Y(1)\ge\sqrt{2v}$. Otherwise the sum reaches
$2k(v)\ge\sqrt{2v}$. This separates the signs and allows the
score contributions at the first three levels to use the
whole interval $|B(1)-B(-1)|<\sqrt{2v}$.

With the [half-path program](../sim/homogeneous/check-local-halves.cpp)
in mode `locations` this adds the following lower bounds to
the first nine neighbour probabilities, in billionths.
$$
 \begin{array}{rrr}
 14972427 & 10175654 & 7029719 \\
 4636432 & 2954482 & 1813273 \\
 1075872 & 593863 & 329895
 \end{array}
$$

#### A second threshold for shallow dips

**Lemma (Computer-assisted).** In the same central test, the
following are lower bounds in billionths on $\Pr\{V(U)>j/4\}$.
Add the early and late columns to the two-depth column. These sums
exceed the [previous scalar and location bounds](#where-the-two-cheapest-endpoints-can-lie)
through level eleven. Levels 12 through 20 use the coarser mesh alone.

| $j$ | Two depths | Early | Late | $j$ | Two depths |
|--:|--:|--:|--:|--:|--:|
| 1 | 155201096 | 6896344 | 615965 | 12 | 243086 |
| 2 | 78134504 | 6299464 | 233385 | 13 | 129009 |
| 3 | 42579308 | 4959969 | 110114 | 14 | 67834 |
| 4 | 24352200 | 3514203 | | 15 | 34494 |
| 5 | 14249987 | 2093334 | | 16 | 17252 |
| 6 | 8250653 | 1378169 | | 17 | 8287 |
| 7 | 4752063 | 870670 | | 18 | 4024 |
| 8 | 2714596 | 531977 | | 19 | 1745 |
| 9 | 1528025 | 313982 | | 20 | 726 |
| 10 | 838261 | | | | |
| 11 | 476787 | | | | |

A separate AI agent checked the barrier argument and tested the
scalar and early witnesses on a four-panel model. The intermediate
splits, late calculation and final integration have had no independent
AI review. No human has read this.

**A smaller budget after a shallow dip.** Use the [neighbour charge](#charging-the-neighbour-on-each-side)
at $v=x/12000$. Set $c=\max(1,\lfloor\sqrt{121x/3000}\rfloor)$.
When $X(s)\ge h-c/96$, an endpoint with $X(s)+P_v(L_X)\le h$
needs $P_v(L_X)\le c/96$. Choose $z=B/12000<v$ with
$P_v(z)\ge c/96$. Thus $L_X\le z$, and the far horizon now uses
$H(z/w)$. For $\nu\ge k'(v-z)$, convexity of $P_v$ gives
$$
 \nu L_X-P_v(L_X)\le\nu z-P_v(z)\le\nu z-c/96.
$$
As in (FB), complete the square in the increment $D$ to obtain
$$
 D-P_v(L_X)\le
 \nu z-c/96+a^2/(4\nu w)-\nu w A(a^2-1).
$$
Use the smallest positive $B<x$ passing the test with $k(v)$
rounded down as before and $k(v-z)$ rounded up to a multiple of
$10^{-7}$. The [program](../sim/homogeneous/check-local-depth.hpp)
checks that such a $B$ exists. Use the same panel and width bounds
and the same slope grid as (FB), discarding slopes below $k'(v-z)$.
On the shorter horizon minimise with the original full prefix
barrier, keeping that barrier if there are no slopes. Outside
the shorter horizon the new panel imposes no condition.

For panel zero keep the full barrier everywhere. For each $i$
before the previous limit $l$ take the prefix through $i$ of
these new barriers, giving a nonincreasing sequence of far minima
$C'_i\ge C_i$. Set both to $-\infty$ from $l$ on. Replace $W_i$
on the near panels by
$$
 W_i^*=\min\{\max(A_i,C'_i),\ \max(A_i+c/96,C_i)\}.
$$
Keep $W_n^*=W_n$ and take the minimum $W^*$ over all panels.
If $W_i^*>h$, a point below $h-c/96$ must be covered by the
full barrier, and one in $[h-c/96,h]$ by the shallow barrier.
This gives $W\le W^*\le M_X$. The thresholds at indices zero
and $n$ are unchanged, preserving [separation at time one](#where-the-two-cheapest-endpoints-can-lie).

**Two last dips.** Translate the test threshold to zero and use
units of $1/96$. Record the last near panel $a$ with minimum below
$-c$ and the last $b$ with minimum below zero. Use $-1$ for a
missing dip. Sum over $-1\le a\le b<l$. Require the full far
prefix through $a$, the shallow prefix through $b$ and the late
test, all at zero. Omit any prefix indexed by $-1$. These conditions
are necessary and sufficient for $W^*\ge0$ at the translated
threshold. Before $a$ impose nothing, and on $a$ require the
deep dip if present. If $a<b$, require survival above $-c$
between the two panels and a minimum in $[-c,0)$ on $b$.
After $b$ require survival above zero. Use the previous Gaussian
bounds, combining consecutive equal far walls and reusing identical
suffixes of backward products. The scalar convolution uses $m=288$
on rows 1 to 6, $m=192$ on rows 7 to 11 and $m=96$ at all
109 budgets for the mean.

**Disjoint gaps.** Use $T_i=\lfloor96W_i^*\rfloor$,
$T=\min_i T_i$ and $K_m=\lceil m k(v)\rceil$. On each pair
take exact gaps $g=K_{96}-T_X-T_Y$ from 2 to 64. Write
$q=m/96$ for the fine to coarse ratio. On rows 1 to 6 the
values of $K_{288}$ are $144,204,252,300,347,395$. Hence
$K_m\ge qK_{96}-1$ on all nine rows with location additions,
including those with $q=2$. The two fine indices sum to at most
$q(K_{96}-g)+2(q-1)<K_m$. Thus the additions are disjoint from
the two-depth scalar event. Use successive groups ending at
$d=7,16,27,43,64$. Translate $T$ to zero on each side and use
units of $1/96$ throughout the location calculation.

**Early endpoints.** Require the late test at least $d$ on
both sides, raising this to $\max(d,27)$ on rows 5 to 9.
For a split $r=8,16,\ldots,56$ require the near path at least
$d$ from panel $r$ onwards. Use the complementary split $64-r$
on the other side. Any two low indices at increment $d$ must
then sum to less than 64. Their endpoints have $s+t<1$.

On rows 1 to 4 insert a test between each pair of successive
splits $r,r+8$. Require the first path at least $\lceil d/2\rceil$
on panels $[r,r+8)$ and at least $d$ thereafter. Use the same
requirements starting at $64-r-8$ on the other half. If two
low indices sum to at least 64, both must lie in the intermediate
blocks. Then their combined increment is at least $d\ge g$,
excluding the pair by (LB). In particular indices attaining
$T_X,T_Y$ must still sum to less than 64.

With $T=0$ fixed, the resulting sequence of events increases on
the first half and decreases on the second. Allocate increases
in the running maximum on the first half and multiply by the
complementary lower probability on the other, as in the
[late calculation](#where-the-two-cheapest-endpoints-can-lie).

To impose $T=0$ exactly, tighten the conditions from threshold
zero to one in three steps. Count the first failure. In the
following description all along-path minima are in shifted units.
Only near panels before $r$ can witness a failure.

1. Raise the far thresholds to one. Use the two last dips above,
   with $0\le b<r$. Require the far tests through $a,b$ to pass
   zero and at least one to fail one.
2. With the far thresholds at one, raise the shallow near threshold
   from zero to one. Let $a$ be the last dip below $-c$ as before,
   and $b$ the first shallow far failure at one. Require
   $a<b<r$, full prefix through $a$ at one, shallow prefix through
   $b-1$ at one and shallow failure at $b$ (automatic at $l$).
   After $a$ stay above $-c$ up to $b$ and take the minimum
   on panels $[b,r)$ in $[0,1)$.
3. Raise the deep near threshold from $-c$ to $1-c$. Let $a$
   be the first full far failure at one, $b$ the last near dip
   below one. Require $0\le a\le b<r$, the full prefix through
   $a-1$ and shallow prefix through $b$ at one, and full failure
   at $a$. Take the minimum on panels $[a,b]$ in $[-c,1-c)$.
   Either panel $b$ hits this band, or it has minimum in $[1-c,1)$
   and the earlier part hits the band.

These conditions follow from the two nonincreasing far minima.
For example, in the last step only indices from $a$ on need the
deep near test, and the first two steps already passed. In each
case use the same two far transition sums as before to impose a
failure within a surviving path. All sums use nonnegative terms.

**Late endpoints.** On rows 1 to 3 use the same $G(u)$, cutoff
$R$ at increment $d$, splits $a,R-a$ and allocation as for
[one depth](#where-the-two-cheapest-endpoints-can-lie). The width
argument still applies since $W_i^*$ is bounded by the charged
height for every admissible endpoint on panel $i$. Require
$W_i^*\ge d$ in shifted units on every panel $i<a$, and $T=0$.
These events are nested as $a$ decreases. A pair of indices
attaining $T_X,T_Y$ now sums to at least $R\ge65$, separating
these paths from all early events in the same orientation.

Use two disjoint sufficient conditions on a half path.

1. If no near minimum from $a$ on falls below $-c$, mark the last
   block of twelve before $a$ with a dip below $d$, exactly as
   for one depth. Require the full far prefix at $d$ through
   the end of this block and no later dip below $d$ before $a$.
   Allow no dip with no prefix requirement. Drop paths with a
   dip below $d$ on $[l,a)$ if $a>l$. Start the remaining
   range at $a$.
2. Otherwise use the last block $[x,z)$ with a dip below $-c$
   on $[a,l)$, cutting at multiples of twelve and at the ends.
   Require the full far prefix $C_{z-1}\ge d$. This covers every
   panel before $z$, including the dip. Leave the near path
   before $x$ free. Start the remaining range at $z$.

On the remaining range through panel 63 require $A_i\ge-c$,
including beyond $l$. Require the minimum of $\max(A_i,C'_i)$
there and the late test $W_{64}$ to lie in $[0,1)$. This suffices
for $T=0$ since $\max(A_i+c,C_i)\ge0$ on that range. It can
discard paths where only this second term falls below one.
Compute the band by the two one-depth witnesses with $C'_i$
in place of $C_i$ on the remaining range. Replace a free near
segment there by survival above $-c$, and a dip below zero
on the last such panel by a minimum in $[-c,0)$. The full
prefix before the range remains in force. A four-panel check
in the [program](../sim/homogeneous/check-local-depth.hpp)
compares these sufficient conditions with the minimum directly.

#### Other disjoint paths and the combined sum

**Paths falling on both sides.** At the first level there is
a disjoint contribution of at least $3194$ billionths, already
for $U$. Write $B_\pm(r)=B(\pm r)$. On each side let $-d_\pm$
be the minimum over $[0,.34]$ rounded down to a multiple of $.02$.
Use $d_\pm$ from $.02$ to $1.60$. On a side with depth $D$ and
opposite depth $E$, require the following bounds on that side's
Brownian motion.
$$
 \begin{array}{c|cc}
 r & \text{lower}&\text{upper}\\\hline
 {[.34,.50]}&-D-.62&\\
 {[.50,.60]}&-D-.74&\\
 {[.86,1.20]}&&-E-.50\\
 {[1.50,2.86]}&&-E-1.62
 \end{array}
$$
Also require $|B_+(.5)-B_-(.5)|<.5$. This excludes both signs of
the central test since each of $h_X+h_Y,A_X+h_Y,A_Y+h_X$
is at most $(X(.5)+Y(.5))/\Delta$ in the chosen sign.

To see why the loss must exceed the first level, suppose otherwise.
Reflect so the bin containing zero is $[-x,t]$ with $x\ge t$.
Then $p=x+t<1.2$, $x\ge.5$ and $t<.6$. If $x\ge.86$, then $t<.34$
and $B_+(t)-B_-(x)\ge.50$. This contradicts the central increment
bound, with equality on a fixed wall a null event.

Otherwise the preceding endpoint is at distance $x+a\in[1.50,2.86]$.
For $t$ in the three successive panels starting at $t_0=0,.34,.50$
we have
$$
 B_+(t)-B_-(x+a)\ge 1.62-\eta,\qquad \eta=0,.62,.74
$$
respectively. Take $i/1000\le x\le(i+1)/1000$ and
$w=1-(i+1)/1000$ for $500\le i<860$.
With $u=((i/1000+t_0)^2-1)_+$, the two-increment Cauchy
bound above gives
$$
 [B_+(t)-B_-(x+a)]^2
 \le [1+u+1/w+(e-u)/w^2](v-Ae),\qquad
 e=p^2-1+w(a^2-1)\ge u .
$$
Indeed at fixed $e$ the coefficient $p^2+a^2/w$ decreases
with $p^2$. The [checker](../sim/homogeneous/check-local-sharing.py)
maximises the quadratic over $e\ge u$ and gets strictly less
than $(1.62-\eta)^2$ on every feasible panel.

For the probability use the [reflected transition bounds](#an-explicit-crossing-at-the-first-level)
with height cells of width $.01$. On each side shift up by $D$.
At time $.34$ and shifted height $y\ge0$ the density for the
minimum in $[0,\delta)$, $\delta=.02$, is
$$
 \phi_{.34}(j)-\phi_{.34}(y+D),\qquad
 j=\begin{cases}|y-D|& y\le\delta,\\
 y+D-2\delta&y\ge\delta.
 \end{cases}
$$
This follows by subtracting survival above $\delta$ from survival
above zero. Use the largest $j$ for the first Gaussian and the
smallest $(y+D)^2-j^2$ for the factor multiplying it,
$1-\exp(-[(y+D)^2-j^2]/.68)$.

Propagate forward from $.34$ to $.50$, and from $2.86$ back to
$.60$ in coordinates shifted up by $E$. At $.60$ a height $y$ in
the first coordinates is $y+E-D$ in the second. The shift is a
whole number of cells. This lets the backward step to $.50$ depend
only on $D-E$. Use the finite height ranges in `falling_mass`,
discarding paths outside them at the indicated times. Multiply
the two sides' masses for each depth pair and pair of cells at
$.50$ whose unshifted heights differ throughout by at most $.50$.
Equality has probability zero. The depths label disjoint events.

**Averaging the pairs.** For any list, $V(C_d)$ is the integral
over $-1<x<0$ of the sum of the two scaled pointwise excesses.
Use the pair test at 74 right endpoints $v_i$. Start at zero,
take 40 steps of $1/80$, 22 steps of $1/20$ and 12 steps of
$1/10$. If the test excludes every cheap pair at $v_i$, credit
$v_i-v_{i-1}$ to the integrand. Even if several tests succeed,
the credit is at most the largest such $v_i$. For each list
this holds away from its finitely many cuts and their translates.
Thus the integrated credit is valid simultaneously for all lists.
Its expectation uses just the probability $p_i$ at one location
by stationarity of the increments and Tonelli. The lower sum is
$$
 2d(E U-b)\ge\sum_i(v_i-v_{i-1})p_i
 \ge\frac{7087379159}{80\cdot10^9}.
$$
The central levels and this integrated claim are separate
consequences. They may use the same paths.

**One cut chosen anywhere in an interval.** For $v=j/4$ use the
following parameters in hundredths. Each of the last two columns
is a probability lower bound in billionths, first with the new cut
fixed at zero, then allowing the whole interval $[-h,h]$.
$$
 \begin{array}{c|rrrrrr|rr}
 j&h&G&L&M&R&C&0&[-h,h]\\\hline
 1&20&56&115&119&145&6&302553&634284\\
 2&31&86&145&130&182&13&57317&103937\\
 3&41&123&165&140&221&23&4085&5338\\
 4&49&168&185&148&249&32&39&41
 \end{array}
$$
Write $B_\pm(r)=B(\pm r)$. Round the minimum of each $B_\pm$ on
$[1,R]$ down to a multiple $m_\pm$ of $.05$. Require
$$
 m_\pm>G,\qquad \max_{[0,h]}B_\pm\le m_\pm-G,\qquad
 |B_+(.5)-B_-(.5)|<\sqrt v .
$$
The last condition separates these paths from **both** signs of
the central test at this level. Indeed $A_X+h_Y$ and $A_Y+h_X$
are each at most $(X(.5)+Y(.5))/\Delta$ and $k_0\Delta\ge\sqrt v$.
This rules out even the case where just one inequality suffices.

For $z=0$ require the joint minimum on the two copies of $[1,3]$
to be at least $L$. For $z=.05,.10,\ldots,L$ require it to lie
in $[L-z,L-z+.05)$ and require at least one half to visit
$-z-C$ or lower by time $h$. These cases are disjoint. In each,
with $T=d^{3/2}$ and $F(x)=B(x)+Tx^2/2$, there is a cut
$r\in[-h,h]$ with $F(r)\le-z$, since $Th^2/2\le C$. Use $r=0$
in the first case. One such cut works for every cheap list.

**Comparing scores.** Suppose $V(C_d)\le v$. Write $[-s,t]$ for
the bin containing zero, $\ell=s+t$, $a,c$ for the adjacent
widths, $u=s+a$, $w=t+c$ and $n=u+w$. If $s\le h$, the left
neighbour has overlap at least $1-h$. Its width is at most
$\min(2,\sqrt{1+v/[A(1-h)]})\le R-h$, so $B_-(u)\ge m_-$.
That neighbour alone spends at least
$$
 (1-h)[A(a^2-1)+G^2/a^2]>v.
$$
When $G^2\le A$ the bracket is smallest at one, and otherwise
it is at least $2G\sqrt A-A$. Thus $s,t>h$ by symmetry.
If $\ell\ge M$, the central overlap is at least $M$ since
$M<1+h$, and $AM(M^2-1)>v$. Hence $\ell<M$, $s,t<1$ and
the three overlaps are $1-s,\ell,1-t$.

Set $P=B_-(u)$ and $D=B_+(w)$. Both are at least $L-z$ since
$1<u,w<3$. Write $X=P-B_-(s)$, $Y=D-B_+(t)$ and
$Z=B_+(t)-B_-(s)$, so $P-D=X-Y-Z$. By the
[score expansion](#grouping-paths-by-height-barriers) the old
score is
$$
 \begin{aligned}
 &3A(u^3+w^3)+3A(sau+tcw-st\ell)+Q+TJ,\\
 &Q=X^2/a+Z^2/\ell+Y^2/c,\qquad
 J=(u+s)X+(t-s)Z+(w+t)Y .
 \end{aligned}
$$
Both new widths $u+r,w-r$ exceed one. Put
$p=[T(u^2+w^2)/2+2L]/n$. Cauchy's inequality on the two
chords gives a lower bound on their total score, for any
$|g|\le1.9$,
$$
 \frac{(F(-u)+F(w)-2F(r))^2}{n}
 \ge np^2+2p(P+D+2z-2L)\ge np^2-Tg(P-D).
$$
Indeed $P+D+2z-2L\ge|P-D|$, and $2p/T\ge n/2+4L/(nT)\ge1.9$
by $n\ge3$ and $8L<9T$. The free choice of $g$ lets us reduce
the cost of bounding the old linear term.

The remaining noise budget is
$$
 W=v-A[\ell(\ell^2-1)+(1-s)(a^2-1)+(1-t)(c^2-1)]
 \ge (1-s)X^2/a^2+Z^2/\ell+(1-t)Y^2/c^2 .
$$
Thus $Q\le W\max\{a/(1-s),c/(1-t)\}$ and
$(J+g(P-D))^2\le W K_g$ with
$$
 K_g=\frac{a^2(u+s+g)^2}{1-s}+\frac{c^2(w+t-g)^2}{1-t}
       +\ell(t-s-g)^2 .
$$
Subtracting, the gain is at least
$$
 \frac{4L^2}n+TLn+(TL-3Auw)\frac{(u-w)^2}n
 -3A(sau+tcw-st\ell)-W\max\{a/(1-s),c/(1-t)\}-T\sqrt{WK_g}.
$$
The [checker](../sim/homogeneous/check-local-groups.py) proves
strict positivity by rational bisection in $(s,\ell,a,c)$ on
$[h,M/2]\times[1,M]\times[1,2]^2$, using symmetry to take $s\le t$.
Discard boxes with $t<s$ or $W<0$. Choose one $g$ per box by
minimising the quadratic with the weights and the three offsets
$u+s,w+t,t-s$ at their upper bounds, clipping to $[-1.9,1.9]$.
For this same $g$ use the worse of both endpoints for each
square. Take worst endpoints in the remaining terms, dropping
any positive contribution from the $(u-w)^2$ term. Use
$2.618<T<2.620$ and square only after checking the sign.
This excludes every such list by a strict three-to-two win.

**Counting paths.** Use the [reflection sums](#grouping-paths-by-height-barriers)
in hundredths. Keep $m_\pm\le3.50$. On each half keep heights in
$[-2.5,3.5]$ at $h$ and $[-3,4]$ at $.5$. At $1,R$ subtract the
corresponding $m_\pm$ and keep both translated heights in $[0,4]$.

* On $[0,h]$ enforce the upper barrier. For $z>0$ distinguish a
  required visit to $-z-C$, no visit, or no extra condition.
  To require a visit with the endpoint above that level, reflect
  in the lower level and subtract the two densities for hitting
  both levels in either order. Two reflections shift the endpoint
  by twice the barrier separation, once with each sign. To forbid
  the visit subtract both single reflections from the free density.
  Take positive parts after taking worst endpoints.
* On $[1,R]$ require a translated minimum in $[0,.05)$. If either
  endpoint is in the band, survival above zero suffices. Otherwise
  the density is $\phi(x+y-.10)-\phi(x+y)$ for translated heights
  $x,y$ and the centred normal density of variance $R-1$. Use the
  lesser endpoint value in $x+y$. The difference is log concave,
  being a Gaussian times $1-\exp[-.10(x+y-.05)/(R-1)]$.
* On $[R,3]$ with starting height $y$ above the required barrier,
  survival has probability $2\int_0^y\phi$ with variance $3-R$.
  For a minimum within $.05$ of the barrier the lower limit becomes
  $(y-.05)_+$. This probability increases up to $.05$ and decreases
  thereafter. Use the worse endpoint and right rectangle sums.
  For $z>0$ separate a minimum in the joint band from one above it.
  If $m_\pm=L-z$ that half already hit the band by time $R$.

Group the half-path masses by the cell at $.5$ and pair only cells
whose greatest separation is at most $\sqrt v$, ignoring null
boundaries. For $z>0$ count a visit on the left with the right
unrestricted, then a visit on the right with none on the left.
In each case count both orders for one outer minimum in the band
and one above, and one order for both in the band.

The checker evaluates free transitions by convolution and the
$x+y$ kernel by reversing one vector first. Round both inputs
down to multiples of $10^{-10}$, multiply the polynomials as
integers in base $2^{80}$, then round down to $10^{-18}$.
Each coefficient is at most $1500\cdot10^{20}<2^{80}$, so no
carry reaches another coefficient.

Add only the last column to the corresponding central lower sums.
At level one include also the falling paths. These have both
$B_\pm(1)<0$, whereas the table requires both $B_\pm(1)>G$.
For this half-unit calculation the first-level lower bounds in billionths are
$91009062+3194=91012256$ for $U$ and
$91012256+634284=91646540$ for $Q_2$.
In fact this sum already works with $D_{\rm cut}$ in the
[32-level count](#how-much-do-crossings-contribute). The central
test uses $U\le D_{\rm cut}$. For the additions, if the common
mark $\tau$ is nonnegative take the list testing the left triple
$(a,i,\tau,k)$. Its middle bin contains zero and the test above
applies to exactly this triple. For $\tau<0$ use the right triple
of the other list. Thus, writing $N(M)$ for the count at $M$,
$$
 E N(H_1)\ >\ E N(D_{\rm cut})\ \ge\ 0.189344095 .
$$
The step from $D_{\rm cut}$ to $H_1$ gains more than $3.4\cdot10^{-45}$ by the
[explicit crossing at the first level](#an-explicit-crossing-at-the-first-level).
Those paths have $V(D_{\rm cut})<0.24$ so they are outside the
first-level contributions just counted. For the next step
[(D1)](#a-first-level-crossing-from-a-dip-between-possible-cuts) gives
$E[N(H_2)-N(H_1)]>3.92\cdot10^{-8}$ from the first level alone.
The [tube in (D2)](#the-second-triple-can-change-all-32-decisions-at-once)
adds 32 times its probability. These two path events are disjoint
since the tube has $W(\pm r)>-1.50$ throughout $[1.21,1.50]$
while the shifted event has $W(t)\le0$ and $W(u)=W(t)-1.50$
in the chosen orientation.

For the half-unit total at $H_2$ use the two disjoint additions in the
[dip calculation](#a-first-level-crossing-from-a-dip-between-possible-cuts).
For the unshifted addition the difference at half a unit excludes
both signs of the central test. On the side of the dip the height at
one is in $[-0.40,0.55]$. The falling paths require both heights
below $-0.50$ and the first row of the table requires both above
$0.56$. The shifted subset has $V(D_{\rm cut})\le V(H_1)<0.24$,
so it is also outside the previous first-level contributions.
Thus we can add $500+8$ billionths at level one, giving
$$
 \Pr\{V(H_2)>1/4\}\ge0.091647048,\qquad
 E N=E N(Q_{23})\ge E N(H_2)\ge0.189344603 .
$$
Only the disjoint subset of the reversals is added here.
Different levels may count the same path.

**Combining with (LB).** To use the [neighbour charges](#charging-the-neighbour-on-each-side)
at levels one through three, group the score events by the cell
at **one** instead of one half. Change the separating condition
to $|B_+(1)-B_-(1)|<\sqrt v$. This lies inside the
[separating interval](#where-the-two-cheapest-endpoints-can-lie)
for both signs of the neighbour and location tests. The separating condition was unused
in the score calculation. For these rows omit the observation
at $.5$, use a free step from $h$ to one, and match the two
untranslated cells at one by the same maximum separation rule.
The [group checker](../sim/homogeneous/check-local-groups.py)
keeps heights in $[0,7.50)$ at one and gives the following
billionths.

| Level | With cut fixed at zero | With cut in the interval |
|---:|---:|---:|
| 1 | 367267 | 749035 |
| 2 | 67943 | 121200 |
| 3 | 4671 | 6094 |

**Lower walls at larger distances.** These stronger
bounds in billionths replace the three rows above before
the short-cut refinement below. They still use just **one two-bin split** against
every affordable central triple.

| Level | Fixed at zero | In the interval | $L$ | End of step and new height |
|---:|---:|---:|---:|:--|
| 1 | 842061 | 1368011 | 105 | (160,95), (180,85), (200,50), (300,10) |
| 2 | 137232 | 184654 | 130 | (200,100), (220,75), (245,40), (300,20) |
| 3 | 6846 | 7327 | 150 | (250,100), (300,50) |

Use hundredths as before. Retain $h,G,M,R,C$, the conditions on
$m_\pm$, the visit requirement and the separation at one. Replace
the common lower height $L$ on $[1,3]$ by a function $l$ equal to
the new $L$ through $R$, then taking the indicated step values.
For the joint minimum used to decide $z$, take the minimum of
$B_\pm(x)+L-l(x)$ on both sides. The two outer noise heights
therefore satisfy $P\ge x-z$, $D\ge y-z$ with $x=l(u)$ and $y=l(w)$.
As before the early gap forces $s,t>h$ and the central width
$\ell<M<1+h$.

Write $m=(x+y)/2$ and $q=(u^2+w^2+4m/T)/n$. For any real $g$
use the tangent to the squared chord sum divided by $n$ at
$nT\max(q,|g|)/2$. Since the chord sum is at least
$nTq/2+(P+z-x)+(D+z-y)$, the split scores at least
$$
 nT^2q^2/4-3An(|g|-q)_+^2-Tg(P-D)+Tg(x-y).
$$
Here the two chords are directed outwards from the dip. The
penalty for a larger $|g|$ lets a high near endpoint compensate
for a low far one.

Now choose $\lambda>\max\{1,a/(1-s),c/(1-t)\}$.
Completing a square in each of $X,Y,Z$ against its part of
the noise budget gives
$$
 Q+T[J+g(P-D)]\le\lambda W+3A\left[
 \frac{a^2(u+s+g)^2}{\lambda(1-s)-a}+
 \frac{c^2(w+t-g)^2}{\lambda(1-t)-c}+
 \frac{\ell(t-s-g)^2}{\lambda-1}\right].
$$
Subtracting, the terms of the gain outside this upper bound are
$$
 \frac{4m^2}{n}+Tmn+(Tm-3Auw)\frac{(u-w)^2}{n}
 -3A(sau+tcw-st\ell)+Tg(x-y)-3An(|g|-q)_+^2 .
$$
In the [checker](../sim/homogeneous/check-local-groups.py)
`stepped_score` bisects the same four dimensions as before.
Use the lowest $x,y$ on the box, so the two bounds on $P,D$
still hold. Use $2.6189<T<2.619$ and worst endpoints, dropping
the positive part of the coefficient of $(u-w)^2$.
Floating point proposes $\lambda,g$ in units of $1/1024$. A box
passes only by rational comparisons, including positivity of all
three denominators and of the resulting lower gain.

For the mass calculation only the continuation from $R$ changes.
Work backwards on the steps in coordinates above each lower wall.
Carry the mass staying nonnegative and the portion also visiting
$[0,.05)$ on at least one step. For this second mass either visit
the band on the current step and keep all surviving continuations,
or stay above $.05$ and require a later visit. Use the same reflected
density differences as on $[1,R]$. Translate heights by each drop
when passing to the next step. The function `descending` truncates
the intermediate heights to the first 780 cells plus the cumulative
drop in cells, omitting index changes greater than 280 within a step.
On the last step use the same integrated survival and visit bounds
as before. These events at a given level can overlap the old ones.

**Separating short cuts from the score walls (Computer-assisted).**
The table bounds $\Pr\{V(Q_2)>j/4\}$ and
$\Pr\{V(D_{\rm cut})>j/4\}$ from below in trillionths on events
disjoint from the credited paths for $U$. These rows replace
the descending-wall credits. Use one row per level. The second
test can retain one old cut and move the other.
The [score checker](../sim/homogeneous/check-local-groups.py)
and [barrier sums](../sim/homogeneous/check-local-rivals.cpp)
were reviewed by a separate AI agent. The review included
independent summation using the same transition kernels and
cross-checks of the strip probabilities. No human has read this.

| Test | $j$ | Mass | $h$ | $C$ | End of step and height |
|:--|--:|--:|--:|--:|:--|
| $Q_2$ | 1 | 2707294252 | 20 | 6 | (145,105), (160,95), (180,85), (200,50), (300,10) |
| $Q_2$ | 2 | 499473385 | 31 | 13 | (182,125), (200,95), (220,70), (245,35), (300,15) |
| $Q_2$ | 3 | 53261373 | 41 | 23 | (221,145), (250,95), (300,45) |
| $D_{\rm cut}$ | 1 | 2806169896 | 16 | 4 | (145,115), (160,105), (180,95), (200,60), (300,20) |
| $D_{\rm cut}$ | 2 | 926578855 | 18 | 5 | (182,150), (200,120), (220,95), (245,60), (300,40) |
| $D_{\rm cut}$ | 3 | 325695677 | 18 | 5 | (221,175), (250,125), (300,75) |

**The path conditions.** Read the parameters in hundredths. Use
the same $v=j/4$, $B_\pm$ and $T,A$ as above. Let $z$ be the
joint maximum of $-B_\pm(x)-Cx/h$ on $[0,h]$, rounded down to
a multiple of $.05$. On each half path use a separate upper bound
$b$ on $B_\pm$ there. Since $Th^2/2\le C$, some $|r|\le h$
satisfies $F(r)\le-z$. Require the displayed lower steps $l$ on
$B_\pm+z$ starting only at $1+h$. Additional lower walls on
$[1,3]$ depend on $d'=b+z$ and will exclude the short cuts.

Use $|B_+(1)-B_-(1)|<\sqrt{2v}$ for separation. The
[time-one argument](#where-the-two-cheapest-endpoints-can-lie)
applies to both orientations of the central calculation.

**Which reply to use.** Keep the central triple with cuts
$-u,-s,t,w$, $u=s+a$, $p=s+t$, $w=t+c$, and heights $P,M,N,D$
as above. Reflect so $s\le t$. If $s,t>h$ for the first test,
or if $t\le1-h$ for the second test, use the two-bin challenger
at $r$. In the first case the old bound on $p$ gives $t<1$.
In the second $s\ge1-t\ge h$. Hence both outside cuts have
distance at least $1+h$ and the same [descending-wall calculation](#other-disjoint-paths-and-the-combined-sum)
applies. The function `rival_scores` uses $p<1.19,1.30,1.40$
respectively, verified by the middle width cost. For the second
test it intersects the range of $t$ with $t\le1-h$.

Write $q=(1-t)_+$ on the remaining triples. When $q>0$ we
have $w\ge2-h\ge1+h$, so $D\ge l(w)-z$. A step beginning at
$x$ requires $c\ge\max(1,x-1+q)$. For either test put
$$
 \rho(f,g,S)=\min_{a\ge f}\{.5715(a^2-1)+g^2/(a^2+S)\}.
$$
Evaluate at $f$ if $.5715(f^2+S)^2\ge g^2$, otherwise use
$2g\sqrt{.5715}-.5715(1+S)$ for $g\ge0$.

**First test, $s\le h$.** The left endpoint distance $u$
cannot exceed the first step end by the left width cost,
as checked in `short_cut`. Suppose $M\le b$ and $(P-M)^2\ge g^2$,
$g\ge0$. The total loss in excess units is at least
$$
 (1-s)\rho(f,g,0)+1.143(s-q)
 +q\min_x \rho\big(\max(1,x-1+q),(l_x-d')_+,s\big),
$$
where $f$ is any lower bound on $a$ at least one and $l_x$
is the height of the step starting at $x$. Indeed $p\ge1+s-q$
and its overlap is at least one. For $q>0$ the overlap is $p$
and $pq\le s$. By Cauchy the increments from $-s$ to $w$ cost
at least $q(D-M)^2/(pq+c^2)$. For $q=0$ omit the last term.

Use cells of width $.001$ for $s$ and $.01$ for $q$ and $u$.
For each cell of $u$, raise the wall on $P+z$ until taking $g$
to be the positive part of that wall minus $d'$ makes the lower
cost exceed $v$ for all compatible cells. Indeed $(P-M)^2\ge g^2$
follows from the two walls for $g>0$ and always holds for $g=0$.
Use $s\le u-1$, $f=\max(1,u-s)$, worst endpoints and round $f$ down to hundredths.

**Second test, $q\le h$.** Retain $t$ and move $-s$ to $-q$.
Put $\delta=s-q$, $o=1+\delta$ and $e=1-s$. The middle overlap
is $o$, and $p\ge o$ so $Ao(o^2-1)\le v$, giving
$\delta<.40$ and $e\ge.40$. Write
$$
 \alpha=(P-M)/a,\qquad \beta=(N-M)/p,\qquad \gamma=(D-N)/c.
$$
The two old slopes directed outwards are
$L=\alpha+T(u+s)/2$ and $R=\beta+T(t-s)/2$. Their sum is positive,
since $|\alpha+\beta|\le\sqrt{v(1/e+1/o)}<T$.
Both outward increments increase by $M-B_-(q)+T(s^2-q^2)/2$,
and the widths change by $\delta,-\delta$. The tangent
$X^2/y\ge 2LX-L^2y$ and its counterpart for $R$ therefore bound
the gain below by
$$
 (L+R)\{2(M-B_-(q))+\delta[T(s+q)-L+R]\}.
$$
A nonpositive gain implies
$$
 M\le b+\delta(\alpha-\beta)/2+K,\qquad
 K=T\delta(a+\delta-1)/4
$$
since $s-t-2q\le\delta-1$. This is also valid for a move
of length zero.

Let $W=v-.5715[o(o^2-1)+e(a^2-1)]$. For $q>0$ the vector
$Z=(\sqrt e\,\alpha,\sqrt o\,\beta,\sqrt q\,\gamma)$ has squared
norm at most $W-.5715q(c^2-1)$. Since then $p=o$,
$$
 P-b-K\le U\cdot Z,\qquad D-b-K\le V\cdot Z,
$$
where
$$
 U=\left(\frac{a+\delta/2}{\sqrt e},\frac{-\delta/2}{\sqrt o},0\right),
 \qquad
 V=\left(\frac{\delta/2}{\sqrt e},\frac{1+\delta/2}{\sqrt o},\frac c{\sqrt q}\right).
$$
The projection of $Z$ on $U$ contributes at most
$$
 J=\frac\delta2\sqrt{W/e}
     \left(1-\frac e{o(a+\delta/2)}\right)
$$
to $V\cdot Z$. Indeed $U\cdot V\ge0$ and
$\|U\|\ge(a+\delta/2)/\sqrt e$. Also
$q\|V\|^2=c^2+S$ where
$S=q[1+(\delta^2/4)(1/e+1/o)]$. Cauchy applied to the
orthogonal component therefore gives
$$
 \begin{aligned}
 W'&=W-q\min_x\rho\big(\max(1,x-1+q),(l_x-d'-K-J)_+,S\big)\ge0,\\
 P+z&\le d'+K+\|U\|\sqrt{W'} .
 \end{aligned}
$$
For $q=0$ retain just the first two coordinates of $U,Z$
and take $W'=W$, giving the same last bound.

The function `retain_cut` takes cells of width $.01$ for
$q,\delta$ and $.02$ for $a$. Raise the left wall strictly
above this last bound on every resulting interval of $u$.
For $K,\|U\|^2,J,S,W,W'$ use upper bounds by taking worst
endpoints in the displayed formulas. Negative upper budgets
exclude a cell. The checker rounds rates down to millionths
using $\sqrt{.5715}>.75595$. It rounds $K,\|U\|^2,J$ up to
millionths, $S$ up to thousandths and the budgets up to
billionths. For both tests take the maximum wall on each $.05$
panel starting at one, restarting the panels at $1+h$. Impose
both walls at each break. This rules out every cheap list in
the first test and every cheap pair with the same mark in
the second, choosing the tested list by the sign of that mark
as before. The [verifier](../verify_gap.py) compares the level,
choice of reply, $h,C$ and every wall step used in the two
programs before summing their results.

**Bridge sums.** Keep $z=0,.05,\ldots,1$ and use $b=.05,.10,
\ldots,2.50$. For each early endpoint $x=B_\pm(h)$ calculate
the conditional probability of staying between $-z-Ct/h$ and
$b$ up to $h$. Put $a=z+b$, $a'=a+C$. For $z>0$ and an interior
endpoint the probability is
$$
 \sum_{k\in\mathbb Z}
 \left[e^{-2k(kaa'+ax+Cb)/h}-
 e^{-2(z+ka)(x+z+C+ka')/h}\right].
$$
Indeed subtract the lower boundary and divide by the strip width
$a+Ct/h$. In time $ta'/(ha+Ct)$ the resulting bridge goes from
$z/a$ to $(x+z+C)/a'$ with variance parameter $h/(aa')$, by its
mean and covariance. Apply the ordinary image formula on $[0,1]$,
dividing by the free density. For $z=0$ survival is zero.
Use $|k|\le m$ with $2m(m-1)aa'/h\ge32$. Each omitted term
is bounded in magnitude by $e^{-2(|k|-1)^2aa'/h}$ for each of
its two images. The geometric tail from either end has ratio
below $.8$ since $a\ge.10$ and $h\le.41$, so one billionth
covers the sum of both tails.

For each $.01$ cell of $x$ bound the survival probability and
distinguish depth below $z$, in $[z,z+.05)$, or below $z+.05$.
For this step write the survival probability as
$$
 1-L_z(x)-U(x)+R_z(x),\qquad
 L_z(x)=e^{-2z(x+z+C)/h},\qquad U(x)=e^{-2b(b-x)/h}.
$$
These first terms use the direct image at $k=0$ and the reflected
images at $k=0,-1$. Bound each term of $R_z$ at its worst endpoint.
For survival use the larger endpoint value of $L_z+U$ by convexity.
For the band put $e=z+.05$ and subtract the two survivals.
The upper hit $U$ cancels. Use the lower bound on $R_e$ minus
the upper bound on $R_z$. For $L_z-L_e$ use the smaller endpoint
value since
$$
 L_z-L_e=L_z(1-e^{-2(e-z)(x+z+e+C)/h})
$$
is log concave on $x\ge-z-C$. If the shallower survival is zero
throughout the cell, simply use survival at $e$ for the band.
For each of these three events take running maxima over increasing
$b$. Allocate each
increase disjointly to that value of $b$, possible conditionally
at every $x$ in the cell since the events are nested in $b$.
Use the resulting weights with the free density to $h$, a
free step to one and the required lower walls from one to three.
The [Jensen bounds](#two-increments-at-a-common-cut) apply on
each box of observation heights. Keep $[-2.5,2.5)$ at $h$ and
$[0,5)$ at one. Beyond one use coordinates translated up by $z$,
keeping $[0,7)$ at wall changes and at three. The backward
calculation depends only on $d'$.

Use the same exponential and $\pi$ enclosures as there, bounding
$e^{-y}$ above by one billionth for $y\ge32$. Round transitions
and backward masses down to billionths. Match original cells at
one whose largest separation is at most $\sqrt{2v}$, ignoring
null boundaries. For each $z$ take the left depth in its band
and the right below $z+.05$, then the left below $z$ and the
right in its band. These choices are disjoint over all $z$.

**Combined count.** For $U$ use the [two-depth test](#a-second-threshold-for-shallow-dips)
through level 20, with its early additions through level nine and
its late additions through level three.
At level eight, $b+2/(2d)>r_*$, giving the stated probability
for $U$ above the equal-bin benchmark.
This gives a score-free sum of at least $0.361401513$.
Use the first three short-cut rows for $Q_2$. For $D_{\rm cut}$
replace them by the other three rows. The two tests can count
the same paths.

At levels 1 to 3 the [crossings through level four](#crossing-several-levels-with-one-dip)
add $0.000188829354$ to the joint test. For levels 4 through 32
use the [movable dip](#a-movable-dip-with-a-choice-of-replies).
Its first table contributes $0.002132479114$. There
$V(U)\le V(Q_3)\le j/4$, so these events are disjoint from the
central test at their own level. The seven extra rows contribute
$0.000469676121$ outside the cells of that table. They require
$|W(1)-W(-1)|<\sqrt{2v}$, whereas the central test requires at
least $\sqrt{2v}$. Omit the 41 billionths from the fourth
short-cut row. The [crossings outside every tilted wall](#crossings-outside-all-the-tilted-walls)
add $1630355$ units of $10^{-18}$, rounded down to one trillionth
after summing. This gives $E N(D_{\rm cut})\ge0.368250942018$.
Adding the [first-level reversal (D1)](#a-first-level-crossing-from-a-dip-between-possible-cuts)
gives
$$
 E N(Q_{23})\ge E N(H_2)>0.368250981234 .
$$
In particular the bounds on $\Pr\{V(Q_{23})>j/4\}$ at $j=3,8$
are at least $0.048116479891$ and $0.003498443717$, respectively.
These include the central contribution. They bound the probability
of exceeding a level, irrespective of which test forces it.

Use all $39216$ trillionths from (D1). Strictness also follows
from the positive gain at the step from $D_{\rm cut}$ to $H_1$.
The reversal is disjoint from the entire first-level
contribution for $D_{\rm cut}$ since $V(H_1)<0.24$. Omit the 500
and 8 billionths from the calculation at half a unit and all
separate [plateau events](#a-single-split-can-cross-all-32-levels).

**Integrating the central bounds (Computer-assisted).** With the
same assumptions the mean bounds are
$$
 E U>0.3321334,\quad E Q_2>0.3321705,\quad E Q_{23}\ge E H_2>0.3322843 .
$$
The [neighbour calculation](#charging-the-neighbour-on-each-side)
works at any positive budget $v$ used here. Run it on the coarser
mesh at $v=x/12000$ for $x=3000j$ with $1\le j\le20$ and for
the following 90 choices near changes of $\lceil48 k(v)\rceil$.
With $w=12000i^2/48^2$, $i=1,\ldots,90$, use
$$
 x=\begin{cases}
 \lfloor w\rfloor & w\le6859,\\
 \lceil\sqrt{\lfloor4\cdot6859w\rfloor}\rceil-1-6859 & w>6859 .
 \end{cases}
$$
Keep the 109 distinct values. At each take the larger of the
original and two-depth scalar bounds. At $x=3000j$ through $j=20$
also include the bounds above for $U$. For $Q_2$ add its three
short-cut rows. For $H_2$ instead use the three joint rows,
the earlier crossings through four, both movable dip tables for
$j\ge4$ and (D1). Omit the
smaller additions outside the tilted walls for the mean. Use the larger of the two
bounds wherever a budget repeats. For each of these three tables
write $p_x$ for the running maximum from the largest $x$ down,
in trillionths. The [verifier](../verify_gap.py) uses
$$
 b+\frac{1}{45600\cdot10^{12}}\sum_x (x-x_-)p_x
$$
where $x_-$ is the preceding smaller budget index, starting at
zero. This integrates the tail on 109 intervals for $U,Q_2$ and
121 for $H_2$, using right endpoints, since $2d\cdot12000=45600$. No disjointness between
different levels is needed. The integration and code have had no
independent AI review. No human has read this.

**A crossing on the same path.** In the first half-unit row take $z=0$,
impose the fixed early upper bound $L-G$ and insert time $1.5$.
Require all three unit increments between $-1.5,-.5,.5,1.5$
to have magnitude at most $.32$, keeping cell indices differing
by at most 31. This also ensures the condition at $.5$.
The lower mass is at least $25257$ trillionths. On the unit
lattice from $-4.5$ to $4.5$ every triple has only one possible
three-bin partition. Hence $V(Q_3)\le2\cdot.32^2$ even though
the two-bin challenger forces $V(Q_2)>1/4$.

### One new cut in place of two

**Proposition (Computer-assisted).** At $d=1.9$ and zero price,
$$
 E Z_{6d,d}\ge E Q_{23}\ge E Q_2>0.3241803 .
$$
Here $Q_2$ uses [only three bins against two](#testing-every-triple).
The [integrated central bounds](#other-disjoint-paths-and-the-combined-sum)
give a higher mean bound. This paired calculation also isolates
the gain from the score comparison.
The proof adds a comparison with a neighbouring bin to the
[two-increment calculation](#two-increments-at-a-common-cut).
There is also a strict gain over $U$ on the same paths, with
$$
 E(Q_2-U)>6.9\cdot10^{-9},\qquad
 \Pr(Q_2-U\ge0.01)>3\cdot10^{-7}.
$$
An independent AI agent checked the original replacement proof
and program. The combination with the two-increment test and the
added computations have had no independent review. No human has read this.

Translate each [pair](#pairing-points-one-bin-apart) to $0,1$ in
floor units and start the rescaled Brownian motion $B$ at zero. Translation and reflection add
only affine changes to the cumulative signal, harmless at fixed
outside cuts. Write $T=d^{3/2}$, $A=T^2/12$. For $j=1,\ldots,10$ put
$u=j/20$, $v=u^2$. Use the following $L,s,p,\rho$ in **hundredths**,
one row per $j$ in order.
$$
 \begin{array}{rrrr}
 L&s&p&\rho\\\hline
 101&1&8&108\\
 102&1&15&116\\
 104&2&22&124\\
 107&4&29&132\\
 111&6&36&140\\
 115&8&43&151\\
 120&11&50&163\\
 125&14&57&174\\
 131&17&64&186\\
 137&20&71&198
 \end{array}
$$
Let $m$ run over positive multiples of $0.05$ with $p<m\le3$.
The event on the right of zero is
$$
 \begin{aligned}
 \max_{[0,.5]} B &< m-p,& \min_{[0,.3]} B&\le m-\rho,\\
 \min_{[1,1+L]} B&\ge m,& \min_{[1,2]} B&\le m+.05.
 \end{aligned}
$$
On the left put $D(t)=B(-t)$ and require
$$
 \begin{aligned}
 \max_{[0,s]} D&<m-u,& \max_{[0,L-.5]} D&\le m+.6,\\
 \max_{[L-.5,1]} D&\ge m+.05-(u-.05),\\
 m-2\le D(t)&\le m+2.2-2u &&(1\le t\le L+1.5).
 \end{aligned}
$$
Different $m$ give disjoint events up to null boundaries by the
minimum on $[1,2]$. Include also the reflection about $1/2$, disjoint
by the sign of $B(1)$. On every layer $w\in((u-.05)^2,u^2]$
these events are disjoint from all three paired tests at level $w$.
Indeed in the positive orientation the two outward maxima in those
tests sum to at least $B(1)-(u-.05)$, while all three tests require
$B(1)$ to exceed that sum by at least $\sqrt w$.
The two visits giving this lower bound on the sum occur within one
unit on each side, where the width charges vanish. Use the actual
penalised maxima in this disjointness argument, before Jensen.

**The new cut.** Suppose the average scaled excess of the pair is at
most $v$. A single bin would have width at most $1+s$ and noise
increment at most $u$ in absolute value, impossible by the barriers.
For adjacent bins both widths are at most $L$, and each noise
increment has magnitude at most $\sqrt{2v}<p$. Indeed for width $l$
the squared increment is at most $l^2[2v-A(l^2-1)]\le2v$ since
$2v<A$, and similarly with $v$ for a single bin. The sum of the
two increments has magnitude at most $2u$ by the paired estimate.
The old internal cut $y$ therefore exceeds $1/2$, since the old right
endpoint has height at least $m$.

Read the bins from right to left, adjoining one further bin on
the left. It exists since the pair was inside the central interval
and the outer endpoint strip is at least three units further out.
Write $a,b,c$ for the three widths and $\alpha,\beta,\gamma$ for
their successive noise increments in this order. In particular
$\alpha=B(y)-B(y+a)$. We have
$$
 1\le a,b\le L,\quad 1\le c\le2,\qquad
 -2.6\le\gamma\le2.2 .
$$
Indeed $B(y-b)$ lies between $m-2u$ and $m+.6$, and
$1\le b+c-y\le L+1.5$.

Keep the outside cuts $y+a,y-b-c$. Replace the two inside cuts by
a minimiser $r$ of $B$ on $[0,.3]$. Set $h=y-r$, $n=a+b+c$,
$\eta=B(y+a)-B(r)$. Thus $.2\le h<1$ and $\eta\ge\rho$.
Both new widths $a+h,b+c-h$ are strictly above one.
Expanding the squares of the data increments divided by the widths,
the new score minus the old is
$$
 \begin{aligned}
 &T[n\eta+(n+h)\alpha+(c+h)\beta-(b-h)\gamma]-C\\
 &\quad+\frac{\eta^2}{a+h}
 +\frac{(\eta+\alpha+\beta+\gamma)^2}{b+c-h}
 -\frac{\alpha^2}a-\frac{\beta^2}b-\frac{\gamma^2}c,\\
 C&=A[(a+h)^3+(b+c-h)^3-a^3-b^3-c^3].
 \end{aligned}
$$

This gain is concave in $\gamma$, so test both endpoints $g$.
Put $W=2v-A(a^2+b^2-2)\ge\alpha^2/a^2+\beta^2/b^2$ and
$F=2(\rho+g)/(b+c-h)$. Support the two positive squares by their
tangents at $\eta=\rho,\alpha=\beta=0$. The coefficient of
$\eta-\rho$ is positive, as are $T(n+h)+F$ and $T(c+h)+F$,
since $1.2T+2(\rho-2.6)>0$. Cauchy gives the lower bound
$$
 \begin{aligned}
 J&-\sqrt{W\{a^2[T(n+h)+F]^2+b^2[T(c+h)+F]^2\}},\\
 J&=T[n\rho-(b-h)g]-C+
 \frac{\rho^2}{a+h}+\frac{(\rho+g)^2}{b+c-h}
 -\frac{g^2}c-\max(a,b)W .
 \end{aligned}
$$
[check-local-replacement.py](../sim/homogeneous/check-local-replacement.py)
proves strict positivity by bisecting the longest side of boxes
in $a,b,c,h$. Drop boxes with $W<0$, take worst endpoints for
each term, and test after squaring with $J>0$. Use that $C$ is
increasing in each width and convex in $h$. This excludes the
candidate by a single three-bin test.

**Probabilities.** The checker translates heights by $-m$ and uses
the [height kernels](#grouping-paths-by-height-barriers) on cells of
width $0.01$. It sums backwards on each half-line, discarding
unlisted cells. To require a visit to a level, use the free transition
density if the starting or ending height already qualifies, and
otherwise reflect the destination in the level. For a forbidden level
subtract the corresponding reflected density, using both subtractions
on the last left interval. On $[1,2]$ every hit of the forbidden
level also visits the required level. On $[0,.3]$ when both endpoints
are above the required lower level and below the forbidden upper level,
subtract instead the two densities for visiting both levels in either
order. Two reflections give the free densities at the endpoint
difference plus or minus twice the separation. As before take the
lowest density for each positive term and the highest for each
subtraction, then the positive part. The two half-line probabilities
multiply by independence.

Let $p_j$ denote the resulting probability bound including both
orientations. Integrate over paired locations and layers before
minimising. The exceptional locations at cuts are null for each
list. The checker gives
$$
 \sum_{j=1}^{10}\frac{2j-1}{400d}p_j>0.000248 .
$$
This adds to the [outward maxima bound](#pairing-points-one-bin-apart).
The following calculation instead combines the score comparison
with the stronger two-increment bound.

**Which pairs the two-increment test misses.** Use its first
40 right endpoints $w_i=i/80$ for the **sum** of the two
excesses. Group them by the unique $j$ with
$2(u-.05)^2<w_i\le 2u^2$ and put $w$ equal to the least $w_i$
in the group. Keep all the score barriers in the row for $j$.
Replace the two visits on $[1,2]$ and $[L-.5,1]$, which were
used only for disjointness, as follows.

Write $a(q)$ for $\sqrt q$ rounded up in units of $1/48$, then
down in hundredths. Set
$$
 e=\min(.56,L-.5,\lfloor100\sqrt{1+w/A}\rfloor/100-.5),\qquad
 r=\min(.24,\lfloor100\sqrt{1+w/A}\rfloor/100-.88).
$$
Require both visits in at least one row of the table.
$$
 \begin{array}{c|cc}
 &\text{right}&\text{left}\\\hline
 \text{early}&\min_{[1,1.25]}B\le m+.05&
           \max_{[0,.25]}D\ge m+.05-a(w/2)\\
 \text{late}&\min_{[1.5,1.5+r]}B\le m+.05&
           \max_{[.25,e]}D\ge m+.05-a(2w)
 \end{array}
$$
The minimum over the two right intervals lies in $[m,m+.05]$,
separating different $m$ up to null boundaries. Again $B(1)>0$
fixes the sign. In coordinates centred at $.5$ the positive test
uses $X(t)=B(.5)-B(.5-t)$ and $Y(t)=B(.5+t)-B(.5)$.
The following arguments apply to every $w_i$ in the group.

* With both early visits the sum of the two minima on
  $[.5,.75]$ in these coordinates is below $a(w/2)$ almost surely.
  This is at most the rounded cap $k_0\Delta$ for two long ends.
  Hence both $A_X+h_Y$ and $A_Y+h_X$ fall short of $k_0$.
* With both late visits consider the first short panel on $Y$.
  The left visit occurs at distance in $[.75,.5+e]$, within
  $[.75,H(w_i)]$ and below $17/16$. In this interval
  $\rho(t)=0$ in the [width credit](#two-increments-at-a-common-cut).
  Thus the allowed offset $(h_X+12d_X)\Delta$ is at most
  $B(.5)-m-.05+a(2w)$. At zero the near test fails since
  $B(.5)<m-p$ and $a(2w)-.05-p<a(w)$. The right visit has
  distance in $[1,1+r]$, inside the far test since
  $1+r\le H(w_i)+1/8$. On this interval the minimum width
  used for the neighbour is one, so the quadratic at zero
  gives $K_0(t)\Delta\ge a(2w)$. The visit makes the far
  sum strictly smaller, again ignoring null boundaries.

Count both early visits first. For both late visits count the
cases where the early right visit fails, or where it succeeds
and the early left visit fails. These are products of half-line
events. The same reflection sums apply. On the left the required
levels are below $m+.6$, so every visit to the forbidden upper
level on the same interval also makes the required visit.
Include the reflected orientation. The resulting lower bounds in
billionths for $j=2,\ldots,10$, in order, are
$$
 1051419,\quad812831,\quad617487,\quad489268,\quad341014,\quad
 192660,\quad106775,\quad59066,\quad30183.
$$
Weight each by its number of indices $i$, respectively
$1,2,3,4,4,5,6,7,8$. The other 34 endpoints keep their original
credits. Integrating over locations before minimising as in the
[two-increment proof](#two-increments-at-a-common-cut) gives
$$
 E Q_2\ge b+\frac{7087379159+10109546}{80(2d)\cdot10^9}.
$$
The addition to the lower sum exceeds $0.00003325$. Comparing
the minima on the same path requires another step.

**A centred pair.** With $b=d^2/12$, the fourth and tenth rows give
$$
 \Pr(Q_2\ge b+0.02/d)>0.0044,\qquad
 \Pr(Q_2\ge b+0.125/d)>0.000277.
$$
Centre the pair, so $[-.5,1.5]$ is the tested interval. At a cut
choose the bin towards the other point, in which case both points
belong to a single bin since widths are at least one. Distinct bins
at the pair have overlap at least $1/2$ each, and a shared bin has
overlap at least one. Thus the scaled central excess is at least
half the paired excess. The two events force paired excess above
$0.2^2$ and $0.5^2$ respectively.

**Separating the two minima.** Use $j=6$ and $m=\rho=1.51$.
Take the replacement cut at $r=0$.
Require $B<m-p$ up to time $.2$, so any old cut $y$ must exceed
$.2$ and we still have $h\ge.2$. Keep the lower barrier on
$[1,1+L]$ and the early one on $[0,s]$ on the left. Extend the
upper barrier $D\le m+.6$ through $L-.2=.95$ and the two-sided
barrier through $L+1.8=2.95$, to allow for the new range of $y$.
Drop the two visits used only for disjointness in the layered sum.
The same score proof forces $d(Q_2-b)\ge.045$.
A unit lattice with a cut at $.5$ fits the endpoint strips, giving
$$
 d(Q_2-U)\ge
 \left(.045-\tfrac12[(B(.5)-B(-.5))^2+
                       (B(1.5)-B(.5))^2]\right)_+ .
$$
The checker retains the three height
cells in this expression and integrates over the intervening pieces
with the same kernels. Cell-to-cell lower bounds are symmetric
under time reversal, so they also propagate the initial masses
forward. Use the greatest possible distances between cells, sum
the positive parts and count the cases attaining at least $.019$
in scaled units. Double by reflection about $.5$, disjoint by the
sign of the unit increment.

### Why moving the cuts alone cannot suffice

**Proposition (Paper).** Take zero price and radius $6d$. In the
[window problem](#finite-windows-with-unknown-endpoints), keep the endpoint
strips and require a list with $m$ bins to beat or tie

* every challenger at the same endpoints with **at least** $m$ bins,
* every coarsening of any such challenger, and
* every replacement of one or two consecutive bins by any feasible
  partition of their span.

Even requiring all candidate widths strictly between $d$ and $2d$,
the mean infimum of the central loss $C_d$ is at most
$$
 \frac{d^2}{12}+\frac{1-S(3/5)^{3/2}}d,\qquad
 S=\frac{8947}{12152}.
$$
At $d=1.9$ this is below $0.6471$. In particular an argument for
the local minimum using just these tests cannot reach $r_*$.
An independent AI agent checked the proof and the conditional moment
calculation below, including its program. No human has read this.

**Proof.** In units of $d$, use either of the spans $[-5,5]$ and
$[-4.5,5.5]$. Increase its right endpoint by $1/n$ for integers
$n\ge3$ and take a score maximiser at count ten. Every width is
at most $1+1/n$ and almost surely all are strictly above one by
[the fixed-count theorem](noise-response.md#which-bins-can-attain-the-floor),
applied on countably many deterministic spans. Translation of the
signal changes fixed-endpoint scores by a common term. No higher
count is feasible. Coarsening cannot improve score by Cauchy–Schwarz.
Two consecutive bins have total length below three, so a challenger
on their span can only move the cut or merge the bins. Thus all tests
hold. Every cut lies within $1/n$ of its position on the corresponding
unit lattice. By continuity the central cost converges to that of the
lattice. The infimum is at most the cheaper of the two limits on
almost every path.

For the two lattices let $J_0,J_1$ be the central noise costs
multiplied by $d$. Both have mean one. Write $Z_1,\ldots,Z_6$
for the independent standard normal increments on the consecutive
half bins of $[-3/2,3/2]$, each standardised to variance one. Then
$$
 4(J_0-J_1)=(Z_2+Z_3)^2+(Z_4+Z_5)^2
 -\tfrac12(Z_1+Z_2)^2-(Z_3+Z_4)^2-\tfrac12(Z_5+Z_6)^2 .
$$
The alternating direction is null. In its orthogonal complement
take the plane spanned by the two orthogonal vectors
$(2,-6,-3,-3,-6,2)$ and $(-1,5,6,-6,-5,1)$.
The trace of $J_0-J_1$ on this plane is
$110/392+226/496=S$. On the remaining three directions the trace
is $-S$. Condition on the squared radii $U,V$ in the plane and
the remaining three directions. They are independent chi-squares
with two and three degrees of freedom. By rotational symmetry,
$$
 E[J_0-J_1\mid U,V]=S(U/2-V/3).
$$
Since $U/2$ is exponential of mean one, Jensen gives
$$
 E|J_0-J_1|\ge S E|U/2-V/3|
 =2S E e^{-V/3}=2S(3/5)^{3/2}.
$$
Use $E\min(J_0,J_1)=1-E|J_0-J_1|/2$ to conclude.

Any number of deterministic phases can be tested simultaneously.
A comparison with **fewer** bins and new knot positions, such as
[three bins against two](#one-new-cut-in-place-of-two), escapes
this obstruction. So can a separate quantitative constraint on spare
length. The proposition concerns only the finite window with free endpoints.

**Pointwise version.** With the same tests but a fresh list for
each test point, the mean infimum of the density at that point is
at most $d^2/12+(1-3/\pi)/d$, below $0.325$ at $d=1.9$. Indeed,
take all rational phases $q\in[0,1)$ on the spans
$[-5+q,5+q+1/n]$, using sufficiently large $n$ for each. At a
fixed test point take phases avoiding a cut there. The resulting
unit bins are dense among all the unit bins containing the point,
and the claim follows from
[the unit-bin minimum](#how-many-paths-must-the-score-comparison-cover).

**Four phases (Computer-assisted).** At $d=1.9$ the mean infimum
for one list over the whole central interval is below $0.5983$. Use the four lattices with cuts at
$k+q/4$ for $k\in\mathbb Z$, $q=0,1,2,3$. As before one can
approach each using the spans $[-5+q/4,5+q/4+1/n]$.

Take the ten independent standardised quarter-bin increments
on $[-5/4,5/4]$. Partition the eight central normals at
$\pm3/8,\pm9/8$ and the other two at $\pm3/5$, giving
$5^8\times3^2$ boxes. Conditional on each box, all quarter
increments are still independent. Let $S_j$ be the conditional
second moment of the sum of the four standardised increments
starting at $j/4$, using ordinary unconditioned normals outside
the ten observed. The four conditional central noise costs,
multiplied by $32d$, are
$$
 qS_{q-8}+4S_{q-4}+(4-q)S_q,\qquad q=0,1,2,3.
$$
Use the cheapest conditional choice in each box, weight by
the box probabilities and add $d^2/12$.

Run [check-local-phases.py](../sim/homogeneous/check-local-phases.py) with Python 3. The checker uses the degree
19 and 20 Taylor bounds in $x^2/2$ for $e^{-x^2/2}$ to integrate
the first three normal moments on the bounded positive intervals.
Obtain tails by subtraction, reflect for negative intervals, and
round probabilities and conditional moments outwards at $10^{-8}$.
All subsequent arithmetic is exact. The resulting upper bound,
rounded upwards, is $0.598257$. See the [mixture bound](#how-high-the-score-tests-must-reach)
for a sharper estimate from the same four phases.

#### How high the score tests must reach

**Proposition (Computer-assisted).** At $d=1.9$ and zero price,
in the continuous radius-six test define
$$
 T_r=r+E(N(Q_3)-r)_+ .
$$
Here $Q_3$ keeps every three-to-three test. Give full credit to
the first $r$ levels and use $Q_3$ for the rest. The following
are upper bounds on $T_r$.

| $r$ | 0 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| Two phases | — | 6.186185 | 6.805273 | 7.492734 | — |
| Three phases | 3.868781 | 5.585621 | 6.282777 | 7.041237 | 7.847616 |
| Four phases | 3.461727 | 5.346729 | 6.081195 | 6.871727 | 7.705355 |

In particular reaching eight requires at least $1.128273$ expected
levels from **three-to-two comparisons above level six** and
at least $0.294645$ above level seven. Indeed
$$
 E N(Q_{23})\le T_r+
 \sum_{j=r+1}^{32}\Pr\{N(Q_3)<j\le N(Q_{23})\}.
$$
The latter sum is at most $32-r$ times the probability that
at least one such crossing occurs. For $r=7$ this requires a crossing
on paths of probability above $0.0117$.
The four phases also give $E Q_3\le 0.575957$.
The same upper bound on mean loss holds for the test with
[strict widths and no three-to-two comparison](#why-moving-the-cuts-alone-cannot-suffice),
by the approximation with slightly lengthened spans there.
The mixture argument and its programs have had no independent
AI review. No human has read this.

**Necessary size of the gain.** If the [32-level sum](#how-much-do-crossings-contribute)
reaches eight, then
$$
 \Pr(Q_{23}>Q_3)>0.1418,\qquad
 \Pr(Q_{23}-Q_3>0.1315)>0.0846 .
$$
Indeed $N(Q_{23})-N(Q_3)$ is in $[0,32]$ with mean at least
$4.538273$. Its probability of being positive is at least $4.538273/32$
and its probability of being at least three is at least
$2.538273/30$. Crossing three levels costs more than $2/(8d)$.
These implications concern this particular sum.

**Gaussian increments of the rigid lists.** For $n=3,4$ take
the unit lattices with phases $i/n$, $0\le i<n$, starting at
$-5+i/n$ and ending at $5+i/n$. Every triple passes all
three-to-three tests by rigidity. Put $X_i=8d(C_i-b)$ for
these lists, $L=\min_i X_i$. Then $4V(Q_3)\le L$.
For a bin whose overlap with $[-1,1]$ has length $w/n>0$
put $Z=2\sqrt{w/n}\,\Delta B$. Each $X_i$ is the sum of the
squares of its $Z$ coordinates. For phase zero $w=n,n$.
For phase $i>0$, in left-to-right order,
$$
 w=i,\quad n,\quad n-i.
$$
The program computes each overlap directly. In steps of $1/n$
from $-2$ a bin starts at some $t\equiv i\pmod n$ and
$w=|[t,t+n]\cap[n,3n]|$. If two bins start $k$ steps apart,
their increment covariance is $(n-k)_+/n$.

**A common mixture for all the phases.** Give each coordinate
of phase $i$ a variance $a_i=4/q_i$, where
$$
 (q_i)=(9,27,27)\quad\text{or}\quad (16,32,48,32)
$$
respectively. The covariance $M$ of $Z/\sqrt{a_i}$ has entries
$\sqrt{c c'}(n-k)_+$, with $c=wq_i/n^2$. Conjugating by the
diagonal matrix of $\sqrt c$ gives the integer matrix with
entries $c(n-k)_+$. The [driver](../sim/homogeneous/check-local-mixture.py)
checks that all leading principal minors of $M-I$ are positive.
The diagonal similarity preserves those minors. By Sylvester's
criterion one may write the scaled vector as $Y+G$ with independent
centred normals of covariances $M-I$ and $I$.

Given $Y$, draw independent Poisson counts $K_i$ with means
$\|Y_i\|^2/2$ for the corresponding blocks. Conditional on
these counts the costs can be generated independently as
$2a_i$ times unit-scale gamma variables of shapes
$r_i+K_i$, where $r_0=1$ and $r_i=3/2$ otherwise. Indeed
given $Y$, the Laplace transform of $X_i/(2a_i)$ is
$$
 (1+t)^{-r_i}\exp\left[\tfrac12\|Y_i\|^2((1+t)^{-1}-1)\right],
$$
which gives precisely this mixture. Gaussian integration gives the
probability generating function of the counts in any subset of phases,
$$
 W(z)=P(z)^{-1/2},\qquad
 P(z)=\det(M-\operatorname{diag}(z_i)(M-I)).
$$
Restrict the covariance to the chosen coordinates and repeat each
$z_i$ throughout its block. The integer matrix above works in the
same determinant. Expand by multilinearity in the rows using
fraction-free elimination. In particular $P(1)=1$.

**Counting failures at level $j$.** Write $x=j q_i/8$. The
conditional probability of $X_i\le j$ given $K_i=m$ is
$$
 F_i(m)=\sum_{l=m+1}^{\infty}
    e^{-x}x^{r_i+l-1}/\Gamma(r_i+l).
$$
This follows by integration by parts, with the remaining gamma
CDF tending to zero as the shape increases. Use terms through
400 and round down in units of $10^{-5}$. To generate the terms,
start at $l=0$ with $e^{-x}$ or $2e^{-x}\sqrt{x/\pi}$,
use $(1-x/2^{44})^{2^{44}}$ and $\pi<3.141593$, then multiply
by $x/(r_i+l)$ at each step. Use integer square roots and round
down in units of $10^{-120}$ throughout. Keep $m$ starting at zero
with respective array lengths $(96,192,192)$ or $(76,150,214,150)$.
Use zero after the last entry.

With these common lower probabilities $f_i$, an upper bound for
$\Pr(L>j)$ is
$$
 E\prod_i(1-f_i(K_i))
 =1+\sum_{\varnothing\ne S}(-1)^{|S|}
   \sum_m [z^m]W_S(z)\prod_{i\in S} f_i(m_i).
$$
It matters that every term uses the same truncated functions.
The coefficients of $W_S$ use the marginal distribution in $S$,
including all possible counts in the omitted blocks.

**Directed rounding despite cancellation.** Write $E_z$ for
the operator multiplying coefficients by total degree. Since
$2P E_z W+W E_z P=0$, at nonzero multi-index $m$ set
$$
 w_m=-\frac{\sum_{0<h\le m}(2|m|-|h|)P_h w_{m-h}}
                  {2|m|P_0},
$$
starting at $w_0=1/\sqrt{P_0}$. Sum over nonzero indices bounded
coordinatewise by $m$. For even subsets round up at every step,
for odd ones round down, including the initial term.

To justify the direction let $B$ be the rounded series and
$R=2P E_z B+B E_z P$. Within the retained rectangle every
coefficient of $R$ has the chosen sign by construction. Now
$$
 E_z(B/W)=R W/2 .
$$
All coefficients of $W$ are nonnegative. Hence the nonconstant
coefficients of $B/W$ have the same weak sign, and its constant
coefficient is on the chosen side of one. Multiplying back by
$W$ proves the desired order coefficient by coefficient.
This works on a rectangle since all required predecessors are
present.

The [integer calculation](../sim/homogeneous/check-local-mixture.cpp)
uses scale $10^{18}\lfloor\sqrt{P_0}\rfloor$, rounding in the
same direction to scale $10^{16}$ for the sums. It retains
three planes since $P$ has degree at most two in the first
variable. It checks nonnegative numerators and bounds every
coefficient in stored units by $8\cdot10^{18}$.
There are at most 191 terms, with $|P_h|\le2\cdot10^{12}$
and $2|m|<1760$. Thus the signed 64-bit multipliers and
signed 128-bit sums suffice. The final sum of weights in
each subset is checked to be at most two. Even a sum of 15
such contributions and one in units of $10^{-36}$ fits the
same accumulator. Round upper probabilities up to billionths,
take running minima and sum above each $r$.

**Between levels.** The four-phase Gaussian vector has dimension
11. Write it as a linear image of a standard Gaussian vector
and condition on the latter's direction. Then $L$ is a fixed
nonnegative multiple of a chi-square with 11 degrees of freedom.
Consequently $\Pr(L>x)$ is convex as a function of $x^6$.
Indeed for a positive multiple the derivative of the CDF in
$y=x^6$ is a positive constant times
$y^{11/12-1}\exp(-c y^{1/6})$ with $c>0$. The same convexity
holds for three phases with 8 in place of 11.
Interpolate the upper probabilities linearly in $x^6$ from
zero to 32, starting at one. Integrate these bounds in $x$.
Use the last bound up to 48 and the unshifted tail $e^{-x/8}$
thereafter, bounding the remaining integral by
$8(1+6/4096)^{-4096}$. Divide by $8d$ and add $b$.

**Two-phase cross-check.** The [half-path checker](../sim/homogeneous/check-local-halves.cpp)
provides the first row independently of the mixture. Use the two unit lattices from
[the moving-cut bound](#why-moving-the-cuts-alone-cannot-suffice).
Each passes all three-to-three tests, since every replacement
has the same cuts. With the same six standard normals $Z_i$,
the two values of $8d(C_d-b)$ are
$$
 \begin{aligned}
 A &= 2(Z_2+Z_3)^2+2(Z_4+Z_5)^2,\\
 B &= (Z_1+Z_2)^2+2(Z_3+Z_4)^2+(Z_5+Z_6)^2 .
 \end{aligned}
$$
For a level $j$ to count for $Q_3$, both must exceed $j$.
To integrate, split these correlated costs into a sum of
**two independent pairs**. Let $x,y,e,v,f$ be projections of
the vector of normals onto the following rows, each normalised
to length one.
$$
 \begin{pmatrix}
 1&1&0&0&1&1\\
 0&0&1&1&0&0\\
 -1&1&0&0&1&-1\\
 1&1&0&0&-1&-1\\
 -1&1&2&-2&-1&1
 \end{pmatrix}
$$
The rows are orthogonal. Adding and subtracting the linear
forms in the first cost gives
$$
 (A,B)=\big((x+\sqrt2 y+e)^2,2x^2+4y^2\big)
       +\big((v+\sqrt3 f)^2,2v^2\big).
$$

**Counting failures.** In mode `ceiling`, partition each independent
coordinate on $[-5,5]$ into intervals of width $h=1/96$. On each
cell take the [density lower bound](#two-increments-at-a-common-cut)
at the midpoint, already multiplied by $h$, and multiply by
$1-h^2/24$. This follows from Jensen applied to the log density
since the variance within a uniform cell is $h^2/12$. Round down
in units of $10^{-7}$. On a box use the product of the cell masses.
Keep the two blocks separate, doubling half the boxes by simultaneous
sign reversal in a block.

Bound both costs of each block above by interval arithmetic, enclosing
$\sqrt2,\sqrt3$ between adjacent multiples of $10^{-4}$ by squaring.
Round up to units of $1/64$ with a final class for values above 32.
Group each block by these two integers. For each level $j$ and each
class of the first block, a two-dimensional suffix sum counts the
classes of the second block where **both** upper sums exceed $j$.
The remaining classes certify failure at that level. Subtract only
the lower mass of those failures from one. This charges all omitted
tails and rounding losses as successes. Sum the resulting bounds
above $r$ and add $r$. In units of $10^{-35}$ even the sum over all
levels is at most $32\cdot10^{35}$, within signed 128-bit arithmetic.

#### A single split can cross all 32 levels

**Proposition (Computer-assisted).** In the same continuous test put
$V(C)=2d(C-b)$. For each row the event
$$
 V(Q_3)\le0.2048,\qquad
 \min\{V(Q_2),V(D_{\rm cut})\}>j/4
$$
has probability greater than the last column. On the paths used
for this bound the cut at zero
defeats every list with $V\le j/4$ on the central triple. In
particular the last row crosses all 32 levels on the same paths.

| $j$ | Height $L$ | Lower bound |
|--:|--:|--:|
| 7 | 2.7 | $3.08\cdot10^{-16}$ |
| 8 | 2.9 | $2.34\cdot10^{-17}$ |
| 16 | 3.7 | $1.80\cdot10^{-22}$ |
| 32 | 4.8 | $3.35\cdot10^{-31}$ |

This covers the [higher levels](#how-high-the-score-tests-must-reach)
but supplies very little probability there. The estimates should not be added at one level.
The proof and [checker](../sim/homogeneous/check-local-groups.py)
have had no independent AI review. No human has read this.

**The event.** On both sides keep $B(\pm r)$ in $[L,L+2]$ for
$1/2\le r\le4$. Require the four heights at $\pm1/2,\pm3/2$ to be
in $[L,L+1]$ with range at most $0.32$. The unit lattice from
$-4.5$ to $4.5$ passes every three-to-three test by rigidity.
Its three central increments have magnitude at most $0.32$, so
$V\le2(0.32)^2$. This proves the bound for $Q_3$.

**The split.** Use the [central triple notation](#other-disjoint-paths-and-the-combined-sum).
For clarity its cuts are $-u,-s,t,w$, where $0\le s\le t$ by
reflection, $p=s+t$, $u=s+a$ and $w=t+c$. The three widths
$a,p,c$ are in $[1,2]$. Let $P,M,N,D$ be the corresponding noise
heights, $X=P-M$, $Z=N-M$ and $Y=D-N$. Only $M$ can lie outside
the band, since $t\ge1/2$. Write $o=s+\min(1,t)$ and
$$
 W=j/4-A[o(p^2-1)+(1-s)(a^2-1)+(1-t)_+(c^2-1)] .
$$
A cheap list needs $W\ge(1-s)X^2/a^2+oZ^2/p^2$.
The split at zero is legal since $u,w\ge1$. Its score gain is
$$
 \begin{aligned}
 &P^2/u+D^2/w-Q-3A(sau+tcw-stp)\\
 &\qquad+T[(u+t)M+(w+s)N-sP-tD],\qquad Q=X^2/a+Z^2/p+Y^2/c .
 \end{aligned}
$$
This follows by expanding the five chords with signal $Tr^2/2$.
Bound $P^2\ge L^2+2L(P-L)$, and likewise for $D$. The gain is
at least
$$
 \begin{aligned}
 &L^2(1/u+1/w)+T(a+p+c)L-3A(sau+tcw-stp)\\
 &\quad-2[(Ts-2L/u)_++(Tt-2L/w)_+]-T(p+a)z-q ,
 \end{aligned}
$$
where $M\ge L-z$ and $Q\le q$. For $s\ge1/2$ use
$z=0$, $q=4(1/a+1/p+1/c)$. For $s\le1/2$ use
$$
 z=p\sqrt{W/o},\qquad q=W\max\{a/(1-s),p/o\}+4/c .
$$
Indeed $N\ge L$, $|Y|\le2$ and the first two terms in $Q$ use
only the displayed noise budget. The lower bound is strictly
positive in both cases by `plateau_score`. Thus no cheap list
passes this central test. This also rules out the pair of lists
for $D_{\rm cut}$ by choosing the tested side from the sign of
the common mark as [before](#other-disjoint-paths-and-the-combined-sum).

**Rational check.** Bisect the longest interval in $(s,p,a,c)$,
starting from each half of $[0,1]$ for $s$ and $[1,2]$ for each
width. Discard boxes with $2s>p$ throughout or negative upper
bound on $W$. Use the interval for $p-s$ with lower endpoint
raised to at least the lower bound on $p/2$. Use $A>0.571$ for
the budget, $3A<1.715$ for the charge and $2.618<T<2.619$.
The charge is nonnegative since $sau+tcw\ge s^2+t^2\ge stp$.
Take termwise worst endpoints. Before squaring to handle $z$,
check positivity of the part independent of $z$.

**Probability.** For heights $L+x,L+y$ at distances $1/2,3/2$
with $x,y\in[0,1]$, let $S(x)=\sin(\pi x/2)$ and $k=\pi^2/8$.
On the strip of width two the killed density over one unit is
at least $S(x)S(y)/4$, and survival from $y$ for another $5/2$
units is at least $S(y)/20$. Indeed in the sine series use
$|\sin(nz)|\le n\sin z$ on $[0,\pi]$. After removing the
sine factors the two lower bounds are
$$
 e^{-k}-\sum_{n\ge2} n^2 e^{-kn^2}>1/4,\qquad
 \frac4\pi\left(e^{-5k/2}-\sum_{n\ge3}e^{-5kn^2/2}\right)>1/20.
$$
Both tails have successive ratios below $0.01$. Multiply by
the free density $e^{-(L+x)^2}/\sqrt\pi$ at the first time.

The checker `plateau_mass` uses hundredths, bounding $S(x)$ below
by $\min(1.4x,0.4+0.6x)$ by concavity. Use left endpoints there
and the right endpoint in the free density. For $e^{-r}$ take
$(1-r/2^{16})^{2^{16}}$ rounding down in units of $10^{-50}$.
For an upper bound use $(1+r/1024)^{-1024}$. On the product of
the two independent halves sum the resulting lower weights for
cells whose largest and smallest indices differ by at most 31.
Group by the smallest index, subtracting within this same table
of lower weights.

#### A movable dip with a choice of replies

**Proposition (Computer-assisted).** In the continuous radius-six test
at $d=1.9$ and price zero put $V(C)=2d(C-d^2/12)$. The table gives
lower bounds in trillionths for
$$
 \Pr\{V(Q_3)\le j/4,\quad V(D_{\rm cut})>j/4\}.
$$
They also hold with $Q_{23}$ in place of $D_{\rm cut}$.

| $j$ | Lower bound | $j$ | Lower bound | $j$ | Lower bound |
|--:|--:|--:|--:|--:|--:|
| 4 | 440252290 | 14 | 22065427 | 24 | 101708 |
| 5 | 386261882 | 15 | 15421791 | 25 | 58690 |
| 6 | 327535006 | 16 | 10086717 | 26 | 31837 |
| 7 | 268706163 | 17 | 3865270 | 27 | 17397 |
| 8 | 214873805 | 18 | 2442611 | 28 | 9481 |
| 9 | 165792725 | 19 | 1487486 | 29 | 5221 |
| 10 | 120738916 | 20 | 903903 | 30 | 2699 |
| 11 | 72645124 | 21 | 522147 | 31 | 1401 |
| 12 | 46898769 | 22 | 309160 | 32 | 668 |
| 13 | 31266104 | 23 | 174716 |  |  |

At level eight the crossing probability is above $0.0002148738$.
On a subset of the last row of probability at least $5.829\cdot10^{-15}$,
$V(Q_3)\le0.2048$ and $V(D_{\rm cut})>8$. Thus all 32 decisions change
on the same path. The [single split](#a-single-split-can-cross-all-32-levels)
forces $V(Q_2)>8$ as well on its own event. Do not add the two
events at the same level. An independent AI agent checked the score
expansions, interval bounds, meander normalisation and probability
scales in the [checker](../sim/homogeneous/check-local-arms.cpp).
The [driver](../sim/homogeneous/check-local-arms.py) reproduces the
table. No human has read this.

**Centred at a dip.** Use floor units. Let $r$ be the time of the minimum
of the Brownian path $W$ on $[-1/2,1/2]$ and set
$B(x)=W(r+x)-W(r)$. Subtracting an affine function from the data changes
scores at common endpoints by the same amount. The signal is therefore
still $Tx^2/2$, with $T=d^{3/2}$ and $A=T^2/12$.

By reflection it suffices to treat $r\ge0$. For levels 4 to 16
use all five shift intervals of length $0.1$ in $[0,0.5]$. For levels
17 to 32 use the first two. Null boundaries do not matter. Impose
lower and upper walls on $B(\pm x)$ from zero to distance three.
Apply each pair of walls on its closed sixteenth and require strict
survival inside, except at the dip itself. At distance one divide
the possible heights into five disjoint intervals, retaining the range
from zero to the largest cap. Write $J$ for the upper endpoint of the
observed interval on a given side. The function `walls` in the checker
gives the initial walls and caps. The score calculation **raises the lower
walls separately for the two sides and the five caps**. Thus a low
height just before one unit can force a low cap on that side alone.

**Which triple to test.** Consider a pair of lists with common nearest
cut $\tau$ as for [$D_{\rm cut}$](#sharing-two-bins-between-neighbouring-triples).
In either list the cuts on either side of $\tau$ are respectively at most
$-1/2$ and at least $1/2$, by the unit floor and the mark condition.
If $r\le\tau$ take the list testing the left triple, otherwise the one
testing the right. Its tested middle bin contains $r$.

Reflect if necessary, including the sign of the shift, so the middle
bin is $[-s,t]$ about the dip with $0\le s\le t$. In the
[previous notation](#a-single-split-can-cross-all-32-levels) the four
cuts are $-u,-s,t,w$, with noise heights $P,M,N,D$ and widths
$a,p,c$ in $[1,2]$. Thus $u=s+a$, $p=s+t$ and $w=t+c$. Write
$$
 \begin{aligned}
 G(s,a,M,P)&=P^2/u-(P-M)^2/a+T(aM-sP)-3Asau,\\
 I&=3Astp-(N-M)^2/p .
 \end{aligned}
$$
The split at zero gains
$G(s,a,M,P)+G(t,c,N,D)+I+Tp(M+N)$ by expanding the chord scores.
We allow the comparison to depend on the old widths.

* If $t\ge1$, keep the cut at $t$ and replace $-s$ by zero. The last
  bin cancels. The gain is $G(s,a,M,P)+I+T(pM+sN)+N^2/t$.
* If $t<1$, split at zero and, when $w\ge2$, also insert a cut at
  distance one on the $t$ side. This insertion adds at least
  $$
    F(w,D)=\frac w{w-1}\left(T(w-1)/2+D/w-J\right)_+^2 .
  $$
  Indeed the gain is the squared deviation from the new chord times
  $w/(w-1)$, and $B(1)\le J$ on this side. Set $F=0$ for $w<2$.

The new widths are at least one. In the first case $u\le3$, $t\le2$
and no bound on $D$ is needed. In the second both outside cuts are
within distance three.

**Joining extensions.** Suppose $V\le j/4$. The overlaps of the three
bins with the original loss interval are at least
$$
 [1+r-s]_0^1,\qquad\min(s,1+r)+\min(t,1-r),\qquad [1-r-t]_0^1
$$
where brackets clip to $[0,1]$ and $r$ is signed after reflection.
Each overlap multiplies $A(l^2-1)+(\Delta B/l)^2$ for width $l$.
Drop the last bin when $t\ge1$. Subtract the lower cost of the
common middle bin from the budget. For each remaining left budget
keep a lower bound on the minimum of $G$ over affordable extensions.
For $t<1$ do the same for $G+F$ on the right, once per cap.

Add the middle gain and minimise the sum of the two bounds over
splits of the remaining budget. This is valid for every pair of
extensions at its own split. The two bounds are nonincreasing in
their budgets, so try only left budgets where an entry first
appears or decreases, giving the rest to the right. For $t\ge1$
give the entire balance to the left.

**How the walls are obtained.** Start with cells of width $1/16$
in $s,t$ and $1/8$ in $M,N$. Include the endpoints one for $s$
and two for $t$ in the last distance cells and use half-open cells
otherwise. Height cells are closed. Intersect them with the initial
walls each time they are used. Discard impossible widths or costs. A strict positive lower
gain resolves a cell. Success for a given cap implies success for
every smaller cap by monotonicity of $F$.

If unresolved, halve all four ranges down to step $1/64$ in
distance. On a remaining unresolved cell, raise the lower wall
on the $t$ side, throughout the sixteenth containing $t$, to at
least the **upper endpoint of the $N$ cell**. Do this for each
unresolved cap and every larger cap. Require strict survival above
the new wall. A cell already excluded by this rule may be skipped.
The calculation uses both orientations of $s,t$, reversing the
shift interval for the second one. All score bounds use the
initial walls, so raising any of them preserves every earlier
exclusion or strict gain. On the retained paths no affordable list
can pass the indicated triple. Compactness gives the strict claim
for $D_{\rm cut}$.

**Integer bounds for the comparison.** Use time, height and gain
units $1/12800$, and round costs down in units $1/1600$. At distance
step $e$ use extension widths in steps of $e$ and heights in steps
of $2e$, or $1/16$ when the lower overlap vanishes. The last height
cell can be shorter. Use
$2.6189<T<2.619$, $0.5715<A$, $1.714<3A<1.715$ and
$0.7560<\sqrt A<0.7561$. For cost use the smallest absolute
height gap $z$ and lower bounds on the overlaps. On a width range
$[\alpha,\beta]$ the rate is minimised at the left endpoint if
$z\le0.7560\alpha^2$ and at the right if $z\ge0.7561\beta^2$.
Otherwise use the lower bound $2(0.7560)z-A$.

For $G$ take $s$ at the upper endpoint, since $G$ decreases in
$s$ for nonnegative heights. Try both width endpoints. If $P\le H$
and $u\ge u_0$, subtract $H^2 e^2/(4u_0^3)$ from the smaller bound.
Indeed $\partial_a^2G\le2H^2/u_0^3$, and a second derivative
bounded above by $C$ permits a shortfall below the chord of at most
$Ce^2/8$. At each width endpoint use $2.6189aM-2.619sP$ for
the trend term. The result is separately concave in $M,P$, so the
four corners suffice. Bound $F$ separately using lower bounds on
each positive factor. If $w\ge2$ is uncertain use zero.

For the middle term let $s_0,t_0$ be the left endpoints and
$p_0=\max(1,s_0+t_0)$. Use
$$
 stp\ge p_0\min\{s_0(p_0-s_0),t_0(p_0-t_0)\},
$$
by first reducing the sum to $p_0$ and then minimising a concave
quadratic. With this term set aside, when $t<1$ take $p=p_0$ and
use the four height corners by separate concavity. For $t\ge1$
the remaining expression
$$
 T[(s+t)M+sN]+N^2/t-(N-M)^2/(s+t)
$$
increases in $s,N$. Use their lower endpoints and try both ends
of the $M$ interval by concavity. For $t$ try both endpoints with
the same interpolation allowance as for $G$, replacing $H,u_0$
by the chosen $N$ and $t_0$. All lower gains are rounded down.
Products of three position factors or a squared height and a
squared mesh step fit signed 64-bit arithmetic. Even
$1715\cdot(3\cdot12800)^3$ is below $10^{17}$.

**Mass and a cheap lattice.** Take the unit lattice from $r-4.5$
to $r+4.5$. Its ends are in the prescribed strips and it passes
every three-to-three test by rigidity. Put $X_\pm=B(\pm0.5)$,
$Y_\pm=B(\pm1.5)$. Require
$$
 (X_+-X_-)^2+(0.5+r)(Y_--X_-)^2+(0.5-r)(Y_+-X_+)^2\le j/4
$$
at both ends of the original nonnegative shift interval. By
affinity in $r$ this bounds $V(Q_3)$ throughout the interval.
For the simultaneous crossing use $0.2048$ on the right instead.

Use the [meander calculation](#a-first-level-crossing-from-a-dip-between-possible-cuts)
with the entrance strip of width four up to time $0.25$. In the
derivative lower bound replace $3-y$ by $8-y$. The walls enforce
positivity throughout both meander lengths, so the joint weight
is $dr/2$ times the product of the two entrance measures followed
by ordinary killed transitions. Counting also the reflected paths
gives the length of the positive shift interval as factor.

Round the walls inward to the height grid of step $1/64$. Use
this grid at each wall change, at $0.5,1,1.5$ and at three.
Restrict the height at one to its cap interval. For the entrance
use the pointwise lower bound. On later steps use a lower bound
for the **geometric mean** of the killed density on each rectangle
of endpoint heights. As in the
[one-wall integration](#two-increments-at-a-common-cut), Jensen
applies to the whole box along a path. The average of the log
product is the sum of the individual average logs even at shared
endpoints.

For a step of variance $\tau$ and cells of width $h$, use the free
density at the midpoint difference times $1-h^2/(12\tau)$.
For the bridge survival let $u=e^{-2xy/\tau}$ for distances $x,y$
above the lower wall and define $v$ similarly with distances below
the upper wall. Let $U,V$ be upper bounds on $u,v$ from the nearest
endpoints. Drop a rectangle touching a wall or with $U+V\ge1$.
By reflection and a union bound the conditional survival is at least
$$
 1-u-v\ \ge\ (1-u)(1-v)
 \left(1-\frac{U}{1-U}\frac{V}{1-V}\right).
$$
Indeed division by $(1-u)(1-v)$ gives the same expression with
$u,v$ in place of $U,V$, decreasing in both. Use the midpoint
value of each one-wall factor with the same log correction as
before. For nearest distance $ih$ to a wall the correction is
$1-1/[24i(i+1)]$. Multiply by the destination width.

Use the [exponential enclosures](#an-explicit-crossing-at-the-first-level)
with $2^{22}$ steps and round outwards in units of $2^{-46}$.
Use integer square roots and $3.141592<\pi<3.141593$. Keep one
forward sum per cell at $0.5$ through time $1.5$, then multiply by
the backward weights from three. Sum the disjoint cap intervals on
each side before pairing sides. For each pair of cells at $0.5$
use the largest possible middle difference. Sort outer cells by
the maximum squared increment from the given inner cell. For each
left outer cell both lattice inequalities then select an initial
segment on the right. Use prefix sums over these segments.

The checker uses signed 128-bit products. At scale $S=2^{46}$
it checks hitting odds at most $10^4 S$ and each accumulated
outer row at most $8S$. There are at most 384 cells per height,
so even $384^2(8S)^2$ fits. Round each shift contribution down
in units of $2^{-60}$ before adding and rounding down for the table.

**Additional paths separated by the increment at one.** At levels 4 through 10
the following lower bounds, again in trillionths, are for disjoint
additions to the respective rows above. These paths satisfy
$$
 V(D_{\rm cut})> j/4,\qquad |W(1)-W(-1)|<\sqrt{j/2}.
$$
No upper bound on $V(Q_3)$ is needed on the additional paths.

| $j$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|--:|--:|--:|--:|--:|--:|--:|--:|
| Additional | 151387360 | 110722521 | 78335292 | 53055069 | 36996912 | 23980103 | 15198864 |

Keep the same dip, cap intervals and score walls. For a positive
shift interval $[a,b]$, the observation at original time $-1$ is
at distance $1+r$ on the left. The observation at original time
$1$ is at distance $1-r$ on the right. In `supplement` intersect
the height walls on $[1+a,1+b]$ on the left and $[1-b,1-a]$ on
the right with the **same** open interval of length at most
$\sqrt{j/2}$. For the five successive shifts use
lower endpoints $(j+k)/64$ with $k=100,96,94,90,94$, and round
the upper endpoint down on the same grid. Include every sixteenth
meeting either interval in positive length on its respective side. The two new
height restrictions give the displayed strict separation since
the dip height cancels.

Calculate both lists of cell weights afresh with these restrictions.
Keep only the four-height cells at $0.5,1.5$ discarded by the lattice
inequalities. Equivalently, from the total product of the restricted
weights subtract the passing sum with **those identical weights**.
This sums lower bounds on exactly the retained cells. The height grid
and lattice test are unchanged, so the additional paths are disjoint
from the crossing credit on the same row.

#### Crossing several levels with one dip

**Proposition (Computer-assisted).** For the same continuous test at
$d=1.9$ and zero price, write $C_j=\{N(Q_3)<j\le N(Q_{23})\}$.
Then
$$
 \Pr(C_3\cap C_8)\ge 0.000093295951 .
$$
Every path in this intersection crosses all six levels from three
through eight. To get the bound, keep the [level-eight score walls](#a-movable-dip-with-a-choice-of-replies)
and replace the right side of the passing lattice inequality by
$3/4$. This gives $V(Q_3)\le3/4$ and $V(D_{\rm cut})>2$. The paths
already contribute to the eighth row. The independent AI review of
the movable dip covered the original weights. The restrictions here
and the following sums have had no independent AI review.
No human has read this.

**Reusing the fourth row at earlier levels.** Now keep the
level-four score walls, with $t/4$ on the right side of the lattice
inequality for $t=1,2,3$. These paths cross levels $t$ through four.
Keep only height cells disjoint from the corresponding [short-cut
contribution](#other-disjoint-paths-and-the-combined-sum) for $D_{\rm cut}$
at $t$. The resulting additional probabilities are in trillionths.

| $t$ | Additional | Left, shifts 0 to 2 | Right, shift 0 | Right, shifts 1 and 2 | Right, shifts 3 and 4 |
|---:|---:|---:|---:|---:|---:|
| 1 | 719799 | 1.05 | 0.95 | 0.85 | 0.60 |
| 2 | 46716341 | 1.50 | 1.50 | 1.50 | 1.20 |
| 3 | 141393214 | 1.75 | 1.75 | 1.75 | 1.75 |

As before reflect to $r\ge0$ and use shift interval
$[i/10,(i+1)/10]$ indexed by $i$. The two outer lattice heights
$Y_-,Y_+$ measure rises from the dip to points at absolute times
$1.5-r,1.5+r$. On the short-cut event $W(r)\le-z$, since the
early minimum used there lies in $[-1/2,1/2]$. Hence the rises
are at least the lower steps imposed on $W+z$ at these times.
The last four columns give lower bounds on those steps throughout
each interval. Omit the left test for $i=3,4$.

Keep a cell if either applicable outer height has upper endpoint
at most its tabulated bound, ignoring null ties. In the
[checker](../sim/homogeneous/check-local-arms.cpp) the sorted
sum for each left cell uses the whole passing right prefix if
the left test succeeds. Otherwise it uses just the part passing
the right height test. This counts the union once. A direct
enumeration checks the rule on a small array. The passing lattice
separates these cells from the central contribution at $t$.
The fourth-row walls imply the [tilted condition](#letting-the-path-choose-a-slope)
at $t$ with slope zero, so they are also disjoint from the
[crossings outside those walls](#crossings-outside-all-the-tilted-walls).
Use the additional probabilities only at their respective levels.

#### How much a dip can certify

**Lemma (Paper).** Use the same Brownian motion and minimum $r$
on $[-1/2,1/2]$. Let $M_L$ require $B(\pm t)\ge0$ for $0\le t\le L$.
Let $A_j$ require $M_1$ and
$$
 B(\pm t)\ge H_j=(j+19)/20\qquad(3/4\le t\le1).
$$
For $1\le L\le5$ and positive integers $j$,
$$
 \Pr(M_L)=\frac1{\pi L},\qquad
 \Pr(A_j)=\frac4\pi e^{-H_j^2}\overline\Phi(H_j/\sqrt3)^2 ,
$$
where $\overline\Phi$ denotes the standard normal upper tail.
An independent AI agent checked the argument. No human has read this.

As in the [dip calculation](#a-first-level-crossing-from-a-dip-between-possible-cuts),
both meander lengths are at most one. On events imposing positivity
up to at least one, the joint weight is $dr/2$ times the two entrance
derivatives. This follows by cancelling the two survival normalisations
against the arcsine density. For $M_L$ each derivative is
$\sqrt{2/(\pi L)}$ by reflection and the range of $r$ has length one.
For $A_j$ put $u=3/4$, $H=H_j$ and let $\varphi_t$ be the centred
normal density of variance $t$. The derivative on either side is
$$
 \begin{aligned}
 &\int_H^\infty\frac{2x}{u}\varphi_u(x)
    \left[1-2\overline\Phi\left(\frac{x-H}{\sqrt{1-u}}\right)\right]dx\\
 &\qquad=4\int_H^\infty\varphi_u(x)\varphi_{1-u}(x-H)\,dx
 =4\varphi_1(H)\overline\Phi(H/\sqrt3).
 \end{aligned}
$$
Here the first equality integrates by parts and the second completes
the square. Take half the square of this derivative.

**Necessary crossings outside the walls (Computer-assisted).**
For the continuous radius-six test at $d=1.9$ and price zero set
$C_j=\{N(Q_3)<j\le N(Q_{23})\}$. If $E N(Q_{23})\ge8$, then
$$
 \begin{aligned}
 \sum_{j=1}^{32}\Pr(C_j\setminus M_3)&>1.14296,\\
 \sum_{j=5}^{32}\Pr(C_j\setminus A_j)&>2.521447,\\
 \sum_{j=8}^{32}\Pr(C_j\setminus A_j)&>0.234645,\\
 \sum_{j=8}^{32}\Pr(C_j\setminus A_8)&>0.044645.
 \end{aligned}
$$
The two last lines distinguish failing the wall at the level being
tested from failing even the lowest wall among those levels.
The two tables in the [movable dip calculation](#a-movable-dip-with-a-choice-of-replies)
use only $M_3\cap A_j$ on row $j$, including the additional paths.
Even exact integration of all those walls could add less than
$0.154$ in total to the credit from other methods if used from
level four on. The deduction was checked by an independent AI agent.
It uses the [four-phase ceilings](#how-high-the-score-tests-must-reach),
which have not had an independent review. No human has read this.

Indeed shifting the normal tail integral gives
$\overline\Phi(x+d)\le e^{-xd-d^2/2}\overline\Phi(x)$ for $d\ge0$.
The ratio of successive probabilities for $A_j$ is at most
$e^{-(2j+39)/300}$. At $j=4,8$ respectively, the normal tails
are below $0.255,0.220$, the factors $e^{-H_j^2}$ are below
$0.267,0.162$ and the ratios are below $0.856,0.833$.
For the tails integrate
$0.3989(1-t^2/2+t^4/8-t^6/48)$ up to $0.663,0.779$ respectively
and subtract from $1/2$. For the other bounds take the reciprocal
of the degree-ten Taylor sum for the positive exponent. Using
$3.14159<\pi<3.14160$ and summing the geometric series gives
$$
 \sum_{j\ge4}\Pr(A_j)<0.154,\qquad
 \sum_{j\ge8}\Pr(A_j)<0.060,\qquad \Pr(A_8)<0.010 .
$$
Subtract $32/(3\pi)$ from $8-T_0$, $0.154\cdot0.856$ from
$8-T_4$, and $0.060$ or $25\cdot0.010$ from $8-T_7$.

#### Letting the path choose a slope

**Proposition (Computer-assisted).** Retain just the
[inner walls](#how-much-a-dip-can-certify), with $H=H_j=(j+19)/20$.
Let $\mathcal A_j$ allow **any** $r\in[-1/2,1/2]$ and
**any** slope $z\in\mathbb R$, chosen after seeing the path.
On both sides require
$$
 W(r+t)-W(r)-zt\ \ge\ H\,1_{\{|t|\ge3/4\}}\qquad (|t|\le1).
$$
For this enlarged event,
$$
 \begin{aligned}
 \Pr(\mathcal A_1)&<0.150285,&\Pr(\mathcal A_3)&<0.109262,\\
 \Pr(\mathcal A_5)&<0.077485,&\Pr(\mathcal A_8)&<0.044147,\\
 \sum_{j=1}^{32}\Pr(\mathcal A_j)&<0.896683,&
 \sum_{j=4}^{32}\Pr(\mathcal A_j)&<0.508599,\\
 \sum_{j=5}^{32}\Pr(\mathcal A_j)&<0.416300,&
 \sum_{j=8}^{32}\Pr(\mathcal A_j)&<0.220585 .
 \end{aligned}
$$
Thus even giving credit for **every** such path on each of the
32 rows would yield less than one expected level. With a free
choice of slope on rows 4 to 32 the [combined count credit](#other-disjoint-paths-and-the-combined-sum)
would still be below $0.90$ with the other contributions fixed.

If the continuous radius-six count at $d=1.9$ and price zero
reaches eight in expectation, the [four-phase ceilings](#how-high-the-score-tests-must-reach)
require
$$
 \sum_{j=m}^{32}\Pr(C_j\setminus\mathcal A_j)>
 \begin{cases}
  3.641590 & m=1,\\
  2.236971 & m=5,\\
  0.074060 & m=8 .
 \end{cases}
$$
Indeed subtract the corresponding upper sums from $8-T_{m-1}$.
Even outside the **union** of all the walls on rows 5 through 32,
a crossing on one of those rows must have probability greater than
$0.01727$. The events are nested, so subtract $\Pr(\mathcal A_5)$
from $(8-T_4)/28$. These restrictions concern the specified walls.
An independent AI agent checked the argument and interval arithmetic
for the calculation starting at level four. No human has read this.

**An integral for an upper bound.** Fix $H>0$ and $u=3/4$.
Write $h(y)$ for the density at time one of the entrance
derivative on a single arm, with the two lower walls $0,H$
before and after $u$. Set
$$
 F(z)=\int_H^\infty h(y)e^{-zy-z^2/2}\,dy .
$$
This is the entrance mass with drift $-z$. At a fixed slope $z$,
take the minimum of $W(t)-zt$ on $[-1/2,1/2]$. If the walls hold,
this is the only possible $r$ almost surely. The meander calculation
gives event probability $F(z)F(-z)/2$. To see the drift factors,
change measure on $[-3/2,3/2]$ using the endpoint increment.
Each arm through time one contains its entire meander.
The two remaining independent outer increments integrate out,
leaving the two exponential weights at time one. The available
range of $r$ has length one.

For $z'<z$, the probability that both slopes work at **the same**
$r$ is $F(z)F(-z')/2$. On the right the steeper line gives the
harder condition. On the left the arm at $z$ has drift $z$ and must
also clear the walls after subtracting $(z-z')t$, with $t$ now
distance from the minimum. For precision, impose this extra condition
only from time $\epsilon\in(0,u)$ on. At that time put
$x=y-(z-z')\epsilon$, where $y$ is the arm height at slope $z$.
On $x>0$ the entrance density becomes
$$
 \left(\frac{2x}{\epsilon}+2(z-z')\right)
 \varphi_\epsilon(x)e^{z'x-z'^2\epsilon/2}.
$$
The remaining increments after subtraction have drift $z'$.
The first term gives $F(-z')$. The second tends to zero because
the starting height tends to zero in probability under the shifted
Gaussian and the survival probability for any fixed positive time
tends to zero there. Decreasing $\epsilon$ to zero proves the
identity. It also shows that $F$ is nonincreasing.

On an increasing finite list of slopes, count the first success
and charge a success at each later slope only if the preceding
slope failed. The total bounds the union from above. Each term
for consecutive $z',z$ is at most
$$
 \tfrac12 F(z)\{F(-z)-F(-z')\}
 \le\tfrac12\int_{z'}^z F(t)(-F'(-t))\,dt .
$$
Use $z'=-\infty$ for the initial term. This bound passes to all
rational slopes by increasing finite sets.

**Arbitrary slopes.** Almost surely no three disjoint closed
intervals with rational ends and positive gaps have equal tilted
minima at any common slope. For a fixed triple in time order the
second minimum minus the first is strictly decreasing in slope,
with decrease at least the gap times the slope increase. Any slope
of equality is determined by increments up through the second
interval. Comparison with the third then involves an independent
Gaussian increment over the intervening gap. Take a countable union.
Also the deterministic ends $\pm1/2$ almost surely admit no finite
supporting slope by Brownian oscillation.

Given any successful pair $(r,z)$, choose a rational closed interval
strictly containing $[r-u,r+u]$ inside $(r-1,r+1)$. There are at
most two minimisers of the tilted path there, since three could
be separated by rational subintervals. If $r$ is the leftmost,
approach $z$ from below by rationals. Otherwise approach from above.
The corresponding minimisers converge to $r$ by compactness and
monotonicity. They are eventually interior to the central interval.
The inner arms satisfy positivity on the chosen interval and
the outer ones clear $H-\epsilon$ by uniform continuity for every
fixed $0<\epsilon<H$. This covers even a tie at the original slope.
Pass to $H$ from below in the integral bound.

**Evaluation.** Completing the square in $t$ gives the upper bound
$$
 \begin{aligned}
 \tfrac12\int_{\mathbb R} F(t)(-F'(-t))\,dt
 &=\frac{\sqrt\pi}{4}\int_H^\infty\!\int_H^\infty
 h(y)h(w)(y+w)e^{(y-w)^2/4}\,dy\,dw\\
 &=\frac1{2\sqrt\pi}\int_H^\infty\!\int_H^\infty
 L(y)L(w)(y+w)e^{-(y+w)^2/4}\,dy\,dw,
 \end{aligned}
$$
where $h(y)=2\varphi_1(y)L(y)$. We have $0\le L(y)\le y$ and
$L$ nondecreasing. Indeed take a free bridge from $\epsilon$
to $y$. Raising the endpoint raises the bridge pointwise under
linear coupling. Divide the wall survival probability by
$2\epsilon$ and let $\epsilon$ decrease to zero. Omitting the high
wall gives $y$ by reflection. This bound on $L$ justifies absolute
integration even with $|w-t|$ from the derivative in the first
integral, since the completed Gaussian leaves at most a linear
factor in $y+w$. It also supplies domination as the wall increases
to $H$. By reflection on the last interval,
$$
 h(y)=\int_H^\infty\frac{2x}{u}\varphi_u(x)
 [\varphi_{1-u}(y-x)-\varphi_{1-u}(2H-y-x)]\,dx .
$$
Complete the square in each product. The two first-moment boundary
terms cancel, giving, with $a=3y-4H$, $b=3y-2H$,
$$
 L(y)=y\Phi(a/\sqrt3)-
 (2H-y)e^{2H(y-H)}\overline\Phi(b/\sqrt3).
$$
This expression is continuous in $H$ for $y>H$.

**Directed bounds.** The [checker](../sim/homogeneous/check-local-slopes.py)
divides $[H,8]$ into thousandths. Use $L$ at the upper endpoints
and $s e^{-s^2/4}$ at the lower sum $s$, since $s\ge2H>\sqrt2$.
Round $L$ up to $10^{-8}$. To sum products at equal lower sums,
square the integer sequence as digits in base $2^{80}$, checking
that the length times the squared largest digit is below the base.
Outside the square use $L(y)\le y$ and $s\ge9$. The remaining
integral is at most
$$
 \frac1{12\sqrt\pi}\int_9^\infty s^4 e^{-s^2/4}\,ds
 \le \frac{2\cdot9^3+12\cdot9+3}{12\sqrt\pi}e^{-81/4}
$$
by integration by parts.

For $\Phi(a/\sqrt3)$ integrate $e^{-x^2/6}/\sqrt{6\pi}$
from zero to $|a|$, adding or subtracting from $1/2$. Use
trapezoids of width $10^{-3}$ with absolute second derivative
bound $1/3$ before normalisation. For the tail factor in $L$ write
$$
 e^{2H(y-H)}\overline\Phi(b/\sqrt3)
 =\frac3{\sqrt{6\pi}} e^{-a^2/6}R_0,\qquad
 R_n=\frac1{b+3(n+1)R_{n+1}}.
$$
Indeed with $I_n=\int_0^\infty t^n e^{-bt-3t^2/2}\,dt$,
$R_0=I_0$ and $R_n=I_n/(n I_{n-1})$ for $n>0$ satisfy this
recurrence by parts. Start with $0\le R_{64}\le1/b$.
Enclose the exponentials [as before](#two-increments-at-a-common-cut)
using $2^{42}$ steps with outward rounding to $10^{-32}$,
then enclose all these factors to $10^{-10}$ with the same
bounds on $\pi$. Round each integral over the square and its
tail allowance up separately to $10^{-10}$.

#### Crossings outside all the tilted walls

**Proposition (Computer-assisted).** In the same continuous
radius-six test at $d=1.9$ and price zero, the table gives lower
bounds in units of $10^{-18}$ on
$$
 \Pr\left(\{V(Q_3)\le j/4,\quad V(D_{\rm cut})>j/4\}
            \setminus\mathcal A_j\right).
$$
In particular these are crossings outside the [tilted walls](#letting-the-path-choose-a-slope)
even when both the slope and the location are chosen from the
observed path. The credited paths are also disjoint from the
other contributions in the [combined count](#other-disjoint-paths-and-the-combined-sum)
at each level.

| $j$ | Lower bound | $j$ | Lower bound | $j$ | Lower bound |
|--:|--:|--:|--:|--:|--:|
| 1 | 10346 | 6 | 336168 | 11 | 47082 |
| 2 | 91394 | 7 | 414103 | 12 | 11695 |
| 3 | 76565 | 8 | 278009 | 13 | 3354 |
| 4 | 184084 | 9 | 67518 | | |
| 5 | 96161 | 10 | 13876 | | |

A separate AI agent checked the geometric argument at levels
three and eight and the modified entrance weights. The complete
numerical table has had no independent review. No human has read this.

**Two observations.** Again take the minimum $r$ on $[-1/2,1/2]$
with no tilt and write $B(t)=W(r+t)-W(r)$. Retain $|r|\le1/4$.
With $q=13/16$ and $H=H_j$, require on each side
$$
 B(\pm q)<H,\qquad B(\pm t)\ge tH/q\qquad(1/16\le t\le3/4).
$$
Suppose a tilted wall is possible at $r'=r+e\delta$ with
$0\le\delta\le3/4$ and $e=\pm1$. If $\delta>0$, support at
the old dip forces $ez\ge B(e\delta)/\delta\ge0$. For $\delta=0$
choose the sign making $ez\ge0$. At the point $r+eq$, the new
height condition for $\delta\le1/16$ requires
$$
 B(eq)\ge B(e\delta)+ez(q-\delta)+H\ge H.
$$
For $\delta>1/16$ support alone gives
$B(eq)\ge q B(e\delta)/\delta\ge H$. Both contradict the observations.

**Score and mass.** Use the [movable dip comparison](#a-movable-dip-with-a-choice-of-replies)
and its passing lattice, now with positive shift intervals
$[0,.10],[.10,.20],[.20,.25]$ and their reflections. For the
first three rows use just the last interval and its reflection.
In the [checker](../sim/homogeneous/check-local-arms.cpp) start
from the same function of the level and shift index, then make
the following changes before the score comparisons. Use one
common cap $J$ at one, rounded down to a multiple of $1/64$.
With $R$ a parameter for the outer walls, use
$$
 (J,R)=
 \begin{cases}
 (1.15,1.80) & j=1,\\
 (1.50,1.80) & j=2,\\
 (1.50,1.90) & j=3,\\
 (1.10+0.10j,1.70+0.10j) & 4\le j\le13 .
 \end{cases}
$$
Number sixteenths from $i=0$. Set the lower wall on $12\le i\le16$
to $H-1/4$. For $1\le i\le11$ take the maximum with
$(i+1)H/13$ rounded up to a multiple of $1/12800$, and for
$1\le i\le8$ also with $\min(0.85H,(i+1)/9)$ rounded down on
the same grid. From $i=16$ onwards set the upper wall to the
larger of the initial lower wall plus $1/16$ and
$R+0.07(i-32)_+$. Let the comparison raise lower walls as before.
The first entrance now ends at $1/16$ in a strip of width four.
Include the observation at $q$ with upper cap $H$ rounded down to
the height grid, omitting null ties. Run the [driver](../sim/homogeneous/check-local-arms.py)
with `--outside` to calculate the table.

For separation from the [short-cut rows](#other-disjoint-paths-and-the-combined-sum)
at $j\le3$, use the side in the direction of $r$. On the short-cut
event $W(r)\le-z$ by the early minimum, with $z$ from that test.
The point one unit farther out has absolute time between $1.20$
and $1.25$, so its original height is at least $J-z$ by the first
lower step. This contradicts the cap at one relative to $W(r)$.
From level four the earlier score paths lie in $\mathcal A_j$.
On every row the passing lattice separates these paths from the
central test.

### Where the two-bin test can still win

**Proposition (Paper).** Work in floor units at any $d>0$ and zero
price, with $Y(x)=W(x)+Tx^2/2$, $T=d^{3/2}$. For a list passing
[the three-bin test](#testing-every-triple), a triple with cuts
$a,j,k,b$ needs the two-bin comparison only at
$$
 x\in I=(b-2,a+2)\subseteq (j,k).
$$
Take $I$ empty if the span is at least four. These intervals are
disjoint for different triples. **None** of the three-bin tests
on the list needs any path value in their interiors.

Indeed any challenger with one width at least two can split that
bin without losing score. Both widths are below two precisely on
$I$, where both exceed one since $b-a\ge3$. A three-bin challenger
must have its first cut at most $b-2$ and its second at least $a+2$.
Every triple to the left ends at or before $k$, so all its feasible
interior cuts are at most $k-1\le b-2$. The same argument on the
right excludes cuts below $a+2$. This also excludes the two-bin
tests from neighbouring triples.

Write $S$ for the total score of the old three bins and $L_{ab}$ for
the line joining the two data values at $a,b$. Completing the square,
the test at $x$ is exactly
$$
 |Y(x)-L_{ab}(x)|\le
 \sqrt{\frac{(x-a)(b-x)}{b-a}
       \left(S-\frac{(Y(b)-Y(a))^2}{b-a}\right)}. \tag{B}
$$
For a deterministic list, expose the path outside the intervals $I$.
Use increments from the left edge of the window throughout, so that
pinning the original noise at zero gives no extra observation inside
an interval. Conditional on the exposed path, the three-bin tests
and the loss are known. If those tests pass, the probability of
passing the two-bin tests is the product of the probabilities of
(B) on the separate intervals. On each interval the remaining data
are the chord between **its own** endpoints, plus an independent
Brownian bridge and the quadratic signal minus its chord there.

**Moving cuts.** A product bound also works for a whole deterministic
box of cuts. Give cut $i$ the range $[l_i,r_i]$ and hide just
$$
 I_i^0=(r_{i+3}-2,l_i+2)
$$
for the triple beginning there. Discard geometrically impossible
boxes first. Each nonempty interval lies inside the corresponding
$I$ for every list in the box. Expose the rest as before. Retain all
lists meeting a given upper bound on loss, all three-bin tests and
all two-bin tests outside the hidden intervals. These conditions use
only exposed data. For (B) on each $I_i^0$ take the least lower edge
and greatest upper edge over the retained lists at each $x$. If
there is no retained list, the box fails. Otherwise the product of
the conditional probabilities of staying between these widened
edges bounds from above the chance of any qualifying list. This
allows different lists at different points. It avoids conditioning
on cuts selected using the unseen bridges.

In fact the pathwise test using the widened edges converges as the
maximum box diameter goes to zero. A qualifying list always passes.
Conversely, take a sequence of passing boxes and a converging
subsequence of retained lists of fixed count. The three-bin tests
and the loss bound are closed. Every $x$ in a limiting open $I$ is
eventually in $I_i^0$. The two edges there converge to (B) for the
limiting list by continuity, since all lists in a box approach the
same limit. This proves the converse. For measurability, outside
the hidden intervals one can impose (B) throughout the closed
interval $[b-2,a+2]$ when $b-a\le4$, including its endpoints
where splitting is available. The exposed portions have endpoints
varying continuously until a portion disappears, with the test
automatic at a collapsed span of four. Thus retained sets are
compact, and the extrema in the widened edges are measurable by
compact projection. Testing them on a countable dense set suffices
by continuity in $x$. This proof has had no independent AI review.
No human has read this.

#### Integrating shared bridge tests on a graph

**Proposition (Paper).** In the continuous radius-six test at
$d=1.9$ and zero price, the following finite calculation lower
bounds the probability of [crossing three through eight on one path](#crossing-several-levels-with-one-dip).
It integrates the union over all chains in a cut graph, including
chains using the same bridge at different thresholds. The result
is a reduction. The size and numerical yield of this calculation
on the full window remain open. It has had no independent AI
review. No human has read this.

**Expose the mesh heights.** Use a fixed mesh in floor units
including the ends of the window. Anchor the noise at the left
end. Use a unit lattice with all its cuts at mesh points whose
loss satisfies $V\le3/4$, choosing among such lattices using the
exposed heights. Give zero credit if none passes. Rigidity then
gives $V(Q_3)\le3/4$. It remains to exclude **all** lists with
$V\le2$ passing both tests.

On mesh interval $J_i$ of length $h_i$ write the data as
$y_i+R_i$, where $y_i$ is the linear interpolant of the noise
plus the quadratic signal. The residuals are independent standard
Brownian bridges of the indicated durations, conditionally on the
mesh heights. Put
$$
 Z_i^-=\sup_{J_i}(-R_i),\qquad Z_i^+=\sup_{J_i}R_i .
$$
Choose positive tube radii $b_i^-,b_i^+$ from the exposed data.
Work only on $Z\le b$, with inequalities coordinatewise. Use the
tubes as height enclosures in the [graph of shared cuts](#refining-only-triples-with-a-continuation).
Keep a superset of qualifying chains. Use additive lower costs for
$V$, with every bin charged once. Any preliminary score pruning
must be valid throughout the tubes. No bridge extremes have yet
been observed.

**A necessary box for each link.** For a link $e$ let $a,b'$ be
the outside cuts of its triple. Take any $J_i$ contained in
$[a+1,b'-1]$ for every allowed position of the cuts. At each
$x\in J_i$ the split is legal. Write $D(x)$ for the right hand
side of (B) and $L(x)$ for its chord. A passing triple requires
$$
 \pm R_i(x)\le D(x)\pm(L(x)-y_i(x)).
$$
For each sign take a nonnegative upper bound on the right side
over the entire interval and the old cut and height enclosures.
Intersect these bounds on $Z_i^\pm$ with the tube radii, using
the radii alone on untested intervals. This gives a vector $w_e$.
The bound is uniform even when another triple uses the inside
of $J_i$ for an old cut. Using an interval only for a single
trial point would not justify bounding its supremum this way.

**Unite the chains.** At each vertex carry pairs $(c,w)$ of
accumulated lower cost and allowable radii. Start with the initial
cost and tube $b$. On extension by link $e$ add its cost and
replace $w$ by $\min(w,w_e)$. Discard costs strictly above two.
With the same available continuations, a pair of lower or equal
cost and larger or equal radii covers the other pair. Keep only
undominated pairs. For a cheaper computation one can replace any
group at that vertex by its minimum cost and coordinatewise
maximum radii. Both rules follow by induction since addition and
minimum preserve the indicated orders.

Let $\mathcal W$ be the resulting terminal vectors. On the tube
a cheap qualifying list implies $Z\le w$ for some $w\in\mathcal W$.
Thus the conditional probability of the desired intersection is
at least
$$
 \Pr\left(Z\le b,\quad Z\not\le w\ \text{for all } w\in\mathcal W
     \mid\text{mesh heights}\right).
$$
In particular there is no multiplication of rejection probabilities
for different chains.

**Nonnegative sum.** On interval $i$ the joint distribution
function of the two extrema at $u,v>0$ is
$$
 G_i(u,v)=\sum_{k\in\mathbb Z}
 \left(e^{-2 k^2(u+v)^2/h_i}-e^{-2(k(u+v)+u)^2/h_i}\right).
$$
This is the reflected heat kernel in $(-u,v)$ at zero divided
by the free density. Use zero when either radius is zero.
Split the rectangle from zero to $(b_i^-,b_i^+)$ at the two
coordinates of all remaining vectors. For each small rectangle
take the double difference of $G_i$, keeping the two extrema
together. Keep only vectors covering its upper corner, then
recurse on the next interval. Boundary ties have zero mass.
Multiply by the rectangle mass and sum. After the last interval
return one for an empty collection of vectors and zero otherwise.
If the collection empties early, use the product of the remaining
tube probabilities. This is exactly the displayed probability
by conditional independence across mesh intervals.

A lower sum may use nonnegative lower bounds on each whole
rectangle mass, obtained by rounding the four terms outwards
before subtraction. For a box of mesh heights use a common passing
lattice, common tubes and uniform link bounds. The bridge law is
unchanged throughout the box. Multiply by a lower bound on the
box probability and sum over disjoint boxes.

**Reference calculation.** The [integer implementation](../sim/homogeneous/check-local-sharing.py)
takes terminal vectors and tube radii in integer units with bridge
variances in squared units. For $A=2(u+v)^2/h_i$ sum the images
through $|k|=m$, where $m=\min(128,1+\lfloor\sqrt{48/A}\rfloor)$.
The absolute tail is at most
$$
 4 e^{-Am^2}\left(1+\frac{1}{2Am}\right).
$$
Indeed each image is at most $e^{-A(|k|-1)^2}$ on the tail.
Use the first term plus the integral, bounding $x^2$ below by
$m^2+2m(x-m)$ for $x\ge m$. Enclose $e^{-x}$ between
$(1-x/2^{22})^{2^{22}}$ and $(1+x/2^{22})^{-2^{22}}$ for
$0\le x<200$, rounding outwards at each step in units of $10^{-60}$.
For $x\ge200$ use zero and one such unit.

Run with `--bridges` for a **Computer-assisted** check on two
bridges of variance parameter four. In the tube $(4,4,4,4)$ exclude
the three boxes with upper corners $(1,3,3,2),(2,2,2,3),(3,1,4,4)$.
The remaining probability is at least $0.113718$. The program
also compares with inclusion-exclusion and tests duplicate and
empty collections. This example tests only the integration step.
It contributes no mass to the count. The code has had no independent
AI review. No human has read this.

### Overlapping triples in narrow strips

**Proposition (Computer-assisted).** At $d=1.9$ use the radius-six
window with outer cuts in $[-6,-4]$ and $[4,6]$ in floor units. Allow
all lists with widths $w_i$ at least one and total spare length
$\sum_i(w_i-1)\le\sigma$. The following are lower bounds on the
probability that **every** such list admits a replacement of three
consecutive bins by two, with both widths strictly above one and
unpriced score gain strictly above $0.01$.

| $\sigma$ | Lower probability |
|---:|---:|
| 0 | 0.862 |
| 0.0001 | 0.823 |
| 0.0005 | 0.701 |
| 0.001 | 0.552 |

In particular the first line allows the lattice phase to depend on
the whole path. The [four particular phases](#why-moving-the-cuts-alone-cannot-suffice)
on the ten-bin spans are all defeated with probability above
$0.9999896$. Even allowing every cut on those spans, including the
two outer ones, to move right by up to $0.002$ while respecting the
floor, the probability is above $0.9994$. No three-bin optimality
assumption is needed. A price $\lambda\ge0$ adds $\lambda$ to the gain.
This excludes nearly rigid witnesses for the cheap three-bin fits.
A different list could still have equally low loss. This proof and
the program have had no independent AI review. No human has read this.

**Covering all phases.** Let $P_m(h)$ bound the probability that
some list of $m$ consecutive bins, with cut $j$ in the strip
$[x+j,x+j+h]$ for $0\le j\le m$, escapes all such improvements.
The bound is uniform in deterministic $x$ by affine invariance.
For $0<h<1$, $2\sigma\le h$, the failure probability in the table
is at most
$$
 P_8(h)+\left\lceil\frac{1+\sigma}{h-\sigma}\right\rceil P_9(h). \tag{S}
$$
Indeed there are at least eight bins. With eight, every cut is
within $\sigma$ of $-4+j$. Otherwise take the last cut at or before
$-4$. It lies in $[-5-\sigma,-4]$ and has at least eight bins
following it. If there are only eight, those bins give the previous
case. If there are at least nine, cover the starting cut by intervals
of width $h-\sigma$. The next nine cuts have accumulated at most
$\sigma$ additional displacement. Brownian motion can be extended
beyond the window for this cover.

**One bridge per triple.** Fix the strips and write $g=1-h$.
Use $g$ as the length unit and $\sqrt g$ as the vertical unit,
preserving scores. Each gap between successive strips now has
length one. The strips have length $s=h/g$. Expose the independent
standard normal noise increments of all the gaps. The strips still
carry independent Brownian motions, independent also of the bridges
inside the gaps. A strip of length zero contributes zero throughout.

For one triple call its three gap increments $X_1,X_2,X_3$ and their
mean $\bar X$. Subtract a common affine slope to centre the data
increments on these gaps. With $F=T\sqrt g$, the new gap increments
and the drift slopes at the four strip centres are
$$
 z_i=X_i-\bar X+(i-2)F,\qquad
 \mu_j=(j-3/2)F-\bar X\quad (0\le j\le3).
$$
The drift on each strip differs from its centre by at most
$\delta=Fh/2$. At fraction $u$ of the middle gap the data are its
chord minus $B(u)+Fg\,u(1-u)/2$, with $B$ a standard bridge. This
whole gap is available for the new cut. Its interior gives both
widths strictly above the floor. Continuity extends a necessary
inequality for escape to both ends.

Use the [trial score](#a-count-bound-using-only-three-bins-against-two)
$2f\Delta Y-lf^2$ at height $f$ on length $l$. Use $z_i$ on the old
bins and take the two new heights
$$
 f_L=-(2-u)D/3,\qquad f_R=(1+u)D/3,
$$
with $D>0$ chosen from the gap increments. On each old bin add the
empirical gain $R_i=(\Delta Y-lz_i)^2/l$ to its trial score. The new
trial score on the gaps is
$$
 -2D[z_1+u z_2-B(u)-Fg\,u(1-u)/2]-D^2(1+u)(2-u)/3.
$$
Thus escape requires
$$
 B(u)+C u(1-u)/2\le (1-u)(K+z_1)+u(K-z_3)+V(u),
$$
where
$$
 C=Fg-D/3,\qquad K=\frac{\sum z_i^2+0.01}{2D}+D/3.
$$
Here $2D V(u)$ is the old minus new trial score on the strip pieces
plus $\sum R_i$. Both $K+z_1$ and $K-z_3$ are nonnegative since
$\sum z_i^2\ge3z_j^2/2$ for each $j$. For fixed old cuts $V$ is
convex in $u$ because the new heights are affine. Bound it by its
endpoint interpolation and add $(-C)_+/8$ to both ends to replace
$C$ by $C_+$. We next bound both endpoints simultaneously over all
choices of old cuts.

**The strip errors.** At $t=0,1$ evaluate $f_L,f_R$ at $u=t$.
Let $a_t$ denote $K+z_1$ or $K-z_3$ respectively plus the curvature
allowance $(-C)_+/8$. Put $q_{iL}=(z_i-f_L)/D$ and likewise for
$R$. The noise part of the strip trial difference divided by $2D$
is bounded by a random variable $U_t$. On the first strip take the
supremum of the suffix increment times $q_{1L}$, and on the last
the supremum of the prefix increment times $q_{3R}$. On the second
strip maximise the sum of prefix and suffix increments weighted by
$q_{1L},q_{2L}$ at a common cut. On the third use $q_{2R},q_{3R}$.
Add the four suprema. Reflection gives the mean, since a weighted
prefix and suffix sum equals a multiple of the whole increment
plus a multiple of the prefix. Thus
$$
 m_t=E U_t=\sqrt{2s/\pi}
 (|q_{1L}|+|q_{1L}-q_{2L}|+|q_{2R}-q_{3R}|+|q_{3R}|).
$$
On a finite grid of possible cuts $U_t$ is a maximum of linear
forms in independent standard normals. The squared Euclidean
norms of their coefficient vectors are at most
$$
 \tau_t^2=s[q_{1L}^2+\max(q_{1L}^2,q_{2L}^2)
                  +\max(q_{2R}^2,q_{3R}^2)+q_{3R}^2].
$$
For $p=8,12$ this gives
$$
 \|a_t+U_t\|_p\le\sqrt{(a_t+m_t)^2+(p-1)\tau_t^2}.
$$

Here is a proof of this moment bound. For a $\tau$-Lipschitz
function $U$ of a standard normal vector and increasing smooth
$\psi$ with polynomially bounded derivative,
$\operatorname{Cov}(U,\psi(U))\le\tau^2 E\psi'(U)$.
Indeed interpolate the correlation of two normal vectors from
zero to one. Differentiating $E[U(X)\psi(U(Y))]$ in the correlation
gives $E[\nabla U(X)\cdot\nabla U(Y)\psi'(U(Y))]$ by Gaussian
integration by parts. Smooth the maximum first and pass to the
limit. For independent standard normal $Z$ interpolate
$$
 a+E U+\sqrt v(U-E U)+\sqrt{1-v}\,\tau Z.
$$
Writing $J$ for this expression, the derivative of $E J^p$ is
$$
 \frac{p}{2\sqrt v}E[(U-E U)J^{p-1}]
 -\frac{p(p-1)}2\tau^2 E J^{p-2}\le0
$$
by integration by parts in $Z$ and the covariance bound conditional
on $Z$. At zero
the normal moment is at most $((a+E U)^2+(p-1)\tau^2)^{p/2}$
by the binomial expansion, since
$\binom p{2j}(2j-1)!!\le\binom{p/2}j(p-1)^j$.
Dense grids give the claim by continuity and domination by strip
suprema with all moments finite.

For the drift part use $(f-\mu)^2-(z-\mu)^2\le(f-\mu)^2$ at the
actual drift $\mu$. Assign $f_j=f_L$ for $j=0,1$ and $f_R$ otherwise.
For $R_i$ the gap has zero residual and $l\ge1$. The noise residual
on the two adjacent strips has absolute supremum with $L^{2p}$ norm
at most $k_p\sqrt s$, where
$$
 k_p=\sqrt2\,[4(2p-1)!!]^{1/(2p)},\qquad k_8<3.83,\quad k_{12}<4.52 .
$$
Indeed the positive supremum is bounded by the sum of two independent
absolute normals of variance parameter $s$, by reflection. Its
$2p$th moment is bounded by twice the moment of the sum of the
signed normals, by symmetry of the two same-sign quadrants. Double
again for the negative supremum. The drift residual is at most
$s[2\max(|X_i|,F/2)+2\delta]$ since $\mu_{i-1}-z_i$ and
$\mu_i-z_i$ equal $-X_i\mp F/2$.

Take the positive part after adding the drift bound and the suprema
of the empirical gains divided by $2D$ to $a_t+U_t$. This gives nonnegative random
endpoints $A,B'$ for the upper line on the bridge, depending only
on strips and gap totals. By the triangle inequality their respective
$p$-norms are at most $A_p,B_p$ given at $t=0,1$ by
$$
 \sqrt{(a_t+m_t)^2+(p-1)\tau_t^2}
 +\frac{s\sum_j(|f_j-\mu_j|+\delta)^2+
 \sum_i(k_p\sqrt s+s[2\max(|X_i|,F/2)+2\delta])^2}{2D}.
$$

**Combining overlapping tests.** Given the gap totals and strips,
let $P$ be the probability that the middle bridge plus
$C_+u(1-u)/2$ stays below the line from $A$ to $B'$. Use
[(C3)](#a-count-bound-using-only-three-bins-against-two) with
$v=A+B'$, $b=B'-A$ and any $0\le\beta\le C_+$. Its tilting
proof only requires the added coefficient to be at least $\beta$.
For zero endpoints use continuity or reflection. For any line
$c-ev\le R(v)$ on $v\ge0$ with $e\ge0$ and $\beta c\le2$,
$$
 P\le1-e^{-Z},\qquad
 Z=(2-\beta c)AB'+\beta e AB'(A+B')+\beta^2/24 .
$$
Taking norms over the strips given the gap totals, Hölder gives
$$
 \|Z\|_4\le W=(2-\beta c)A_8 B_8+
 \beta e A_{12}B_{12}(A_{12}+B_{12})+\beta^2/24.
$$
Then $\|P\|_4\le1-e^{-W}$ by Jensen since
$x\mapsto (1-\exp(-x^{1/4}))^4$ is increasing and concave.
Its derivative at $x=y^4$ is $e^{-y}[(1-e^{-y})/y]^3$.

Escape for the entire list requires all these bridge events
simultaneously. Their conditional probabilities multiply because
each uses a different middle gap. To average the product over
strips, group the triples by starting index modulo four. Apply
Hölder with exponent four to the four groups. Within each group
the sets of four strips are disjoint. This bounds the probability
given the gap totals by the product of the individual $1-e^{-W}$
bounds. The argument covers even cuts selected using **all** the
bridges, since each upper line works simultaneously for its
whole family of triples.

**Integer calculation.** The [checker](../sim/homogeneous/check-local-strips.cpp)
divides $[-6,6]$ into cells of width $1/50$ for the independent
standard normal gap increments. For three successive cell indices
$i,j,k$ let $w_{ijk}$ be the resulting upper bound on $1-e^{-W}$
and $p_i$ an upper cell mass. Start with $M_{ij}=p_i p_j$.
Each additional bin replaces the array by
$$
 M'_{jk}=p_k\sum_i M_{ij}w_{ijk}.
$$
Sum the entries and add $2.1\cdot10^{-9}$ per bin for the tails,
using $2\varphi(6)/6$ as an upper bound. The following upper
bounds, rounded up, give the table by (S) and the four fixed
phases by a union bound.

| $h$ | $P_8$ | $P_9$ | $P_{10}$ |
|---:|---:|---:|---:|
| 0 | 0.00006377 | 0.000012834 | 0.000002597 |
| 0.00045 | 0.00024685 | 0.000061777 | 0.000015473 |
| 0.002 | 0.00133904 | 0.000445306 | 0.000148102 |

The program uses the following enclosures.

* The centred slopes use only the two differences of cell indices.
  For the remaining terms bound $|\bar X|$ by the first of
  $0.5,1,1.5,6$ covering the three cells' mean range. Maximise
  the convex drift sum at the two ends of this symmetric interval.
  Bound $|X_i|$ by this mean bound plus the maximum deviation of
  $X_i$ from the mean.
* Try $D$ close to $0.96$ and $1$ times
  $\sqrt{3\sum z_i^2/2}$ at the cell centres, raised to at least
  one. Keep the smaller probability bound. For each trial the two
  expressions $K+z_1,K-z_3$ are convex, so use the eight vertices
  in the increments, enlarging the two outside cells for rounding
  of $F$. A centred increment has uncertainty at most two thirds
  of a cell width and a pair difference at most one width, before
  that rounding.
* The Mills ratio is the integral of $\exp(-vu-u^2/2)$ over
  $u\ge0$. It is convex with derivative $vR(v)-1$. Use lines
  below its tangents at $1/2,3/4,1,3/2$. The checker verifies
  each intercept and slope by integrating the degree 15 and 16
  Taylor bounds on $\exp(-vu)$ there, starting with
  $1.2533141<\sqrt{\pi/2}<1.2533142$. For each line try the
  quadratic minimiser in $\beta$ rounded up and clipped to the
  allowed range, also allowing zero.
* Use scales $10^9$ for the cell calculations and $10^{18}$ for
  the array. Products and quotients round outwards. Square roots
  use integer comparisons to correct floating point guesses.
  Use $\sqrt{2/\pi}<0.798$ for the mean strip errors.
  For normal masses use 32 midpoint panels per cell,
  $1/\sqrt{2\pi}<0.398942281$ and $|\varphi''|\le1/2$.
  For $0\le x<24$ bound $e^{-x}$ by $(1-x/N)^N$ and
  $(1+x/N)^{-N}$ with $N=2^{24}$, rounding outwards at
  $10^{-18}$ at the start and each squaring. Beyond this range
  use $[0,10^{-9}]$.

### Which very cheap lists pass both tests?

**Theorem (Paper).** Use the [radius-six window](#testing-every-triple)
at any $d>0$ and zero price. Keep the full width range $[1,2]$ in
floor units. No bound on total spare length is needed. Put $b=d^2/12$
and abbreviate $\{2d(M-b)\le v\}$ by $M_v$ for each minimum $M$.
Let $U$ drop the score tests and let $L$ restrict $U$ to translates
of the unit lattice. Let $M$ be either $J$ or $Q_{23}$, so that
[the same list](#when-the-two-tests-require-different-cuts) has to
pass both the three-to-two test and at least the single-cut moves.

There is a constant $0<p_d<1$ such that as $v\downarrow0$,
$$
 \Pr(M_v\mid L_v)\longrightarrow p_d,\qquad
 \Pr(M_{w(v)}\mid U_v)\longrightarrow p_d
 \quad\text{if }w(v)\to0,\quad w(v)/v\to\infty. \tag{P9}
$$
In particular $\limsup\Pr(M_v)/\Pr(U_v)\le p_d$. At the same
threshold this last comparison is only an upper bound. Also, for
some fixed $\eta_d>0$,
$$
 \Pr(S_v,\ J>b+\eta_d)\asymp_d\sqrt v,
 \qquad S=\max(Q_2,Q_3).
$$
Thus the gain from requiring the same list persists on a positive
fraction of paths where the separate tests allow very low loss.
This proof has had no independent AI review. No human has read this.

**The probability in (P9).** Use nine consecutive unit bins. In
each of the middle three bins replace the Brownian noise by an
independent standard bridge with zero increment. Use ordinary
independent Brownian increments and paths on the other six.
Add the usual signal $Tx^2/2$, $T=d^{3/2}$, to the cumulative
noise. Then $p_d$ is the probability that all seven triples beat or tie
every two-bin replacement. It is positive by taking the noise
uniformly small, since at zero noise equal thirds strictly beat
the best split. It is below one because a high enough excursion
inside the central bin defeats the middle triple.

Here is why the outside bins enter the answer. Very low loss almost
always puts three nearly unit bins across the centre. Under this
conditioning the limiting path looks like ordinary noise with the
three corresponding unit increments set to zero. A wider neighbour
would allow a profitable single-cut move at one of these prescribed
positions. Repeating the argument forces the unit lattice all the
way to both endpoint strips. Its shortest possible span has nine
bins. We prove the conditioning step first because a cut selected
from the path need not have the oscillations of a fixed point.

**Locating the three bins.** Write $B$ for the noise in floor units,
using increments from $-6$. For $0\le s\le1$ put
$$
 t_i(s)=-2+s+i\quad(0\le i\le3),\qquad
 X_i(s)=B(t_i(s))-B(t_{i-1}(s))\quad(1\le i\le3).
$$
The scaled excess for this lattice is
$$
 g(s)=sX_1(s)^2+X_2(s)^2+(1-s)X_3(s)^2,\qquad
 2d(L-b)=\min_s g(s).
$$
Every phase extends to the cuts $-5+s,\ldots,4+s$.
By the [small-loss proof](#paths-close-to-the-minimum-loss),
$\Pr(U_v)\asymp_d\Pr(L_v)\asymp_d\sqrt v$. Its lower bound already
uses unit bins. We condition on either event, denoted by $E_v$.

Call a phase eligible for $U_v$ if three bins meeting $[-1,1]$
in positive length have first interior cut $-1+s$ and together cost
at most $v$ in scaled excess. For $L_v$ require unit widths.
Any such triple extends to a list by adding unit bins up to the
endpoint strips. Fix $0<\epsilon<1/2$. Except on a set of
unconditional probability $O_d(\sqrt{\epsilon v}+v)$, every cheap
list has three such bins with $s\in[\epsilon,1-\epsilon]$.
Indeed the two-bin cases and smaller end overlap at most $12v$
cost $O_d(v)$ in the small-loss proof. Otherwise sum its panel
bounds $O_d(v^{3/2}/\sqrt u)$ only up to smaller overlap
$u\le\epsilon$. If $s>1-\epsilon$, the right overlap is below
$\epsilon$. On the remaining compact phase interval the budget
forces all three widths to be $1+O_{d,\epsilon}(v)$ and all three
noise increments to be $O_{d,\epsilon}(\sqrt v)$.
For the right overlap use $1-s-O_d(v)$ since the middle bin is
wholly inside the interval.

Choose an eligible phase $s_v$ measurably, for example by taking
the leftmost one in the first nonempty compact range
$[1/k,1-1/k]$, $k=2,3,\ldots$, with both end overlaps at least
$1/k$. Use $1/2$ if no such phase exists. The sets used for this
choice are compact by continuity. In what follows constants in
panel estimates can depend on $d,\epsilon$.

**Conditioning on the existence of a cheap phase.** Under $E_v$ the
joint laws of $(s_v,B)$ are tight. Every weak limit has phase in
$(0,1)$ and, given phase $s$, has the law of $B$ with the three
$X_i(s)$ pinned to zero. Also $g(s_v)/v$ is tight as $v\downarrow0$.
Here are details that account for the freedom to choose the phase.

1. Cover $[\epsilon,1-\epsilon]$ by panels of length at most $v$,
   using a regular mesh. For a panel with left end $q$, all four
   cuts lie within $C v$ of the $t_i(q)$ for a fixed $C$. Expose
   the noise increments within these four strips. If their ranges
   sum to $R$, the three independent Gaussian gap increments must
   each be bounded in magnitude by $C\sqrt v+2R$. Their variances
   are bounded below. The conditional probability of this necessary
   event is at most $C'(\sqrt v+R)^3$. The variable $R/\sqrt v$
   has uniformly bounded moments of every order. This gives
   $O(v^{3/2})$ per panel and the same bound weighted by
   $(1+R/\sqrt v)^k$ for any fixed positive integer $k$.
   The three lattice increments at any eligible phase there are
   also bounded by $C\sqrt v+2R$. Sum over the panels and divide
   by $\Pr(E_v)$ to get tightness of $g(s_v)/v$ on this compact
   range.
2. The same $O(v^{3/2})$ panel estimate holds weighted by the
   Hölder norm of $B$ of order $2/5$. Indeed decompose into
   strip paths, the three linear interpolations across the gaps,
   their bridges and the two exterior paths. On the necessary
   event the interpolation slopes are bounded by $C'(\sqrt v+R)$.
   The bridges and exterior increments are independent of that
   event. The strip Hölder seminorms have uniformly bounded
   moments by Brownian scaling, and the seminorm of the concatenation
   is bounded by the sum of the seminorms. Summing gives tightness
   in the uniform norm. In both steps let $\epsilon$ decrease to zero
   using the end-overlap estimate.
3. For a fixed finite partition of this compact phase range into
   intervals, the probability that two different intervals contain
   eligible phases is $o(\sqrt v)$. For phases separated by at least
   $a>0$ the eight strips of two fine panels have gaps bounded below
   in terms of $a,\epsilon$ for small $v$. After exposure, the six
   increments across pairs of strips have a bounded joint density.
   Indeed their linear map on the seven successive gap increments
   has rank six. In the coordinates of the eight strip heights
   modulo constants it takes differences along two disjoint chains.
   There are only finitely many orders. Thus each pair of panels
   costs $O_{a,\epsilon}(v^3)$ by the range estimate, giving $O(v)$
   in total for fixed $a$. For phases closer together, a phase must
   lie within $a$ of a partition boundary. Step 1 bounds this by
   $O(a\sqrt v+v^{3/2})$ per boundary. Let $a$ decrease to zero.
4. For a partition interval of length at most $\rho$, choose a
   representative $q$. Enclose the four possible cut locations
   in strips covering the $t_i(s)$ there with $Cv$ padding.
   Existence of an eligible phase in the interval uses only the
   strip increments and the three gap totals. In particular the
   gap bridges and the exterior increments retain their original
   laws under this conditioning. Construct a path pinned at $q$
   by rescaling each gap bridge to the corresponding whole unit
   interval, multiplying heights by the inverse square root of the
   gap length. Keep the exterior increments beyond the strips,
   filling the two short missing exterior parts with independent
   Brownian increments. Anchor the result at $-6$. This gives
   exactly the pinned law.

   The uniform distance to the original path tends to zero in
   conditional probability, summed over the partition intervals
   with their conditional weights, as first $v\downarrow0$ and
   then $\rho\downarrow0$. Indeed each gap total is bounded by
   $C\sqrt v$ plus twice the modulus of continuity at $\rho+2Cv$.
   Rescaling the gap changes the time by at most $2(\rho+2Cv)$
   and the height multiplier by $O(\rho+v)$. The new exterior
   pieces have suprema tending to zero in probability. Apply
   tightness from step 2. Step 3 allows summing the probabilities
   of interval events in place of selecting one of them for any
   fixed partition. Phases outside the compact range contribute
   at most $O_d(\sqrt\epsilon)$ in the limit.

Testing against bounded Lipschitz functions proves the stated
conditional law. Indeed the pinned law varies continuously with
$q$ by subtracting the three linear increment contributions from
a single Brownian path. The distribution of the limiting phase
itself is immaterial.

**Propagation to the outer cuts.** Fix $0<s<1$ under the pinned
law. Almost surely the only way to have central loss $b$ uses
the three prescribed bins. Every bin of positive overlap must
have width one and zero noise increment. The two-bin option
requires the increments on $[-1,0]$ and $[0,1]$ to vanish, a null
event. At any other phase $q$ the three lattice increments have a
bounded joint density uniformly on closed sets away from $s$.
This follows by the same rank argument as in step 3, now conditioning
on the three increments at $s$. On paths with Hölder norm at most
$K$ a simultaneous zero requires all three values at a mesh point
of spacing $h$ to be $O(K h^{2/5})$. The union bound costs
$O(K^3 h^{6/5-1})$. Let $h$ tend to zero and exhaust the ranges
of $K$ and $q$.

At every prescribed lattice position in the interior of the window
the path almost surely oscillates on each side above and below
every line through that point, arbitrarily close to it. This is
the fixed-time Brownian oscillation property, unchanged by the
piecewise linear correction for pinning or the smooth signal.
Suppose a bin of width one abuts a wider bin there. Move the cut
a short distance into the wider bin. With old slopes $f,g$ from
left to right the trial score gain at displacement $h$ is
$$
 2(f-g)\{Y(x+h)-Y(x)-(f+g)h/2\}.
$$
Some such move improves the score if $f\ne g$. If $f=g$, a move
off their common chord strictly improves the empirical score.
Both cases violate the single-cut test. Starting with the three
prescribed bins and repeating proves that the list is all unit
bins. The endpoint strips then require at least the nine bins
from $-5+s$ to $4+s$.

Consequently under the pinned law $J=b$ is equivalent almost surely
to survival of those nine bins. They themselves are allowed, and
all three-to-three tests are automatic on them, so this is also
equivalent to $Q_{23}=b$. Ties against the best two-bin replacement
have probability zero. Given all bin increments, the [band (B)](#where-the-two-bin-test-can-still-win)
for a unit triple is tested on the full middle bridge. A bridge
touching either smooth boundary in the interior crosses it almost
surely, by Brownian absolute continuity before the final time and
the strong Markov property at first contact. At either endpoint a
tie would require equal slopes on the two bins merged there, a
null event or impossible for adjacent pinned bins.

**Passing to probabilities.** Along any subsequential conditional
limit, closedness of $\{J\le b+\delta\}$ for each fixed $\delta>0$
bounds the upper limit in (P9) by $p_d$ on sending $\delta$ to zero.
This closedness follows by the [compactness of the local tests](#testing-every-triple).
Conversely, strict survival of the nine bins at the selected phase
is open in phase and path by continuity of the challenger maxima.
Its limiting probability is $p_d$, independent of the phase by
translation and affine invariance. The lattice cost meets the
threshold on $L_v$ except for negligible exceptional cases, and on
$U_v$ it meets the enlarged threshold with conditional probability
tending to one by tightness of $g(s_v)/v$. This gives both lower
limits. Since $M_v\subseteq U_v$, using $w(v)=\sqrt v$ gives the
upper bound on the ratio.

**Two lists can still be cheaper.** Condition on $L_v$. Keep the
first six unit bins of the selected lattice and divide the last
three units into two bins of width $3/2$. There is positive
probability in every pinned limit that this list strictly passes
all three-to-two tests while the original last triple strictly
fails. To see this, take cumulative data linear on each bin of
the modified list, with different adjacent slopes. Prescribe the
slopes on the three pinned bins to be those of the quadratic
chords. This meets all three increment constraints. On each
modified triple a two-bin approximation has strictly positive
squared error for the piecewise constant derivative, whereas
the original last triple loses to the split at its midpoint.
Both strict conditions persist on a uniform neighbourhood, which
has positive probability by the support of independent Brownian
motions and bridges.

On this open event the limiting $J$ is strictly above $b$ almost
surely by propagation. Back on $L_v$ the modified list has unchanged
central loss, and the original list passes all three-to-three
tests. Thus both separate minima qualify. For some $\eta_d>0$ the
conditional probability of $S_v$ and $J>b+\eta_d$ stays bounded
away from zero. Otherwise take a sequence $v\downarrow0$ with that
probability tending to zero for margins decreasing to zero. In a
subsequential limit the open event just constructed still has
positive probability with $J>b+\eta$ for some fixed $\eta>0$,
a contradiction by openness. Multiply by $\Pr(L_v)$ for the lower
bound. The upper bound follows from $S_v\subseteq U_v$.

### How far the overlap matters at very low loss

**Corollary (Paper).** Use the same hypotheses and notation as
[(P9)](#which-very-cheap-lists-pass-both-tests). For the
[overlapping triples](#sharing-two-bins-between-neighbouring-triples)
both limits in (P9) hold with the following constants. In the
nine-bin experiment let $c$ be the probability that the middle
triple passes. Let $f_j$ be the probability that the next $j$
triples on the right all pass, starting next to the middle,
and put $f_0=1$.

| Minimum $M$ | Limit of $\Pr(M_v\mid L_v)$ and $\Pr(M_{w(v)}\mid U_v)$ |
|---|---:|
| $D_{\rm sep},D_{\rm cut},H_1$ | $q_1=c f_1$ |
| $H_2$ | $q_2=c f_1 f_2$ |
| $H_3$ | $q_3=c f_2 f_3$ |
| $D_{\rm omit},H_4$ | $q_4=c f_3^2=p_d$ |

Here $w(v)\to0$ and $w(v)/v\to\infty$. Each step gives a
strict decrease. In fact for each $j=1,2,3$ some $\eta>0$ gives
$$
 \Pr\{(H_j)_v,\ H_{j+1}>b+\eta\}\asymp_d\sqrt v .
$$
In contrast, for every fixed $\eta>0$,
$$
 \Pr\{(D_{\rm sep})_v,\ H_1>b+\eta\}
 +\Pr\{(D_{\rm omit})_v,\ Q_{23}>b+\eta\}=o_d(\sqrt v).
$$
Thus the effect of sharing cuts at a fixed positive loss gap
becomes rare among very cheap fits. Extending the chain still
matters on a positive fraction of them. This proof has had no
independent AI review. No human has read this.

**Counting from the mark.** Use the conditional law in the proof
of (P9). The phase $s$ has no atom at $1/2$ in any limit. The
panel estimate there puts conditional mass $O(a+v)$ in an open
interval of radius $a<1/4$ about $1/2$. By reflection take
$0<s<1/2$. Number the unit bins from the left endpoint $-5+s$.
Attaining loss $b$ forces bins 4, 5 and 6, the three with pinned
increments. The nearest cut is $s$, between bins 5 and 6. The
first left test uses bins 4 through 6 and the first right test
uses bins 5 through 7.

The single-cut moves in the tested triples force consecutive
unit widths by the oscillation argument in (P9). In detail,
the first right test forces bin 7, then each further test
forces the next bin on its side. The list cannot stop before
the strip, first reached after five bins to the left of $s$
and four to the right. Thus $H_j=b$ requires the middle test,
$j-1$ more on the left and $\min(j,3)$ on the right. The same
tests suffice by extending with untested unit bins. The first
two tests are forced even on separate lists since the phase
is almost surely unique at loss $b$. Conversely their success
allows a single unit lattice for both.

For either omission the skipped triple is interior. Indeed the
three pinned bins lie strictly inside $[-2,2]$ and the endpoints
are at least four units from zero. Even if bin 7 has width two,
its right end is below four. Thus every adjacent pair still
belongs to a tested triple, so the single-cut moves force the
whole unit lattice in both lists. Between them the two lists
test every triple on the shortest span. This gives exactly
the survival event for $H_4$.

The middle, left and right groups use independent bridges and
independent unpinned increments. The pinned increments are fixed
at zero. This gives the products in the table. As in (P9),
strict survival on the selected phase gives the lower limits,
and compactness gives the upper limits. The mark is locally
constant as a choice of index off the null phase $1/2$.

**Strict losses from extending the chain.** The probabilities
satisfy $1>f_1>f_2>f_3>0$ and $c>0$. Small noise suffices for
survival. To fail just the next test keep all increments small
and insert a sufficiently high excursion in its middle bridge.
This leaves the earlier tests unchanged and describes an event
of positive probability. For the lower bound on a fixed gap,
condition on $L_v$. In every pinned limit, strict survival for
$H_j$ and failure for $H_{j+1}$ have joint probability
$q_j-q_{j+1}>0$. On that event $H_{j+1}>b$ by propagation
and compactness. Use openness with a positive margin as in
the proof of (P9), or take a contradicting subsequence with
margins decreasing to zero. The upper bound follows from $U_v$.
For the two little-oh bounds, condition on $U_v$, enlarge the
threshold to $w(v)=\sqrt v$ and subtract the corresponding
nested probabilities in the same row. Their limits agree and
$\Pr(U_v)=O_d(\sqrt v)$.

### A bound on the small-loss ratio

**Corollary (Computer-assisted).** At $d=1.9$ and zero price the
[limits by depth](#how-far-the-overlap-matters-at-very-low-loss)
satisfy
$$
 q_1<0.050452,\qquad q_2<0.0022114,\qquad q_3<0.000081923,\qquad
 q_4=p_d<0.0000156.
$$
In particular, for the [full tests](#which-very-cheap-lists-pass-both-tests),
$$
 \limsup_{v\downarrow0}\Pr(J_v\mid U_v)<1/64000,\qquad
 \limsup_{v\downarrow0}\Pr(J_v\mid (Q_3)_v)<1/1500.
$$
Both inequalities also hold for $Q_{23}$ in place of $J$. The
second conditioning requires beating all three-bin replacements.
For $J$ the two minima in the conditional probability may
use different lists. For $Q_{23}$ one list must pass both tests.
The bound gives no numerical cutoff for $v$.
This calculation has had no independent AI review. No human has
read this.

**The seven tests.** Use the [strip checker](../sim/homogeneous/check-local-strips.cpp)
at $h=0$, keeping the allowance of $0.01$ for a challenger.
Write $w(x,y,z)$ for the [cell bound](#overlapping-triples-in-narrow-strips)
for one triple's survival given the three increments. For a
pinned zero use the smaller bound from the two adjacent closed cells,
minimising over all assignments if several zeros occur. At zero
strip width all mean buckets give the same bound. The middle triple
uses a separate bridge. The three triples on the right use, in
order, the increment vectors $(0,0,X),(0,X,Y),(X,Y,Z)$ with
independent standard normals $X,Y,Z$. Their bridges are distinct.
The left three have the same law by reflection and use independent
increments and bridges. Hence
$$
 p_d\le w(0,0,0)
 \left(E[w(0,0,X)w(0,X,Y)w(X,Y,Z)]\right)^2.
$$
For $f_1,f_2$ stop the product after one or two factors.
The program sums over the included variables in reverse order
with upper cell masses, rounding up at $10^{-9}$ after each sum.
It adds $7\cdot10^{-9}$ for up to three omitted tails on each
side. The upper bounds on $(c,f_1,f_2,f_3)$ in billionths are
$(224660306,224567938,43831141,8319468)$. Multiply these bounds
as in the table, rounding up at $10^{-18}$.

**How often a lattice is cheap.** For the second ratio we use
$$
 \liminf_{v\downarrow0}v^{-1/2}\Pr(L_v)\ge 1/\sqrt{2\pi}.
$$
Indeed $L_v\subseteq (Q_3)_v$ and the [small-loss estimate](#paths-close-to-the-minimum-loss)
gives $\Pr(U_v)\le17\sqrt v$. By (P9),
$\Pr(J_v)\le(p_d+o(1))\Pr(U_v)$, and
$17\sqrt{2\pi}\cdot0.0000156<1/1500$.

To prove the lattice bound, restrict $s$ to $I=[\epsilon,1-\epsilon]$
and put $D_s=\operatorname{diag}(s,1,1-s)$. Let $f_s$ be the
density of $D_s^{-1/2}V$, with $V$ uniform in the spherical shell
$1-\delta\le |V|\le1$, $0<\delta<1$. For the three lattice
increments $X(s)$ in (P9) set
$$
 Y_v=\int_I f_s(X(s)/\sqrt v)\,ds .
$$
Positivity implies $L_v$. With $c=(2\pi)^{-3/2}$,
$E Y_v\sim c |I| v^{3/2}$. Given $X(s)$ the covariance of
$X(s+t)$ is $t M+O(t^2)$ with
$$
 M=\begin{pmatrix}2&-1&0\\-1&2&-1\\0&-1&2\end{pmatrix},
 \qquad \det M=4.
$$
Indeed the change is the vector of successive differences of
four independent prefixes conditional on the old totals. Three
have variance $t(1-t)$ and mean $t$ times the corresponding old
increment. The last has variance $t$ and mean zero. In particular
the covariance dominates $2\epsilon t M$ for $s,s+t\in I$.

Integrating over ordered pairs of phases and setting $t=vu$ gives
$$
 \lim_{v\downarrow0}\frac{E Y_v^2}{v^{5/2}}=
 2c\int_I\iint f_s(x)f_s(y)
 \frac{dx\,dy}{4\pi |M^{-1/2}(x-y)|}\,ds .
$$
To see the limit, given $X(s)=\sqrt v x$, the later rescaled
vector tends to $N(x,uM)$. The conditional expectation of the
later density is bounded by $C_{\epsilon,\delta}\min(1,u^{-3/2})$
by boundedness and the covariance estimate. Apply dominated
convergence and integrate the Gaussian transition density over
$0<u<\infty$ to obtain the displayed kernel.

For independent copies $V,V'$ the difference is isotropic.
Averaging $1/|V-V'|$ over directions at fixed radii gives the
reciprocal of the larger radius by direct integration of the
uniform cosine on $[-1,1]$. This is at most $1/(1-\delta)$.
For a uniform unit vector $e$ and $F=M^{-1/2}D_s^{-1/2}$, the
remaining angular factor satisfies
$$
 E|Fe|^{-1}\le(E|Fe|^{-3})^{1/3}
 =|\det F|^{-1/3}=(4s(1-s))^{1/6}\le1,
$$
by computing the volume of $\{x:|Fx|\le1\}$ in polar coordinates.
Thus $\Pr(L_v)\ge(E Y_v)^2/E Y_v^2$ gives a lower coefficient
$2\pi c |I|(1-\delta)$. Send $\epsilon,\delta$ to zero.

### Very low loss for the stationary fit

**Theorem (Paper).** Fix $d>0$ and zero price. For the [stationary
partition](#the-original-fit-with-data-chosen-width-and-price) $\Pi$,
let $V=2d(C_d(\Pi)-d^2/12)$, using the average loss on $[-d,d]$.
There is $\alpha_d>1/2$ such that
$$
 \Pr(V\le v)=O_d(v^{\alpha_d})\qquad(v\downarrow0).
$$
The same bound holds with $\Pi$ replaced by the cheapest list
passing just the [tests for $J$](#when-the-two-tests-require-different-cuts)
in a window of radius at least $6+2\lceil\log(1/v)\rceil$ in floor
units, with the usual endpoint strips. Thus a logarithmically growing
window already improves on the [square-root order](#paths-close-to-the-minimum-loss)
at radius six. This proof has had no independent AI review.
No human has read this.

**Exponent at $d=1.9$ (Computer-assisted).** Here one can take
$\alpha_d>7/6$. In particular
$$
 E\left[(C_d(\Pi)-d^2/12)^{-7/6}\right]<\infty .
$$
This uses the ten-bin calculation in [overlapping triples](#overlapping-triples-in-narrow-strips).
The deduction has had no independent AI review. No human has read this.

**Why the window size matters.** A very cheap centre nearly fixes
several successive cuts. A wider next bin must allow the preceding
cut to move without finding a better score. This restricts how fast
the uncertainty in the cuts can grow. While it stays small, every
ten further bins must survive all their three-to-two comparisons.
We keep these two probability estimates independent by reserving
short intervals near the predicted cuts for the single-cut tests.

Work in floor units, with noise $B$ and cumulative signal $Tx^2/2$
as before. Put
$$
 m=\lceil\log(1/v)\rceil,\qquad r=m^{-6}.
$$
We need at most $m$ further bins in each direction from the centre.
These exist in the stated window since the starting cuts (ends of
the bins meeting the centre) are within three units of zero, every
width is at most two and the outer cuts are at distance at least
$4+2m$. The stationary partition satisfies
the same width and score tests by [local optimality](#looking-from-a-uniform-location).

Outside an event smaller than any power of $v$, throughout
$[-3m-20,3m+20]$ the noise oscillation on every interval of length
at most four is at most $m$, and on every interval of length at
most $2r$ is at most $m^{-2}$. For each length cover by intervals
of twice the length with half overlap and apply reflection and a
union bound. Both tail estimates are a polynomial in $m$ times
$O(\exp(-c m^2))$. We use these oscillation bounds for pathwise
implications only. All probability estimates for the resulting
necessary events use ordinary Brownian motion without conditioning
on the oscillation bounds.

**Following a cut outwards.** Use the coordinate pointing outwards
on either side, subtracting any affine trend from the data.
Suppose a cut lies in $[x,x+h]$, $0<h<r$. The next cut is at
least $x+1$. If it is at $x+1+z$, the current cut may move out
as far as $x+z$ by the width constraint. The two-bin challenger
has no upper width limit. By the [trial score for
a moving cut](#which-very-cheap-lists-pass-both-tests), for one
sign the process
$$
 D_\pm(t)=\pm[B(x+t)-B(x)]+H t,\qquad H=m+3T+1,
$$
cannot fall below its value at the current cut during this move,
up to time $2r$. Indeed the two old slopes relative to the signal
slope at the cut have magnitudes at most $m+T$, and the further
quadratic correction per unit displacement is at most $Tr$. Equal
slopes would require the data to stay on their common line over
the whole move.

Define $\tau$ as the largest $t\in[0,r]$ for which at least one
sign satisfies
$$
 \min_{h\le u\le h+t}D_\pm(u)\ge\min_{0\le u\le h}D_\pm(u).
$$
If $z>h$, the test must hold up to $t=\min(z-h,r)$. Thus
$h'=h+\tau$ bounds $z$ whenever $h'<r$. Otherwise we stop
tracking the cut. This rule depends only on increments on
$[x,x+2r]$. Start at a deterministic strip $[x_0,x_0+h_0]$ and
repeat at $x_i=x_0+i$ with the successive random widths $h_i$.
Stop at the first index $K$ with $h_K\ge r$, or continue to $m$
if there is no such index. At each step the new strip is
independent of all strips used so far, since $2r<1$.

**One step in moments.** For $0<\gamma<1/2$, uniformly in
$0<h<r$ as $v\downarrow0$,
$$
 E[(h'/h)^\gamma]\le A_\gamma+o(1),\qquad
 A_\gamma=\frac4\pi\int_0^{\pi/4}(\sin t)^{-2\gamma}\,dt.
$$
For a fixed sign without drift, the test at $t=hy$ is that the
minimum up to $h(1+y)$ occurs by $h$. By the arcsine law this
has probability $(2/\pi)\arctan(1/\sqrt y)$. The union bound for
both signs, capped at one, is the tail of $\cot^2 U$ for $U$
uniform on $[0,\pi/4]$. Adding the drift changes the bound by
$o(1)$ for each $y$, since $H^2 r\to0$. More precisely, when
$hy\le r$, Hölder with exponent $k>1$ on the Gaussian drift
likelihood bounds each probability by its driftless value to
power $1-1/k$ times $\exp((k-1)H^2r)$. For $hy>r$ the tail is
zero. Take $(1-1/k)/2>\gamma$ and integrate tails with weight
$\gamma(1+y)^{\gamma-1}$. This proves the uniform bound and
also gives bounded moments at every slightly larger exponent
below $1/2$.

**Independent tests away from the cuts.** Consider blocks of ten
bins starting at indices $0,10,20,\ldots$ on this side. For each
nominal unit interval $[x_i,x_i+1]$ erase the noise increments on
$[x_i,x_i+2r]$, leaving the rest unchanged. That is, keep the
noise constant on the erased part, then add the original increments
from its right endpoint. Concatenate these paths and restore the
quadratic signal. At the right end of each block extend its noise
constantly another $r$ units. The resulting block paths, anchored
at their respective starts, are independent of one another and
of **all** the increments used in tracking cuts.

If tracking continues through the end of a block, all its cuts
are within $r$ to the right of their nominal locations. The original
and modified noises, anchored at block start, differ by at most
$11m^{-2}$ on the extended block by the oscillation bounds. Hence
on the modified path some such list must pass the three-to-two
tests with tolerance $c_1/m$ in score. Indeed after subtracting
the signal slope at block start, all increments being scored are
$O_d(m)$ by covering the block with intervals of length four, and
lengths are at least one. This comparison uses the same cuts on
both paths. In particular it holds for every possible choice of
the cuts, even one using the erased increments.

As $v\downarrow0$ the upper limit of the probability of this
modified block event is at most the probability $p$ that ten fixed
unit bins pass all three-to-two tests under ordinary Brownian noise.
Couple on a single path. Erasing the short initial pieces changes
the path uniformly by $o(1)$ by continuity, and any passing lists
converge to the fixed lattice. Use closedness of the tests. We have
$p<1$ at every $d$, since an excursion inside one bin can beat
its triple while the values at all cuts stay bounded. At $d=1.9$
the [ten-bin bound](#overlapping-triples-in-narrow-strips) gives
$p\le0.000002597$, even allowing gain $0.01$.

**Combining the two requirements.** Choose constants
$$
 p<q<1,\qquad A_\gamma<a,\qquad a^{10}q<1 .
$$
Such a $\gamma>0$ exists because $A_\gamma\to1$ as $\gamma\downarrow0$.
At $d=1.9$ take $q=0.0000027$, $a=3.6$ and $\gamma$ slightly
above $1/3$. Indeed $3.6^{10}q<1$ and
$$
 A_{1/3}\le\frac4\pi (\pi/4)^{1/3}
 \left(3+\frac3{49}(\pi/4)^2\right)<3.58 .
$$
Here $(\sin t/t)^{-2/3}\le(1-t^2/6)^{-2/3}\le1+t^2/7$ for
$0\le t\le\pi/4$, by convexity in $t^2$ and checking the endpoints.
Both numerical inequalities follow using $3.14<\pi<22/7$.
Use continuity in $\gamma$.

For sufficiently small $v$, each block event has probability at
most $q$ and the one-step moment is at most $a$. Let $F$ require
the block events for every complete block tracked before stopping,
up to step $m$. Write $R_0$ for the noise range in the initial
strip of length $h_0$, and $W_0=1+R_0/\sqrt{h_0}$. Then
$$
 E[W_0 1_F]\le C\left[(h_0/r)^\gamma+q^{\lfloor m/10\rfloor}\right].
 \tag{R10}
$$
For $h_0\ge r$ take $F$ certain and use boundedness of $E W_0$.
Otherwise, at the first step
$E[W_0 h_1^\gamma]\le C h_0^\gamma$ by Hölder, using the slightly
higher moment and all moments of the standard Brownian range.
Iteration on paths still tracked gives
$$
 E[W_0 1_{\{K=j\}}]\le C (h_0/r)^\gamma a^{j-1},
 \qquad 1\le j\le m .
$$
On this event at least $\lfloor(j-1)/10\rfloor$ blocks must pass
for $F$. Their tests are independent of the weight and the stopping
index. Multiply by $q^{\lfloor(j-1)/10\rfloor}$ and sum, using
$a^{10}q<1$. When there is no stop all $\lfloor m/10\rfloor$
blocks must pass. This proves (R10).

**The central cost.** Use the [covering of the central cuts](#paths-close-to-the-minimum-loss),
translated to $[0,2]$. Put $\theta=\min(\gamma,-(\log q)/10)>0$.
For $v\le h_0<r$, (R10) gives $E[W_0 1_F]=O((h_0/r)^\theta)$
since $q^{\lfloor m/10\rfloor}\le q^{-1} v^\theta$. The same
estimate is trivial for $h_0\ge r$.
For three active bins with smaller end overlap in $[u,u+12v]$,
$u=12jv$, $j\ge1$, reflect so this is on the left. The two end
strips have lengths $h_L=O_d(v/u)$ and $h_R=O_d(v)$, both at
least $v$. Track outwards from the inner edge of each. Conditional
on both exterior paths including those strips, the probability
that the central increments can meet the budget is at most
$$
 c_2\frac{v^{3/2}}{\sqrt u}\,W_L W_R ,
$$
with the weights from (R10). Indeed expose also the two internal
strips, of lengths $O_d(v)$. The three independent gap increments
have bounded densities. Their allowable interval lengths are at most
twice the noise budgets $O_d(\sqrt{v/u}),O_d(\sqrt v),O_d(\sqrt v)$
in absolute increment, plus twice the ranges of the adjacent strips.
Multiply and average over the two internal strips. Each end range
occurs in only one factor. For two active bins or smaller end overlap
at most $12v$, use just the two bins covering all but at most $12v$
of the centre. Their three cut strips have lengths $O_d(v)$, which
we can enlarge to at least $v$, and the same argument gives
$O_d(v) W_L W_R$.

In each case the two exterior requirements use independent paths.
Apply (R10) on each side, then sum over the panels. The result,
apart from the negligible oscillation exception, is bounded by
$$
 c_3(v/r)^{2\theta}\left[v+
 v^{3/2}\sum_{u=12jv\le1/2}u^{-1/2-\theta}\right]
 =O_d\left(\sqrt v\,(v/r)^{2\theta}\right)
$$
since $\theta<1/2$. The logarithmic factor from $r$ permits any
exponent strictly below $1/2+2\theta$. At $d=1.9$ we have
$\theta>1/3$, proving the claim. Integrating the tail of the
negative power gives the moment bound.

### A tent of arbitrary height

**Proposition (Paper).** Use the units and notation of [the height barriers](#grouping-paths-by-height-barriers).
Fix any $d>0$ at zero price, $Z=Z_{6d,d}$, $b=d^2/12$ and
$G$ as in the [pointwise benchmark](#a-benchmark-without-the-score).
Put $f(x)=(1-|x|)_+$ and
$$
 a=B(0)-[B(-1)+B(1)]/2,\quad E=B-af,\quad
 R=\operatorname{osc}_{[-4,4]} E.
$$
At zero price, for every continuous path and $a\ne0$,
$$
 d(Z-b)\ge
 \left(|a|-T-R-\frac{3R^2+7TR+6A}{|a|}\right)_+^2,
 \qquad d(G-b)\le 3A+R^2 .
 \tag{P}
$$
The first bound is sharp to leading order for bounded $R$ as $|a|$ grows.
It covers peaks and troughs, including bins that barely enter the test interval.
An independent AI agent checked this argument. No human has read this.

**Proof.** For any continuous path an exact maximiser exists at fixed
endpoints by compactness. Split bins longer than two as needed, which
cannot decrease the score at zero price. Restrict a candidate
between the nearest cuts strictly to the left of $-2$ and strictly to the right of $2$. They exist, lie in $[-4,4]$
and leave at most five inner cuts by spacing. Compare to a list with
knots $-1,0,1$, filling each remaining span $1<r\le3$ by
$\lceil r\rceil-1$ equal bins. There is spare length, so the
[restriction argument](#finite-windows-with-unknown-endpoints)
covers even the relaxed test. The increase of the sum of cubed lengths
is at most $12$. Subtract the common span and use
$r[(r/(\lceil r\rceil-1))^2-1]\le6$ per side.

Let $P$ denote averaging on candidate bins, $Q$ averaging on challenger
bins, $u=f'$, $z=PB'$ and $y=\langle u,z\rangle$. Averages of path
derivatives mean increments over lengths. The noise part of the central
loss in scaled units is $\tfrac12\int_{-1}^1 z^2\ge y^2/4$. Outside
that integral use the entire restricted span. Since $Qu=u$ and
$\langle u,E'\rangle=0$,
$$
 \|QB'\|^2\ge 2a^2,\qquad
 \|z\|^2=ay+a\langle Pu,E'\rangle+\|PE'\|^2
       \le ay+2|a|R+6R^2 .
$$
Indeed $\|Pu\|_1\le2$, all lengths are at least one and there
are at most six bins.

Two estimates control the cross term with the line.
First $|\langle x,(P-Q)u\rangle|\le1$.
On each unit half of the tent the integral of $x-Px$ has magnitude
at most $1/2$. If the unit lies within a single bin, compare midpoints.
If split at a cut, the two integrals have opposite signs, and a
piece of length $p$ contributes magnitude at most $p(2-p)/2$.
Second $|\langle x,(P-Q)E'\rangle|\le7R$.
Integrate by parts to compare the integrals of the two linear
interpolants of $E$. Both are positive sums of ordinates of total
weight at most eight, with at least a half at each common endpoint.
Cancel these two half masses first.

The score of the first list up to common terms is
$\|z\|^2+2T\langle x,z\rangle-A\sum l^3$.
Thus $ay+2|a|R+6R^2\ge 2a^2-2T|a|-14TR-12A$.
Use $d(Z-b)\ge\inf y^2/4$ to finish the first claim. For $G$ at
$x\in[-1,1]$ take the symmetric bin of radius $\max(1/2,|x|)$,
on which the tent increment is zero. Conversely every candidate has
$dC_d\le 4A+(\sqrt2|a|+\sqrt6 R)^2/2$ by the norm bound on $PE'$
and $\|Pu\|\le\sqrt2$.

**Conditioning.** Under Brownian motion $a\sim N(0,1/2)$ is independent
of $E-E(0)$ by Gaussian projection, since
$\operatorname{Cov}(B(x),a)=(f(x)-1)/2$.
For any $r>0$ put $D_r=3r^2+7Tr+6A$ and
$$
 L_r(v)=\tfrac12\left(T+r+\sqrt v+
       \sqrt{(T+r+\sqrt v)^2+4D_r}\right).
$$
Then, writing $\bar\Phi$ for the standard normal tail, for $v\ge0$,
$$
 \Pr\{d(Z-G)>v\}\ge
 2\Pr\{R\le r\}\,\bar\Phi\big(\sqrt2\,L_r(v+3A+r^2)\big).
$$
The probability factor is positive. For instance $\sup_{[-4,4]}|B|\le r/3$
implies $R\le r$ since $B(0)=0$.

### How often a large loss is forced

**Theorem (Paper).** Fix any $d>0$, zero price, radius $6d$ and
central half-width $d$. Use $Z=Z_{6d,d}$ and the pointwise benchmark
$G$ above. As $z$ tends to infinity,
$$
 \begin{aligned}
 \Pr\{dZ>z\}&\asymp z^{3/2}e^{-z},\\
 \Pr\{d(Z-G)>z\}&\asymp z^{-1/3}e^{-z}.
 \end{aligned} \tag{T6}
$$
Here $\asymp$ bounds the ratio above and below by positive constants
depending only on $d$. Below, $c,C$ denote positive constants that
can change from line to line. The same conclusions hold for $Z^{\rm ex}_{6d,d}$.
In particular the exponential moments of either scaled variable are
finite precisely at exponents below one. Two independent AI agents
checked this proof. No human has read this.

A large increment on a bin inside the central interval can force a
large loss. There are two endpoints to choose. To force a large
**difference** from the pointwise benchmark at the leading probability
scale, two adjacent bins must cover almost exactly $[-1,1]$. The two increments can nearly
cancel on a longer interval. The freedom left in their relative sizes
accounts for the second power of $z$.

**A bound uniform in the outside cuts.** Continue in units of $d$.
Use either of the following deterministic step functions $h$ supported
on $[-1,1]$, with $a=\|h\|_2$ large.

* Take height $a/\sqrt{|I|}$ on one interval $I\subset[-1,1]$ of
  length at least one and zero elsewhere.
* Take opposite signed heights on the two unit halves, with both
  magnitudes at least $a/3$.

Write $B'=h+E'$ in the sense of increments. Require zero residual
increment on each prescribed interval, so $\langle h,E'\rangle=0$.
Assume $\operatorname{osc}_{[-6,6]}E\le M$ and, at each endpoint $k$
of those intervals,
$$
 |E(x)-E(k)|\le M/a+\epsilon a|x-k|\quad(-6\le x\le6)
 \tag{C6}
$$
for a fixed small $\epsilon>0$. Then
$$
 2d(Z-b)\ge a^2-O(1).
 \tag{L6}
$$
The constant can depend on $M,d$, uniformly over the templates.
It is important here to lose only a bounded amount of squared norm.

Indeed, for any allowed endpoints use the challenger with the prescribed
intervals and the two remaining outside bins. Those bins have lengths
at least three. The challenger has spare length, and strict competitors
approximate its score. Let $P$ average on a candidate list, $r=h-Ph$
and $D=\|r\|^2$. The values of $h$ are separated by at least $a/3$
when different. On each bin compare two independent uniform positions.
Jensen and $|h(x)-h(y)|\le 3(h(x)-h(y))^2/a$ give
$\|r\|_1\le 6D/a$ after summing. Split bins at the template endpoints.
On each piece either (C6) applies or the piece is a whole bin, of length
at least one, where $M\le\epsilon a$ for large $a$. There are at most
15 pieces and $|r|\le2a$. Thus
$$
 |\langle r,E'\rangle|\le30M+6\epsilon D.
$$
Set $v=E'+Tx$. The candidate score is
$a^2-D+2\langle h-r,v\rangle+\|Pv\|^2$. The challenger scores at
least $a^2+2\langle h,v\rangle$ since it represents $h$ exactly.
Here $\|Pv\|^2=O(1)$ by the width floor and the bound on $E$,
and $|\langle r,Tx\rangle|=O(\sqrt D)$. Hence $D=O(1)$ on taking
$12\epsilon<1$. Testing the central noise square against $h$ gives
$$
 \int_{-1}^1(PB')^2\ge 2\langle h,PB'\rangle-a^2
 =a^2-2D-2\langle r,E'\rangle.
$$
This proves (L6) for every candidate.

For a fixed choice of intervals condition on the standardised increments,
taking $h$ equal to the observed average noise there. The conditional
residual satisfies the required bounds with probability at least $1/2$
for $M$ large enough, uniformly for large $a$. Indeed it has the law
of a fresh Brownian motion with the corresponding average slopes
subtracted on the prescribed intervals. Bound the fresh oscillation by
$M/2$ and each absolute average slope by $\epsilon a/2$. The subtracted primitive is the linear
interpolant on the prescribed block, constant on either side, so its
oscillation is at most the fresh oscillation. For each
endpoint and each direction and sign, the probability of crossing
$M/a+\epsilon a s/2$ at distance $s$ is at most $e^{-\epsilon M}$
by the Brownian hitting formula. A union bound suffices.

**Lower bounds in (T6).** Write $u=\sqrt{2z}$ and choose $a$ in
$[u+K/u,u+(K+1)/u]$ for a sufficiently large fixed $K$.
For a single interval the probability of this event with positive
increment and the residual bounds is at least $c e^{-z}/u$, with
$c>0$ independent of the interval. Take both endpoints on a grid
of spacing $H/u^2$ in $[-1,-3/4]$ and $[3/4,1]$ respectively.
Two distinct standardised increments have correlation $\rho$ with
$1-\rho$ at least a constant times the sum of the endpoint distances.
Indeed twice this deficit is the squared norm of the difference of
the normalised indicators. If both exceed $u$, the standardised sum
exceeds $u\sqrt{2/(1+\rho)}$. By the Gaussian tail bound the joint
probability is at most
$$
 C u^{-1}e^{-z}\exp[-u^2(1-\rho)/4].
$$
For each grid pair the sum over the others is below $c e^{-z}/(2u)$
if $H$ is large, by two geometric series. Inclusion and exclusion
through pairs over order $u^4$ intervals now gives the first lower bound.

For the two halves use polar coordinates on the two standard normals.
Take opposite signs with difference $\Delta$ of their magnitudes
at most $u^{1/3}$. This permits angular length of order $u^{-2/3}$.
The radial interval has probability comparable to $e^{-z}$.
On the residual event we have $dG=O(1)$. Indeed if the larger magnitude
is $p$ on the left and the smaller $q$ on the right, the bin
$[-q/p,1]$ cancels the prescribed increment. On the remaining part
of length $\Delta/p$ take $[-1,1]$ at a cost $O(1+\Delta^2)$ per unit.
Reflection covers the other order. Thus the average is bounded since
$\Delta^3/p=O(1)$. Increasing $K$ if necessary proves the second lower bound.

**Upper bound for the full loss.** We bound the largest central cost
over all lists, even ignoring the score. Write $I_i$ for the bins
meeting $[-1,1]$ in positive length, $l_i$ for their lengths,
$w_i=|I_i\cap[-1,1]|/l_i$ and $X_i=\Delta B_i/\sqrt{l_i}$.
There are at most three. A necessary condition for $dC_d>z$ is
$$
 \sum_i w_i X_i^2>u^2-8A,
 \tag{U}
$$
since scaled bias is at most $4A$. Designate the middle bin for three
bins, the one with larger overlap for two, or the only bin otherwise.
It has overlap at least one. Its endpoints $x,y$ lie in $[-3,3]$ and
the remaining overlaps are $(1+x)_+,(1-y)_+$, with sum at most one.

Cover each endpoint by a grid cell of size $\eta=u^{-2}$. For a given
pair of cells, bound the Euclidean norm on the left of (U) after
taking its square root by
$$
 \sqrt{X^2+m_1 Y_1^2+m_2 Y_2^2}+V/u .
 \tag{N}
$$
Here $X$ is the standardised increment between the cells, $m_i$ the
largest remaining overlaps on their respective cells, capped at one,
and $Y_i=\sup_{s\ge1-\eta}|B_i(s)|/s$ for Brownian increments
starting at the outer cell edges and going outwards.
Indeed delete the parts of the increments inside the cells, keeping
the original denominators. For an outside bin the remaining length
$s$ is at least $1-\eta$ and at most its original length. The deleted
parts cost at most twice the sum of the cell oscillations, giving
$V$ after multiplication by $u$. The four variables $X,Y_1,Y_2,V$
are independent and $V$ has a uniform Gaussian tail by reflection.

By time inversion and reflection each $Y_i$ has tails bounded by twice
those of $|N(0,1)|/\sqrt{1-\eta}$. This costs a factor four in
probability for the increasing event. Write $m=\max(m_1,m_2)$.
As $m_1+m_2\le1+2\eta$, the resulting squared norm without $V/u$
is bounded in this comparison by
$$
 (X^2+mY^2+0.6 Z_0^2)/(1-\eta)
$$
for independent standard normals. At threshold $v$ for the norm
of the numerator, the probability is bounded by
$$
 C e^{-v^2/2}/\sqrt{1+v^2(1-m)} .
$$
Indeed for the first two normals condition on polar angle $\theta$.
The radial tail is at most $e^{-v^2/2}\exp[-v^2(1-m)\sin^2\theta/2]$,
whose angular integral gives this bound. When $0.6Z_0^2\le v^2/2$,
replace $v^2$ by $v^2-0.6Z_0^2$ and integrate. On the complementary
event use the radial exponential bound without the angular factor,
integrating $e^{0.3Z_0^2}$ on that tail, which is exponentially small.
Taking $v=\sqrt{1-\eta}(\sqrt{u^2-8A}-V/u)$ on $V\le u^2/2$
costs only a constant on averaging, since $V$ has all exponential
moments. Larger $V$ has probability $O(e^{-c u^4})$.

Summing over the cell pairs costs $O(u^3)$ times $e^{-z}$.
Indeed for the left overlap there are $O(u^2)$ choices of the other
endpoint, and summing $(1+u^2(1-m_1))^{-1/2}$ over the first endpoint
costs $O(u)$ by summing $(1+j)^{-1/2}$ from the origin back to $-1$
and using $O(1/u)$ farther left. Here $x\le0$ by the overlap condition.
The right overlap gives the same bound. This proves the first upper
estimate in (T6).

**Upper bound for the gain.** Suppose $d(C_d-G)>z$. Fix a small
$\gamma>0$. Outside an event of probability $O(e^{-(1+c)z})$,
$c>0$, all such lists satisfy
$$
 \sum X_i^2\le(1+\gamma^2)u^2,\qquad
 \operatorname{osc}_{[-3,3]}(B-\textstyle\int h_0)\le\gamma u .
 \tag{R6}
$$
Here $h_0$ is the average noise on the listed bins and zero off them.
Append to the $X_i$ any one residual increment in $[-3,3]$ divided
by $\sqrt6$. At fixed intervals the resulting Gaussian vector has
diagonal covariance bounded by the identity by orthogonal projection.
Take all unit linear combinations over all positions. This separable
Gaussian process has finite expected supremum by continuity, the
width floor and the Brownian maximum bound. Borell's inequality
gives (R6) since by (U) either failure requires squared norm at least
$u^2(1+\gamma^2/6)-8A$.

Two $|X_i|$ must exceed $\epsilon_0 u$ for some small $\epsilon_0>0$,
taking $\gamma$ sufficiently small afterwards. Otherwise (U) gives
one $|X_i|\ge u/2$ with overlap at least $3/4$ by (R6) and
$$
 \sum (1-w_i)X_i^2+2d(G-b)\le\gamma^2 u^2+8A .
 \tag{D6}
$$
Trim a quarter from each end of that overlap. At each remaining
point every trial bin for $G$ meets the large bin in length at least
$1/4$. Its absolute increment is at least
$u/(8\sqrt2)-2\sqrt2\epsilon_0 u-\gamma u$ by (R6). Thus $d(G-b)$
is at least a fixed positive multiple of $u^2$ for small
$\epsilon_0,\gamma$, contradicting (D6).

The two large bins must be adjacent since (D6) forces both overlaps
close to one. Let $s$ be the largest distance of their ordered
endpoints from $-1,0,1$ respectively. If $D_*$ is the sum of their
two deficits $1-w_i$, their total overlap is at least $2-D_*$
and their total length outside is at most $2D_*$. Thus $s\le3D_*$
by the length floor, and $s$ is arbitrarily small for small $\gamma$.
Any third overlap is at most $D_*$, so the third $X_i^2$ is at most
$2(\gamma^2u^2+8A)$ by (D6). Absorb its weighted contribution into
the two large deficits, which cost at least $\epsilon_0^2 u^2 D_*$.
Relabelling the large pair as 1 and 2 gives
$$
 X_1^2+X_2^2\ge u^2+c u^2s+2d(G-b)-8A.
 \tag{A6}
$$

Grid the three endpoints as before. Let $j$ be the integer part of
$u^2$ times the smallest possible $s$ in the cell triple. There are
$O((1+j)^3)$ triples at this index. Let $p,q$ be the two signed
standardised increments on the intervals between the cells, and
$r^2=p^2+q^2$. They are independent standard normals. The residual
after removing these two averages is independent of them.
Let $V$ be twice $u$ times the sum of the three cell oscillations and
let $M$ be the residual oscillation on $[-3,3]$. Both have uniformly
Gaussian tails and are jointly independent of $p,q$ since the
subtracted primitive is constant on each cell. As in (N), $\sqrt{X_1^2+X_2^2}\le r+V/u$.
We can discard $r>2u$ or $V>u^2/4$ even after summing over all
triples, at an exponentially smaller cost. Consequently $r\ge u/2$ and
$$
 r^2\ge u^2+c j+2d(G-b)-C(1+V).
 \tag{J6}
$$

One more restriction concerns the angle of $(p,q)$. Put
$\Delta=\big||p|-|q|\big|$. Up to an error in every increment of at most
$D=M+C(1+j)/u$, the path has slopes $p,q$ on the two unit halves
and zero elsewhere. Indeed the two lengths differ from one and their
endpoints from $-1,0,1$ by $O((1+j)/u^2)$, and $r\le2u$.
Suppose $|p|\ge|q|$ and $\Delta>0$. For
$$
 -1+\Delta/(4|p|)\le x\le -1+\Delta/(2|p|)
$$
a bin containing $x$ and staying on the left meets $[-1,0]$ in length
at least $\Delta/(4|p|)$. If it crosses zero the contribution from
the left has magnitude at least $|p|-\Delta/2$ and that from the
right at most $|q|$. Thus in both cases the absolute noise increment
is at least $\Delta/4-D$. Use reflection for the other order.
Averaging over this strip gives
$$
 2d(G-b)\ge c(\Delta-4D)_+^3/u .
$$
Condition on the residual. For $u/2\le r\le 2u$, $\Delta$ is at
least $c u$ times the angular distance to the nearest diagonal.
In (J6) integrate the radial tail at each angle using this last
lower bound. The angular factor is at most
$C(D/u+u^{-2/3})$, by integrating $\exp[-c u^2 x^3]$ beyond
angular distance $C D/u$. The probability for the triple is at most
$$
 C e^{-z-c'j} E\left[e^{CV}(D/u+u^{-2/3})\right]
 \le C' e^{-z-c'j}(1+j)u^{-2/3}
$$
with $c'>0$. The sum over triples proves the second upper estimate.
The upper bounds apply to arbitrary lists and the lower bounds to
every relaxed winner. This proves (T6).

**The full loss with only three bins against two (Paper).** For both
[local minima](#testing-every-triple) we have
$$
 \Pr\{d Q_2>z\}\asymp\Pr\{d Q_{23}>z\}\asymp z^{3/2}e^{-z}.
$$
This concerns the first line of (T6) only. An independent AI agent
checked the argument. No human has read this.

The upper bound follows by comparison to $Z$. For the lower bound it
suffices to recover (L6) for $Q_2$ for a single interval $I=[p,q]$.
Restrict the grid above to $-.95\le p\le-.8$ and $.8\le q\le.95$.
This preserves the order of its size and gives $l=q-p\ge1.5$.
For a triple of consecutive bins let $P$ be its averaging operator
and $H$ that of a two-bin replacement. Put $D_P=\|h-Ph\|^2$ on
the triple, and similarly for $H$. The same residual estimate under
(C6), applied to both lists on this span, gives
$$
 D_P\le D_H+O(1+\sqrt{D_P}+\sqrt{D_H})+12\epsilon(D_P+D_H).
$$
Indeed the common terms involving $h$ cancel on this span. Taking
$\epsilon=1/200$ shows $D_P=O(1)$ whenever $D_H=O(1)$ or
$D_H\le 4D_P/5$.

Call a bin active if it overlaps $I$ in positive length. For overlap
$s$ and excess width $\alpha$ outside $I$ its contribution to the
deficit, in units of the squared pulse height $a^2/l$, is
$f(s,\alpha)=s\alpha/(s+\alpha)$. There are at most three active
bins. There is at least one inactive neighbour on either side by
the endpoint strips and the width cap. If the first overlap is at
least one, its bin starts at or to the right of $p-1>-2$ and has
at least two predecessors. The same holds on the right by reflection.

* For three active bins, take the first two and their left neighbour.
  Splitting at $p$ represents the pulse exactly there, as the second
  bin is wholly inside $I$. Reflect for the last two.
* For one active bin, write $\alpha,\beta$ for its left and right
  excesses. Use either two predecessors and a cut at $p$, or two
  successors and a cut at $q$. The smaller deficit in the stated
  units is $f(l,\min(\alpha,\beta))\le(2/3)f(l,\alpha+\beta)$,
  since $l+\alpha+\beta\le2$.
* For two active bins write $s,r$ for the overlaps and $\alpha,\beta$
  for the respective excesses. If $s\ge1$, use the first and two
  predecessors and cut at $p$. Exact representation forces
  $\alpha=O(a^{-2})$. Now take the two active bins and a right
  neighbour and cut at $q$. The replacement deficit in the stated
  units is $f(l,\alpha)=O(a^{-2})$. Reflect if $r\ge1$.
  Otherwise $s,r\ge1/2$. Suppose $\alpha\le\beta$ by reflection.
  Use both active bins and a right neighbour and split at $q$. Then
  $$
   f(s,\alpha)+f(r,\beta)\ge f(s,\alpha)+f(r,\alpha)
      \ge(5/4)f(l,\alpha).
  $$
  Indeed $(l+\alpha)/(s+\alpha)\ge5/4$ and likewise with $r$ since
  $s+\alpha,r+\alpha\le2$.

Thus every active bin has bounded deficit in original score units.
Their sum gives the required $D=O(1)$ on the whole list, and the
central noise estimate and grid probability calculation apply unchanged.

### The gain from applying both tests

**Theorem (Paper).** Fix $d>0$ at price zero. Use [the local tests](#when-the-two-tests-require-different-cuts)
and put $M=J$ or $Q_{23}$. As $z\to\infty$,
$$
 \Pr\{d(M-U)>z\}\asymp\Pr\{d(M-G)>z\}\asymp z^{-1/3}e^{-z}.
$$
In fact the same holds for $M=Z,Z^{\rm ex}$. For some
$c>0$ and all large $z$,
$$
 \Pr\{d(S-G)>z\}\le e^{-(1+c)z},\qquad
 e^{-1.34z}\le \Pr\{d(Q_{23}-S)>z\}\le e^{-(1+c)z}.
$$
Here $S$ allows a different list for each test. In particular their
joint use gives unbounded gains over the stronger of the two separate
bounds on a path. This proof has had no independent AI review.
No human has read this.

**The sharp order.** The upper bound is (T6) by inclusion. Use the
two opposite slopes in its lower bound, writing $a$ for their
Euclidean norm. Their magnitudes divided by $a$ tend to $1/\sqrt2$.
By the [quantitative comparison](#when-the-two-tests-require-different-cuts),
applied to the template $h$ alone with exterior slopes zero and
after changing sign if necessary, there is a permitted move for $J$
decreasing its total squared error $D$ by at least $c_0 D$.
This is uniform for large $a$ by homogeneity. Call the two averaging
operators $P,H$, including the unchanged bins. On the residual event
(C6), the calculation for (L6) bounds the difference between the
actual and template score gains by
$$
 O(1+\sqrt D)+24\epsilon D .
$$
Indeed both projection errors are at most $D$ in squared norm,
and the common term involving $h$ cancels. There are boundedly many
bins, also after a move. Hence for a passing list $D=O(1)$ on
choosing $24\epsilon<c_0$. The central noise estimate gives (L6).

On these same paths even $dU=O(1)$. With the larger magnitude $p$
on the left and the smaller $q$ on the right, take $[-q/p,1]$ and
four unit bins on either side. The middle increment of the template
is zero. Only the unit bin on its left also meets the central interval,
in length $\Delta/p$ with $\Delta=p-q$. Its increment is bounded
by $\Delta+O(1)$, so its contribution is bounded since
$\Delta^3/p=O(1)$. Reflect for the other order. The polar probability
calculation in (T6) now gives the lower bound for $J-U$.

**What the separate tests miss.** Suppose $B/L$ tends uniformly,
up to a constant, to the tent $f=(1-|x|)_+$ or its negative,
$L\to\infty$. Then
$$
 d Q_{23}/L^2\to1,\qquad
 \limsup d Q_2/L^2\le1/4,\qquad \limsup d Q_3/L^2\le1/8 .
$$
The first follows by compactness and the forced cuts for the pure
tent, since $Y/L$ has the same limit up to a constant.
For $Q_2$ use just $-4,-2,0,2,4$. Each triple has limiting score
one after division by $L^2$. Its best single cut scores $3/4$,
by testing the breaks and the feasible extremes. Thus the strict
comparison persists. For $Q_3$ use the rigid half-integer lattice.
Both cost bounds follow by summing squared mean increments times
overlaps and dividing by two.

In the [tent decomposition](#a-tent-of-arbitrary-height), take the
coefficient in $[L,L+1]$ with $L^2=1.339z$ and bound the independent
residual oscillation on $[-6,6]$ by a fixed large constant. The same
covariance identity holds on this larger interval. The probability
is $\exp(-1.339z+o(z))$ and $1.339(1-1/4)>1$. This proves the
lower bound for $Q_{23}-S$.

**Excluding the rate one.** Put $u=\sqrt{2z}$ and consider paths
$B/u$ in the uniform norm. The unit energy ball consists of paths
$F$ pinned at zero, absolutely continuous with $\int_{-6}^6(F')^2
\le1$. Both events in the second display stay a positive distance
from this compact ball for all large $u$. Otherwise pass to a
subsequence with $B/u\to F$ in the ball. In either event
$d(Z-G)>z$. The scaled bias divided by $u^2$ vanishes. For the list
attaining $Z$, pass to a limiting list at constant count. With
$P$ its averaging operator,
$$
 \int_{-1}^1(PF')^2\le\int_{-6}^6(F')^2\le1.
$$
Both inequalities must be equalities and $dG/u^2\to0$.
The latter limit is the average of the minimum squared slopes of
$F$ on allowed bins at each point, by uniform convergence and the
width floor. Equality forces $F'$ to be zero except on whole bins
inside $[-1,1]$, constant on each. A single nonzero bin makes the
pointwise minimum positive in its interior. With two nonzero bins
they must be the two unit halves with opposite equal slopes. Indeed
if the larger magnitude strictly exceeds the other, points just
inside its outer end admit no cancelling bin, and same signs
cannot cancel either. Thus $F$ is a signed tent of height $1/\sqrt2$
up to a constant.

The separate bounds above already contradict the event for $S-G$.
For $Q_{23}-S$, equality also forces $dQ_2/u^2\to0$. But any
limiting list for $Q_2$ would then cover $[-1,1]$ by bins of zero
tent increment. Chaining their endpoint heights forces them all
to be zero, since the outer endpoints lie outside the open support.
Thus $[-1,1]$ itself is a bin. Replacing it and its two neighbours
by a split at zero strictly improves the score, a contradiction.

Finally the probability of staying a fixed distance $\rho>0$
from the unit ball is at most $e^{-(1+c)z}$ for some $c>0$.
For example interpolate $B/u$ on a fixed fine mesh containing zero.
By reflection for each bridge the probability of uniform error
above $\rho/2$ is at most $2N\exp(-\rho^2u^2/(2h))$ for $N$
steps of length at most $h$. Otherwise the interpolant has energy
above $1+\delta$ for some $\delta>0$ by scaling it into the unit
ball and using $\|F\|_\infty\le\sqrt6$ there. Its energy times
$u^2$ is chi-squared with $N$ degrees of freedom. Taking $h$ small,
both bounds give the claimed exponential improvement.

### Resuming the radius-six calculation

At $d=1.9$ and price zero one sufficient target is
$E Z_{6d,d}>3/(2\sqrt[3]{6})$. Start with
[the endpoint strips and strict challenger test](#finite-windows-with-unknown-endpoints).
The central average is over $[-d,d]$. The outer cuts may vary on each
path. By (W) this would imply $R(1.9,0)>r_*$. The
[score difference](#measuring-what-one-extra-interval-contributes)
offers another route to that same risk inequality. The
[comparison over all pairs](homogeneous-gap.md) would still be open.

#### How to recheck the calculation

Run the [verifier](../verify_gap.py) from the repository root in a Git
checkout. Use Python 3.10 or newer, Node.js with BigInt and GNU C++17
with `__int128`, UBSan and OpenMP. The full regression uses x86-64
compiler flags. No third-party Python or Node packages are needed for these two
verification modes. The separate [statistical tests](#a-statistical-test-for-continuous-cuts)
use `uv` and the pinned version of Python-FLINT in their driver.

```sh
python3 oracle/verify_gap.py quick
python3 oracle/verify_gap.py full
```

Both modes run the internal checks for the
[first completion](#first-completion-of-a-cheap-stretch),
[conditional bridge](#eliminating-one-full-brownian-bridge),
[endpoint exchange](#exchanging-the-two-outer-cuts-across-fits),
[extension](#measuring-what-one-extra-interval-contributes),
[cell minima](#finite-alphabets-for-both-scores),
[phase order](#a-correction-for-minima-in-the-wrong-order),
[cell updates](#reading-one-cell-at-a-time) and
[conditional moments](#integrating-out-the-time-of-the-minimum).
They check the [one-vector obstruction](#why-one-upper-vector-fails)
and the [pressure matrix](#a-matrix-using-only-the-previous-duration),
including [moving windows](#a-window-measured-from-the-preceding-cut)
and [neighboring paths](#an-upper-bound-from-neighboring-paths).
They also compare the [group sampler](#integrating-all-splits-on-the-same-cells)
with direct enumeration and check the
[distance sampler](#a-numerical-test-of-the-distance-rule)
and [grouping constants](#measuring-the-grouping-constants).
The [statistical test of group sizes](#testing-many-group-sizes-at-once)
has its own replay command. Run the longer simulations separately as described
in each section. Both modes also reproduce the
[binary walks](#merging-paths-on-a-binary-walk) and
[finite records](#learning-which-signs-to-remember) through
three steps per floor. Full adds the 48-sign calculation
and the [second-order check](#using-two-preceding-cut-positions).
The separate [block-length checker](#paying-for-a-path-one-observation-at-a-time)
uses SciPy via `uv run oracle/sim/homogeneous/check-local-context.py`.

* **Quick** is the default. It checks the entries, builds the local
  binaries and verifies the [noise excess on three minimum widths](knot-stein.md#noise-on-three-minimum-widths-with-moving-endpoints).
  It runs the score and geometry checks including the
  movable dip at level eight and direct enumeration of the weighted
  lattice sums on a small array. It checks the
  [shared bridge sum](#integrating-shared-bridge-tests-on-a-graph)
  on three overlapping boxes.
  It replays the [ordered minima test](knot-stein.md#a-statistical-sign-test-for-the-ordered-minima)
  from its saved scores. It checks the [label probability bounds](#certificates-that-leave-one-phase-unobserved),
  the three-phase mixture and the upper bounds for
  [tilted dips](#letting-the-path-choose-a-slope).
  It checks the first central row and the first three neighbour charges on the
  coarser mesh and compares all three convolution meshes with direct sums
  of discrete masses. It enumerates the two ways to witness a minimum
  band on a five-panel model and checks both location sums in the
  first gap group at level one. For two depths it tests the witnesses
  on four panels, the coarse scalar sum at level three and both
  additions for gaps 2 to 7 there. It checks the joint short-cut
  mass at level three, leaving its rational score checks for Full.
  It reproduces the 8-step lattice batch and replays
  the [global test](global-risk.md#rechecking) and checks that invalid
  inputs, insufficient evidence and disabled assertions cause failures.
* **Full** includes all 18 central and 74 pair rows, the finer neighbour
  integration, the 109 budgets for the mean at both depths, all 54 location groups,
  the finer two-depth sums through level eleven, 45 early and 15 late groups,
  the six short-cut probabilities and their matching score profiles,
  all 29 movable dip rows, the six-level intersection, the three
  earlier crossings through four, seven additions beyond the lattice cells,
  all 13 crossings outside the tilted walls,
  the [upper bounds](#how-high-the-score-tests-must-reach)
  with only three-to-three tests, the remaining local
  checks below, the [width and price checks](homogeneous-gap.md#where-to-resume)
  and the global recurrence regression. It recomputes the combined counts and mean
  bounds from the emitted rows. It runs both lattice modes on all four
  grids and checks their depth-four means and standard errors on the
  same paths at both shared tolerances.

Both modes use temporary directories and compare the regenerated output
byte for byte with the saved rows of `local-triples.csv`, `local-levels.csv`
and `local-overlap.csv`, the full `global-results.txt` and all seven
`global-*-faces.csv` files. On a mismatch, inspect the first differing
line before changing any saved file. A different compiler or maths
library can affect floating-point output. Add `--jobs 1` to run the
checks serially. The default is four workers.

To isolate a single inequality, use the linked checker. For example,
compile the [half-path sums](../sim/homogeneous/check-local-halves.cpp)
with `g++ -std=c++17 -O3 -march=native` and pass `central 1 1` or `dual`.
Use `integral` for intermediate budgets, `dense` for the finer
integration at the count levels or `locations` for the restriction
on the two low panels. Use `depth-mean`, `depth` and `depth-locations`
respectively for [two depths](#a-second-threshold-for-shallow-dips).
Use `ceiling` for the two-phase upper tail. Run
[check-local-mixture.py](../sim/homogeneous/check-local-mixture.py) for four phases
or add `--thirds` for three.
The two row numbers after `central`, `pair`, `locations`, `depth` or
`depth-locations` are inclusive. Omit both
numbers for the entire range. Keep assertions enabled and use
`-fsanitize=undefined -fno-sanitize-recover=all` for the strip calculation.

#### Proof dependencies

The [window bound (W)](#finite-windows-with-unknown-endpoints) transfers
a lower bound on the expected minimum central loss to risk. [Testing every triple](#testing-every-triple)
allows a smaller minimum. The [shared cuts](#sharing-two-bins-between-neighbouring-triples)
give $H_3\le H_4=Q_{23}\le Z_{6d,d}$. The [32 levels](#how-much-do-crossings-contribute)
give one sufficient test for the mean. These are **Paper** arguments.
The table identifies the numerical steps and what each one supplies.
In the first nine rows each filename begins with `check-local-`.

| Input and use | Checker | Scope |
|:--|:--|:--|
| [Height boxes](#bounding-the-joint-minimum-on-a-height-box) and [central peaks](#checks-on-paths-with-a-central-peak) | [score.js](../sim/homogeneous/check-local-score.js) | **Computer-assisted** checks on individual boxes and the recursion |
| [Score-free benchmark](#a-benchmark-without-the-score) and [paired points](#pairing-points-one-bin-apart) | [geometry.js](../sim/homogeneous/check-local-geometry.js), [pairs.py](../sim/homogeneous/check-local-pairs.py) | **Computer-assisted** bounds and the [limit of using total increments](#what-the-total-increment-can-certify) |
| [Two increments at a common cut](#two-increments-at-a-common-cut) plus [height barriers](#grouping-paths-by-height-barriers) | [halves.cpp](../sim/homogeneous/check-local-halves.cpp) with [one](../sim/homogeneous/check-local-locations.hpp) or [two](../sim/homogeneous/check-local-depth.hpp) depths, plus [groups.py](../sim/homogeneous/check-local-groups.py) | **Computer-assisted** central count and mean, with location additions through level nine and [short-cut probabilities](../sim/homogeneous/check-local-rivals.cpp) through level three |
| [How high the score tests must reach](#how-high-the-score-tests-must-reach) | [mixture.py](../sim/homogeneous/check-local-mixture.py), [mixture.cpp](../sim/homogeneous/check-local-mixture.cpp) and `halves.cpp ceiling` | **Computer-assisted** upper bounds from rigid lists |
| [Movable dip](#a-movable-dip-with-a-choice-of-replies) | [arms.cpp](../sim/homogeneous/check-local-arms.cpp) and [arms.py](../sim/homogeneous/check-local-arms.py) | **Computer-assisted** crossings at levels 4 through 32, [crossings of several levels](#crossing-several-levels-with-one-dip) and disjoint additions through level 10. Use `--outside` for the [other crossings](#crossings-outside-all-the-tilted-walls). [slopes.py](../sim/homogeneous/check-local-slopes.py) bounds the [enlarged event](#letting-the-path-choose-a-slope) |
| [First-level crossing](#an-explicit-crossing-at-the-first-level) | [sharing.py](../sim/homogeneous/check-local-sharing.py) | **Computer-assisted** first-level crossings from sharing both bins and [adding the second triple](#a-first-level-crossing-from-a-dip-between-possible-cuts), plus disjoint contributions for $U$ and $H_2$ |
| [Point pairs with a neighbouring bin](#one-new-cut-in-place-of-two) | `halves.cpp pair` and [replacement.py](../sim/homogeneous/check-local-replacement.py) | **Computer-assisted** lower bound for the mean loss, with additions at pair indices 1 to 40 |
| [Four phases](#why-moving-the-cuts-alone-cannot-suffice), [narrow strips](#overlapping-triples-in-narrow-strips) and the [small-loss ratio](#a-bound-on-the-small-loss-ratio) | [phases.py](../sim/homogeneous/check-local-phases.py), [strips.cpp](../sim/homogeneous/check-local-strips.cpp) | **Computer-assisted** restrictions on possible cheap lists |
| [Long intervals near maximum count](#replacing-three-bins-near-the-maximum-count) | [triples.py](../sim/homogeneous/check-local-triples.py) | **Computer-assisted** spare length and score bounds for the long fit |
| [Depth and tolerance comparisons](#testing-three-consecutive-bins-against-two-on-the-lattice) | [local-triples.cpp](../sim/homogeneous/local-triples.cpp) | **Simulation** on fixed path streams |
| [Continuous cut cells](#a-statistical-test-for-continuous-cuts) | [local-continuous.py](../sim/homogeneous/local-continuous.py) | **Simulation** with one-sided errors, including the [paired crossings](#comparing-the-two-tests-on-each-path). Run separately |

The [central bounds](#two-increments-at-a-common-cut) yield both
a level count and a mean. The [pair integral](#one-new-cut-in-place-of-two)
bounds the mean separately. Do not add the two integrals.
At zero tolerance the simulated $H_3$ counts average
above eight on each grid. At tolerance $n^{-1/3}$ even $H_4$ falls
short on each grid. The [limit at strict levels](#strict-levels-also-converge) gives no
error bound for these fixed grids. Neither observation certifies
a continuum probability.

#### What remains to certify

**Target at one tuning.** The goal is a deterministic
proof of $R(1.9,0)>r_*$. The
[continuous score test](#a-lower-confidence-bound-for-the-continuous-score)
clears this comparison statistically (**Simulation**) using
$P_0$ directly. A deterministic bound on $P_0$ would also
suffice in place of the lower graph bound below.
The [cell test](#a-one-sided-test-using-the-minimum-in-each-cell)
splits it into two expectations. Both are long-run maximum
scores per unit length, called pressures here. At $m=16$ try
the following sufficient budget for the original graphs.
$$
 P_F>1.700,\quad P_G<0.872,\qquad
 1.700-0.872-\frac{(1.9/16)^2}{6}>0.82564>r_* .
$$
These two pressure inequalities are **Conjecture**.
The [separate estimates](#a-matrix-using-only-the-previous-duration)
give the scale (**Simulation**). There is no further error
for changing from a continuous fit to grid cuts in this test.
The deterministic bounds on the two expectations are missing.
The same budget applies if the lower pressure is replaced by
a smaller one using the [height menu](#reading-one-cell-at-a-time).

**First calculation to try.** On the upper side, use
[groups of bins](#keeping-the-best-split-inside-each-group).
The [moving windows](#a-window-measured-from-the-preceding-cut)
exclude all sizes up to 33. A [statistical test](#testing-many-group-sizes-at-once)
gives evidence against sizes through 3,072 (**Simulation**).
The [direct score test](#direct-confidence-bound-for-the-upper-pressure)
gives evidence for the budget and for all sizes from
4,000,000 on (**Simulation**). The [squared norm test](#using-two-preceding-cut-positions)
gives $P_G<1.17925$ (**Computer-assisted**). For a fixed count,
[the asymptotic expansion](#the-error-for-a-fixed-bin-count)
gives a scale, without a finite error bound. Try
[keeping only the overshoot](#keeping-only-the-overshoot)
when ending groups by distance. This leaves a single
expectation for each of 32 possible spans.
The [sampled roots](#a-numerical-test-of-the-distance-rule)
suggest where to look (**Simulation**).

On the lower side try the [cell states](#reading-one-cell-at-a-time)
with one phase interval and [averaged vectors](#a-lower-bound-with-averaging).
Check the achievable pressure before paying for the vector
approximation. The [conditional moments](#integrating-out-the-time-of-the-minimum)
reduce integration at a possible cost to that pressure.
For a different upper calculation, [averaging](#averaging-several-next-vectors)
improves the asymptotic list size and permits
[exact integration of a proposed row](#integrating-a-certificate-row).
The [exponent for choosing one successor](#how-many-vectors-each-side-requires)
concerns small tolerances. The [explicit cost at a given width](#a-numerical-obstruction-for-a-common-routing)
uses the stronger assumption of a common routing.

**The radius-six route.** The original alternative is to
integrate the unrounded central loss $C_d$ of the cheapest
list passing both triple tests. The [fixed refinement](#refine-only-the-affordable-continuations)
and [paired pooling comparison](#trying-the-pooled-loss-against-unknown-endpoints)
give the motivation (**Simulation**). The 32 levels below remain
useful for diagnosing lost credit. A direct risk bound can also
use the loss between levels and above the last one.

[Exact grouping](#the-number-of-histories-needed-for-exact-grouping)
and [uniform error on typical prefixes](#uniform-grouping-on-a-positive-mass-of-prefixes)
can already demand exponentially many states. For a smaller
calculation, try controlling the **expected** loss from
forgetting a history, with a separate bound on rare failures.
The [binary examples](#merging-paths-on-a-binary-walk) allow
exact checks. The [finite records](#learning-which-signs-to-remember)
still use the full graph to construct a predictor. Sums of
[short local observations](#a-full-floor-of-increments-still-falls-short)
have their own obstruction near one floor. The
[strict gap at every shorter length](#every-shorter-observation-length-has-a-strict-cost)
by itself does not rule out reaching $r_*$.

Compare the [charged bound](#charging-a-pair-or-triple-for-surviving-a-comparison)
with the [upper test](#certifying-an-upper-bound-on-the-same-box)
on common paths before increasing the mesh. If even the upper
estimate is too low, investigate which outer cuts allow cheap lists.
An estimate on sampled paths alone cannot rule out the test.

**Next calculation.** The [combined sum](#other-disjoint-paths-and-the-combined-sum)
is below one. Of the amount credited there, less than $0.0069$
comes from testing the score. Even estimating the first seven levels
perfectly cannot settle the sum without [higher crossings](#how-high-the-score-tests-must-reach).

**A sufficient probability for one level (Computer-assisted).**
It suffices to show
$$
 p=\Pr\{V(Q_3)\le3/4,\ V(Q_{23})>2\}\ge0.106434 .
$$
Indeed on this event $N(U)\le2$ and $N(Q_{23})\ge8$. Everywhere
else $N(Q_{23})\ge N(U)$. Thus the [score-free bound](#other-disjoint-paths-and-the-combined-sum)
gives $E N(Q_{23})\ge0.361401513+6p$, reaching $1.000005513$ at
the displayed probability. This argument gives up every previous
score contribution and needs no separation from those paths.
It has had no independent AI review. No human has read this.

The [six-level intersection](#crossing-several-levels-with-one-dip)
has a direct lower bound. Even allowing [every slope and dip location](#letting-the-path-choose-a-slope)
with the eighth-row inner walls gives probability below $0.044147$.
So this route to one level needs more than $0.062287$ outside
those walls. The [paired sample](#comparing-the-two-tests-on-each-path)
suggests looking for several ways to exclude cheap lists on each path.

For a deterministic calculation, try a unit lattice with $V\le3/4$
and use the [adaptive graph](#refining-only-triples-with-a-continuation)
to keep only chains with $V\le2$. For each surviving pair of
adjacent triples retain the same three cut cells at their join.
Use the [shared bridge calculation](#integrating-shared-bridge-tests-on-a-graph)
to test the chord inequality on whole intervals. Measure how
many different radius vectors remain at each vertex and the
probability lost when combining them.
The [two observations](#crossings-outside-all-the-tilted-walls)
give a way to verify that a cell falls outside the tilted walls,
though the sufficient probability above needs no such restriction.

The [fixed refinement test](#refine-only-the-affordable-continuations)
clears the equal-bin benchmark with its loss statistic
(**Simulation**). Its count credit averages below eight, even
before allowing for sampling error. Keep this sample fixed.
Check the bridge enclosures and pruning independently.
For a deterministic risk bound one can integrate more loss levels
and keep the tail beyond 32, while the original count question
requires the same 32 strict inequalities.

**Why the existing height barriers fall short.** The mean must rise
by $r_*-b\approx0.525$ above the trivial bound $b$. The barriers (V) prove
at most $0.0014/190$ of it. Their probability is only about $0.0016$
(**Simulation**). On some such paths $d(C_d-b)$ goes down to $0.034$ in a
[grid search](../sim/homogeneous/group-search.c) (**Simulation**), so the uniform bound $0.01$ cannot improve much. The proof of (V)
also needs all central widths near $d$. They can reach $2d$ at the
size of gain required. The [paired test](#one-new-cut-in-place-of-two)
uses a movable cut and proves a strict gain over $U$, still small.
For a pair in distinct bins it tests those bins with a third on
one side. It leaves the other neighbouring triple untested.

**1. Bound the level count.** To show $E Q_{23}>r_*$, use the [two tests on every
triple](#testing-every-triple). The [joint recursion](#bounding-the-joint-minimum-on-a-height-box)
already checks one height box at a time. Aim for a sum of eight in
the [32-level test](#how-much-do-crossings-contribute). The
[total increment ceiling](#what-the-total-increment-can-certify)
rules out reaching eight by refining the outward maxima alone.
The [two-increment bound](#two-increments-at-a-common-cut)
retains the common cut height. [Charging both neighbours](#charging-the-neighbour-on-each-side)
strengthens the first twenty levels. [Two depths](#a-second-threshold-for-shallow-dips)
charge a smaller allowance after a shallow dip. The [location test](#where-the-two-cheapest-endpoints-can-lie)
also excludes pairs that cannot span a legal central bin.
Most of this sum already holds for $U$. The first three levels also
allow a split near zero or a move retaining the other cut. The [remaining 29](#a-movable-dip-with-a-choice-of-replies)
allow the reply to depend on the extensions of the middle bin.
[Even full credit through level seven](#how-high-the-score-tests-must-reach)
requires three-to-two gains higher up to reach eight.
[A split at zero](#a-single-split-can-cross-all-32-levels) can
supply them on a single path. Its probability bound is tiny.

**2. Join the two extensions.** Combine the [left and right tests](#sharing-two-bins-between-neighbouring-triples)
at the same three cuts $i,t,k$ of the common pair. Agreement at the
marked cut alone misses positive mass at every level by (SC).
The [first-level event](#an-explicit-crossing-at-the-first-level)
gives a very small explicit contribution.
[Sample counts](#testing-three-consecutive-bins-against-two-on-the-lattice)
suggest that the second triple on each side contributes more.
[The simultaneous crossing](#the-second-triple-can-change-all-32-decisions-at-once)
proves this step can add every level, but the tube gives negligible
mass. The [dip between possible cuts](#a-first-level-crossing-from-a-dip-between-possible-cuts)
uses a lattice shifted to a nearby minimum. Its level-one bound is
still small. For a bound on the total, try to exclude entire ranges
of the three shared cuts, testing each extension only on the range
where it could pass.
For a given pair, first propagate feasible extensions from each side and
only then minimise the sum of costs. The [lattice comparison](#testing-three-consecutive-bins-against-two-on-the-lattice)
suggests trying $H_3$ first. With $t$ fixed this needs at most
three tests per side. The fourth can matter only towards the more
distant strip, and only if four bins there have total spare length
below $|t|$.

**3. Bound survival at a finite level.** For a box of cuts expose the path
outside the [disjoint intervals](#where-the-two-bin-test-can-still-win)
and first discard lists that are too expensive or fail a three-bin
test. Bound the widened bands (B) only for the surviving lists.
The [strip calculation](#overlapping-triples-in-narrow-strips) handles
tiny total spare length, with no loss cutoff. The [small-loss
limit](#which-very-cheap-lists-pass-both-tests) needs no restriction
on outer widths beyond the window rules. Its [ratio](#a-bound-on-the-small-loss-ratio)
controls [every depth](#how-far-the-overlap-matters-at-very-low-loss)
as the excess tends to zero. A bound at the first level
$2d(C_d-b)=1/4$ from this ratio still needs control of the error
at finite thresholds.
The [stationary bound](#very-low-loss-for-the-stationary-fit) separates
the single-cut and three-to-two tests by the parts of the path
they use. For a finite level, charge explicitly for the noise erased
near each cut and use the loss cutoff to narrow the bands.

**4. Combine probability bounds.** Several boxes may pass on the same
path. The [four-phase bound](#why-moving-the-cuts-alone-cannot-suffice) concerns the gain
in the minimum, which need not rise when one list fails. Take the
larger of the [barrier sum](#two-increments-at-a-common-cut) and
a box sum at each level unless disjointness is proved. The [rare-event bound](#how-many-paths-must-the-score-comparison-cover)
rules out relying on large peaks alone.

**5. Check the scope and review the proof.** Even a sum of eight would
settle only this width and price. For the global claim, cover the
[remaining parameters](homogeneous-gap.md#where-to-resume), for example
by the [finite test on boxes](#a-finite-test-with-a-converse).
The shared-cut and second-triple proofs, the 32-level implication and the combined
numerical bounds still need independent review. No human has read this.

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
* [Three equal bins against a moving cut](knot-stein.md#three-bins-against-a-free-cut-on-a-fixed-span)
  gives a strict risk gap on a deterministic block even if the price is
  chosen from the data (Computer-assisted).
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
beyond $j$, by the sum-of-squares splitting identity. The program
marks dominated starts after finding the best score at $j$, so
the winning predecessor can discard earlier candidates too.
The [pooling replay](knot-stein.md#what-pooling-costs-on-long-lattices)
uses the same traceback. The code checks
against unpruned fits on the first three paths for rates up to 64,
checks traceback scores, and compares paired optima at the same count.
In the summary, `reuse` is the target. The auxiliary `cross` column
is the trapezoid estimate of $-X/L$ in the comparison notation.
`optimism` adds this to reuse, a distinct covariance diagnostic.
The trapezoid integrates the conditional mean given uniform grid values.
For the secant calculation only the unconditional zero mean of the
common integral is needed. All numerical runs use floating point.
