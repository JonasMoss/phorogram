# The loss constant at a fixed relative minimum width

See [the H¹ extension](h1-fixed-width.md) for the squared-loss limit
in expectation, including densities with zeros, and score tolerances.

Research proof draft, unrefereed. This continues [the rate and sample
reduction](fixed-relative-width.md). The main step here is a local
argument for differentiability at the **specified** loss tilt zero.
The sample conclusion also uses the separate coupling argument in that
note. All claims concern first-order realised loss.

See [the regular-bin comparison](regular-comparison.md) for the upgrade
to mean squared error, including the required score tolerance.

## Result

Use minimum length 1 in local coordinates. Write $W$ for Brownian motion,
$Y(x)=W(x)+\theta x^2/2$, and, for a partition of $[0,R]$, write
$$
 B=\theta^2\sum |I|^3/12,\quad N=\sum W(I)^2/|I|,\quad
 X=\theta\sum\int_I(x-\operatorname{mid} I)\,dW(x).
$$
The integral on a variable interval is defined pathwise by integration
by parts. Let $m$ be the count. With the notation of the preceding note,
$$
 H(\theta,\lambda,q)=\lim_{R\to\infty}R^{-1}
 E\min_\pi\{B-N+2X+\lambda m+q(B+N)\}.
$$
At zero tilt this is equivalent for each path to maximising
$\sum Y(I)^2/|I|-\lambda m$. The true loss of the fitted slopes
against $\theta x$ is $B+N$.

**Local claim.** For every fixed real $\theta$ and finite $\lambda\ge0$,
$C(\theta,\lambda)=H_q(\theta,\lambda,0)$ exists. Any partition within
$o_P(R)$ of optimal base cost has $(B+N)/R\to C$ in probability.
$C$ is continuous in the two parameters, including at zero price.

**Sample consequence.** Under the assumptions in [§1 of the preceding
note](fixed-relative-width.md), let $w_n n^{1/3}\to c\in(0,\infty)$.
Fit by maximising $Q_\alpha-\lambda W_\alpha$ to within $o_P(n^{1/3})$.
For fixed nonnegative fitting and evaluation powers,
$$
\boxed{\quad n^{2/3}D_\gamma(f,\hat f)\ \longrightarrow_P\
\frac1c\int_0^1 f(x)^\gamma
 C\!\left(c^{3/2}f'(x)/\sqrt{f(x)},\lambda\right)\,dx .\quad}
$$
Here $D_0$ is twice KL and $D_1$ is integrated squared error.
Indeed the two one-sided derivatives of $F$ in §2 of that note now
agree by dominated convergence (uniform local Lipschitz bounds in $q$).
The fitting power cancels because the penalty uses the matching
$W_\alpha$. A constant unweighted price per bin gives the local price
$\lambda/f(x)^\alpha$ instead by the same block reduction.

**Strict comparison.** $C(0,0)>C(0,\lambda)$ for every fixed $\lambda>0$.
Consequently any such price beats zero for sufficiently small fixed $c$
at each fixed density in this class. This compares two methods at the
same floor. It does not optimise over floors. In fact the constant at
a given price is asymptotic to $C(0,\lambda)\int f^\gamma/c$ as
$c\downarrow0$ (positivity is shown below).

## 1. Eliminate the problematic tilt to first order

Use the surrogate minimum $J_R(q)$ with interval cost summed to
$$
 B/(1-q)-(1-q)N+2X+\lambda m.
$$
It exceeds the original objective on a given partition by
$q^2 B/(1-q)$. The moment estimate in the preceding local lemma gives
$E B=O(R)$ at either minimiser uniformly for $|q|\le1/4$:
absorb the cross term by half the bias and compare with equal bins.
Thus the limiting expected minima per length differ by $O(q^2)$ and
agree at zero. It suffices to differentiate the surrogate. Crucially,
the surrogate still selects by ordinary squared fit, for the path
$$
 Y_q(x)=W(x)+\theta x^2/[2(1-q)]
$$
and price $\lambda/(1-q)$. The whole fit score has a positive common
factor $1-q$. Adding any affine function to this cumulative path
changes the score by a partition-independent quantity.

## 2. Events forcing a common interior cut

Fix $(\theta,\lambda)$ and $|q|\le1/4$. On disjoint blocks of
length 12 use coordinates $[-6,6]$, recentering the path by an
affine function. We construct an event of fixed positive probability,
depending only on that block's Brownian increments, with one cut
$\tau$ required by **every** surrogate optimum, simultaneously for
all these $q$. Only complete blocks are used.

**Shape.** Let $P(x)=(3/2-|x|)_+$. Prescribe that after division by
a large constant $M$, the recentered path $y_q$ is uniformly within
$\epsilon$ of $P$. We may take the recentered path to be the Brownian
increment from the block start plus $\theta x^2/[2(1-q)]$, divided by
$M$. Choose $M$ large enough for the drift and also for the price
divided by $M^2$ to be uniformly small.

For any global optimum introduce temporary boundaries at $-4$ and
$4$. When a boundary would create a fragment shorter than one,
move it to the endpoint of that fragment away from the boundary
(if both are short choose either endpoint). Each boundary moves by
at most one. They cannot interfere since the original separation
is eight. Thus all retained lengths are at least one, and the
boundaries are at distances 3 to 5 from zero. Splitting only
increases unpenalised fit by the squared-mean identity. Keep the
exterior pieces. On the inside try the three knots $-3/2,0,3/2$,
which are feasible. Global optimality implies that the clipped
interior fit falls short of the trial fit by at most six times $\lambda/[(1-q)M^2]$, since the replacement adds at most five cuts. This argument
also covers arbitrarily long bins arriving from outside.

For $P$ the trial fit is $\int(P')^2=3$. Any clipped partition
missing a knot within distance $r$ of any one of the three kinks
loses at least $r/2$ in squared projection error, by looking just
at the two adjacent lengths $r$ there. There are at most ten
interior pieces. All their scores change by $O(\epsilon)$ uniformly. Fix $r$ small,
then $\epsilon$ small and $M$ large. There must be a knot within
$r$ of each kink. They are consecutive, since $1.5+2r<2$.

**Pinning the middle knot.** Require in addition a common $\tau$
with $|\tau|<r/2$ and
$$
 y_q(\tau)-y_q(x)\ge |x-\tau|/3\qquad(|x|\le r).
$$
For neighbours $a,b$ near the two outside kinks, the relevant score
as a function of middle location $x$ and height $v$ is
$$
 (v-y_q(a))^2/(x-a)+(y_q(b)-v)^2/(b-x).
$$
At the template its partial derivatives in $v,x$ are $4,0$.
By taking $r,\epsilon$ small we keep the former above 3 and the
latter below $1/2$ in absolute value throughout the comparison
rectangle. Moving the middle knot to $\tau$ is feasible and strictly
improves fit unless it is already there. The count is unchanged.

**Positive probability via a flat-topped tent.** Here is a construction
that avoids conditioning the exterior paths at a random maximum.
Write $W$ for the Brownian increments starting at $-6$. With positive
probability its unique maximiser $T$ is in $(-d,d)$, $d=\min(r/4,\epsilon/8)$ and
$\|W\|_\infty\le A$ for some fixed finite $A$ (use full support).
Choose $M$ now, so $A/M$ and the divided drift are each below
$\epsilon/4$ in supremum norm, the divided drift has Lipschitz
constant below $1/6$, and the price bound above holds.

Almost surely at this interior maximum, for some random $\rho>0$,
$$
 W(T)-W(x)\ge M|x-T|\qquad (|x-T|<\rho).
$$
The argument below works for every fixed finite $M$. By a countable
cover we can fix deterministic rational $z,a$, $a>0$, such that
$|z|+a<\epsilon/2$, $|T-z|<a/2$ and $4a<\rho$ on a positive
probability subevent.

Translate $W$ by the deterministic Cameron–Martin function
$$
 M P_{z,a}(x),\qquad P_{z,a}(x)=\min(P(x-z),3/2-a).
$$
It starts at zero and differs after division by $M$ from the template
by at most $|z|+a$. The translated path still peaks at $T$.
For $|x-z|\le3a$ the Brownian cone alone gives slope at least one
in divided units. For $|x-z|>3a$, $|x|\le r$, the tent alone gives
$$
 P_{z,a}(T)-P_{z,a}(x)=|x-z|-a
 \ge (4/7)|x-T|.
$$
Indeed $|x-T|\le |x-z|+a/2$. Both slopes exceed $1/2$, so subtracting
the drift Lipschitz bound leaves at least $1/3$. Thus a single $T$ works for all $q$.
Equivalence under the translation gives positive probability under
the original law. For marking use the unique maximiser of the
undrifted path and test the tube and cone inequalities for all $q$
on a countable dense set, extending by continuity. This makes both
the event and the chosen cut measurable in the block increments.

**Brownian maximum detail.** On an interior compact subinterval,
consider two points at distance between $u$ and $2u$ with one the
global maximum and the other within $2Mu$ in height. Use mesh cells
of length $u/4$. There are $O(1/u)$ possible ordered cell pairs.
For each, the two cell maxima must be within $2Mu$. Conditional on
the two within-cell increment paths, the independent Gaussian gap
increment gives probability $O(\sqrt u)$ for this. The outside
motion to the left (run backwards) and to the right must stay below
the larger maximum. By reflection their conditional probabilities
are bounded by constants times their respective cell oscillations
plus $2Mu$, since both exterior lengths are bounded below. The two
exterior increments are independent of the cells and gap. The
product has expectation $O(u)$ before the gap probability factor.
Thus the event costs $O(\sqrt u)$ after summing over pairs.
Borel–Cantelli on dyadic $u$ gives the cone locally at the maximum
almost surely. Uniqueness and compactness extend it with some
positive random slope. Restrict to an interior maximum and then
to deterministic slope and height bounds of positive probability.

## 3. Differentiate between the common cuts

On a deterministic interval with integer block endpoints, all base
maximisers almost surely have the same fitted step function in
$L^2$. Indeed perturb the cumulative path by $t\int_0^x b$ for a
deterministic rational step function $b$. The maximum squared fit
minus price is finite and convex in $t$. Its derivative exists for
almost every $t$. Fubini and equivalence of Brownian law under these
Cameron–Martin translations imply existence almost surely at zero:
the event of failure at $t$ is the translate of failure at zero.
Every active partition must then give the same derivative
$2\int b\,\hat g$, where $\hat g$ is its fitted step function.
Use a countable dense family. In particular every maximiser has
the same true squared error, even if a redundant cut gives a tie.

Now mark the successful blocks of §2. Between consecutive marked
cuts the surrogate minimum is a separate compact minimisation for
all small $q$. At zero its minimisers have common loss. To see this
despite random endpoints, extend each to the same deterministic
block-aligned outer interval by adjoining optimal exterior pieces.
Both cuts are compulsory on that interval, so each extension is
globally optimal. Apply the preceding uniqueness statement on the
countable family of outer intervals. On a segment the derivative
of the objective at zero for a fixed partition is exactly $B+N$.
Compactness (a finite union of closed simplices with minimum lengths)
and equality of all active derivatives give differentiability of
the segment minimum by the two envelope inequalities.

For clarity, let $p>0$ be the success probability on a block. Write
$E_*$ for expectation conditional on success in block zero, and
$J_{0,+}(q)$ for the minimum between its forced point and the next
one. Then
$$
 \lim_{R\to\infty}E J_R(q)/R=(p/12)E_* J_{0,+}(q),\qquad
 C(\theta,\lambda)=(p/12)E_*[(B+N)_{0,+}].
$$
Indeed the number of blocks to the next success has geometric tail.
All costs and absolute difference quotients for $|q|\le1/4$ are
bounded by a constant times
$1+\theta^2 D^3+D(1+\lambda+\operatorname{osc}(W)^2)$
on a segment of length $D$, by integration by parts and minimum
length 1. Polynomial Brownian moments on deterministic intervals
and Cauchy–Schwarz against the geometric tail give integrability,
even after multiplying by another gap length. Thus in expectation
the boundary segments and an overcounted terminal segment cost
$O(1)$, by summing the gap tail over possible starting blocks.
Stationarity gives the first identity without any independence
assumption on consecutive segment costs. More explicitly, extend
the motion past $R$ and sum the complete forward rewards from each
of the $m=\lfloor R/12\rfloor$ candidate blocks, using zero at a
failure. The expected sum is $mp E_*J_{0,+}(q)$. For a start $j$
blocks from the right edge, the expected absolute reward counted
beyond that edge is bounded by
$K\sum_{k\ge j}(1+k)^d(1-p)^{(k-1)/2}$ for some fixed $d$,
by the above moment bound applied on $k+1$ blocks. Summing over
$j\ge1$ costs $O(1)$. The initial and terminal partial segments obey
the same geometric estimate, including the event of no marks. Dominated differentiation
gives the second by §1. It is strictly positive: on slopes the
bias is positive, and on a flat the Brownian increments between
the two forced points are nonzero with positive probability
(for example condition on a failed intervening block with an
absolutely continuous endpoint increment, an event of positive
probability when the marking event has probability below one).
Only positive probability of positive loss is needed here.

The local subadditive convergence at tilts $0,\pm t$ and the
two secant bounds give convergence in probability for near-optima.
The continuity of $H$ from the local lemma and concavity in the tilt
give continuity of $C$: first bound derivatives at nearby parameters
by their two fixed secants, pass to the parameter limit, then shrink
the secants. No differentiability in the width or price is required.

## 4. Flat stretches strictly benefit from a price

At $\theta=0$ the unpriced fit maximises exactly its own true loss
$N$. At a positive price the fit maximises $N-\lambda m$.
A strict improvement per length follows from an elementary local
event, independent of the rare marks above.

Take a block $[0,16]$ with oscillation less than $a$, where
$2a^2<\lambda$. No two consecutive bins wholly in the block can
occur in a priced optimum: merging would lose at most $2a^2$ in
fit and save $\lambda$. So at most three bins meet its interior
in positive length. Inside use five disjoint windows of length
two, $[2,4],[4,6],\ldots,[10,12]$. At least one window can be
isolated with both exterior remainders at least one or zero:
there are at most two interior cuts, each spoiling at most two
windows by belonging to its interior or lying at distance strictly
less than one outside it. Equivalently the open enlarged windows
have length four and stride two. Outside cuts near the block edges
cannot spoil these windows.

Require also that on **each** window the two unit increments
differ by at least $a/2$. This event has positive probability by
a small uniform tube around a zigzag alternating between zero and
$3a/4$ at the integer times. Split off a feasible window and split
at its midpoint. These refinements increase $N$ by at least
$a^2/8$ per successful block. The selected windows in distinct
blocks are separated by at least one, so all refinements can be
made simultaneously. The law of large numbers implies
$$
 C(0,0)-C(0,\lambda)\ge
 P(\text{successful quiet block})\,a^2/128>0 .
$$
Continuity extends this strict inequality to a neighbourhood of
zero slope for each fixed price. Since $f$ stays positive with
bounded slopes the neighbourhood eventually covers the entire
sample integral when $c$ is sufficiently small.

## 5. Paired local simulation

[Code](../sim/fixed_width/slopes.cpp) and [results](../sim/fixed_width/slopes.csv).
Minimum length 1, horizon 64, grid step 1/16, 96 independent paths
shared across all settings. Dynamic programming maximises fit minus
price over every feasible grid partition. Changes are price 2 minus
price 0 with paired Monte Carlo standard errors.

| $\theta$ | Change in mean loss per length | SE |
|---:|---:|---:|
| 0 | −0.392 | 0.010 |
| 0.125 | −0.396 | 0.009 |
| 0.5 | −0.391 | 0.010 |
| 1 | −0.308 | 0.012 |
| 2 | +0.108 | 0.019 |
| 3 | +0.267 | 0.014 |
| 4 | +0.261 | 0.013 |

The experiment suggests a reversal with increasing slope. Neither
a unique crossing nor the location of a continuum crossing follows.
The standard errors exclude finite-horizon and discretisation errors.
The proof for small slopes is independent of this simulation.
