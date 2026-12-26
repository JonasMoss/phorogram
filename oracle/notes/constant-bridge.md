# A common long-bin tail for the Gaussian and return problems

[AI referee report](../reviews/constant-bridge.md)

**Research draft.** This gives a comparison in an overlap
of scales. It uses the paper results of [LC](limit-constants.md),
especially Lemmas 2–5, 9 and the identification at the end of §6.
The count constant at the smallest scale remains open.

**Subsequent result.** [Microscopic duration profiles](count-short-tail.md)
removes the lower growth restrictions on $D$ below. Any $D\to\infty$
works, with $Dw\to0$ still required for the Gaussian comparison.
It also controls very short durations and proves absolute continuity
of subsequential limits. Agreement at bounded durations remains open.

## Statement

In natural time let the Gaussian mesh be $u$, with standard Brownian
motion $W$. A bin of length $l$ costs $l^3/12+(\Delta W)^2/l$.
Put $w=u^{2/5}$ and denote the mean number of selected bins longer
than $a$ per unit time by $N_u(a)$, in the long-interval limit first.
This limit exists by the forced sites of [grid law](grid-law.md)
Theorem 0, with $\theta=u^3$. In particular
$\sqrt w N_u(0)=\psi(u^3)/u^{4/5}$.

**Claim G.** As $u\downarrow0$, for any $a\to0$ with
$(a/w)^{5/2}/\log(1/u)\to\infty$,
$$
\sqrt a\, N_u(a)\ \longrightarrow\ \kappa\sqrt{2/\pi}.
\tag{1}
$$

In the [return model](poisson-transition.md) put $h=z^{-1/5}$,
$H=h^2$. Write $Q_z(D)$ for the expected number of selected edges
longer than $DH$ per elementary gap in the long-chain limit. It exists
by the same cycles as for $q$ with a length-filtered reward, using
a fixed local rule for any remaining ties. In particular $Q_z(0)=q(z)$.

**Claim R.** For $D/\sqrt h\to\infty$ as $h\to\infty$,
$$
\sqrt D\, h Q_z(D)\ \longrightarrow\ \sqrt{2/\pi}.
\tag{2}
$$

Thus comparing the scaled tails $\sqrt w N_u(Dw)$ and $h Q_z(D)$
at common $D$ satisfying both hypotheses gives ratio $\kappa$. For
example take $w=h^{-2}$ and $D=h$. This does not imply that the same
ratio holds at $D=0$. These tails are a vanishing share of the count.

## 1. The return comparison

Write $A=DH$. An edge of length $k>A$ has no interior renewal at
distance more than $2/(zA)$ from both ends by the strict split test.
It must contain an elementary gap of length at least $k-4/(zA)$.
Conversely every gap longer than $A$ sits in such an edge, and two
cannot be in the same one since $zA^2=D^2/h\to\infty$. The expected
fraction is squeezed between $\Pr(K>A)$ and
$\Pr(K>A-4/(zA))$. Apply the Borel tail. This proof is uniform in
the phase and the endpoint constraint, even before taking the chain
limit, with the inequalities interpreted as expected counts per gap.

## 2. A Gaussian hitting test inside a single block

The point is to test all possible affine chords at once. Normalize
a block of length $\tau\asymp a$ to time one and height $\sqrt\tau$.
The grid spacing becomes $v=u/\tau$. Fix an interval $I$ of positive
length in the unit block. Start Brownian motion $B$ at $x$. Fix
$\epsilon>0$. Ask for the following event:
for every affine function $p$ on $I$ with $\sup_I|p|\le\delta$, some
grid time $t\in I$ satisfies
$$
|B(t)-p(t)|<\epsilon\tau^{3/2}.
\tag{3}
$$
As $u\to0$ then $\delta\downarrow0$, the probability of a zero inside
$I$ but failure of this event goes to zero. This is uniform in grid
offset and bounded $x$, also for varying $I$ converging to a nontrivial
interval. A zero at a deterministic endpoint at time zero is harmless
since Brownian motion then returns immediately.

*Proof.* First find many nearby grid observations at a **coarser**
spacing $4v$. On any deterministic subinterval made of $4^j$ consecutive coarse
cells and of length bounded below, LC Lemma 3(b), after Brownian
rescaling, gives uniform convergence in probability of
$$
\sum_t\sqrt{4v}\,h_0((B(t)-p(t))/\sqrt{4v}),
\qquad h_0(y)=\int_0^1p_s(y)\,ds ,
$$
to the continuous-in-curve limit of these sums. Here $p_s$ is the
normal density of variance $s$ and $t$ runs over coarse left endpoints.
The limit is continuous in the uniform norm on the unit energy ball
by uniform convergence of continuous sums. For $p=0$ it is ordinary
zero local time. Indeed the summands are conditional means of local
time increments. The centered increments are orthogonal, with sum
of second moments $O(\sqrt v)$ on bounded intervals, by integrating
$2p_s(x)p_{t-s}(0)$ for ordered times $s<t$ in the same cell.
For sufficiently small $\delta$ the affine functions in question have
energy at most one. Uniform continuity near the zero curve follows
also directly by first fixing a coarse finite sum in Lemma 3(b).
All these probability estimates hold on varying deterministic
subintervals with lengths bounded below, by scaling and the arbitrary
additive constant in LC.

Here is a precise way to choose subintervals. On a zero in the interior,
local time on the interior is positive almost surely by the strong
Markov property at the first hit. For a compactness argument take a
subsequence with $x$ and the endpoints of $I$ converging, coupling by
one standard Brownian motion. Hitting in the approximations implies
hitting in the closed limit interval along any subsequence of hits.
Ordinary local times converge by joint continuity. Tile the interior
by full coarse blocks of length $4^j(4v)$ between $r/4$ and $r$,
for small fixed $r$. Only strips of length at most $r$ are omitted
at the ends. Letting $r$ be small and then a positive threshold small,
outside arbitrarily small probability on a hit, the sum over these
blocks exceeds that threshold simultaneously for the small affine
functions. There are boundedly many blocks at fixed $r$.
By LC (3.2) and Lemma 3(a) the terms with standardized distance
above $K$ contribute arbitrarily little in probability for large fixed
$K$, using Gaussian decay of $h_0$. Consequently each line has at least
$c/\sqrt v$ coarse left endpoints within $K\sqrt{4v}$, with $c>0$
depending on the allowed probability error.

The abundance of qualifying left endpoints for a finite net is
measurable on the coarse skeleton.
To use independent
midpoints given the skeleton we need both endpoints close.
Discard coarse increments exceeding $K'\sqrt{4v}$ in absolute
value among the qualifying cells. To justify this uniformly, use an
affine net of mesh $o(\sqrt v)$ on $I$ of polynomial size, and test
each net line with the bound $K+1$. Qualifying left endpoints are
predictable. Among at least $c/\sqrt v$ trials, fewer than half have
large increments except with probability $\exp(-c'/\sqrt v)$ by the
Bernoulli tail over prefixes, for large fixed $K'$. This argument
precedes conditioning. Choose the net fine enough to approximate all
lines within $\min(v,\epsilon\tau^{3/2}/4)$ in supremum norm.
Its size is polynomial in $1/u$ by the scale assumption.

Now the independent bridge midpoints in the remaining cells have
variance $v$ and means within $C_{K,K'}\sqrt v$ of each tested line.
Their chances of hitting the strip of half the width in (3) are at
least $c'\min(1,\tau^{3/2}/\sqrt v)$. The failure exponent is at
least a constant times
$\min(v^{-1/2},\tau^{5/2}/u)$, which dominates $\log(1/u)$.
Union over the net and approximate all lines. No conditioning on a
zero of the original path was used for the bridge trials. This proves
the test. $\square$

## 3. A statistic of the selected knots

Work on a long interval of length $\ell$ consisting of whole mesh
cells. Let $K$ be the optimum and $c$ its chord curve. For a time
window of length $a$ starting at $t$, record whether it meets $K$.
The integral of the indicator over starts inside the interval, with
the last endpoint allowed even for windows extending past it, equals
$\sum_{l}\min(a,l)$ over bin lengths. We show
$$
\frac1{\ell\sqrt a}\mathbb E\sum_l\min(a,l)
\ \longrightarrow\ 2\sqrt{2/\pi}\,\kappa
\tag{4}
$$
in the iterated regime of (1). Choose fixed large $R$, and
$\tau=4^{-j}\in[Ra,4Ra)$, $r=a/\tau$. Ignore a final fractional unit
interval, negligible as $\ell\to\infty$ at fixed mesh. Windows crossing
a block boundary contribute at most $2a$ per block containing a knot,
hence $O(R^{-1/2})$ after normalization by LC Lemma 5 for zeros of
$W-c$. We work on $\int c'^2\le4\ell$. Its complement has vanishing
probability for fixed sufficiently small mesh by comparison with
regular bins of lengths near one and the law of large numbers. All
statistics used here are bounded after division by $\ell$ at fixed
mesh, so this localization is harmless.

For a block $J$ rescale as in §2, subtract a constant level $y$, and
write $x=(W(t_J)-y)/\sqrt\tau$. On blocks where
$|c-y|\le\delta\sqrt\tau$, the window hit indicator at relative start
$s\in[0,1-r]$ is bounded above by a visit of $B$ to $[-\delta,\delta]$
on $[s,s+r]$. It is bounded below by event (3) on
$[s+\eta r,s+(1-\eta)r]$ with $\epsilon=(\eta r)^2/4$.
Indeed if there is no knot, $c$ is affine there, and a hit would
give a strict split since the allowable vertical error is half the
product of the two distances to the bin ends. Both distances are at
least $\eta r\tau$.

Integrate each bounding indicator in $s$ and divide by $\sqrt r$.
Multiplying by $\sqrt\tau$ now gives the block contribution in (4)
before division by $\ell$. For either bound its conditional mean
before multiplication approaches
$$
F_r(x)=r^{-1/2}\int_0^{1-r}\Pr_x(B\text{ hits zero on }[s,s+r])\,ds
$$
with error $o(1)e^{-|x|}$ as mesh tends to zero, then $\delta$ and
$\eta$ tend to zero at fixed $R$. For the lower bound use §2 and the
fact that (3) for the zero line requires a visit to a vanishing strip.
For both use continuity of the Brownian extrema laws for almost every
$s$ and Gaussian tails for large $|x|$. Compactness in $r$ and $x$
gives uniformity.

The kernel satisfies
$|F_r(x)-2\sqrt{2/\pi}\,h_0(x)|\le o_R(1)e^{-|x|}$.
Indeed the reflection principle gives the convolution of $p_s$ with
$r^{-1/2}2\Phi(-|\cdot|/\sqrt r)$, integrated up to $1-r$. The
second kernel has mass $2\sqrt{2/\pi}$. For $s$ near zero the
convolution is bounded by $Cs^{-1/2}e^{-c x^2}$ for $r\le1$,
and away from zero use the approximate identity.

## 4. Uniformity and passage to the constant

Apply LC Lemma 2 to the two block bounds minus their conditional
means. They satisfy its two hypotheses with $B=C_R$ since a positive
indicator requires a visit within bounded rescaled distance of $y$,
and the conditional mean has Gaussian decay. Use LC's good leaves
with rounding tolerance $\delta/2$. The preceding sandwich applies
there to every chord curve. On the unit interval the bad leaves cost
$O_R(\delta^{-2}\sqrt\tau)$ and replacing the rounded level in $h_0$
costs $O(\delta S_\tau)$ by (3.2). The conditional mean errors also
sum against $C S_\tau$. These bounds hold in fourth mean by LC Lemmas
2–3, using the deterministic $O_R(\tau^{-1/2})$ bound on failure.

Use the subdivision argument of LC Lemma 4 directly, with the
absolute deviation of the window sum from the stated multiple of
$T_\tau$ on each final interval bounded by the preceding estimates.
Specifically, on a final interval of
length $b=4^{-i}$ and energy at most one in Lemma 4, rescale the
whole argument above with block size $\tau/b$, grid spacing $u/b$,
and strip width in block coordinates still $\epsilon\tau^{3/2}$.
The pathwise inequalities hold on every block wholly in that interval.
The unit estimates are uniform in grid offset. For fixed $i$ they
have the same limiting errors as above. For every $i$ use the crude
unit bound $C_R(S_{\tau/b}+\sqrt{\tau/b}\,V_{\tau/b})$ on the
absolute deviation, since selected knots are zeros. Its supremum
over the unit energy ball is bounded in fourth mean by LC Lemma 3.
Thus the
$O(2^{-i/2})$ expected weights in Lemma 4 permit truncation before
passing to the limit. High-energy final blocks at scale $\tau$ cost
$O_R(\sqrt\tau)$ per unit time. This uses no independence of the
curve and the blocks.

It remains to replace $T_\tau(c)/\ell$ by $\kappa$ in mean expectation.
LC Lemma 5 permits first using fixed $\tau_0$ at error
$O(\tau_0^{1/20})$. The grid costs are asymptotically optimal in
mean per unit length by LC (Q2)–(Q3), taking the long interval limit
first (equivalently take a diagonal with lengths sufficiently large
at each mesh for both the mean cost and the capped count). Lemma 9
at uniform block starts therefore gives the mean limit
$t(\tau_0)$ of LC §6, which tends to $\kappa$ there. For noninteger
lengths one may extend the chord by a final bin to the next integer,
of expected cost at most $1+1/12$ by independent increments. This
does not change the local limit. Let $R$ grow to obtain (4).

Finally the long-interval expectation of $\sum\min(a,l)/\ell$
is concave in $a$ with right derivative $N_u(a)$ by stationarity
or integration over the bin-length intensity measure. Squeeze by
secants at $(1\pm\epsilon)a$, use (4), then send $\epsilon$ to zero.
This proves (1). $\square$

## 5. What the local-time diagnostic estimates

In the same iterated limit, the **expected** bridge diagnostic in
[constant audit](constant-audit.md) tends to $\kappa$ for the uncapped
Gaussian optimizer. This statement also applies to its central 80%.
It has no asserted rate. In particular a finite-mesh count divided by
this diagnostic need not approximate the renewal rate at that mesh.

To see this, first fix the mesh and a finite integer horizon (or extend
as in §4). Conditional on the mesh values, the chord is known and each
cell has the ordinary bridge law. The conditional expectation of
$T_\sigma(c)$ tends as $\sigma=4^{-k}\to0$ to the sum of conditional
mean zero local times computed in the audit. Indeed it is a Riemann
sum of Gaussian densities convolved with the approximate identity
$\sigma^{-1/2}h_0(\cdot/\sqrt\sigma)$. Away from cell ends convergence
is uniform for each fixed skeleton. Near the ends each summand after
division by $\sigma$ is bounded by
$C\min(\sigma^{-1/2},\operatorname{dist}(t,\text{cell ends})^{-1/2})$,
so a strip of length $d$ there costs $O(\sqrt d+\sqrt\sigma)$ per
cell, uniformly in the skeleton. This proves convergence in mean for
the conditional expectations.

The first comparison in LC Lemma 5 also holds **in expectation along
the optimizer** without an energy cutoff, uniformly in the horizon and
small mesh. In its subdivision proof the number of selected intervals
at a given depth is bounded by a constant times horizon plus total
energy. Hölder applied jointly to expectation and the sum over all
candidate intervals uses only the expected number selected, bounded
by $C\ell$ by the regular comparator. The same applies to the terminal
high-energy intervals. Thus the normalized expectation of the bridge
diagnostic differs from $\ell^{-1}\mathbb E T_{\tau_0}(c)$ by at most
$C\tau_0^{1/20}$, by letting $\sigma$ vanish first. For any fixed
interior fraction use the same argument on whole unit intervals in
that fraction. With fixed mesh the two partial units cost $O_u(1)$
in expectation by the cell bound. LC Lemma 9 applies also at a uniform
block start restricted to that fraction, since restriction costs only
the reciprocal of the fraction in the probability of a discrepancy
with the ground state, and the Brownian increments at that place have
unchanged law. Finish as in §4. $\square$
