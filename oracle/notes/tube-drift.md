# A knot replacement at a grid site in the tube

**Paper argument for a general target.** For the slope-one oracle,
[Lean proves the deterministic exclusion](../lean/GridMiddle/Replacement.lean)
and the [one-sided crossing bound](../lean/GridMiddle/GridHit.lean).
For the Sobolev oracle, [run_interior](../lean/GridH1/RunInterior.lean)
now proves a version under local mean slope control for either slope
sign. [RunSwing.edge](../lean/GridH1/RunSwing.lean) gives the associated
two-sided swing test. See the [precise hypotheses](grid-h1-sites.md#interior-exclusion-for-either-slope-sign).
The full general-target statement below remains a paper argument.

In the coordinate $u=nx$, let $P$
be the fitted cumulative count, $N$ the observed count, and $a=P'$ the
fitted density. Use $g$ for the target held fixed during comparisons.
Write
$$
h=(n^2/G)^{1/5},\qquad \nu=n/G=h^5/n .
$$
Here $h$ differs from the strip height of
[fine grid counts](fine-grid-counts.md) (FG). Consecutive grid sites
are $\nu$ apart in $u$. A site is allowed to contain observations,
with the same endpoint convention as at every knot.

## Deterministic lemma

Take any contiguous run of complete bins of a grid minimizer. Suppose
$0<c_0\le a\le C_0$ on the run, $g$ is absolutely continuous with
$0<c_1\le g'\le C_1$ there in the $x$ coordinate, and $a$ is
nondecreasing, as follows from the merge comparison. There are fixed
constants $\lambda,\epsilon>0$ depending only on these bounds with
the following property. Let $0<A\le n^{.65}$ and assume
$\operatorname{osc}a\le\epsilon A/n$ on the run. At **every grid site**
$t$ in the run at distance at least $A$ from both run ends,
$$
P(t)-N(t)\notin[d,2d],\qquad d=\lambda A^2/n.                 \tag{1}
$$
The same proof works for $A=o(n)$, and it is convenient in applications
to take $A\ge C\sqrt{n\nu}$ for a sufficiently large constant $C$.
There is no requirement on observation-free margins, numbers of knots,
or lengths of bins. In particular the site need not be an exact crossing.

*Proof.* Let $l\le t-A$ be the last knot in the run satisfying this
inequality and $r\ge t+A$ the first knot satisfying the latter bound,
including the outer endpoints. Set $L=r-l$ and
$\Delta=\operatorname{osc}_{(l,r)}a$. Suppose $z=P(t)-N(t)\in[d,2d]$.
Let $Q_0$ interpolate $P$ at $l,t,r$, and $Q$ interpolate at the same
sites after lowering the middle value by $z$. The latter is exactly
the empirical cumulative fit replacing all bins between $l,r$ by the
two grid bins cut at $t$. It is admissible since $z=o(A)$ and both
old interpolated slopes are at least $c_0$.

On the left the old height differs from its first value only during
the final $A$ units, and on the right it differs from its last value
only during the initial $A$ units. Thus
$$
\|Q_0-P\|_\infty\le 2\Delta A,\quad
\|Q_0'-a\|_1\le4\Delta A,\quad
\|Q_0'-a\|_\infty\le\Delta .
$$
The difference $Q-Q_0$ is a negative triangular tent of depth $z$,
area $-zL/2$, derivative bounded by $z/A$ and variation $2z$. Put
$E=Q-P$. By integration by parts the change in squared loss multiplied
by $n$ is
$$
\begin{aligned}
\int_l^r (E')^2\,du-2\int_l^r E\,da+
 \frac{2}{n}\int_l^r E g'(u/n)\,du
&\le (4\Delta A+2z)(\Delta+z/A)+2\Delta(2\Delta A+z)\\
&\quad+4C_1\Delta A L/n-c_1 z L/n .
\end{aligned}
$$
Divide by $z L/n$. Since $L\ge2A$, $z n/A^2\le2\lambda$ and
$\Delta A/z\le\epsilon/\lambda$, the positive terms are bounded by
$C\lambda(1+\epsilon/\lambda)^2+4C_1\epsilon/\lambda$.
Choose $\lambda$ small and then $\epsilon$ sufficiently small. The
cost strictly decreases, a contradiction.

## Parameters for a rational interval

In FG's notation for a bin of height $v=\nu a$ in observations per
cell, take a window of $W\asymp h^2/\nu$ cells and strip
$\sigma\asymp\nu/h$. A bad height from [D2](grid-general.md) has
$|v-p/r|<32/(r^2\sigma W)$ with $r\le4/\sigma$. In a dyadic class
$Q\le r<2Q$ the corresponding heights $a$ are thus within $C S/(nh)$
of centers $p/(\nu r)$ separated by at least $S/(4n)$ for distinct
centers, where $S=n/(\nu Q^2)$. In particular $S\gtrsim h^3$.
Take
$$
 A=C'\max\{h^{5/2}n^{.005}, S/h\}.                           \tag{2}
$$
Choosing $C'$ large gives $\Delta\le\epsilon A/n$ in each center's
interval, and $d\gtrsim n^{.01}\nu$. In the range
$n^{.135}\le h\le n^{2/9}$, $S\le n^{.69}$, this has
$A\le n^{.65}$, $A/S=O(n^{.005}h^{-1/2})$ and $d=o(h)$.
Indeed $A^2/(nh)=O(n^{.01}\nu/h+n^{.38}/h^3)=o(1)$.
For the linear oracle the excluded wider spacings
$S>n^{.69}$ can be paid for separately by D4. In bounded
positive heights there are $O(n/S)$ centers since existence implies
$\nu Q\gtrsim1$. Widening the neighborhoods by $C M/T$ for a fixed
derivative cutoff $M$ costs $O(1/h+M n^{2/3-.69})$ in length per
class under the linear density. Sum over classes before applying
D4's deterministic-set estimate. Its large-derivative term is paid
once with $M$ large.

Thus at a time in one such height interval, a site in the same bin
and at least $A$ from either end of the center's run may be tested
by (1), without any arithmetic assumption on $v$.
