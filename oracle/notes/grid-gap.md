# Slope drift from replacing a cluster by one knot

[AI referee report](../reviews/grid-gap.md)

**Paper lemma, no Lean proof.** This replaces the long
one-cell translation in [intermediate transfer](intermediate-transfer.md)
when only a lower bound on slope drift is needed. It allows arbitrarily
large gaps between the knots being changed.

## Statement

Use the spatial coordinate $u=nx$, with counts on the vertical axis.
Write $P$ for fitted cumulative counts, $a=P'$ for the original fitted
height, and $g(u/n)$ for the target. The target can be the linear oracle
or a pilot held fixed while comparing partitions. Work on any contiguous
run of complete occupied bins of a minimizing partition on which
$$
0<c_0\le a\le C_0,\qquad
0<c_1\le g'(x)\le C_1\quad\text{a.e.}
$$
Assume $g$ absolutely continuous there and $a$ nondecreasing, as follows
from the merge test. Put $\nu=n/G=h^5/n$, $h=(n^2/G)^{1/5}$, and let
$\alpha=1/(\nu a)$ be physical cells per observation. Assume $h\to\infty$,
$2h^{5/2}\le B$ and $B^2/n=o(1)$. A crossing $t$ satisfies $P(t)=N(t)$
between observations, where $N$ is the sample counting function in $u$.
Call it robust if $(t-B^2/n,t+B^2/n)$ contains no observations.

There is a constant $K$ depending only on the four bounds above such that,
for any interval of $\alpha$ of width $W$ with $Wh^5\le B$, the robust
crossings on bins in that interval are covered by **at most $K$ rank intervals**
of length at most $K\max(2h^{5/2},Wh^5)$. A shared endpoint qualifies if
either of its bins does. This holds simultaneously for all such intervals
and runs, for all sufficiently large $n$. The same statement holds for
an observation-free margin in $y=nF(x)$ after changing constants when
the sampling density is bounded above and away from zero.

For general $W$, subdivision therefore gives at most
$K(1+Wh^5/B)$ intervals of length $KB$. No upper bound on bin lengths
or number of contaminated knots occurs in this assertion.

## Proof

By monotonicity, the selected bins are consecutive. Their total height
variation is at most $C_0^2\nu W$. Set $b=\max(2h^{5/2},Wh^5)$, so this
variation is at most $C_0^2 b/n$. Subdivide the slope interval into
at most $\lceil1/\epsilon\rceil$ equal pieces, retaining the original
$b$ throughout. Here $\epsilon>0$ is a small fixed constant. Work on
the consecutive bins of a single piece. Choose a large fixed $D$ and write
$R=Db$. If a robust crossing $t$ lies at distance at least $R$ in $u$
from both ends of this piece’s run, take the last knot $l\le t-R$ and
the first knot $r\ge t+R$ in that run, allowing its two outer endpoints.
All interior knots of $[l,r]$ lie in $(t-R,t+R)$. Write $L=r-l$
and $\Delta=\operatorname{osc}_{(l,r)}a\le C_0^2\epsilon b/n$.

Let $Q_0$ interpolate $P$ linearly at $l,t,r$. On $[l,t]$ the original
height differs from its initial value only on the last $R$ units, and
on $[t,r]$ it differs from its final value only on the first $R$ units.
Consequently
$$
\|Q_0-P\|_\infty\le 2\Delta R,\qquad
\|Q_0'-a\|_1\le4\Delta R,\qquad
\|Q_0'-a\|_\infty\le\Delta .
$$
In particular this error scales with $R$, even if $L\gg R$.

Take $d=b^2/(4n)$ and choose a grid point $t+v$ with $d\le v\le 2d$.
Indeed $d/\nu=b^2/(4h^5)\ge1$ and $v=o(R)$. By robustness its
empirical count is $P(t)$. Replace the whole interval by the two bins
with this knot. Their cumulative fit $Q$ interpolates the endpoints and
$(t+v,P(t))$. The difference $Q-Q_0$ is nonpositive. Its values at
$t$ and $t+v$ are at most $-c_0 v/2$ by the slope bounds. The two outer
triangles thus give
$$
\int_l^r (Q-Q_0)\,du\le -c_0 vL/8,\qquad
\|Q-Q_0\|_\infty\le C v,\qquad
\|Q'-Q_0'\|_1\le C v.
$$
The last estimate follows also from the three linear pieces. On the
middle piece the two derivatives differ by at most $\Delta+C v/R$,
since the new left slope differs from the old interpolated left slope
by $O(v/R)$, and the old interpolated slopes differ by at most $\Delta$.
This bound holds on the outer pieces too.

Put $E=Q-P$ and $S=\Delta R+v$. With all integrals in $u$ on $[l,r]$,
the change of objective multiplied by $n$ is
$$
\int(E')^2-2\int E\,da+\frac{2}{n}\int E g'(u/n)
\le C S(\Delta+v/R)+C\Delta R L/n-c v L/n .
$$
Here integration by parts has no endpoint terms. The first bound uses
$\|E'\|_1+\|E\|_\infty\le CS$, $\|E'\|_\infty\le C(\Delta+v/R)$,
and $da$ has mass at most $\Delta$. The second and third terms use the
decomposition $E=Q_0-P+(Q-Q_0)$.

First fix $D$ large enough that $C v/R$ is arbitrarily small compared
to $L/n$, since $vn/(RL)\le1/(4D^2)$. Next take $\epsilon$ small enough
that $\Delta R/v\le4C_0^2\epsilon D$ and $n\Delta/L\le C_0^2\epsilon/(2D)$
are sufficiently small. The cost change is then strictly negative, a
contradiction. On each piece every robust crossing is therefore within
$R$ of a run end, hence within $C_0R$ in rank. Taking
$K\ge\max(2\lceil1/\epsilon\rceil,C_0D)$ proves the assertion.

## Simultaneous crowding bound

Assume the sampling density bounded above and away from zero. With
probability tending to one the robust crossing count for the run and
interval in the statement is at most
$$
C\sqrt{\max(2h^{5/2},Wh^5)}\log^2 n
\qquad(Wh^5\le B)
$$
simultaneously for all such runs and intervals. In particular
$C\sqrt B\log^2 n\,(1+Wh^5/B)$ suffices without a width restriction.

To see this, work first in a Poisson sample of intensity $f(u/n)$
in $u$. On any of the rank intervals in the proof, restricted to its
piece, the inverse count clock is within $O(b^2/n)=o(1)$ of an affine
clock $u_i=w+\lambda i$ by the bound on height variation and the lower
height bound. Allow $w\in[-Cn,Cn]$ and $\lambda\in[1/(2C_0),2/c_0]$
on meshes $n^{-4}$ rounding both parameters upward. All actual
crossings of ranks $i$ in this piece are therefore within one unit of
the corresponding nominal times. With arbitrarily high polynomial
confidence every unit interval contains $O(\log n)$ observations
by the Poisson tail and integer covering. Hence a crossing requires
$|N(u_i)-i|\le C\log n$, extending the counting function constantly
outside $[0,n]$ and discarding the bounded number of trial times
outside $[0,n]$ within one unit of that interval.

For any deterministic affine clock and any contiguous $m$ trial ranks
with times in $[0,n]$, the count $X$ of such near hits satisfies
$$
\mathbb E\binom Xj\le (C\sqrt m\log n)^j .
$$
Indeed for increasing specified ranks the conditional chance of each
hit is at most $C\log n/\sqrt{\Delta i}$ by the Poisson maximum mass,
using the distance from the preceding specified rank, and distance
from the initial trial plus one for the first. Sum over the positive
rank increments up to $m$. The binomial generating function at
$1+(2C\sqrt m\log n)^{-1}$ is thus bounded by two. The resulting
$O(\sqrt m\log^2 n)$ tail bound allows a polynomial union over clocks
and rank intervals and conditioning back on total count $n$. Taking
$m\le Kb+1$ in each of the boundedly many pieces proves the claim.
