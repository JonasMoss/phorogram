# Stability of nearly optimal paths in the Poisson limit

**Paper argument, unreviewed.** This concerns the Cox model of
[ratio one](ratio-one.md) §2, including signed prices. The bounds
are uniform in the length. They give stability of the whole interpolated
path on its large scale and of the count on a shrinking price interval.
The order of limits in (D) is still open. No Lean proof is claimed.

Use local time $[0,L]$, $L\ge1$, inverse clock $\tau$, $T=\tau_L$,
and independent unit Poisson marks $\Pi$ on local time times height.
Start at zero and end at $T$ with free height. For each chain take
the best terminal height, i.e. extend the last height constantly.
Use cost $d^3/12+(\Delta y)^2/d+\beta$ for duration $d$, with
$|\beta|\le b$. Write $Z_P$ for the polygonal interpolation in
clock time, $N_P$ for the edge count and $K_P$ for the interior marks.
Write $P_*$ for the optimum, and $\mathcal A_e$ for all chains
within $e>0$ of its cost, at this same price.

**Claims.** The optimum exists and is almost surely unique at each
fixed price. The counts satisfy $\mathbb E N_{P_*}^2\le C_b L^2$.
Conditional on the clock, for $a\ge1$,
$$
\Pr\left(\sup_{P\in\mathcal A_e}\|Z_P-Z_{P_*}\|_\infty
       >a\sqrt{eT}\mid\tau\right)\le C(\tau)/a^2,
\qquad \sup_{L\ge1}\mathbb E C(\tau)<\infty.                 \tag{1}
$$
For any clock-measurable set $B\subset[0,L]$ of local times, except
on an event of conditional probability at most $C(\tau)/a^2$,
$$
\#\bigcup_{P\in\mathcal A_e}
 ((K_P\triangle K_{P_*})\cap(B\times\mathbb R))\le X_B,
\qquad \mathbb E[X_B\mid\tau]\le 4a|B|\sqrt{eT}.          \tag{2}
$$
Thus both estimates hold even for adaptively chosen competitors.

## 1. Existence and an integrable count bound

Here is a signed-price version of the candidate sum in
[count short tail](count-short-tail.md). For successive durations
$k,d$ the merge test requires the slopes to differ by at most
$$
(k+d)/2+\sqrt{b(1/k+1/d)}.
$$
Indeed the kinetic saving on merging is $kd/(k+d)$ times the
squared difference and the bias increase is $kd(k+d)/4$.
Consider chains with $m\ge1$ interior marks, local times $r_i$,
heights $y_i$ and incoming durations $d_i$, satisfying just the
tests between these $m$ incoming edges. Sum over such chains the weight
$$
W=2^m e^{-A r_m}
\frac{1}{1+y_1^2/d_1}
\prod_{i=1}^m (1+d_i)^{-3}.
$$
The expectation of the sum is finite uniformly in $L$ for large
$A=A_b$. Indeed apply the Poisson factorial moment formula conditional
on the clock. Given the times, integrate heights backwards. At each
step $i\ge2$ the allowed width is bounded by
$$
C_b\min(1,\sqrt{d_i})(1+d_i)^2
 (1+d_{i-1})(1+d_{i-1}^{-1/2}),
$$
by multiplying the slope bound by $2d_i$. The first height integral
is $\pi\sqrt{d_1}$. Thus each small-duration singularity cancels
and the polynomial factors absorb the growth at large durations.
The height integral excluding $2^m e^{-Ar_m}$ is at most $C_b^m$.
Hence the expected sum is bounded by $\sum_{m\ge1}(2C_b/A)^m$,
by integration over successive positive local-time increments.

For a tested chain costing at most the direct edge plus one,
$y_1^2/d_1\le T^3/12+bm+1$.
Writing $S$ for the sum of weights, taking logs gives
$$
m\le C_b\left(1+L+\log(1+S)+
\sum_{r\le L}\log(1+\Delta\tau_r)\right).
$$
Here $\log(1+T)$ and $\sum_i\log(1+d_i)$
are bounded by the jump sum by multiplication, and $O(\log(1+m))$
is absorbed. The jump sum has second moment $O(L^2)$ by the Lévy
density $(2\pi)^{-1/2}x^{-3/2}$, and $\mathbb ES$ is bounded.
Any chain can be improved or left unchanged by repeatedly deleting
strictly profitable merges until the tests hold. Competitive survivors
now have bounded count and bounded heights by Cauchy–Schwarz, hence
come from a finite random box. This proves existence and the asserted
moment bound. Ties at a fixed price have probability zero by varying
one height belonging to just one of two distinct chains in deterministic
finite boxes and exhausting the plane.

## 2. A one-dimensional perturbation

Fix the clock. For an interval $I=[s,t]\subset[0,T]$ of length $d$,
translate each mark at clock time $v$ by $x|I\cap[0,v]|/d$.
The optimum value $F(x)$ has the same conditional law for every $x$.
It is conditionally integrable by the direct edge and the count bound.
Each fixed chain costs a quadratic with coefficient at most $1/d$
by Cauchy–Schwarz on each edge. Its linear coefficient is
$D_P=2(Z_P(t)-Z_P(s))/d$, including when $I$ meets the constant
terminal piece. Therefore
$$
F(\pm x)\le F(0)+e\pm xD_P+x^2/d
\quad(P\in\mathcal A_e).
$$
Both signs also hold with $e=0$ for the optimum. Adding inequalities
with opposite signs for the two paths gives, for $x>0$,
$$
x|D_P-D_{P_*}|\le e+2F(0)-F(x)-F(-x)+2x^2/d.
$$
The part after $e$ is nonnegative and has conditional expectation
$2x^2/d$. Taking $x=\sqrt{ed}/u$ and applying Markov shows that
the probability of *any* increment discrepancy exceeding
$u\sqrt{ed}$ is at most $2/u^2$ for $u\ge1$.

Apply this first to $[0,T]$, then to both halves of each dyadic cell
meeting the closed clock range. At level $j$ there are at most
$C(1+\sum_r\min(1,2^j\Delta\tau_r/T))$ such parent cells, by
removing the large jump interiors and bounding the remaining length.
Their expected number is $O(2^{j/2})$. Indeed after scaling to $L=1$,
the Poisson insertion formula for jumps bounds the expected sum by
$C\int_0^\infty x^{-3/2}\mathbb E\min(1,2^jx/T)\,dx
=C'2^{j/2}\mathbb E T^{-1/2}$ using the clock before insertion.
Take $u=a2^{3j/8}$ at level $j$. The union bound is summable in
expectation and the allowed increment errors sum to $Ca\sqrt{eT}$.
On omitted cells all paths are affine and midpoint interpolation is
exact. Successive dyadic interpolation proves (1) after adjusting
constants.

## 3. Deleting a disputed point

On the good event of (1), for each disputed mark $p=(r,y)$ the
optimum after deleting $p$ is also in $\mathcal A_e$, since some
such chain omits it. Another such chain visits it. Thus
$|y-Z_{P_*(\Pi\setminus\{p\})}(\tau_r)|\le 2a\sqrt{eT}$.
Count all marks in $B$ satisfying this last test as $X_B$. The
Poisson insertion formula gives (2) immediately, since the path
after deletion is independent of the inserted height. This avoids
taking a union over possible vertical locations of the optimizer.

## 4. Price consequences and limitation

For two deterministic prices at distance $h>0$, the higher-price
optimum belongs to $\mathcal A_{hN_{P_*}}$ at the lower price.
By the moment bound use $e=KhL$ outside probability $O_b(K^{-2})$.
Since $T/L^2$ has a fixed law, (1) gives uniform tightness of the
supremum path difference divided by $\sqrt h L^{3/2}$. For fixed
$K,a$ on $T\le KL^2$, (2) bounds the expected number of disputed
marks on the good event by $4aK |B|\sqrt h L^{3/2}$ for deterministic
$|B|$. With $B=[0,L]$ this proves
$$
L^{-1}\mathbb E|K_{P_*}\triangle K_{P_{\rm high}}|\to0
\quad\text{if } hL^3\to0,
$$
by Cauchy–Schwarz on the exceptional events and then increasing
$K,a$. For $|B|=O(L^{-3/2})$, even a clock-selected neighborhood
of a large jump, the probability of **any** disagreement tends to
zero whenever $h\to0$, uniformly in $L$. This does not prove that
the optimizer uses a mark inside such a neighborhood. Pinning the
ends of large edges there and controlling smaller scales remain open.

## 5. Nondegenerate subsequential price curves

In fact $\mathbb E N_{P_*}\ge c_b L$. To see this, condition on the
clock and consider the area $V$ in local time times height of all
single-mark insertions that strictly lower the cost of a specified
chain. On its terminal edge one can keep the old terminal height for
the test. In the factorial moment calculation of §1, restrict each
candidate to survive all such tests and multiply its weight by
$e^V$. This leaves the same upper bound, since the remaining Poisson
process avoids the area with probability $e^{-V}$. Include the direct
chain with initial weight one. The same log estimate gives
$\mathbb E V(P_*)\le C_b L$. At clock distances $u,v\ge D$ from
the adjacent knots, counting both boundaries, the insertion strip has
width at least $uv/2$ for $D$ sufficiently large depending on $b$.
Indeed the cost change for height error $x$ from the chord is
$(u+v)(x^2/(uv)-uv/4)+\beta$. Thus the expected local time outside
the radius-$D$ neighborhoods of the knots is at most $2C_bL/D^2$.

Choose $D$ fixed so this is at most $L/4$. At local time $r$, let
$M(r)$ be the local-time measure within clock distance $2D$ of
$\tau_r$. By stationary increments and stable scaling,
$\mathbb E M(r)\le 2\int_0^\infty\Pr(\tau_s\le2D)ds\le C\sqrt D$.
Hence except on expected measure $L/4$ we have $M(r)\le4C\sqrt D$.
Each selected neighborhood contains at most $4C\sqrt D$ of this
remaining measure, by taking any such $r$ in it. This proves the lower
bound since the neighborhood count is $N_{P_*}+1\le2N_{P_*}$.

Consequently the expected price differences from zero divided by $L$
are relatively compact on bounded price intervals, with concave limits
having all interior slopes between $c_b$ and $C_b$, by the usual
two competitor inequalities. Here the difference is taken before
expectation. Neither uniqueness of the limit nor differentiability
at zero follows.
