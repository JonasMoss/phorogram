# The global logarithmic correction for fast-width histograms

Research proof draft. The limit $3C_\gamma$ of the mean loss below the jump is in Lean by [another proof](critical-tight.md#the-lower-side-in-lean),
the limits in probability and for the bin count below the jump are not. This argument uses the scan
estimates in [the local calculation](critical-extremes.md) and the
first-order fast-width results. The new issue is simultaneous selection
of all the exterior endpoints. We allow the number of bins to vary.

## Statement

Use the positive-density [selection model](../lean/Penalised/FastAssembly.lean)
at fitting power $\alpha\ge0$. Assume also that $f$ is continuous and on
finitely many pieces is flat or $C^{1,\eta}$ with $0<c\le |f'|\le C$,
with at least one sloping piece. Write
$$
 L=2\log(n^{-1/3}/w)\to\infty,\quad nw/(\log n)^3\to\infty,
 \quad h=(L/n)^{1/3},\quad d=1/h,\quad
 T_j=6^{-1/3}\int_0^1 f^j(f'^2/f)^{1/3},\quad C_j=T_j/2 .
$$
For $n$ iid observations select any histogram within one unit of the
supremum of
$$
 \sum_I\{n|I|\phi_\alpha(g_I)-\lambda g_I^\alpha(1-N_I/n)\},
 \qquad g_I=N_I/(n|I|),\qquad \phi_\alpha''(y)=2y^{\alpha-1}
$$
over partitions of minimum width $w$, with continuous endpoints. Take
deterministic prices $\lambda/L\to1$. For every fixed evaluation power
$\gamma\ge0$ the proposed limits in probability are

| Condition | Bin count divided by $d$ | $d^2 D_\gamma(f,\widehat f)$ |
|---|---:|---:|
| $\limsup (\lambda-L)/\log L<5/3$ | $2T_0$ | $3C_\gamma$ |
| $\liminf (\lambda-L)/\log L>5/3$ | $T_0$ | $C_\gamma$ |

The loss limits also hold in mean absolute error under the
[usual measurability and smoothing conditions](../lean/Penalised/FastSubMean.lean).
In particular use raw heights for $\gamma>0$ or uniform mixing with
weight $1/n$ for $\gamma=0$ (twice forward KL).
Sections 1–5 prove the table using fixed blocks, taking $n\to\infty$
first. [Section 6](#6-refinement-to-a-log-log-window) narrows the
undecided region to order $\log\log L$ about $L+(5/3)\log L$.
The [order-one follow-up](critical-tight.md) uses a different counting
argument to handle every diverging offset. A [further draft](critical-curve.md) proposes the risk curve at fixed
offsets.

## 1. First-order structure at any price ratio tending to one

Write $Z_I=(N_I-nP(I))/\sqrt{nP(I)}$, $v_{j,I}=\bar f_I^j$, with
$\bar f_I$ the population average. Call widths at most $hL^{-6}$ short.
Let $U_j,S_j$ be sums of $v_{j,I}/d$ on long and short bins respectively,
$N_j=\sum v_{j,I}Z_I^2/(dL)$ and $B_j=d^2D_j(f,\bar f_D)$ the scaled
population projection bias. Here $N_j$ denotes noise at power $j$, distinct from the observed count
$N_I$ on cell $I$. The following inputs do not require any
rate for $\lambda/L\to1$.

1. [Model.above](../lean/Penalised/FastAbove.lean) bounds the bin
   count by $O_P(d)$ and gives $B_\alpha+U_\alpha\to 3T_\alpha/2$.
   Its price hypothesis is convergence to one from either side.
   [Model.long_transfer_scaled](../lean/Penalised/FastLongTilt.lean)
   at scale one gives $B_j\to T_j/2$ and $U_j\to T_j$ for each $j$.
2. The [score expansion](../lean/Penalised/FastExpansion.lean) gives
   $S_\alpha-N_\alpha\le o_P(1)$ by comparison to a deterministic
   price-one layout with $B_\alpha+U_\alpha\to3T_\alpha/2$ and no
   shorts (drop its favourable noise). The long noise is $o_P(1)$
   by the [long-bin bound](../lean/Penalised/FastLong.lean). The uniform
   [single-bin excess bound](../lean/Penalised/FastShort.lean) at
   $L+o(L)$ gives $\sum_{\rm short}(Z_I^2-L)_+=o_P(dL)$.
   Since weights are bounded above and away from zero this implies
   $$
    \sum_{\rm short}|Z_I^2-L|=o_P(dL),\qquad N_j=S_j+o_P(1).
   $$
3. Pair consecutive shorts disjointly within each run. By the
   [touching-pair estimate](../lean/Penalised/FastPair.lean) the sum of
   $Z_I^2+Z_J^2$ over these pairs is at most $L$ times their number
   plus $o_P(dL)$. By step 2 it equals twice that leading term up to
   $o_P(dL)$. Thus there are $o_P(d)$ pairs and at most three times
   as many shorts in runs of length at least two.
4. All but $o_P(d)$ long bins lie on slopes and have lengths in
   $[c_0 h,C_0 h]$ for suitable fixed positive constants. Here is a
   direct check. Set $s=(f'^2/(6f))^{1/3}$ and $r_I=d\int_I s$ for
   long bins within one piece. On a slope the largest such length
   tends to zero since $B_0=O_P(1)$ and each cell gap is bounded
   below by a constant times its cubed length (curvature and slope
   lower bounds). Likewise each sloping portion of a junction bin
   has vanishing length by restricting the constant approximation
   to that portion. Shorts cover $O_P(L^{-6})$ length. Taylor
   expansion on each slope gives the bin contribution to $B_0$ as
   $(1+o_P(1))r_I^3/(2d)$ uniformly, by the variance $|I|^2/12$
   of the coordinate on the interval. Flats have $r_I=0$.
   Omitting finitely many junction bins, $\sum r_I/d\to T_0$,
   $\sum 1/d\to T_0$ and $\sum r_I^3/d\le T_0+o_P(1)$.
   Hence $\sum (r_I-1)^2(r_I+2)=o_P(d)$, proving the claim.

Consequently, apart from $o_P(d)$ exceptions, each short is a single
insertion between two regular long bins as in step 4. Call such an
interface marked. We will count marks, ignoring boundary shorts and
interfaces incident to exceptional bins or crossing piece boundaries.
All discarded shorts together number $o_P(d)$.

## 2. Local experiments that hold for selected blocks

Fix an integer $k\ge2$. Use deterministic tiles of width $h$ with
enlargements by a fixed multiple depending on $k,c_0,C_0$ so that
any $k$ consecutive regular longs with intervening single insertions,
starting in the tile, fit with room to spare. Ignore enlargements
crossing a piece boundary, costing $O_k(1)$ regular starts. Each
tile contains at most $1+1/c_0$ regular starts. It therefore suffices
to have a failure probability $o(1)$ uniformly for each deterministic
enlargement. Indeed Markov's inequality gives $o_P(d)$ starts in
failed tiles. No independence across tiles or conditioning on the
selected starts is needed.

Use units $h$ from the left edge of the enlarged interval, with
$f_0,f'_0$ evaluated there. Put $a=|f'_0|/\sqrt{f_0}$, bounded above
and away from zero, and $q=w/h=e^{-L/2}L^{-1/3}$. After subtracting
terms independent of the partition of any given subinterval and
dividing by $f_0^\alpha$, the contribution per bin is uniformly
$$
 J(x,y)-\lambda+o_P(1),\qquad
 J(x,y)=\frac{(Y(y)-Y(x))^2}{y-x},\qquad
 Y(t)=a\sqrt L\,t^2/2+W(t).
$$
Here $W$ is standard Brownian motion in local units. This is the
[empirical coupling](critical-extremes.md#5-empirical-transfer)
on a bounded interval, absorbing the sign into $W$. In particular
the error in each standardised increment is
$O_P(\log n/\sqrt{nw}+\sqrt h+h\sqrt L+\sqrt L h^\eta)=o_P(L^{-1/2})$,
and the maximum absolute increment after standardisation is
$O_P(\sqrt L)$. The height error from $f_0$ is $o_P(1/L)$, so the
cubic Taylor remainder and the change of the penalty are $o_P(1)$.
All bounds are uniform over tile indices by the fixed regularity
constants. A separate coupling per tile suffices since a local
violation can be defined by existence of a bad configuration on that
tile. Equivalently, use a single KMT coupling and count failed tiles
on its extension. All local replacements of a bounded number of bins
can gain at most a fixed constant, by global one-unit optimality.

Collapse each intervening short to its left endpoint $t_i$. The
resulting long skeleton has cuts $t_0<\cdots<t_k$, with spacings in
$[c_0,2C_0]$. Write $G(t)=\sum_{i=1}^k J(t_{i-1},t_i)$.
Up to the common long penalty, the local objective becomes
$$
 G(t)+\sum_{i\text{ marked}}(Z_W(t_i,t_i+u_i)^2-\lambda)+o_P(1),
 \qquad Z_W(x,y)=\frac{W(y)-W(x)}{\sqrt{y-x}},
 \quad q\le u_i\le L^{-6}.                                      \tag{1}
$$
The bound also holds for the replacements below, with skeleton
spacings bounded below by $c_0/3$. Indeed displacing a long endpoint
by at most $L^{-6}$ costs $o_P(1)$ by Brownian continuity with
modulus $O_P(\sqrt{L^{-6}\log L})$ at that scale, and the standardised
short signal is $O(\sqrt{L L^{-6}})$. The full short scan has squared
maximum at most $L+C\log L$ with probability tending to one by
[(2) of the scan estimates](critical-extremes.md#1-continuous-scan-estimates)
with any sufficiently large $C$.

## 3. Below the correction every regular interface wants a mark

Suppose $\lambda\le L+(5/3-\epsilon)\log L$ eventually with
$\epsilon>0$. Use $k=2$. On every grid cell of length $1/L$
contained in the enlargement, scan lengths $[q,2q]$ with both
endpoints in the cell. The probability a particular cell misses
squared level $u^2=L+(5/3-\epsilon/2)\log L$ is at most
$$
 \exp\{-c(Lq)^{-1}u^3 e^{-u^2/2}\}\le \exp(-c' L^{\epsilon/4})
$$
by [(3) of the scan estimates](critical-extremes.md#1-continuous-scan-estimates).
This beats the $O(L)$ cells. Uniformly moving a regular interior
cut by at most $2/L$ changes $G$ by $O_P(1+\sqrt{\log L})$,
by the Brownian modulus on the enlargement and the bounded inverse
spacings. At an unmarked cut choose a full nearby cell and insert
its winning interval. Formula (1) gives a gain tending to infinity
uniformly, contradicting near optimality. Thus only $o_P(d)$
regular interfaces are unmarked.

## 4. Above the correction a block cannot carry many marks

Suppose $\lambda\ge L+(5/3+\epsilon)\log L$ eventually.
We prove that for some integer $m=m(\epsilon)$ **independent of $k$**,
a deterministic enlargement with probability tending to one contains
no eligible block with $m$ or more internal marks.
Constants in the proof can depend on fixed $k$. A block is eligible
if its physical long bins are regular, its internal gaps are empty
or single shorts, and no admissible replacement with the same two
exterior endpoints improves the original objective by more than one.

### 4.1 Separate the two sources of randomness

We may test necessary conditions using $W$ for $G$ and an independent
Brownian motion $U$ for the squared marks, with additive slack bounded
by a fixed constant. To see this, interpolate $W=P+E$ on a regular
mesh of spacing comparable to $L^{-3}$, with $P$ piecewise linear.
The bridges $E$ are independent of $P$. With independent copies
$P',E'$ also independent of the original, the motions $P+E'$ and
$P'+E$ are independent. Replacing the long motion by the former
changes its path by $O_P(L^{-3/2}\sqrt{\log L})$ uniformly, hence
changes $G$ by $o_P(1)$. Replacing the short motion by the latter
changes standardised short increments by at most
$L^{-3}(\operatorname{Lip}P+\operatorname{Lip}P')
=O_P(L^{-3/2}\sqrt{\log L})$.
Thus all short squared increments change by $o_P(1)$ too. Rename
the two new motions $W,U$. These comparisons hold simultaneously,
including for the competitors, regardless of how the block is picked.

### 4.2 The skeleton is near equal spacing inside its own endpoints

Delete all marks and space the $k$ long bins equally between the actual
endpoints, writing $t^*$ for this skeleton. Each mark contributes at
most $C\log L$ by the scan upper bound. Hence
$$
 G(t^*)-G(t)\le C_k\log L.                                      \tag{2}
$$
Deleting just mark $i$ and allowing that cut alone to move by any
$|v|\le c_0/4$, keeping other marks and cuts fixed, also gives
$$
 Z_U(t_i,t_i+u_i)^2\ge\lambda-C_k,\qquad
 G(t+v e_i)-G(t)\le C_k\log L.                                 \tag{3}
$$
The first inequality uses $v=0$. All replacements are feasible for
large $L$, since the other short lengths are at most $L^{-6}$.

Use $r_i=t_i-t_{i-1}$. The exact expansion is
$$
 G(t)=a^2L\left(\int_{t_0}^{t_k}x^2\,dx-\sum_i r_i^3/12\right)
 +a\sqrt L\sum_i(t_i+t_{i-1})(W(t_i)-W(t_{i-1}))
 +\sum_i Z_W(t_{i-1},t_i)^2 .                                  \tag{4}
$$
On the spacings in question the deterministic loss from equal spacing
is at least $c_k L D^2$ for $D=\max_i |t_i-t_i^*|$. This follows by
strong convexity of the cube there and Cauchy–Schwarz on partial sums.
With probability tending to one, $\|W\|_\infty\le C_k\sqrt{\log L}$
and increments over distances $v$ are bounded by
$C_k\sqrt{(|v|+L^{-1})\log L}$. Reflection on overlapping intervals
at dyadic scales down to $1/L$ gives these bounds by a union bound.
Hence (2) implies
$$
 c_k LD^2\le C_k\left(\sqrt{L(D+L^{-1})\log L}+\log L\right),
 \qquad D\le C'_k R,\quad R=(\log L/L)^{1/3}.                  \tag{5}
$$
Crucially the equal spacing here is relative to two arbitrary endpoints.
There is no prescribed global lattice.

### 4.3 A marked cut must be near a Brownian extremum

Put $b=L^{-1/3}(\log L)^{-2}$. At a marked cut the deterministic
change in (4) under $|v|\le b$ is bounded by
$C_k L(R b+b^2)$ since its two adjacent spacings differ by $O_k(R)$.
The cross term changes by
$$
 -a\sqrt L(t_{i+1}-t_{i-1})(W(t_i+v)-W(t_i))
 +a\sqrt L\,v(W(t_{i+1})-W(t_{i-1})).
$$
The final sum in (4) is $O_k(\log L)$ on the stated good event.
The coefficient of the Brownian increment has magnitude at least
$c\sqrt L$. From (3) we conclude
$$
 W(t_i)-W(t_i+v)\le
 C_k\{(\log L)/\sqrt L+\sqrt L(R b+b^2)+b\sqrt{\log L}\}.
                                                                    \tag{6}
$$
For the probability bound we need the drop at the much smaller
$1/\sqrt L$ scale. Retain the **linear dependence on distance**
in this inequality. With $A_k=C_k(\log L)/\sqrt L$ and
$H_k=C_k(\sqrt L(R+b)+\sqrt{\log L})$ the same calculation gives
$$
 W(t_i)-W(t_i+v)\le A_k+H_k |v|\quad(|v|\le b),\qquad
 H_k\sqrt b=O_k(1).                                            \tag{7}
$$
Round $t_i$ down to a grid point $z$ of spacing $1/L$.
By the same modulus bound, (7) implies
$$
 W(z)-W(z\pm v)\le 2A_k+H_k v\quad(0\le v\le b/2)
                                                                    \tag{8}
$$
after increasing $C_k$ if necessary. Only interior grid points with
room for this test need be considered.

For a fixed $z$ the two sides are independent. Each has probability
at most $C_k A_k/\sqrt b$ by Brownian scaling and reflection with
drift. Explicitly, for a standard motion $B$ the probability that
$\sup_{0\le t\le1}(B(t)-u t)\le x$ equals
$\Phi(x+u)-e^{-2ux}\Phi(u-x)$ for $x,u\ge0$. It vanishes at zero
and has uniformly bounded derivative in $x$ for bounded $u$.
Thus (8) costs at most
$$
 C_k L^{-2/3}(\log L)^4.                                       \tag{9}
$$

### 4.4 Count possibilities for many simultaneous marks

By (3), at $z$ there must also be a scan exceedance for $U$ in
$[z,z+2/L]$ at squared level $L+(5/3+\epsilon/2)\log L$ for large
$L$. The upper scan bound gives probability at most
$$
 C (Lq)^{-1} L^{3/2} e^{-L/2} L^{-5/6-\epsilon/4}
 = C L^{-\epsilon/4}.                                          \tag{10}
$$
This event is independent of (8). For distinct marked grid points
in the block the joint tests are independent too, because they use
increments on disjoint neighbourhoods separated by at least $c_0/2$.
We bound unconditional probabilities of these necessary tests, without
conditioning on a good event, a selected block or rounded endpoints.

Round the two exterior endpoints on a grid of step $R$. There are
$O_k(R^{-2})$ pairs on the enlargement. For fixed rounded endpoints
and fixed marked indices, (5) leaves at most $C_k LR$ possibilities
for **each marked grid point**. No enumeration of unmarked cuts is
needed. Restrict the tuples to the separated ones above. By (9)–(10)
and a union bound, the probability of $m$ or more marks on the good
event is bounded by
$$
 C_{k,m} R^{-2}
 \left[LR\,L^{-2/3}(\log L)^4 L^{-\epsilon/4}\right]^m
 \le C_{k,m} L^{2/3-m\epsilon/4}(\log L)^{13m/3}.
$$
Choose any integer $m>8/(3\epsilon)$. The bound tends to zero for
every fixed $k\ge m+1$. The $L^{2/3}$ endpoint cost is paid once
per block. The $L^{2/3}$ choices per marked location cancel against
the two-sided Brownian test. Using the scan alone would miss this
cancellation.

## 5. From blocks to loss

Break the ordered long bins into regular runs at all exceptions in
Section 1, including multiple shorts and changes of piece. There are
$o_P(d)+O(1)$ breaks. For fixed $k$ cut each run into disjoint full
blocks of $k$ longs and a leftover of fewer than $k$. Leftovers and
their interfaces cost $o_P(d)$. Failed tiles cost $o_P(d)$ marks for
this fixed $k$. In the upper regime each remaining block has at most
$m-1$ internal marks and at most one outgoing mark. Thus for each
fixed $k>m$,
$$
 S_0\le (m/k) U_0+o_P(1).
$$
Taking $k$ arbitrarily large proves $S_0\to0$. In the lower regime
Section 3 gives one mark per long apart from $o_P(d)$ exceptions.
Pair each mark with its preceding long. The sums of the differences
of their weights are $O(1)$ by Lipschitz continuity of $f^j$ and
disjointness. Hence $S_j=U_j+o_P(1)$ below and $S_j=o_P(1)$ above.

Finally $d^2 D_\gamma=B_\gamma+N_\gamma+o_P(1)$ by the
[relative-count sandwich](../lean/Penalised/FastSubRisk.lean),
since $N_\gamma=O_P(1)$. This proves the table. Light mixing gives
the same probability limit by the bounds in
[FastHalf](../lean/Penalised/FastHalf.lean). The price ratio eventually
lies in $[3/4,2]$, so the existing price-band mean-absolute theorems
[used for fixed subcritical prices](../lean/Penalised/FastSubMean.lean)
apply directly to these probability limits. This step does not require
an expectation estimate on the number of failed tiles.

## Scope of the fixed-block proof

The logarithmic coefficient comes from a continuous two-endpoint scan.
A grid with mesh comparable to $w$ changes that scan. The empirical
coupling here requires $nw/(\log n)^3\to\infty$, which includes
$w=K n^{-\beta}$ for fixed $K>0$ and $1/3<\beta<1$. The argument
does not give a tight global centring, a mixture law, or an optimal
finite-sample penalty. In particular the entropy bound in Section 4.4
spends a fixed positive fraction of $\log L$.

## 6. Refinement to a log-log window

Here is a stronger version of the two conclusions. Write $l=\log L$,
$B_L=L+(5/3)l$. For any fixed $\xi>0$, the same lower and upper
rows, respectively, hold if eventually
$$
 \lambda\le B_L-(4+\xi)\log l,\qquad\text{or}\qquad
 \lambda\ge B_L+(22+\xi)\log l.                               \tag{11}
$$
The constants 4 and 22 are sufficient bounds from the proof.
We retain $\lambda/L\to1$. In the upper proof we may restrict to
$\lambda\le L+3l$ since Section 4 covers the complementary subsequence.

**Lower side.** In Section 3 use cells of length $1/(Ll)$ and squared
level $B_L-(4+\xi/2)\log l$. The miss probability is now at most
$\exp(-c l^{1+\xi/4})$, still summable over the $O(Ll)$ cells in
the sense that their total failure probability tends to zero.
Moving by two cell lengths changes the long score by $O_P(1)$
uniformly by the modulus at this finer scale. The gain diverges.

**Upper side, exceptional counts.** Put
$e=\sqrt{l/L}+\sqrt{\log n/(nw)}=o(1/l)$.
We need $o_P(d/l)$ exceptional bins in Section 1. Here are the rates
without a quantitative transfer theorem. The single and pair upper
bounds have threshold $L(1+O(e))$ and excess $O_P(d)$, and the long
noise is $O_P(e)$ in scaled units. At $|\lambda/L-1|\le 3l/L$
the rate in the score expansion and the price-one competitor
[Model.fixed_competitor](../lean/Penalised/FastAbove.lean) give
$$
 B_\alpha+U_\alpha+S_\alpha-N_\alpha
 \le 3T_\alpha/2+O_P(e),\qquad
 S_\alpha-N_\alpha\ge -O_P(e).
$$
Indeed the size terms are bounded in probability by Section 1.

Use the weighted version of the cubic argument. Each sloping portion
of a bin has length $O_P(h^{2/3})$ uniformly, by $B_\alpha=O_P(1)$
and the curvature lower bound. On the long nonjunction bins,
$$
 \frac1d\sum v_{\alpha,I}r_I=T_\alpha+O_P(e),\qquad
 B_\alpha\ge\frac1{2d}\sum v_{\alpha,I}r_I^3-O_P(e).
$$
For the first relation the omitted sloping mass is
$O_P(L^{-6}+h^{2/3})$ and replacing $f^\alpha$ by its bin weight
costs $O_P(h^{2/3})$. For the second, expanding the Jensen gap about
the bin mean gives leading term
$\bar f_I^{\alpha-1}f'(x_I)^2|I|^3/12$ before scaling, with relative
error $O(|I|^{\min(1,\eta)})$ on slopes, for any $x_I\in I$.
The same relative estimate holds for replacing the slope factor by
its integral version in $r_I^3$. The errors sum to $o_P(e)$ since
$B_\alpha=O_P(1)$ and $h$ decays faster than any inverse power of $L$.
Flats contribute zero to both sums.

Consequently
$$
 B_\alpha+U_\alpha\ge 3T_\alpha/2+
 \frac1{2d}\sum v_{\alpha,I}(r_I-1)^2(r_I+2)-O_P(e).
$$
The last nonnegative sum divided by $d$ is $O_P(e)$ and
$S_\alpha-N_\alpha=O_P(e)$. Repeating steps 2–4 of Section 1 gives
$O_P(de)$ irregular longs and shorts in multiple runs, as needed.

**Growing blocks and local approximation.** Take $k=\lceil l\rceil$.
Use deterministic tiles of length $kh$ with enlargements of length
$O(kh)$. Each meets $O(k)$ regular starts, so an $o(1)$ failure
probability per tile still discards $o_P(d)$ regular starts. For the
block count one may also charge a failed tile only $O(1)$ disjoint
full blocks starting there, by their minimum length $kc_0h$.

In local units the domain now has length $O(l)$. We only compare
long lengths in a fixed compact subset of $(0,\infty)$ and short
lengths in $[q,L^{-6}]$. The uniform Gaussian approximation in
Section 2 still costs $o_P(1)$ **per bin**. For clarity, in the
empirical coupling the bridge, volatility and trend errors are
bounded in probability by
$$
 C\big(\sqrt h+lh\sqrt L+\sqrt L\,l^{1+\eta}h^\eta\big)
$$
for these lengths. The volatility estimate follows from the same
dyadic reflection bound as in the local calculation with
$O(l/q)$ blocks. The KMT error is $O_P(\log n/\sqrt{nw})$ on shorts
and $O_P(\log n/\sqrt{nh})$ on longs. Standardised increments
including signal are $O_P(\sqrt L)$ on shorts and $O_P(l\sqrt L)$
on longs. Thus the square errors are $o_P(1)$ in both cases.
The height errors from $f_0$ are $o_P(1/L)$ on shorts and
$O_P(lh)$ on longs, which also suffices for the cubic and penalty
errors. The bridge splitting and endpoint collapse retain $o_P(1)$
per bin, since the extra factors of $l$ in the signal and in
the size of the domain leave their negative powers of $L$ intact.
For (2) spend $O(k)$ total error. For (3) cancel the unchanged bins
**before** approximating, so only two longs and one mark are involved.
In particular the first inequality of (3) loses only $O(1)$.

**Tracking constants in the location test.** With probability tending
to one the full scan squared is at most $L+C l$ for fixed large $C$,
by the $O(l)$ domain version of the scan bound. The modulus used
in Section 4.2 holds with fixed constant for distances up to $O(k)$
and bound $C\sqrt{(|v|+L^{-1})l}$ by the same dyadic argument.
For equal spacing between actual endpoints, strong convexity gives
loss at least $cLD^2/k$. Comparing the cross terms in (4), each
coefficient is $O(k)$, its change is $O(D)$, and each long Brownian
increment is $O(\sqrt l)$. Hence
$$
 cLD^2/k\le C\left[
 k^2\sqrt{L(D+L^{-1})l}+k\sqrt{Ll}\,D+kl\right].
$$
If $D\ge L^{-1}$ the three terms separately give upper bounds
of orders $k^2(l/L)^{1/3}$, $k^2\sqrt{l/L}$ and $k\sqrt{l/L}$
when dominant. Thus we may take $R=L^{-1/3}l^3$ in (5) with a
fixed multiplicative constant. For one cut the exact difference
in (4) involves only the two adjacent increments. The bound (7)
therefore holds with $A=C l/\sqrt L$,
$H=C(\sqrt L(R+b)+\sqrt l)$ and $b=L^{-1/3}l^{-6}$, all constants
independent of $k$. Again $H\sqrt b=O(1)$.

The two-sided probability in (9) becomes $O(L^{-2/3}l^8)$.
The independent scan probability is $O(l^{-11-\xi/2})$ by (11)
and the bounded slack in (3). There are $O(LR)$ choices per marked
index after rounding the two exterior endpoints. For any fixed
$0<\rho<1$ take $m=\lceil\rho k\rceil$. The resulting probability
bound on the good event is
$$
 C(k/R)^2\,2^k
 \left[C LR\,L^{-2/3}l^8 l^{-11-\xi/2}\right]^m
 \le C(k/R)^2\,2^k(C l^{-\xi/2})^m=o(1).
$$
Indeed the positive logarithmic costs are $O(l)$ and the negative
one is of order $l\log l$. The constants raised to $m$ are uniform.
There are $o_P(d/k)$ breaks, so leftovers cost $o_P(d)$ bins and
block boundaries cost $O_P(d/k)$. Section 5 now gives
$S_0\le\rho U_0+o_P(1)$ for every fixed $\rho>0$, proving (11).
