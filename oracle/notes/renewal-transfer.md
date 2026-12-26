# A joint range below the second grid transition

**Update.** [One-cell moves](intermediate-transfer.md) extend the lower end of this range to $n^{3/2}(\log n)^{18}$.

**Paper proof, no Lean formalization.** Both AI referees
([A](../reviews/renewal-transfer-a.md), [B](../reviews/renewal-transfer-b.md))
accepted this argument conditional on the cited inputs. Their clarification
of the interval in section 1c is incorporated. This uses [RF](renewal-fifth.md) and the
crossing and block arguments in [GP](grid-phase.md), sections 5–7.
The point is to keep a *positive proportion* of the rank words,
on each of which we work with a nearly optimal fixed-end path.
All constants below can depend on the fixed linear density.

**Claim.** For $f(x)=1+s(x-1/2)$ with $0<s<2$, along every deterministic
sequence $n^{199/100}\le G=o(n^2)$, with probability tending to one
$$
m_G^-\ge c_f n^{4/15}G^{1/5}.
$$
Thus $\mathbb E m_G^-\asymp n^{4/15}G^{1/5}$ by
[normal grid count, Corollary 3](normal-grid-count.md).
This extends the lower bound into a joint range. The exponent 1.99
is chosen for slack. No limiting constant is claimed.

Write $P=n^{1/500}$, $M=\lceil P^6\rceil$, $d=G/n^2$. Throughout
$z\asymp d$, $H=z^{-2/5}$, $h=\sqrt H\to\infty$ with $h\le C P$.
Use $P$ only as a scale, not for the fitted curve.

## 1. A finite renewal word

Consider $M$ iid Borel gaps. With probability at least $0.8$ for large
$n$, the following holds. The full rank span is at most $P^{13}$,
and the middle half contains a gap of length at least $P^{11.5}$.
On **every** contiguous subword of at least $0.9M$ gaps, consider
integer paths as in RF, with an arbitrary prescribed total displacement.
Suppose a path satisfies

1. its cost is within $P^{-11}$ of the prescribed-total primary minimum,
2. it has no two consecutive edges of equal slope.

Then it uses at least $c M/h$ edges. We do not require a random
incoming phase. The constants and probability bounds below work for
each deterministic $z\asymp d$, without a simultaneous claim in $z$.

The rank span restriction fails with probability $O(M P^{-13/2})$
by truncation. Absence of the middle gap has probability at most
$\exp(-c M P^{-11.5/2})$. These estimates use the Borel tail.

### 1a. Many good phases for every starting tilt

Use the exceptional set $E_H$ of RF (7). It can be taken to be a
union of $O(H)$ intervals. Indeed $\sum_D Q_D^2=O(H)$ and the
weighted sum for small indices changes only at $O(\sum_{l\le h} l)$
endpoints. Enlarge the intervals by $H^{-2}$ on each side, so the
total measure is at most $0.02$ for large $H$.

The law of $K$ has a component of mass at least $c\sqrt z$ uniform
on $\lfloor1/z\rfloor$ consecutive integers starting at $\lceil1/z\rceil$,
since each such mass is at least $c z^{3/2}$. On this component
$zK$ modulo one has interval discrepancy $O(z)$, uniformly under
translation, by spacing. In $r=\lceil P^3\rceil$ independent steps
the probability of no such component is at most $\exp(-c r\sqrt z)$.
Condition on the component indicators and the other steps, leaving
one uniform choice. Consequently from any past the chance of landing
in the enlarged exceptional set after $r$ steps is at most
$0.02+O(Hz)+\exp(-c r\sqrt z)<0.04$.

Apply this along each residue class of the gap index modulo $r$,
ignoring its first observation. By the bounded martingale difference
inequality the fraction in the enlarged set exceeds $0.08$ with
probability at most $\exp(-c M/r)$ per class for large $P$.
Take a union over the classes and an $H^{-2}$ net of initial phases.
Absorbing the omitted indices, with probability tending to one,
**for every $U$**, at most $0.1M$ of the returns $T_l$ have
$U-zT_l\bmod1\in E_H$. Translating the origin to a subword just
changes $U$. This argument also covers rational $z$.

### 1b. Near optimality with a prescribed total

Use local ranks starting at zero in the subword, of rank span $T$.
Normalize the prescribed total $A$ to $0\le A<T$ by shifting all
slopes by the same integer. By telescoping in GP (1) this preserves
cost differences. Use tilt $U=A/T+zT/2$. Even with the imposed total,
the cost above the *free* minimum is at most
$$
P^{-11}+(M^2/4+M/2)/P^{11.5}=O(P^{1/2}).
$$
Indeed freely round the optimal increments and put the total correction
on the largest gap as in GP section 2. The middle gap is contained in
every such subword and is forced in the free problem.

On edges of length $k\ge2A_0H$, where $A_0>2$ is the RF distance
constant, call the rounding poor if
$|\alpha-(U-z(i+j)/2)|>1/H$.
Rounding each such increment on the same path in the free problem saves at least
$k/H^2-1/(4k)\ge k/(2H^2)$ in the free problem. Summing over
poor edges gives total rank length $O(H^2P^{1/2})=O(P^{4.5})=o(M)$.
They therefore contain only $o(M)$ interior returns.

### 1c. Survival estimate for approximate paths

The merge condition is now $0<\alpha-\alpha'<2z(k+l)$. Indeed
a negative difference has magnitude at least $1/(kl)$ and merging
saves at least $z$ by RF section 1. A difference at least $2z(k+l)$
saves at least $2z^2 kl(k+l)$, which exceeds $P^{-11}$. Equal slopes
were excluded. Thus RF (5)–(6) hold with twice the transition constant.
There are still polynomially many first increments. The primary
objective in GP (1) at fixed total, omitting the tilt term, is
$\sum m^2/k+z\sum(i+j)m$. Comparing to the single edge and using
$\sum |m|\le\sqrt{T\sum m^2/k}$ gives $\sum|m|=O(T^2)$.

For a deterministic path declare a return usable if both distances
are at least $A_0H$ and either $k>2/(zH)$ or the slope satisfies
the first bound of RF (7) for every translate of the test interval
and the second for the fixed difference interval
$\|l\alpha\|_{\mathbb Z}\le B/h$. This
depends only on the path and the current return. In the latter case
the split test in RF section 4 gives a saving bounded below by
$c zk/h\ge c h^{-4}$, since the error in (3) is between $B/h$ and
$2B/h$ and we choose $A_0(A_0-1)>4B$. In the former case the width
$w=zr(k-r)$ at the current return (here $r$ is its distance from the
left end) is above $A_0$. Enlarge $A_0$ to exceed 4 and choose an
integer giving error in $[1,2]$. The saving is at least $zk/2$.
These improvements all exceed $P^{-11}$ for large $P$.

For the original word, the crowding argument of RF section 5 gives
with probability at least $0.97$ at most $0.1M$ crowded returns by
increasing its crowding constant. If the candidate has at most
$\delta M/h$ edges, the returns within $A_0 H$ of its knots, except
crowded ones, cost at most $0.1M$ for small enough $\delta$. At every
remaining return outside the bad phases and poor edges, either the
long-edge shortcut applies or the slope is within $2/H$ of the local
phase, so RF (7) applies. Thus at least $M/2$ returns are usable.

Apply RF sections 4–5 to each possible subword start index, using the
fresh renewal process after that index, with no restriction on the
number of subsequent returns in the path sum. The level budget (4)
for the whole word holds for all the subwords. For $L=JH$ its right
side is at most $C M/(h\sqrt J)$ with probability at least $0.97$
by Markov with an absolute enlarged $C$. These are deterministic tests for each enumerated path. The return-weight sum times
the bridge survival bound with at least $M/2$ usable returns is at most
$$
P^{C'}\exp\left\{(M/h)(-c_5+C''/\sqrt J+C'''\delta(1+\log J))\right\}.
$$
This absorbs all choices of subword start and first edge. Take $J$
large and then $\delta$ small. Since $M/h\gtrsim P^5$, the bound
vanishes. Only the path constraints of this subsection enter the
union, so no conditioning on the empirical phase bound or the forced
gap is involved. This proves the finite word assertion.

## 2. Finding enough words in the physical grid

Use $y=nF(x)$ and $T_0=n^{1/3}$. The crossing mass and energy inputs
of GP section 5 apply since $G\gg n^{2/3}$. The total number of
crossings divided by $T_0^2$ tends in probability to the strictly
positive $\kappa\int(fs)^{1/3}$. Take the blocks of GP section 6 with
$b=\lceil P^{38}\rceil$ and $\rho=1/b$ as oscillation tolerance and
level mesh. Fix the energy cutoff $\Lambda T_0$ first as in [BL](borel-law.md), then
let $\Lambda$ tend to infinity. The same estimates hold since
$\log n\ll b\ll T_0$ and
$$
T_0 b^4=o(T_0^2),\qquad
J_{\rm act}=O_P(1+T_0^2\sqrt{\log n/b}),\qquad
M J_{\rm act}\log n=o_P(T_0^2).
$$
Here $J_{\rm act}$ counts active good blocks. The first estimate
pays for all crossings in bad blocks. The third pays for incomplete
words, dirty ranks and edges of blocks as in GP section 6.
Removing words touching a crossing in or at a bin higher than
$2\sup f$ costs $O_P(MT_0)=o_P(T_0^2)$ crossing gaps by GP section 7.

Use the deterministic $z=ds/f(x_0)^3$ with $x_0$ the left location
of each block. Call a word good if it satisfies section 1 and has
a gap larger than $C_f P^5$ in both its first and last
$\lfloor M/25\rfloor$ gaps. Choose $C_f$ so $C_fs/(2\sup f)^3>2$.
The two new requirements fail with probability at most
$2\exp(-c_f M/P^{5/2})$ by the Borel tail. Thus a fresh iid word is
good with probability at least $0.75$ for large $n$.

Apply the prefix Hoeffding argument of GP section 6 to the single
indicator of this event for each deterministic block and level. The
indicator may depend on $n$ and the block, but successive disjoint
words of length $M$ still give iid indicators before the stopping
and sample conditioning. There are polynomially many prefixes,
blocks and levels. Even using the loose prefix error
$C\sqrt{(h_I+1)\log n}$ for a block with $h_I$ returns, the total
error measured in gaps is
$$
O_P(M\sqrt{J_{\rm act}\log n\,(T_0^2+J_{\rm act})})=o_P(T_0^2)
$$
since $P^6 P^{-38/4}\sqrt[4]{(\log n)^3}\to0$.
Consequently with high probability at least $c_f T_0^2/M$ clean,
good words remain. This uses only the proportion of good words.
It does not require convergence of empirical laws on growing alphabets.

## 3. Physical approximation at the required precision

As in GP section 7 a gap $K>C_f P^5$ forces both endpoints in a clean
word. The same split test works since $G/n^2\ge P^{-5}$ and the grid
move in $y$ is $O(n/G)=o(\rho)$. Retain from the left endpoint of
the first such gap to the right endpoint of the last. At least
$0.9M$ consecutive gaps remain. Let $T\le P^{13}$ and $L$ be the
retained rank span and grid width, $B=\lfloor L/T\rfloor$ and
$A=L-BT$. Both ends are actual knots.

The $y$ span is $T+O(\rho)$ and the density varies by $O(b/n)$
inside the block. Thus
$$
B=\frac G{nf(x_0)}(1+O(\rho/T+b/n+n/G)),\qquad
|z_B-z|=O(\rho/T+b/n+n/G),\quad z_B=nsB^3/G^2.
$$
In particular $B\gtrsim P^{495}$. At fixed total $A$, the exact and
primary objectives, up to positive scaling and common terms, are
$$
\sum\frac{m^2}{k+m/B}+z_B\sum (i+j)m,\qquad
\sum\frac{m^2}{k}+z\sum (i+j)m.
$$
Compare each optimizer with the one-edge path. For the exact problem
$\sum(k+m/B)=L/B\le 2T$. Weighted Cauchy–Schwarz gives
$(\sum|m|)^2\le2T\sum m^2/(k+m/B)$. Since the linear term is bounded
by $C T\sum|m|$ in absolute value and the one-edge cost is $O(T^2)$,
we get $\sum|m|\le CT^2$ for both optimizers, including the unrestricted
integer primary optimizer at that total.

Every primary competitor under this last bound is feasible on the
physical grid. Indeed $Bk+m>0$, and its knots differ from the chord
in grid indices by $O(T^2)$. In $y$ the deviation from interpolation
is $O(T^2 n/G+T^2/n)=o(\rho)$ by bounded curvature of $F$. The
interpolated positions differ by at most $2\rho$ from nominal times,
within the clean margin $5\rho$. Conversely all actual knots in the
span are clean returns. There are no interior empty bins.

On this candidate set the absolute difference of the two objectives
is bounded by
$$
C\{T^6/B+T^3(\rho/T+b/n+n/G)\}=O(P^{-12}).
$$
For the first term use $|m|/B\le k/2$ and sum $2|m|^3/(Bk^2)$.
Thus the actual path has primary excess at most $P^{-11}$ for large
$n$. Equal adjacent slopes would mean equal physical heights, impossible
in a least-count optimum. Section 1 applies, giving at least $cM/h$
occupied bins per retained span. The spans have disjoint interiors
and actual knots at both ends. Summing gives
$$
m_G^-\gtrsim T_0^2 d^{1/5}=n^{4/15}G^{1/5}.
$$
This completes the draft argument. $\square$
