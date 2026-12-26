# The fifth power in the Borel renewal problem

**Paper proof, no Lean formalization.** Two independent AI reviews
([A](../reviews/renewal-fifth-a.md), [B](../reviews/renewal-fifth-b.md))
accepted the bounds. The two clarifications have been incorporated. See [Poisson transition](poisson-transition.md)
for the model. We combine the rational transition count of
[normal grid count](normal-grid-count.md) with repeated split tests
as in [fine grid counts](fine-grid-counts.md). Here the renewal
structure lets us test directly on integer ranks.

Let $T_0=0,T_i=K_1+\cdots+K_i$ for iid Borel(1) gaps. The gap and
return probabilities are
$$
p_r=e^{-r}r^{r-1}/r!\asymp r^{-3/2},\qquad
u_r=e^{-r}r^r/r!\asymp r^{-1/2}\quad (r\ge1).
$$
Take one independent uniform phase $U\in[0,1)$. Select a subsequence
of returns from 0 through $T_M$ including both ends. An edge $i,j$
of length $k=j-i$ and integer increment $m$ costs
$$
z^2 k^3/12+(m-Uk+zk(i+j)/2)^2/k.
$$
The total increment is free. Minimize the sum and take the fewest
edges among minimizers. Write $D_M$ for this count and
$q(z)=\lim_M\mathbb E D_M/M$. The limit exists by the forced-gap
argument of the return note.

**Theorem.** There are absolute positive constants with
$$
c z^{1/5}\le q(z)\le C z^{1/5}\qquad(0<z\le1).
$$
The same bounds apply to the secondary convention of
[grid phase](grid-phase.md), section 4, for irrational $z$. They give
neither a sharp constant nor a uniform transfer to sample grids.

Set $H=z^{-2/5}$, $h=\sqrt H=z^{-1/5}$. We take $M\to\infty$ at
fixed $z$. It suffices to treat large $H$. On the remaining compact
range use $D_M\le M$ and the positive frequency of elementary gaps
$K>1/z$ which force their own edges by (3) below.

## 1. Deterministic constraints

Write $\alpha=m/k$ for the slope of an edge. Free rounding gives
$$
|\alpha-(U-z(i+j)/2)|\le 1/(2k).                         \tag{1}
$$
For consecutive edges of lengths $k,l$ and slopes $\alpha,\alpha'$,
comparison with their merger at the same total increment gives
$$
0<\alpha-\alpha'<z(k+l).                                \tag{2}
$$
The cost difference is $kl/(k+l)$ times
$(\alpha'-\alpha)(\alpha'-\alpha+z(k+l))$. Equality permits a merge.
For the secondary rule the upper equality is impossible at irrational
$z$ and the lower one preserves all moments.

An interior return at distance $r$ from the left end admits a strict
improvement whenever an integer $a$ satisfies
$$
0<a-\alpha r<zr(k-r).                                    \tag{3}
$$
Indeed the cost difference for increments $a,m-a$ is $k/[r(k-r)]$
times $(a-\alpha r)(a-\alpha r-zr(k-r))$. Width above one suffices.

## 2. How many candidate chains?

For $L\ge1$ assign a transition $k,l$ the least integer $b\ge0$
with $k+l\le 2^b L$. The sum $S_L$ of these levels satisfies for
every grouping of the first $M$ gaps
$$
S_L\le 2\sum_{i=1}^M\sum_{a\ge0}\min(1,K_i/(2^aL)).       \tag{4}
$$
Each transition longer than $2^aL$ consumes at least one truncated
unit and each gap participates at most twice. The right side has
mean at most $C_0 M/\sqrt L$ by the Borel tail. By the strong law
$S_L\le2C_0 M/\sqrt L$ with probability tending to one, for all
groupings simultaneously.

The probability that prescribed increasing ranks starting at zero
are returns is $\prod u_k$ over their spacings. Given one edge, the
sum of next-edge weights obeying (2) at level $b$ satisfies
$$
\sum_{l,m'} u_l\le C_1 z (2^bL)^{5/2}.                    \tag{5}
$$
Put $R=2^bL$. Reduce $\alpha=p/q$, so $q\le k\le R$ whenever a
transition is possible. For $D/2<l\le D$, $D=R,R/2,\ldots$ down
to the last $D\ge1$, the positive integer $pl-qm'$ is at most
$zRDq$. Each value fixes $l$ modulo $q$, hence there are at most
$zRDq(1+D/q)\le2zR^2D$ choices. Multiply by $C/\sqrt D$ and sum.
Excluding zero determinant is essential.

We may restrict to $T_M\le M^4$ with probability tending to one
by truncating gaps at $M^4$ and applying Markov. Given $U$, (1)
then permits only polynomially many first edges. Summing over level
sequences by stars and bars, the sum of weights of all candidate
chains with $m$ edges and $S_L\le s$ is bounded by
$$
M^{C_2}2^{m+s}(C_1zL^{5/2})^{m-1}2^{5s/2}.              \tag{6}
$$
Here $m$ denotes the count, with increments separately specified.
We sum over deterministic ranks and increments satisfying (1),(2).
There is no requirement in the weight that the last rank be the
$M$th return.

**Upper bound.** Take $L=\epsilon H$ with $2C_1\epsilon^{5/2}<1/2$.
With high probability use $s=\lceil2C_0M/\sqrt L\rceil$. Sum (6)
over $m\ge C M/h$ with a sufficiently large absolute $C$. The tail
is geometric and tends to zero. Since $D_M/M\le1$ this gives the
upper bound in mean.

## 3. A rotation estimate robust to selection of the slope

For sufficiently large $H$ there is a set $E_H$ of circle measure
at most $1/100$ such that if $V\notin E_H$ and
$\|\alpha-V\|_{\mathbb Z}\le3/H$, the following hold simultaneously.
Put $N=\lfloor H\rfloor$. For a large absolute constant $B$ and every
circle interval $I$ of length $B/h$,
$$
\#\{1\le l\le N:l\alpha\bmod 1\in I\}\ge c_B h,\qquad
\sum_{l\le N}l^{-1/2}1_{\{\|l\alpha\|_{\mathbb Z}\le B/h\}}\le C_B .
                                                               \tag{7}
$$

*Proof.* For $D=N,N/2,\ldots$ with $D\ge h$, exclude neighborhoods
of rationals $p/q$ given by
$$
q<Q_D=\eta h(D/H)^{1/4},\qquad
\|V-p/q\|_{\mathbb Z}\le 3/H+2/(qD).
$$
The total excluded measure is
$O(\sum_D(Q_D^2/H+Q_D/D))=O(\eta^2+\eta)$.
Fix $\eta$ sufficiently small. By Dirichlet approximation with bound
$\lfloor D\rfloor$ there is now a reduced $p/q$ with $Q_D\le q\le D$
and $\|\alpha-p/q\|_{\mathbb Z}\le 2/(qD)$. After subtracting the
initial index, each full block of $q$ consecutive indices gives a
translated $q$-grid within $2/q$. At $D=N$ each full block gives at
least $qB/h-O(1)$ hits. Take $B$ large in terms of $\eta$.
For the second estimate the number of hits up to $D$ for the symmetric
interval is $O_B(D/h+D/Q_D)$ including the final partial block.
On $D/2<l\le D$ the weighted bound is
$O_B(\sqrt D/h+\sqrt D/Q_D)$, summable geometrically.
For $l\le h$ a hit implies $\|lV\|_{\mathbb Z}\le (B+3)/h$.
The corresponding weighted sum has integral $O_B(h^{-1/2})$ over $V$.
Remove the set where it exceeds one, costing arbitrarily little for
large $H$. $\square$

## 4. A split with probability bounded below

Take an interior renewal time $t$ in a candidate edge $(i,j)$ with
both distances at least $AH$, where $A>2$ is an absolute constant.
Require $V=U-zt\bmod1\notin E_H$. If $k>2/(zH)$ then (3) already
holds at $t$. Otherwise by (1)
$$
|\alpha-(U-zt)|\le1/(2k)+zk/2\le3/H .
$$
For $1\le l\le N$ the strip in (3) at $t+l$ has width at least
$A(A-1)/h$. Fix $A$ so $A(A-1)>2B$. A sufficient condition is
$\{\alpha(t+l-i)\}\in[1-2B/h,1-B/h]$, a translated interval test
in (7).

For a fresh renewal process at $t$, let $X$ count hits at renewals
through $t+N$. By (7), $\mathbb E X\ge c>0$ since $u_l\ge c/h$.
After any hit another hit at distance $d$ requires
$\|d\alpha\|_{\mathbb Z}\le B/h$. By the renewal property and (7),
$\mathbb E X^2\le(1+2C C_B)\mathbb E X$. Thus $\Pr(X>0)\ge p_0>0$.
The expected number of renewals through $N$ is $O(h)$. By Markov,
with probability at least $p=p_0/2$ there is a hit in the next
$R=\lceil C_3 h\rceil$ gaps and within time $N$, for fixed large $C_3$.

**Conditioning.** Given that all prescribed ranks in the candidate
chain are returns, expose internal returns successively. At a stopping
return $t$ inside $(i,j)$, the future to $j$ is a renewal process
conditioned to return at $j$. Later prescribed returns cancel.
For a first hit at distance $l\le N$ within the first $R$ gaps, the
probability of that prefix is multiplied by
$u_{j-t-l}/u_{j-t}\ge1$ because $u_{r+1}/u_r=e^{-1}(1+1/r)^r<1$
for $r\ge1$. Thus the same lower bound $p$ holds in this bridge.
There is no conditioning on the number of internal renewals.

## 5. Few edges give too many opportunities to split

Call an internal return usable when the distance and phase conditions
of section 4 hold. First we count usable returns in the original sample,
without conditioning on the chain.

* Among $T_0,\ldots,T_M$ the expected number with bad phase is at most
  $(M+1)/100$, by uniformity of $U$ conditional on the gaps.
* For each return count neighbors within rank distance $2AH$ among
  these same returns, including itself. The expectation is at most
  $1+2\sum_{r\le2AH}u_r\le C_A h$, by reading gaps in either direction.
  Call it crowded if it has more than $C_4 h$ neighbors. Choose
  $C_4$ so the expected number of crowded returns is at most
  $(M+1)/100$.
* With probability at least $0.9$ at most $(M+1)/4$ returns are bad
  or crowded, by Markov. In each interval of radius $AH$ about a
  selected knot there are at most $C_4 h$ noncrowded returns. Indeed
  any one of them sees all the others within $2AH$. Therefore if
  $m\le\delta M/h$ and $\delta$ is small, for large $M$ at least
  $M/2$ returns are usable for **every** such chain from 0 to $T_M$.

Now fix a deterministic candidate chain and condition only on its
ranks being returns, with $U$ fixed. Scan forward to the first usable
return, test the next $R$ gaps or through the end of that edge if
earlier, then resume the scan. A test reads at most $R$ gaps and
accounts for at most $R+1$ usable returns including the start. The
test fails the chain if a profitable split is seen as in section 4.
The decision to start is measurable at the current return. On a
surviving chain with at least $M/2$ usable returns there are at least
$\lfloor M/(2(R+1))\rfloor$ tests. By successive conditioning the
probability of starting and surviving this many tests is bounded by
$(1-p)^{\lfloor M/(2(R+1))\rfloor}\le\exp(-c_5M/h)$ for large $M$.
No independence between tests is asserted. We did not condition on
the good sample event of the preceding paragraph, on the level budget
of the random optimizer, or on the last rank being the $M$th return.

Finally use $L=JH$ in (4)–(6) with $J$ a large fixed constant.
With probability tending to one $s=\lceil2C_0 M/(h\sqrt J)\rceil$
suffices. For each prescribed path multiply the return probability
by the survival bound **with at least $M/2$ usable returns**. Summing (6) over $1\le m\le\delta M/h$ gives
an upper bound
$$
M^{C_6}\exp\left[
\frac{M}{h}\left(-c_5+\frac{C_7}{\sqrt J}
                      +C_8\delta(1+\log J)\right)\right].
$$
Take $J$ large, then $\delta$ small. This tends to zero. The bound
is uniform in fixed $U$ and may now be integrated. Hence with probability
at least $0.9-o(1)$ the optimum has more than $\delta M/h$ edges.
Taking expectations proves the lower bound. $\square$

## Consequence and limitation

Together with Claim 2 of [grid phase](grid-phase.md) for a fixed
positive linear density with $0<s=f'<2$ (reflect first if decreasing), this gives in the **iterated**
limit, $G/n^2\to d$ first and then $d\downarrow0$,
$$
\lim_{n\to\infty}\mathbb E m_G^-/n^{2/3}
\asymp \kappa d^{1/5}\int_0^1 (s^2/f)^{4/15}\,dx .
$$
Indeed $(fs)^{1/3}(ds/f^3)^{1/5}=d^{1/5}(s^2/f)^{4/15}$, and
$ds/f^3$ is irrational almost everywhere. No interchange of limits
is used. In particular this does not by itself close the joint-limit
gap at $G=n^{4/3}$ or show that $q(z)/z^{1/5}$ converges.
See the separate [finite-word argument](renewal-transfer.md) for a
joint range near $n^2$.
