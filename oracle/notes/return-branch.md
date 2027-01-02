# The next explicit branch of the retained fraction

**Paper argument, no Lean proof.** See the [AI referee report](../reviews/return-branch.md) for the proof and its dependencies. Use the free integer endpoint and least-count convention of
[the Poisson return model](poisson-transition.md). Put $p=e^{-1}$ and
$\delta=1/2-z$. For $1/3<z<1/2$ I obtain
$$
\boxed{q(z)=1-\tfrac12 p^2[1+(1-p)^2]
-\delta p^3[(1-p)(5+p)-1].}                              \tag{1}
$$
For irrational $z$ in this range the secondary rule of
[grid phase](grid-phase.md) gives the same result. At the endpoint,
$$
q(1/2-)=0.905294\ldots,\quad
q(1/2)=1-\frac{p^2}{1+p}=0.901062\ldots,\quad
q(1/2+)=1-\frac{p^2}{2}=0.932332\ldots.
$$
These are fractions of renewal contacts. A linear-density spatial
integral is insensitive to the value at a single resolution.

## Reduction to pairs of unit gaps

An edge skipping a return with left and right distances $u,v$ must
have $zuv\le1$. For $z>1/3$ a nonsingleton group therefore has rank
span at most three. For span three any split has $uv=2$. Unless the
integer increment $m$ is divisible by three, the distance up to the
next integer from $mu/3$ is $1/3$ or $2/3$, strictly below $2z$.
This would improve by the [split test](renewal-fifth.md), equation (3).
If divisible by three, split with identical slopes preserving the
whole cost. For three unit gaps repeat at the other interior rank.
A span-two group of unit gaps with even increment also splits for free.

So first optimize over elementary gaps and disjoint odd-increment
pairs of unit gaps. Then merge equal adjacent slopes. On the open
interval we show uniqueness of the refined optimum apart from a
phase set of measure zero. Thus all remaining count distinctions
arise from equal-slope mergers, which preserve every secondary moment.

## Which pairs win?

Let $x=U-z(i+1/2)$ be the preferred unit increment starting at rank
$i$. Write $c$ for $x-z/2$ modulo one in $[-1/2,1/2)$. Relative to
rounding the two unit increments individually the gain from the best
odd-increment merger is
$$
g(c)=\min\{2|c|-1/2,\delta\}.
$$
Indeed, for $|c|\le(1-z)/2$ the two rounded increments agree. Subtract
the odd pair's noise $2(1/2-|c|)^2$ and extra bias $z^2/2$ from
$2c^2+z^2/2$. Otherwise the rounded increments differ by one and
merging saves $1/2-z$. Ignore the finitely many rounding ties and
zero gains in a finite word.

A positive pair has center modulo one in $(1/4,3/4)$. Successive
centers move left by $z$. Two successive positive centers cannot wrap
inside this interval and three consecutive ones are impossible. In
an overlap the centers are $1/4+t+z$ and $1/4+t$, $0<t<\delta$.
Their gains are $\min(2(\delta-t),\delta)$ and $\min(2t,\delta)$.
Only the midpoint ties. Take the better pair in each overlap.
Since the phase is uniform conditional on the gaps, the savings
per gap in limiting expectation are
$$
S_1=p^2/2-p^3\delta.
$$
The subtraction counts rejected pairs. Bounded boundary errors vanish.

## Equal slopes after pairing

No selected odd pair can be in an equal-slope merger. The common slope
would have denominator two, requiring an adjacent even length. Their
union would have span at least four and skip a return, impossible by
the strict split test. That test also excludes two elementary gaps of
length two merging. Among remaining edges count each equal adjacency
once, even in a longer run. A run of $r$ equal edges saves $r-1$.

**Two unit gaps.** Their center $c$ must be in $[-1/4,1/4]$ to
survive as adjacent singletons. There their rounded increments agree.
The probability that the left unit survives its outside competitor
depends on $t=c+1/4$ as follows, ignoring boundaries:
$$
W(t)=\begin{cases}
1 & 0<t<\delta,\\
1-p+p^2 & \delta<t<3\delta/2,\\
1-p & 3\delta/2<t<1/2 .
\end{cases}
$$
The outside pair centered at $c+z$ is inactive for $t<\delta$.
Otherwise it needs a preceding unit. When present it can lose to a
further pair at $c+2z$ precisely for $t<3\delta/2$ by the two-gain
comparison, and that requires one more unit. The right probability
is $W(1/2-t)$. The outside gaps are independent conditional on the
center since the latter is uniform given the entire gap list.
As $3\delta<1/2$ the exceptional end intervals do not overlap. Thus
$$
S_2=p^2\int_0^{1/2} W(t)W(1/2-t)\,dt
=p^2[(1-p)^2/2+2(1-p)\delta(p+p^2/2)].
$$

**A unit and a double gap.** Subtract a common integer slope so the
unit rounds to zero. Its preferred increment $x$ lies in $(-1/2,1/2)$.
The double rounds to zero precisely when $|x-3z/2|<1/4$. The
intersection is $(1/2-3\delta/2,1/2)$ of length $3\delta/2$.
On it the outside pair center $x+z/2$ lies between $3/4-2\delta$
and $3/4-\delta/2$, active throughout. Its own predecessor center
$x+3z/2$ lies in $(5/4-3\delta,5/4)$, inactive throughout.
Therefore the unit survives exactly if its preceding gap is nonunit.
Reflection (reverse the order and negate the increments, changing
the tilt to $zT-U$ for span $T$) gives the reverse case.
Since $\Pr(K=2)=p^2$,
$$
S_3=3p^3\delta(1-p).
$$
Now $q=1-S_1-S_2-S_3$, giving (1).

## Exactly at one half

The span-three test still applies. Three unit gaps cannot all round
to the same integer except on a null set. A unit and a double can
have equal rounded slopes only on a null set by the interval calculation
above. At $z=1/2$ a pair of units always merges at zero cost change
from their individual rounded values. Thus the optimum savings are
exactly the maximum matching in runs of unit gaps. The lower bound
on savings in the return note is attained, giving $q(1/2)=1-p^2/(1+p)$.

## Checks and consequence

[branch_check.py](../sim/transition/branch_check.py) compares the local
counting rule against full integer-arithmetic dynamic programming on all
128 length-seven words of ones and twos at six resolutions and 100
phases each. All 76,800 cases passed. This checks the local rule, not
the integration. At $z=0.499$ formula (1) gives 0.905175, compared
with [0.905070 (SE 0.000246)](../sim/transition/threshold.csv).

For $f=1+s(x-1/2)$, Claim 2 of [grid phase](grid-phase.md) now has
an explicit integrand for $d\ge(1+s/2)^3/(3s)$, using (1) and the
previous upper branch. The count at the isolated branch boundaries
does not affect this integral. For $s=1$ the threshold falls from
$27/16$ to $9/8$.

## Global prediction (added after review)

Put $D=(1+s/2)^3/s$. For $d\ge D/3$ divide the limiting count by
its free counterpart. The unknown $\kappa$ cancels. For each branch
$q(z)=A+Bz$ put $a=f(x)$ and intersect the branch range in $a$ with
$[1-s/2,1+s/2]$. The contribution over $[l,r]$, dropping the common
factor $s^{-2/3}$, is
$$
\frac{3A}{4}(r^{4/3}-l^{4/3})+
\frac{3Bds}{5}(l^{-5/3}-r^{-5/3}).
$$
Divide the sum by $I=\int_{1-s/2}^{1+s/2} a^{1/3}\,da$.

| $d$ for $f=1/2+x$ | Limiting fraction of the free count |
|---|---:|
| $9/8$ | 0.965998 |
| $3/2$ | 0.980590 |
| $27/16$ | 0.986405 |
| $2$ | 0.991628 |
| $3$ | 0.999487 |
| $27/8$ | 1 |

For $e=1-d/D\downarrow0$ and $a_+=1+s/2$ the deficit comes only
from $a_+(1-e)^{1/3}<a\le a_+$. With $v=1-a/a_+$ one has
$1-z=e-3v+O(e^2)$ there. Integrating gives a relative deficit
$p^2a_+^{4/3}e^2/(6I)+O(e^3)$ for fixed $s$. Thus a linear local
approach to saturation gives a quadratic global one.
