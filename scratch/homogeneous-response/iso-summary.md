### Isotonic comparison at low prices

**Theorem (Computer-assisted).** In the same experiment,
$R(\delta,0)>0.826$ for $0<\delta\le1.16$. More generally
$R(\delta,\lambda)>0.8255>r_*$ whenever the floor and price
are both at most the entries in one column.

| Largest floor | 1.09 | 1.12 | 1.14 | 1.16 |
|:--|--:|--:|--:|--:|
| Largest price | 0.085 | 0.05 | 0.012 | 0 |

The claims allow expected score deficits $o(L)$ at each fixed
tuning by the [local law](knot-noise.md#the-original-fit-with-data-chosen-width-and-price).
Independent AI agents checked the proofs and arithmetic. No
human has read this.

A large score forces some fitted cuts to be high above the
convex minorant, since projection of its increasing slope onto
the bins can only lose energy. The [height lemma](#paying-for-height-above-the-convex-minorant)
makes this quantitative. The [midpoint calculation](#conditioning-on-the-bridge-midpoint)
supplies a large enough score at the right endpoint. The derivative
identity then extends the comparison to the left.

**Proof.** Work with exact fits. Use $D$ for a reference floor,
$\alpha\le D P_0(D)$ for its zero-price certificate, and $x$ for
the actual floor. Suppose $x\in[a,b]\subseteq(0,D]$. If risk is
at most $0.8255$, then the limiting count per length exceeds
$0.358$ by [the count bound](bin-response.md#increasing-the-derivative-cost-on-long-bins).
At price $\lambda\le p$ a zero-price winner at $x$ is a competitor
losing at most $\lambda/x$ per length. Hence the limiting score
**before** the price deduction is at least
$$
 P_0(x)-p(1/x-0.358)\ge
 \frac{\alpha-\tfrac32 K(D-b)-p}{b}+0.358p=:Q.
$$
Here $1/D>0.358$ and we used the [score derivative](#zero-price-and-the-score-derivative)
with $P_0-R_0<K$ from $a$ to $D$. The resulting bound is
decreasing in $x$ since $\alpha-p>3KD/2$. For $p=0$ this
calculation works without the risk hypothesis.

Use the following rows with equal subdivisions of the indicated
intervals. The first three use cap $c=0$. In the last row free
splitting bounds the widths by $2b$ on each subinterval $[a,b]$,
so the cap can be positive.

| Interval | $D$ | $\alpha$ | $p$ | $K$ | $c$ | Pieces |
|:--|--:|--:|--:|--:|--:|--:|
| $[1.05,1.09]$ | 1.09 | 2.331 | 0.085 | 1.329 | 0 | 4 |
| $[1.09,1.12]$ | 1.12 | 2.3664 | 0.05 | 1.329 | 0 | 4 |
| $[1.12,1.14]$ | 1.14 | 2.378 | 0.012 | 1.2868 | 0 | 4 |
| $[1.12,1.16]$ | 1.16 | 2.407 | 0 | 1.2868 | 0.2 | 8 |

The [signed bridge](../sim/homogeneous/check-signed-bridge.py)
uses $\theta=0.84$, eight trials and normal cells of width $1/6$
at $1.14$. At $1.16$ the [two half-windows](../sim/homogeneous/check-half-bridge.py)
use $\theta=0.87$. For the last two rows §8 gives
$K=1.329-0.0422$ throughout the range in question.

In the notation of §8 write $D(a)$ for the spacing cost,
$V(a)$ for the [projection cost](#the-cost-of-projecting-the-convex-minorant)
and $U_0=0$. The [checker](../sim/homogeneous/check-isotonic.py)
bounds the risk below on each piece by
$$
 Q-1.329+D(a)+
 \frac{a^2}{k+c}\left(Q-1.9935+V(a)-B_k/a\right)
 +\frac{k}{k+c}2a U_c(b).
$$
Indeed apply the height lemma with lower width $a$, cutoff $k=3.1$
and cap $c$, using §7 for both multiples of $E M_{1/2}$. Take
slope step $3/4$ and $m=12$ for the projection, and $\tau=0.07$,
$q=1.425$ for the tail. The checker uses the lower sums of §8
with the reduced slope steps for the projection and the same
exterior survival factors. For the upper tail bound round square
roots up at scale $10^{18}$ and bound $e^{-x}$ by the reciprocal
of the degree 100 Taylor sum for $e^x$ at positive $x$.

The first three rows give more than $0.8255$ on each piece, a
contradiction. Smaller floors follow by §7. The last row gives
more than $0.826$ on each piece. The preceding zero-price result
covers the smaller floors.
