### Isotonic comparison at low prices

**Theorem (Computer-assisted).** In the same experiment,
$R(\delta,0)>0.828$ for $0<\delta\le1.17$. More generally
$R(\delta,\lambda)>0.8255>r_*$ whenever the floor and price
are both at most the entries in one column.

| Largest floor | 1.09 | 1.12 | 1.14 | 1.16 | 1.17 |
|:--|--:|--:|--:|--:|--:|
| Largest price | 0.105 | 0.07 | 0.03 | 0.016 | 0 |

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

Use four equal subdivisions of each indicated interval.
The first four rows use cap $c=0$. To verify the stronger
$0.83$ bounds in §7 repeat those four rows with respective prices
$0.095,0.065,0.025,0.01$ and replace $0.358$ by $0.352$ throughout the
score calculation, using the [count bound at risk $0.83$](bin-response.md#5-a-bound-on-the-number-of-bins).
In the last row free
splitting bounds the widths by $2b$ on each subinterval $[a,b]$,
so the cap can be positive.

| Interval | $D$ | $\alpha$ | $p$ | $K$ | $c$ |
|:--|--:|--:|--:|--:|--:|
| $[1.05,1.09]$ | 1.09 | 2.331 | 0.105 | 1.329 | 0 |
| $[1.09,1.12]$ | 1.12 | 2.3664 | 0.07 | 1.329 | 0 |
| $[1.12,1.14]$ | 1.14 | 2.378 | 0.03 | 1.2868 | 0 |
| $[1.14,1.16]$ | 1.16 | 2.407 | 0.016 | 1.2868 | 0 |
| $[1.16,1.17]$ | 1.17 | 2.415 | 0 | 1.2868 | 0.15 |

The [signed bridge](../sim/homogeneous/check-signed-bridge.py)
uses $\theta=0.84$, eight trials and normal cells of width $1/6$
at $1.14$. The [two half-windows](../sim/homogeneous/check-half-bridge.py)
give the last two scores. For the last three rows §8 gives
$K=1.329-0.0422$ throughout the range in question.

In the notation of §8 write $C_0(a)$ for the spacing cost from
[three contacts](#the-cost-of-projecting-the-convex-minorant),
$V(a)=(2\rho/a)\sum_{i=1}^{32}C_{i\rho}(a)$ for the projection cost
with $\rho=1/32$, and $U_0=0$. The [checker](../sim/homogeneous/check-isotonic.py)
bounds the risk below on each piece by
$$
 Q-1.329+C_0(a)+
 \frac{a^2}{k+c}\left(Q-1.9935+V(a)-B_k/a\right)
 +\frac{k}{k+c}2a U_c(b).
$$
Indeed apply the height lemma with lower width $a$, cutoff $k=3.1$
and cap $c$, using §7 for both multiples of $E M_{1/2}$. Take
slope step $3/4$ for the contacts, and $\tau=0.07$,
$q=1.425$ for the tail. The checker uses the lower sums of §8. For the upper tail bound round square
roots up at scale $10^{18}$ and bound $e^{-x}$ by the reciprocal
of the degree 100 Taylor sum for $e^x$ at positive $x$.

The first four rows give more than the target on each piece,
a contradiction. Combining successive rows and using the signed
bridge through $1.05$ covers all smaller floors. The last row gives
more than $0.828$ on each piece. The stronger $0.83$ bounds
cover the smaller floors.

