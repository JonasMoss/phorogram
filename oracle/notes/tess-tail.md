# A uniform clipping bound for the direct risk test

Use the floor-one notation of the [fractional comparison](fractional-gap.md)
and the coupled two-state lattice upper program of the
[knot comparison](knot-tilt.md). Let $A$ be the full continuous lower
maximum per length of $F=N/t-tB-2X-sm$, with the common twice-area
term replaced by the grid trapezoid. Let $U$ be the sliding upper
maximum per length for
$$
 G=(1-q)N/t-(1+q)tB-2X-sm
$$
with shift $z$. In this note
$$
 q=0.65,\quad T=128,\quad h=1/64,\quad K=10,\quad z=0.45,\qquad
 1.6\le t\le2.5,\quad 0\le s\le0.625 .
$$
For any $r\le0.83$ and total comparison allowance $c\le0.001$, put
$H=A+z-U-qr t^{-1/3}-c$. Then
$$
 \boxed{E(-1.85-H)_+\le 10^{-5}.}
$$
The bound applies at every fixed parameter. It uses the full lower
maximum even when the simulation only exhibits feasible competitors.

## Comparing to grid edges

We use the [point test](knot-test.md) grid notation. Let $D_i$ be
the largest absolute perturbation from grid level $w_i$ to either
coupled cell extremum, $D=\max_iD_i$, $d=0.84$, $E_1=(D-d)_+$,
$E_2=(D^2-d^2)_+$. The $D_i$ are independent across cells and each
is the maximum of two absolute normal variates of scale $1/8$.
For a fixed lattice edge let $l$ be its length, $u=w_j-w_i$,
$Z$ its twice-area grid trapezoid minus $l(w_i+w_j)$.
The variable $Z$ is centred normal with variance at most $l^3/3$,
independent of $u$ by orthogonality. Write
$\beta=128/(128-l+h)<b=1.085$.

Given an upper path, fill its gaps at both ends with grid bins.
If an end gap $g$ satisfies $0<g<1$, first discard its adjacent
upper edge, so the new gap has length $p=g+l$. Otherwise $p=g$.
Each nonzero $p$ is in $[1,11]$. Use $\lfloor p\rfloor$ grid bins
of as equal lengths as possible with any fixed ordering. All remaining
edges are used unchanged in the lower path at grid levels.

On a retained edge with signed upper perturbations $a,a'$,
completing the square as in the [two-triangle bound](knot-triangle-tail.md)
bounds the increase in squared noise by
$$
 \frac{(1-q)(a-a')^2}{tl(q-(l-h)/T)}
 \le 0.75(a-a')^2.
$$
The coefficient is largest at $l=1,t=1.6$. Use
$(a-a')^2=2(a^2+a'^2)-(a+a')^2$ and clip $|a+a'|$ at $2d$.
The price difference $(1-\beta)s$ is nonpositive. Charge $zl$
of the global shift to this edge. Its contribution to the upper
minus lower score, before division by $T$, is at most
$$
 1.5(D_i^2+D_j^2)+f(l)+2bl E_1+
 (\beta-1)(Z-4.7l^{3/2})_+,
$$
where, by $\sqrt l\le(l+2.25)/3$,
$$
 f(l)=\max_{0\le x\le2d}(\beta lx-0.75x^2)
 +(\beta-1)(4.7l(l+2.25)/3+zl)
 -(1.65\beta-1)1.6l^3/12.
$$

Let $P$ be the maximum over all such grid paths, including the
empty path, of
$$
 [3\sum_{i\text{ visited}}D_i^2+
   \sum_{\text{edges}}(f(l)-dl)]/T .
$$
The moment of $D_i^2$ at exponent 30 is at most
$2/\sqrt{1-60/64}=8$. The finite sum
$$
 8\sum_{j=64}^{640} \exp(10(f(j/64)-dj/64))<0.9
$$
is checked by the [rational checker](../sim/homogeneous/tess-tail-check.py)
using $e^{-x}\le1/(\sum_{k=0}^{16}x^k/k!)$ for $x\ge0$.
Summing length lists with no total length restriction, including the
initial vertex and at most 8193 starts, gives
$\Pr(P>x)\le8193(80)e^{-1280x}$ for $x\ge0$.
Write $J$ for the sum of the final positive-part terms in the
retained-edge bound over **all** lattice edges divided by $T$.

## The end gaps

Charge each end the baseline $dp$ and the shift $zp$. The fill
contributes negative cross term, cubic cost at most $2.8$, and
price at most $sp$. For a fill of $n\le9$ bins the sum of cubes is at most
$n(1+1/n+1/64)^3<13.32$ by checking $n=1,\ldots,9$.
For $n=10$ the largest sum, bounded by extending to $p=11$ with
ten bins, is $[6(70)^3+4(71)^3]/64^3<13.32$.
For $n=11$ the sum is 11. In particular the variance of the whole fill cross term
is at most $4.5$.

When no edge is discarded, the price is absorbed by $(d+z)p$.
For a discarded edge the combined price change is at most
$s(p-1)\le0.625(l-1)+sg$. The term $sg$ is absorbed by
$(d+z)g$. Completing a square gives
$$
 (1-q)(u+a'-a)^2/(tl)\le
 0.35u^2/l+(7/12)(a'-a)^2/l.
$$
Since $|a+a'|+|a-a'|\le2D$, the endpoint perturbation cost
before the multiplier is at most
$\max(2lD,(7/3)D^2/l)\le2ld+2lE_1+(7/3)E_2$.
Put
$$
 V=Z-(1.1/6)l^3+0.35u^2/l .
$$
The discarded-edge score including the residual price change and
the charges $-(d+z)l$ is therefore at most
$$
 b[V_++3.4+2lE_1+(7/3)E_2].
$$
Indeed after taking out $V$, the remaining deterministic part
inside $\beta$ is at most
$$
 [2d+(b-1)z-d/b+0.625]l-0.625-(0.22-1.1/6)l^3
 \le1.57l-0.625-(0.11/3)l^3<3.4.
$$
Let $R$ be the sum over the two ends of the respective maxima of
$V_+$ over possible discarded edges. Likewise let $C$ be the sum
of the maxima of negative fill cross terms, allowing empty fills.
There are at most $64(577)$ candidate edges and 706 fills per end.
The ends use disjoint grid increments. At exponent 1.1 the moment
of $V$ is at most $(1-2(1.1)(0.35))^{-1/2}<2.1$.
The two-end bounds are consequently
$$
 \Pr(R>x)\le[1+64(577)(2.1)]^2 e^{-1.1x},\qquad
 \Pr(C>x)\le706^2 e^{-x^2/18}.
$$
For the latter, sum over fill pairs whose joint cross term has
variance at most nine. No selected-edge Gaussian law is assumed.

## Summing the allowances

Charging the baseline $d$ once per length, the total is
$$
 -H\le d+P+2bE_1+J+0.462+0.001+
 [b(R+6.8+(14/3)E_2)+C+5.6]/128.
$$
At $P=0.02,R=32,C=19$ with $E_1=E_2=J=0$, this is below 1.85.
By a union bound over cells and Gaussian integration,
$EE_1,EE_2$ are bounded by $16386e^{-32d^2}$ divided respectively
by $64d$ and 32. Also
$EJ\le8193(577)(0.085)(32)e^{-33.135}/128$
by the variance bound for $Z$.
Integrating the displayed exponential tails of $P,R,C$ above their
thresholds (using the tangent to $x^2/18$ at 19 for $C$) and applying
the coefficients gives total expected overshoot below
$3.8\cdot10^{-6}$, as verified with rational arithmetic by the checker.
