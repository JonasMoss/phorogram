### Zero price and the score derivative

**Theorem (Computer-assisted).** In the unit-slope experiment with
empirical bin heights put $R_0(d)=R(d,0)$, $P_0(d)=P(d,0)$ and write
$v_0(d)$ for the limiting bias per length. Then
$$
 \begin{aligned}
 &R_0(d)>0.826 &&(0<d\le1.12),\\
 &d R_0'(d)<-0.004 &&(1.12\le d\le1.125,\ R_0(d)\le0.826).
 \end{aligned}
$$
Thus a minimum with risk at most $r_*$ must lie above $1.125$.
The second line allows a downward crossing. As in (A) of
[the local law](knot-noise.md#the-original-fit-with-data-chosen-width-and-price),
the limiting risks include fits with expected score deficit $o(L)$
at each fixed tuning. An independent AI agent checked the argument
and the numerical implications. No human has read this.

The [signed bridge checker](../sim/homogeneous/check-signed-bridge.py)
gives $D P_0(D)\ge\alpha$ for the following additional rows.
The third row will be used for the uniform bound in §11.
All three use normal cells of width $1/6$.

| $D$ | $\alpha$ | Quadratic coefficient $\theta$ | Trials $m$ |
|---:|---:|---:|---:|
| 1.12 | 2.3664 | 0.87 | 8 |
| 1.125 | 2.3697 | 0.87 | 8 |
| 1.645 | 2.7786 | 0.60 | 4 |

**Transporting the score.** For $0<a\le b$ put
$$
 S(a,b)=D(a)+2a U(b)
$$
using the [two area costs](#both-costs-at-zero-price) in §8.
Here $D(a)$ denotes the spacing cost, distinct from the reference
floor $D$ in the table. Thus $P_0(x)-R_0(x)<1.329-S(a,b)$ on
$[a,b]$. The [score identity](knot-noise.md#risk-from-the-width-and-price-derivatives)
turns this bound into a way of using a single certificate at many
floors. If $P_0-R_0<K$ on $[d,D]$, then
$$
 (xP_0(x))'=\tfrac32(P_0(x)-R_0(x)),\qquad
 R_0(d)>\frac{\alpha-\tfrac32 K(D-d)}d-K .
$$
Indeed integrate the derivative backwards and use the bound once
more at $d$.

Through $1.08$ use §7. From $1.08$ to $1.09$ the preceding signed
bridge gives $P_0\ge2.331/1.09$ by feasibility, and
$S(1.08,1.09)>0.0406$. From $1.09$ to $1.12$ use $D=1.12$.
Take $K=1.329-0.0412$ up to $d=1.11$ and $K=1.329-0.0422$
thereafter, by §8. After multiplying by $d$ the desired comparison
is affine on each interval and holds at both endpoints.

**Excluding stationary points.** On $[a,b]=[1.12,1.125]$ we have
$P_0(d)\ge2.3697/b$ by feasibility. Set $w=1.05$,
$\beta=2-2/w^3$ and $C=w(1.329-S(a/w^2,b/w^2))$.
The rescaled area inequality gives $\beta v_0<R_0+C-P_0$. By the
[curvature inequality](knot-noise.md#curvature-along-rays-of-prices),
$$
 d R_0'(d)<3v_0-R_0
 <\frac3\beta\left[(1-\beta/3)R_0+C-2.3697/b\right].
$$
At $R_0\le0.826$ the last expression is below $-0.004$ by the same
checker. This proves the second line. The curvature inequality
also gives strict decrease throughout $0<d\le0.91$ since §7 gives
$R_0(d)\ge0.83>d^2$ there.
