# A common tail calculation for the global comparison

This note proves the one-sided integrability estimate used in
[the global test](global-risk.md). It does not assume ordinary Gaussian
increments on random fitted bins. Constants are checked by
[global-tail.py](../sim/homogeneous/global-tail.py) using fractions
and upper bounds on negative exponentials.

Take $h=1/64$, $K=14$, $T=128$, $1\le t\le5.65$, $0\le s\le16$.
On each triangle interpolate $z$ affinely from the supplied vertex
shifts, all in $[0,6.4]$. Write $A$ for the full continuous lower
maximum per length with minimum width one and common twice-area
replaced by the grid trapezoid. Write $U$ for the sliding upper
program at full risk tilt. For $H=A+z-U-.83t^{-1/3}-th^2/6-10^{-7}$,
the claim on each mesh is
$$
 E(-c-H)_+\le10^{-5}.
$$
The scale $c$ is 19 for small, 21 for tip, 3.8 for outer, 4.1 for
belt, 5.8 for high, and 7.2 for top and right. The discarded
deterministic target and two allowances together are below 0.831.

For an edge from $i$ to $j$ let $l=(j-i)h$,
$\beta=T/(T-l+h)<b=1.123$. Set $D_i=w_i-v_i$ where $v_i$ is the
minimum on cell $i$, $D=\max_iD_i$, $d=.84$, $E_1=(D-d)_+$.
Let $Z$ denote twice the grid trapezoid integral on the edge minus
$l(w_i+w_j)$. This is a centred normal on every fixed edge with
variance $(l^3-lh^2)/3\le l^3/3$. This follows by summing squared
coefficients of the independent increments. The upper edge value is
$$
 \beta[Z+l(D_i+D_j)-tl^3/6-s+zl].
$$
By reflection and the union bound,
$E E_1\le8193e^{-32d^2}/(64d)$.

## Relaxed upper meshes (small and tip)

Here $t=1$ and all positive lattice lengths up to 14 are allowed.
Let $M=\max_{ij}(Z/l-l^2/6)_+$. For any one edge the Gaussian
exponent at threshold $7.5$ is at least
$3(7.5+l^2/6)^2/(2l)>38$, and its derivative in the threshold
is at least $3(7.5)/14$. Thus
$$
 E(M-7.5)_+\le8193(896)\frac{14}{3(7.5)}e^{-38}.
$$
Summing by length gives $U-z\le b(M+2D)+(b-1)z$.
For $A$ use 32 equal bins of length four and drop the positive
noise. Then $A\ge Z_0-4/3-s/4$, with $Z_0$ the average cross
term of variance at most $16/(3T)=1/24$. Consequently
$E(-Z_0-1.3)_+\le e^{-12(1.3)^2}/(24(1.3))$.
Substituting $M=7.5,D=d,-Z_0=1.3$ into the resulting bound on $-H$
gives less than the designated scale. The weighted excess expectations
sum to less than $5.4\cdot10^{-8}$.

## Upper meshes with minimum width one

Take the upper path. Fill either end gap of length $g$ by grid bins,
first discarding the adjacent edge if $0<g<1$. The final gap $p$ is
zero or lies in $[1,15]$. For each positive gap use $\lfloor p\rfloor$
grid bins as equal as possible in a fixed order. In the lower program
keep the interior grid sites, use the actual grid levels there and
drop all positive squared noise terms. Charge the global subtraction
of $zT$ by length, including the gaps.

**Retained edges.** Subtracting the lower edge and $zl$ bounds the
difference by
$$
 2blD+(\beta-1)(Z+zl)-l^3/12 .
$$
Indeed the price difference is nonpositive, and the cubic loss is
at least $l^3/12$. With $Z$ replaced by $4.7l^{3/2}$, the last two
terms divided by $l$ are at most
$(4.7\sqrt l+6.4)l/114-l^2/12\le0.03$, checked at every lattice length.
Let $J$ be the sum of $(\beta-1)(Z-4.7l^{3/2})_+$ over all eligible
edges divided by $T$. By Gaussian tails
$EJ\le8193(896)(.123)(32)e^{-33.135}/128$.
Here $l^{3/2}/\sqrt3<32$ and $3(4.7)^2/2=33.135$.

**End terms.** Each fill costs at most $19t/12$ in cubic loss, by
enumerating the grid lengths. Let $C$ be the sum over the two ends
of the maxima of the negative fill cross terms, including empty fills.
Each pair uses disjoint increments and has variance at most $38/3$.
There are at most 962 choices per end. Therefore
$\Pr(C>x)\le962^2\exp(-3x^2/76)$.

For discarded edges put $V=Z-l^3/10$. At exponent 0.6 the Gaussian
moment of $V$ is at most one. Let $R$ be the sum of the two maxima
of $V_+$ over possible discarded edges, one maximum per end. The two
ends use disjoint increments. Including the zero option,
$\Pr(R>x)\le(1+64(833))^2 e^{-0.6x}$.

With no discarded edge the remaining price and shift cost at that
end is at most $14(s-z)_+$. With a discarded edge it is at most
$$
 sp-\beta s+\beta zl-zp\le sl+(b-1)zl
$$
since $p=l+g$ and $g<1$. Thus besides $bV_+$ and $2blE_1$, the
discarded edge and price and shift terms cost at most
$$
 [2bd+(b-1)z+s]l-l^3/15 .
$$
If the bracket is at most $a$, the maximum for positive lengths is
$2a\sqrt{5a}/3$. Bounds $W$ covering both cases are 9, 22, 110,
140 and 140 on outer, belt, high, top and right respectively. For
the first case take the maximum of $s-z$ over vertices. For the second
one may bound $z$ and $s$ separately.

**Total.** Count $2bE_1$ by length only once across retained and
discarded edges. Altogether
$$
 -H\le .831+2bd+.03+2bE_1+J+
 [bR+C+2(W+19t/12)]/128 .
$$
The baseline at $R=59,C=26,E_1=J=0$ is below the applicable scale.
Integrating the tails beyond these thresholds (using the tangent of
the quadratic exponent at 26 for $C$) gives total weighted overshoot
below $8.2\cdot10^{-8}$. This proves the claim.
