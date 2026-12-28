# A low midpoint and two Brownian survival factors

*Computer-assisted paper argument, Brownian model, awaiting review.*

The [common cap](#a-common-cap-at-the-actual-midpoint) raises the guaranteed unscaled payment through $(7/4)^2$ from 0.1261 to **0.2053** at length 33 and from 0.2595 to **0.3252** uniformly from length 96 onwards. This improves the [bound for perfect pruning from one long root](cart-propagation.md#8-one-long-root).

The first three sections give the comparison using [coupled layers](cart-layers.md) for lengths $l\ge7$. Its key step is to use the observed midpoint in the [crossing argument](cart-midpoint.md#1-a-distant-split-with-little-noise). We can integrate the resulting barrier without subtracting a worst-case probability of a distant winner.

## 1. A boundary with one junction

Write $Z_0=-z$ at the midpoint, $y=2|p-1/2|$, $u=2y/(1-y)$, $H=\sqrt{1+u}$ and $B(u)=HZ(p)-Z_0$ as in the midpoint argument. Let $a\le A=l^{3/2}/4$ be a nonnegative lower bound. Fix a radius $0<r\le7/4$. A partial payment below $r^2$ requires a signed winner with $|Z_*|<r$, since a switch pays at least $A^2/6$. For $0<d\le1/2$ put
$$
 t=2d/(1-d),\quad H_d=\sqrt{1+t},\qquad
 b=a d^2/2-r(H_d-1).
$$
If $z\ge r+a d^2/2$ and $b>0$, such a winner must hit the following boundary on one of the two sides,
$$
 B(u)\ \ge\ \begin{cases}
 b&u\le t,\\
 bu/t&u\ge t .
 \end{cases}
$$
Indeed on the near part $B(u)\ge z-rH_d$. On the far part the signed winner beats the midpoint, so the earlier crossing comparison gives $B(u)/u\ge a d(1-d)/4-r/(H_d+1)=b/t$.

On a free bridge the two residual motions are independent Brownian motions conditional on the midpoint. Extend each motion after time 2, which can only decrease survival. Write $x=b/\sqrt t$. Given $B(t)=w<b$, the probability of staying below $b$ up to $t$ is $1-\exp(-2b(b-w)/t)$ by reflection. From $t$ onwards an independent increment must stay below a line of slope $b/t$ and starting height $b-w$. Its infinite-horizon survival is the same expression, by the Brownian hitting probability with constant negative drift. Equivalently invert time and apply pinned reflection again. Thus one side survives with probability
$$
 f(x)=\int_{-\infty}^x\phi(v)(1-e^{-2x(x-v)})^2\,dv
     =1-3\overline\Phi(x)+e^{4x^2}\overline\Phi(3x).
$$
This is increasing by the survival interpretation. Use both sides, giving $f(x)^2$. An alternative for $z\ge r\sqrt3$ keeps both motions below $z-r\sqrt3$ up to time 2, giving $[2\Phi((z-r\sqrt3)/\sqrt2)-1]^2$.

## 2. Earlier caps and selected nodes

Take the maximum of all available bounds at $z$, or zero if none applies. Call this $g_r(z)$. It is nondecreasing and vanishes for $z<r$. With $r_i\le r_j=r$, impose the earlier cap $Z_0\le r_i$ and, optionally, the [raw maximum cap](cart-wedge.md#2-the-joint-test) $W\le w_i$ with $W=\max Y$ and $w_i=r_i+0.134(A_+-r_i)$ rounded upwards. Failure at layer $j$ implies the analogous cap at $j$.

Given the midpoint, each survival event is decreasing in the remaining path. Further upper tests can only increase its probability by bridge association. Now average the lower bound $g_r(-Z_0)$, itself decreasing in the path. Association conditional on $Z_0\le r_i$ again allows us to drop all other upper tests. This gives the coefficient
$$
 \alpha_{ji}\ \ge\ \frac{\int g_{r_j}(z)\phi(z)\,dz}{\Phi(r_i)}
$$
where $\alpha_{ji}$ denotes the actual conditional chance of paying layer $j$ inside cap $i$. An alternative is $F(-r_j)/\min(F(w_i),\Phi(r_i))$, since $W\le-r_j$ suffices and is inside both caps. Omit the raw cap for lengths from 96 onwards.

For precision about selection, reconstruct the signed address by the [exterior procedure](cart-signed.md#3-why-this-applies-at-a-selected-node). At fixed core and exterior, condition also on the midpoint for the first comparison, including cap $i$ among the upper tests. The free conditional survival probabilities now use the given midpoint and the two core pins. Multiply by the acceptance probabilities before summing. On the realized path these free probabilities have liminf at least the corresponding open-event probabilities on the full pinned bridge, by coupling the two halves and taking strict survival on $[0,2]$. The same reasoning works with a chosen witness for each midpoint bin, since there are only finitely many witnesses. This bounds the accepted success mass below by the accepted integral of $g_r(-Z_0)$. For the second comparison apply the exterior procedure without the extra midpoint exposure to this latter integral. The limiting free midpoint has a density, so the step bounds converge off a null set. Neither step conditions a descendant charge on success at an ancestor.

## 3. Calculation

Run `python3 -B oracle/sim/cart/gate/barrier.py` from the repository root. The script uses lengths rounded down to whole units for $a$, spacings $1/64$ for $r$, $1/128$ for $z,d$ and $1/2048$ for the normal integrals in $f$. Round the starting $z$ bin up, the boundary height and $x$ down. Each bin keeps the best previously available bound. Sum through $z=6$ with the right endpoint for the free density. For $x\ge0$ use $e^{4x^2}\overline\Phi(3x)\ge\phi(x)3x/(1+9x^2)$ by Mills' inequality and $e^{4x^2}\phi(3x)=\phi(x)$. Truncate $x$ at 6 before estimating survival. Use the same normal lower sums as in [the midpoint calculation](cart-midpoint.md#5-reproduction-and-scope).

Apply the [finite assignment](cart-layers.md#1-allocating-the-layers) to the best coefficient at each pair of thresholds. Keep the better of the two complete lower integrals, old and new, at each truncation used for the child bonus. At 96 the new credit is 259561 millionths, valid at all larger lengths. An offset of 0.250 gives $L C(R)>0.9464$ for $R\ge24$ after restoring common noise, by the same linear recursion. Below 24 the previous estimate $0.8041+3.63/24$ from 1.75, or the common noise alone below 1.75, suffices. The eight-cut lower sums are 0.6056 uniformly and 0.7662 at length 33. The comparison with 3 remains open.

[CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the near boundary, junction and reflection exponents, the arithmetic using a Mills bound and the assignment. Brownian survival, selection, integration and the numerical conclusions are outside Lean.

## A common cap at the actual midpoint

**Paper.** For lengths $\ell\ge7$ the following test prices one split under **arbitrary inherited upper restrictions**. It also applies in the full pruning recursion. The [long-root calculation](cart-propagation.md#8-one-long-root) uses this test on the same tree as the earlier small-node estimates. The proof and numerical work have not had independent AI review. No human has read this.

The main point is to keep the restriction on the two sides of the midpoint when averaging over its height. A low signed maximum constrains both sides. It also makes some earlier cuts more likely. The tests below allow the probability of those earlier choices to vary with the midpoint.

### Which midpoint laws have to be checked?

Use the coordinates in §1. In particular $Z_0=-z$ is the standardized midpoint noise, $A=\ell^{3/2}/4$, $H=\sqrt{1+u}$, $h=2H/(2+u)$ and $0\le u\le2$ on either side. Given $z$ on a fresh node,
$$
 Z(u)=(B(u)-z)/H
$$
for two independent Brownian motions. Let $m=\max(Ah+Z)$ and use the [partial switch payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch) truncated at $K^2$, for $K=1$ or $7/4$. Call it $Q$ and ignore the null sign ties as in that argument. At a negative switch it pays $K^2$ since $K^2\le A^2/6$. On agreement it pays the squared noise at the signed winner truncated at $K^2$.

Choose $0<c<3/4$. We want $E Q\ge c^2$. Outside the cap $C=\{m\le A+c\}$ this already holds pointwise. Indeed the winning signed noise then exceeds $c$. Under $C$ one has $z\ge-c$. Put $p(z)=\Pr(C\mid z)$ for the free bridge. At $-c\le z\le0$ the signed winner's noise is at least $-z$, so $Q\ge z^2$. For $z>0$ take decreasing events $E_j(z)\subseteq C$ on the two pinned pieces, sufficient for $Q\ge r_j^2$, with $0=r_0<r_1<\cdots<r_J=K$. Write
$$
 g(z)=\sum_{j=1}^J(r_j^2-r_{j-1}^2)\Pr(E_j(z)\mid z).
$$
The events need not be nested. Each paid layer has its own indicator bound. Use the following signed surplus with the standard normal density $\phi$.
$$
 f(z)=\phi(z)\begin{cases}
 (z^2-c^2)p(z),&-c\le z<0,\\
 g(z)-c^2p(z),&z\ge0.
 \end{cases}
$$
A sufficient test is
$$
                    \int_x^\infty f(z)\,dz\ge0
                    \quad\text{for every }x\ge-c .                 \tag{4}
$$

Indeed let $U$ be the older upper tests and put $\alpha(z)=\Pr(U\mid C,z)$. Under the cap with the midpoint fixed the bridge is associated, so $\Pr(E_j,U\mid C,z)\ge\Pr(E_j\mid C,z)\alpha(z)$. Multiplying by $p(z)$ uses the inclusion $E_j\subseteq C$. The expected value of $(Q-c^2)\mathbf 1_U$ is consequently at least $\int\alpha f$.

Now $\alpha$ is nondecreasing. On a time grid include the midpoint and hold fixed the outer pins and the coordinate caps in the original path coordinates. Lowering the midpoint multiplies the density of the other ordinates, up to normalization, by an exponential decreasing in its one or two neighbors. The conditional distribution under the caps is associated by the [bridge lattice inequality](cart-signed.md#2-an-upper-restriction-and-an-increasing-event). Thus the probability of a decreasing test increases. A test at the midpoint itself can only become easier. Pass to dense grids, exhausting strict comparisons by positive margins on compact pieces. The cap probability is positive for $z>-c$ on the free bridge. Expressing $\alpha$ as an integral of indicators of upper intervals proves the assertion by (4). No location or sign of an absolute winner was used to choose which descendants to count.

**At a selected node.** Use the [exterior construction](cart-signed.md#3-why-this-applies-at-a-selected-node) at one fixed signed address. At first the free probabilities are those between the two core pins with the node chord subtracted. The midpoint density and $p,g$ change accordingly. The previous monotonicity argument still holds. For each such core the possible shortfall per accepted path is bounded by the supremum of the negative parts of the suffix integrals divided by the corresponding free masses of $\{C,z\ge x\}$. Indeed the same mixture of suffixes multiplies the two integrals. The mass of acceptance outside $C$ can only help.

For $z\ge4$ include 1 as a layer endpoint. Use the event $Z\le-1$ throughout the search for all layers through 1 and the empty event above. This pays 1 on the event. Its free conditional probability at $z=4$ is at least $[2\Phi((4-\sqrt3)/\sqrt2)-1]^2>9/16$ by reflection, for example by Mills' bound at 1.6. It increases with $z$ also on a fixed core by coupling the pinned pieces. Thus the tail has nonnegative surplus on all sufficiently expanded cores at a realized address. For $x\le4$ the denominators are bounded away from zero by the free mass of $\{C,z\ge4\}$ in the limit. The core pins converge to the node chord. The free surplus integrands converge in $L^1$ by coupling two ordinary bridges and using Gaussian domination for the midpoint densities. For almost every pin the cap and the piecewise linear tests below have null touching boundaries. In the limiting coordinates they are Brownian tests against piecewise smooth curves starting strictly above zero. This follows from reflection and absolute continuity under a Cameron–Martin shift. Consequently the suffix integrals converge uniformly on $[-c,4]$. The bound on the conditional shortfall tends to zero, and one can always clip it at $c^2$. Multiply by acceptance probability before summing over cores and use bounded convergence at the realized address. This avoids any uniform lower bound on acceptance by the ancestor walls.

### Two tangent lines on each side

For $z>0$ and one layer $r$, if $Q<r^2$ the signed winner has $Z_*>-r$ and beats the midpoint. At its location on one of the two sides this requires
$$
 B(u)\ge\max\{z-rH,\ F(u)\},\qquad
 F(u)=a\left(H-\frac{2(1+u)}{2+u}\right)-z_+(H-1),
$$
where $a\le A$ is a nonnegative lower bound and $z_+\ge z$ is the upper end of the pin bin. The first function and $F$ are convex in $u$. Indeed $F''=4a/(2+u)^3-(a-z_+)/(4H^3)\ge0$ since $H+1/H\le5/2$.

Let $z_-$ be the lower pin endpoint. Choose $0<t\le2$, $D=\sqrt{1+t}$ such that $a(1-2D/(1+D^2))\ge z_--r$. Both functions at $t$ are at least
$$
 b=z_--rD-(z_+-z_-)(D-1).
$$
For $b>0$ use the line of slope $-r/(2D)$ up to $t$, then the line of slope $F'(t)$, both through $(t,b)$. By convexity each is below its corresponding barrier. Stay strictly below these lines on both sides for the event $E_j$. This forces the noise at the signed winner to be at most $-r$ since any challenger beating the midpoint with higher noise would hit the barrier. In particular $m\le A-r$ and the cap holds. In the absence of a junction one may just use the tangent to $z_--rH$ on the entire search. Any layer may instead use the empty event.

Put $x=b/\sqrt t$, $k=x+r\sqrt t/(2D)$ and $q=\sqrt t F'(t)$. We have $k,q\ge x$ since $tF'(t)\ge F(t)-F(0)\ge b$. Given $B(t)=w\sqrt t$ with $w<x$, the near survival probability is $1-e^{-2k(x-w)}$. Extending the far line to infinity gives the lower probability $1-e^{-2q(x-w)}$ for the other piece. Integrate their product against $\phi(w)$ up to $x$. With $R(v)=\overline\Phi(v)/\phi(v)$ this gives the one-side lower bound
$$
 \Phi(x)-\phi(x)\big[R(2k-x)+R(2q-x)-R(2k+2q-x)\big].
$$
It is increasing in all three arguments by the integral representation. Square the nonnegative bound for the two sides. For the near line alone take $t=2$ in the reflection formula using its height there, and omit both terms involving $q$.

### Bounding the cap probability

To upper bound $p(z)$, on each side we need
$$
 B(u)\le z+cH+A H(1-h).
$$
On $[0,v]$ use $H\le1+u/2$ and the secant of the convex function $H(1-h)$ with zero value at 0. Write $D=\sqrt{1+v}$, $x=(z+c)/\sqrt v$ and
$$
 q=\frac{c\sqrt v}2+\frac{A D(D-1)^2}{(1+D^2)\sqrt v}.
$$
Reflection at this line on both sides gives
$$
 p(z)\le[\Phi(x+q)-e^{-2xq}\Phi(q-x)]^2 .
$$
The probability increases with either parameter. Take the smallest upper bound from several durations separately in each pin bin. The test never asks for independence of the sides after earlier selections.

### Integer checks for the midpoint test

**Computer-assisted.** The [checker](../sim/cart/gate/barrier.py) prices lengths $[i,i+1)$ for $7\le i<96$, then takes the smaller of the credits on $[96,128)$ and $[128,\infty)$. On the last interval use $p\le1$. Otherwise use $D=1+j/128$ for $j=3,5,8,12,16,24,32,48,64,88$ in the cap test. Use the upper length endpoint in $q$ and the upper pin endpoint in $x$. For $A$ and the cap square roots use outward rounding at scale $10^6$.

Use spacing $1/128$ for $c$ and for pins up to 4, and $1/64$ for $r$. Use the first admissible junction $D$ on the grid of spacing $1/4096$ below $\sqrt3$, using $a$ rounded down. Skip $z_-\le r$ and any nonpositive rounded height. Round $x,k,q$ down at scale 1024 in the two-tangent formula, using $q\ge x$. With no junction use the last grid tangent of the near curve, evaluating its height at 2. For the cap round the arguments up instead.

Use the [exponential table](../sim/cart/gate/strip.py) with probability scale $P=10^7$, lower error at most $2/P$ and argument spacing $1/65536$. For normal integrals on $[0,6]$ use left and right sums at spacing $1/1024$ with multipliers 0.399 and 0.3989 respectively. For $0\le v\le4$ bound $R(v)$ by the same sums from $v$ to 6 without the multiplier, dividing by the bracketed exponential at $v$. Add $1/P$ above for the unnormalized tail before dividing, by Mills' inequality. Above 4 use $v/(1+v^2)\le R(v)\le1/v$. The cap reflection exponential uses the next grid argument at or above $\sqrt{4xq}$, skipping bounds outside the table.

In each pin bin bound the surplus integrand from below by a constant, taking the smaller or larger endpoint exponential according to its sign and omitting the common normalizing factor. On $[-c,0]$ use $(z_+^2-c^2)$ times the probability upper bound. Check every suffix sum in reverse order. This also covers a threshold cutting a bin, by linear interpolation. The cap search need only find one passing value, rechecked at the end. No monotonicity of the rounded tests is needed. Use the better of this entire estimate and the earlier one for each truncation **before** applying the child bonus in [the midpoint calculation](cart-midpoint.md#3-paying-for-the-two-children).

Run the [full calculation](../sim/cart/gate/propagate_long.py) with `--tangents` as in the [reproduction instructions](cart-propagation.md#8-one-long-root). The floating-point checks in [test_propagate.py](../sim/cart/gate/test_propagate.py) compare individual probabilities with direct integration and reflection. The lower sums use only integer arithmetic.

**Lean.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the two necessary inequalities at a winner in `Layers.tangent_hit`, the tangent comparisons in `Layers.tangent_near` and `Layers.tangent_far`, the bin correction in `Layers.tangent_height`, the cap secant in `Layers.tangent_secant` and the finite suffix mixture in `Layers.tangent_suffix`. The probability argument and integer bounds remain outside Lean.
