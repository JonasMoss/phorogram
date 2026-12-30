# A low midpoint and two Brownian survival factors

*Computer-assisted paper argument, Brownian model, awaiting review.*

The [two-curve recursion](#a-quantitative-recursion-with-only-two-ancestral-cuts) replaces all earlier tests by the constraints from the cuts at the two ends of each node. The error in normalized expected risk is below $0.000181$ when carried to the first lengths below 192, using the actual optimal costs under the remaining tests there. [Keeping nearby cuts](#continuing-the-averaging-down-to-length-12) extends this to first lengths below 48 with at most ten curves and error below $4\cdot10^{-17}$. The [overlap comparison](#only-two-curves-down-to-48) now gives error below $1.5\cdot10^{-12}$ at 48 using just the two incident curves. The resulting expectation still needs a lower bound.

The [sharp midpoint transfer](#the-sharp-large-length-midpoint-transfer) identifies the limiting price for a parent and both child midpoint charges. Its worst-case calculation reduces to two equal quarter cutoffs.

The [full-pruning comparison](#full-pruning-under-arbitrary-incoming-upper-tests) reduces the strict long-root question to a uniform test on a bounded length range, assuming the fixed-root estimates. It permits arbitrarily rare upper restrictions at the starting node. The [mean-path comparison](#the-excess-risk-from-the-incoming-mean-path) characterizes when such tests do change the leading risk, including when averaging whole frontiers.

The [full pruning concentration estimates](#exponential-concentration-of-the-actual-pruning-cost) give exponential tails in the root length for fixed errors, including the lower tail under arbitrary starting upper tests. They give a [bounded exponential test](#a-bounded-exponential-test-for-the-strict-inequality) for the strict gap.

The [large deviation rate](#the-large-deviation-rate-of-the-signed-payments) for a cheap sum of signed payments agrees with that for independent squared normals. This includes the worst incoming upper tests in the regime where both leaf count and average leaf length diverge.

The [many-generation comparison](#averaging-several-large-generations-at-once) shows that for a growing number of signed splits with diverging average leaf length the **least mean payment per split tends to one**, even allowing arbitrary earlier upper tests. For a fixed number of levels the [Gaussian dilation bound](#dilation-towards-the-nonpositive-cone) limits the loss from previous tests to less than $\frac12\log n$ for $n$ leaves in the large-length limit.

At a [nearly cheapest parent](#what-a-cheap-parent-leaves-to-its-children) the two children jointly recover the limiting free prices. There is an expansion for the least charge through order $1/\sqrt\ell$.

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

## Averaging several large generations at once

**Paper.** The worst price at a single split **cannot repeat indefinitely**. On a long interval under arbitrary inherited upper tests, the first $d$ generations together pay at least
$$
                2^d-1-\tfrac12\log(2^d)-o(1)                    \tag{5}
$$
in raw cost units for fixed $d$. All $2^d$ selected subtrees are still available. There is a sharper Gaussian comparison below. The result does not yet price the generations where lengths are of order one. It has not had independent AI review. No human has read this.

Use [the incoming laws](cart-walls.md#the-measure-at-the-winning-cut) of a noise bridge, denoted by $U$, including the free law and the permitted endpoint contacts. One may also use finitely many interior upper tests. With $n=2^d$ and $m=n-1$, grow the first $d$ levels by the continuous **signed** rule. Let $Z_v$ be the standardized winning noise and $s_v$ the physical node length. Put
$$
             D_{\ell,n}=\sum_{|v|<d}\min(Z_v^2,s_v^3/96)
$$
on the root of length $\ell$. At every pin the [signed-tree inequality](cart-walls.md#a-capped-payment-on-the-signed-tree) pays this amount locally even if the true absolute winner differs. Thus optimal pruning cost excluding common root noise dominates $D_{\ell,n}$ plus the sum of the $n$ residual optimal costs on the selected frontier.

Let $Y$ be the same bridge on the unit interval in standard Brownian units and write
$$
 H_n=n\sum_{i=1}^n (Y(i/n)-Y((i-1)/n))^2,\qquad
                    e_n=\inf_U E_U H_n .
$$
The tests are in the corresponding units. The family of all such tests is unchanged by rescaling. For fixed $d\ge1$,
$$
        \lim_{\ell\to\infty}\inf_U E_U D_{\ell,n}=e_n,\qquad
                    m-\tfrac12\log n\le e_n\le m .               \tag{6}
$$
The infimum permits a different set of tests at every length. The upper bound uses the free law. We first prove the estimate for $H_n$ independently of CART.

### A bridge under arbitrary upper tests

Use the $n$ increments multiplied by $\sqrt n$, a standard Gaussian vector $G$ on the $m$-dimensional hyperplane with zero sum. Its squared norm is $H_n$. Start with positive-probability upper tests. Conditional on the grid, the chance of passing them is a decreasing function $w$ of the $m$ interior grid ordinates, by interpolation plus independent bridges. The proof works for any nonnegative bounded decreasing weight of positive mean.

Take the least concave majorant of the grid path and decompose $G=P+Q$ into its scaled increments and the residual scaled increments. Let $k$ be the number of **interior** vertices of the majorant. For each fixed vertex set the decomposition is orthogonal, since $P$ is constant on each piece and $Q$ sums to zero on it. In the unconditioned Gaussian law the two projections for that fixed partition are independent. The exact vertex set is specified by strictly decreasing slopes on $P$ and nonpositive interior residual ordinates in each piece. Null collinearities can be dropped. Each restriction is a cone in its own subspace. Thus conditionally on the vertex set,
$$
          |P|^2\sim\chi_k^2,\qquad |Q|^2\sim\chi_{m-k}^2
$$
independently of each other and of the angular variables, with $\chi_0^2=0$.

Two facts about the weight are useful.

* For fixed $P$ and residual direction the weight increases with $|Q|$, since the residual path is nonpositive. Hence the weighted mean of $|Q|^2$ is at least $m-k$ whenever the weighting has positive mass.
* For fixed vertices and $P$ the average weight is at most $w_0=E[w\mid k=0]$. Indeed the majorant has nonnegative ordinates. The residual ordinates are independent negative grid bridges in the pieces. Their joint law is the law of the full grid bridge conditioned nonpositive **and pinned to zero at the interior vertices**. It is stochastically higher than the full bridge conditioned nonpositive. Given any nonpositive values at those vertices, raising them to zero increases each constrained segment in stochastic order by the endpoint tilt and association. Integrate over the original vertex values. This proves the assertion for every decreasing $w$.

The second fact is a comparison to a specific event of probability $1/n$. To see the full distribution $p_k=\Pr(k)$, consider a composition of $n$ into $k+1$ lengths $l_i$. The probability of nonpositive residuals is $\prod_i 1/l_i$ by cyclic shift at the unique maximum of each discrete bridge (exclude the repeated endpoint). The slope ordering has the same probability as for independent normals of variances $1/l_i$, since subtraction of the common sample mean from all increments does not change the order. Summing over ordered compositions allows us to average over all $(k+1)!$ permutations of each list, counting repetitions. The average ordering probability is $1/(k+1)!$. Hence $p_k$ is the coefficient of $t^n$ in $(-\log(1-t))^{k+1}/(k+1)!$. Summing with powers of $x$ by expanding $(1-t)^{-x}$ gives
$$
          \sum_k n p_k x^k=\prod_{j=1}^{n-1}(1+x/j).              \tag{7}
$$
In particular $p_0=1/n$ and $Ew\ge w_0/n$.

The weighted energy loss from $m$ is at most the weighted mean of $k-|P|^2$. For $s>0$, its exponential moment, now referring to $k-|P|^2$, is at most
$$
 n\sum_k p_k b^k,\qquad b=e^s/\sqrt{1+2s}
$$
by the second weight comparison. By (7) this is at most $n^b$, since $b\ge1$ and $1+b/j\le(1+1/j)^b$. Jensen gives a loss of at most $(b/s)\log n$. At $s=4/3$ we have $b<2$ by the exponential series. This gives a direct bound without Gaussian set inequalities. The dilation argument below improves the coefficient to $1/2$.

### A finite sum for the loss

One can use any $D\ge0$ such that
$$
              \sum_{k=1}^{m} n p_k\,E(k-D-\chi_k^2)_+\le D .    \tag{8}
$$
Then $E_U H_n\ge m-D$. Indeed the contribution to $E[w(m-D-H_n)]$ from $k=0$ is at most $-D w_0/n$. At each other vertex set first take the conditional mean over the residual. The first weight comparison permits replacing $|Q|^2$ by $m-k$. Drop negative contributions and bound the conditional weight by $w_0$. The remaining terms are precisely bounded by the left side of (8) times $w_0/n$. This proof and the moment bound pass to contact laws by the [collar limit](cart-walls.md#the-transfer-inequality), using convergence of second moments.

**Computer-assisted.** These are the bounds for $e_n$ from (8) alone. For $n>2$ use the [stronger bounds](#dilation-towards-the-nonpositive-cone) below. They have not had independent AI review. No human has read this.

| Generations | Splits | Loss bound $D$ | Total price | Price per split, rounded down |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0.294529 | 0.705471 | 0.705471 |
| 2 | 3 | 0.653153 | 2.346847 | 0.782282 |
| 3 | 7 | 1.133572 | 5.866428 | 0.838061 |
| 4 | 15 | 1.724097 | 13.275903 | 0.885060 |
| 5 | 31 | 2.405524 | 28.594476 | 0.922402 |
| 6 | 63 | 3.144029 | 59.855971 | 0.950094 |

For $k>D$, set $a=(k-D)/2$, $h=k/2$. Integrating a Taylor upper polynomial for $e^{-t}$ on $[0,a]$ gives
$$
 E(k-D-\chi_k^2)_+
 \le \frac{2a^{h+1}}{\Gamma(h)}
       \sum_{j=0}^{128}\frac{(-a)^j}{j!(h+j)(h+j+1)} .           \tag{9}
$$
The [rational check](../sim/cart/gate/test_cut_pressure.py) `test_knot_prices` expands (7) in rational arithmetic, bounds $\sqrt{a/\pi}$ above on a $10^{-16}$ grid using Machin's formula and checks (8). For $n=2$ the best price is strictly between $0.705471$ and $0.705472$. Indeed at equality in (8) the decreasing weight accepting $N\le\sqrt{1-D}$ for the standard midpoint noise $N$ attains the bound. All negative values have $k=0$ and only positive excesses are retained for $k=1$. The opposite strict comparison at $D=0.294528$ uses the degree-15 lower Taylor polynomial in $2\int_0^{\sqrt{1-D}}(1-D-t^2)\phi(t)\,dt$. A single midpoint test is allowed, or approximate by caps on shrinking intervals. There is no claim of sharpness for the other rows.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the conditional loss with the two weight bounds in `Layers.knot_cell` and the finite cancellation against the atom in `Layers.past_knots`. The bridge and majorant laws and the numerical checks remain outside Lean.

### Dilation towards the nonpositive cone

**Paper.** A single Gaussian comparison bounds both the loss of energy and its lower tail. Write $\phi,\Phi$ for the standard normal density and distribution function, $r=\phi/\Phi$ and
$$
     D(a)=\sup_{x\in\mathbb R}(x-a)r(x),\qquad
     D_n=D(\Phi^{-1}(1/n)).
$$
For any grid size $n\ge2$ and any of the incoming laws in (6),
$$
 \begin{aligned}
       E_U H_n&\ge m-D_n,\
       E_U e^{-t H_n}&\le (1+2t)^{-(m-D_n)/2}\qquad(t\ge0),\
       D_n&\le D_2+\tfrac12\log(n/2),\qquad D_n\sim\tfrac12\log n .
 \end{aligned}                                                     \tag{33}
$$
The asymptotic refers to the **allowance**. Sharpness of the actual loss for large $n$ is open. This proof has not had independent AI review. No human has read this.

As before use the scaled increments $G$ on the zero-sum hyperplane of dimension $m=n-1$. Let $C$ be the cone where the grid path has all interior ordinates nonpositive. Its standard Gaussian mass is $1/n$ by cyclic shift at the unique maximum of the grid path, counting the two ends once. Write $\gamma$ for that Gaussian measure. For any Borel set $E$ decreasing in the interior ordinates, $E+C\subseteq E$. In particular for $0<s<1$,
$$
         sE+(1-s)C\subseteq sE .
$$
For $\gamma(E)=\Phi(x)$ strictly between zero and one, the Ehrhard–Borell inequality gives
$$
       \gamma(sE)\ge\Phi(sx+(1-s)a),\qquad a=\Phi^{-1}(1/n).
$$
Here the Gaussian inequality is used in its Borel set form (C. Borell, *The Ehrhard inequality*, 2003). Equivalently apply it to compact subsets followed by inner approximation. The convex set form alone suffices for the bridge tests. Indeed condition on the independent residual bridges between knots. Each test is then an affine upper inequality in the neighboring grid ordinates with nonnegative coefficients.

The two sides agree at one. Differentiate from the left, using the Gaussian density under dilation for the left side, to get
$$
       \int_E(m-|G|^2)\,d\gamma
               \le (x-a)\phi(x)\le D_n\gamma(E).                 \tag{34}
$$
Null and conull sets satisfy the last bound directly. Integrate over the residual bridges or take superlevels of any bounded nonnegative decreasing weight on the grid. This proves the first inequality. It also gives the shifted version
$$
           E[|G|^2-c\cdot G\mid E]\ge m-D(\Phi^{-1}(\gamma(c+C)))
$$
for every vector $c$ in the hyperplane. Indeed use $sE+(1-s)c$ on the left of the probability comparison and the cone translated by $c$ on the right. The density derivative contributes $+c\cdot G$ on the left of (34). The shifted bound also passes to mixtures.

For the Laplace transform, under a further tilt by $e^{-t|G|^2}$ the base Gaussian has variance $1/(1+2t)$ on its span. Rescale to the standard Gaussian. The same weight evaluated at the rescaled argument is still decreasing. Thus the negative log derivative of the transform is at least $(m-D_n)/(1+2t)$. Integrate from zero. All these comparisons pass to contacts by the [collar limit](cart-walls.md#the-measure-at-the-winning-cut), using convergence of second moments for the energy.

To see the size of $D_n$, note that $v(x)=x+r(x)$ is positive and strictly increasing. It is the mean of $Y=x-Z$ under $Z\le x$ for a standard normal $Z$, and its derivative is the variance of $Y$ by exponential tilting. We have $r'=-rv$ and $r''=r(v^2-v')>0$. Indeed $Y$ has survival $S(t)=\Phi(x-t)/\Phi(x)$ for $t\ge0$, with strictly increasing hazard $r(x-t)$. Integrate $S(t+u)<S(t)S(u)$ for $t,u>0$ to get $E Y^2/2<(E Y)^2$.

The unique optimizer $x>a$ solves $(x-a)v(x)=1$. Thus $D(a)=r(x)/v(x)$ and $D'(a)=-r(x)$, by differentiating at the optimizer. Convexity gives
$$
           r(a)\ge r(x)+(a-x)r'(x)=2r(x).
$$
Consequently $dD(a)/d(-\log\Phi(a))\le1/2$, giving (33) by integration from $a=0$. For (6), $D_2=1-x^2$ at the optimum with $a=0$. That optimum exceeds $0.81$. Indeed $\phi(0.81)<0.30$ by the first three terms of the exponential series, and $\Phi(0.81)\ge1/2+0.81\phi(0.81)$ gives $0.81v(0.81)<1$. Hence $D_2<0.3439<\tfrac12\log 2$ using $\tfrac12\log 2>1/3+1/81$. For the reverse asymptotic use $x=a/2$, so $D(a)\ge a^2/4$ when $a<0$ since $r(x)>-x$. Now $-\log\Phi(a)\sim a^2/2$ by the normal tail estimate.

The comparison works on any deterministic grid by using its nonpositive cone mass instead of $1/n$. In particular a linear term can pay for some or all of the loss from previous tests. The translation $c$ must belong to the same grid space as the energy. For example a sufficient shift for $D\le0.294529$ is to put each interior ordinate of $c$ at $\Phi^{-1}(1-1/(2m))$ times the free standard deviation there, by a union bound.

**Computer-assisted.** Here are upper bounds for $D_n$ and lower bounds for the limiting total and average in (6). They have not had independent AI review. No human has read this.

| Leaves | Loss at most | Total at least | Per split at least |
|---:|---:|---:|---:|
| 2 | 0.294529 | 0.705471 | 0.705471 |
| 4 | 0.603958 | 2.396042 | 0.798680 |
| 8 | 0.919984 | 6.080016 | 0.868573 |
| 16 | 1.240239 | 13.759761 | 0.917317 |
| 32 | 1.563536 | 29.436464 | 0.949563 |
| 64 | 1.889160 | 61.110840 | 0.970013 |
| 128 | 2.216641 | 124.783359 | 0.982546 |
| 256 | 2.545646 | 252.454354 | 0.990017 |
| 1024 | 3.207305 | 1019.792695 | 0.996864 |

The [rational check](../sim/cart/gate/test_cut_pressure.py) `test_cone_prices` takes lower candidates $a_0,x_0$ with denominator $10^{10}$. It checks $\Phi(a_0)\le1/n$ and $(x_0-a_0)v(x_0)<1$. Thus the optimum at $a_0$ exceeds $x_0$, giving $D_n\le D(a_0)\le r(x_0)/v(x_0)$. Bound the normal density and its integral by the degree 49 and 50 polynomials in $-t^2/2$ for the exponential. Use Machin's formula and alternating sums for $\pi$ and enclose $1/\sqrt{2\pi}$ on the $10^{-18}$ grid.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the consequence of (34), the half coefficient from the tangent and stationarity, and the last numerical comparison in `Layers.cone_energy`, `Layers.cone_half` and `Layers.cone_bound`. The Gaussian inequality, calculus and numerical inputs are outside Lean.

### From the grid to continuous CART

**Paper.** Here are the uniformity details for (6). They are needed because the earlier upper tests may become arbitrarily unlikely. No human has read this and the proof has not had independent AI review.

Under $U$ the mean function $\mu=E_U Y$ is nonpositive and convex. On a finite grid the negative mean is a sum of bridge covariance functions with nonnegative coefficients, the upper face weights from [the transfer argument](cart-walls.md#the-transfer-inequality). Pass to dense testing and then contacts as there. Also, for every linear combination $X$ of finitely many ordinates,
$$
       E_U e^{t(X-E_U X)}\le e^{t^2\operatorname{Var}_0(X)/2}.    \tag{10}
$$
Indeed Gaussian translation makes $\log E_U e^{tX}-t^2\operatorname{Var}_0(X)/2$ concave in $t$ by log concavity of passage probability under an affine shift. Take its tangent at zero. Use finite grids first, with a nondegenerate representation on the span of the variables, and pass to continuous tests and contacts by the exponential collar bounds. In particular $Y-\mu$ has a uniformly bounded supremum in every fixed positive moment and is tight on $[0,1]$. For instance the largest absolute centered increment between neighbors at dyadic resolution $2^{-j}$ has $L^p$ norm at most $C_p\sqrt{1+j}\,2^{-j/2}$ by (10) and a union bound. Sum the dyadic interpolations, also with a weight $2^{j/4}$ for a uniform Hölder bound.

Consider a sequence of increasing root lengths with bounded means of $D_{\ell,n}$, $n$ fixed. The midpoint noise $N=2Y(1/2)$ is tight. To see this, a divergent negative mean at the midpoint would force $\mu$ to tend uniformly to $-\infty$ on the middle half, by convexity and the zero endpoints. Then even the first capped square would tend to infinity in probability, by (10). Thus $|\mu(1/2)|$ stays bounded. Convexity gives $\|\mu\|_\infty\le2|\mu(1/2)|$ and uniform Lipschitz bounds on closed interior intervals. We get uniform moments of the supremum and tightness on compact interior intervals. No equicontinuity at a moving contact is needed.

Rescale time to $[0,1]$. Through depth $d$ the parent lengths are at least $4^{-d}$ in this scale. Every winning fraction converges in probability to $1/2$, since its deterministic signal has a strict maximum there, grows as $\ell^{3/2}$ and competes with noise bounded by a fixed multiple of $\|Y\|_\infty$. Consequently every interior pin converges to its dyadic target and its ordinate differs from the ordinate at that target by $o_P(1)$. Only the two fixed root ends can lie outside a common compact interior interval. Thus every standardized winning noise differs by $o_P(1)$ from the corresponding dyadic contrast. The sum of their squares at the dyadic positions is exactly $H_n$ by the chord identity. The caps diverge and the uniform fourth moments give
$$
                       E_U D_{\ell,n}-E_U H_n\longrightarrow0 .
$$
Apply this first to any fixed history in unit coordinates (bounded means follow from the fixed moments), then to histories approaching the infimum at each length. The free law supplies the bounded comparator. This proves (6).

### Growing numbers of generations

**Paper.** Write $s=\ell/n$, still with $n=2^d$. There is no need to keep $d$ fixed. As $n\to\infty$ and $s\to\infty$ at arbitrary relative speeds,
$$
              \liminf \inf_U\frac{E_U D_{\ell,n}}{n-1}\ge1 .       \tag{11}
$$
The result concerns the actual sum over the first $d$ levels, including all imbalanced nodes. It has not had independent AI review. No human has read this.

At a node of physical length $l$ let $p$ be the winning fraction, $\xi=|p-1/2|$, $Z$ the winning noise and $N$ the midpoint noise. Write $Z(t)=r_tN+V(t)$ for the standardized bridge noise, with $r_t$ the correlation with $N$ under the free law. On the search $1/\sqrt3\le r_t\le1$. At the winner
$$
 Z-N\ge\frac{l^{3/2}}2\xi^2,\qquad
 r_p\,\frac{l^{3/2}}2\xi^2\le V(p)-(1-r_p)Z .
$$
The first follows from $1-\sqrt{1-4\xi^2}\ge2\xi^2$. Conditional on $N$ the two residual pieces are free pinned bridges subject to upper tests. Association bounds the second moment of $\sup V_+$ by a universal constant, since before the tests the residual does not depend on $N$ or $l$. Use positive slacks first, then the contact limit. With $Q=\min(Z^2,l^3/96)$ we get
$$
                E_U[l^3\xi^4]\le C(1+E_U Q).                     \tag{12}
$$
On saturation use $\xi\le1/4$ directly. This works conditional on each ancestral signed pin history by (1) of [the pin law](cart-walls.md#the-measure-at-the-winning-cut). It is important that the true negative peak has not been used to decide which nodes to visit.

Take an arbitrary sequence of histories with $E_U D_{\ell,n}\le 2n$, as suffices for the lower bound. Choose a uniformly random binary address independently of the path. Let $l_i,\xi_i$ be the node length and absolute displacement fraction at depth $i$ along this address. The mean payment there is at most $2n/2^i$ by averaging the whole level. Therefore
$$
 \begin{aligned}
 E\sum_{i<d} \xi_i\,1_{\{l_i\ge\ell/2^{i+1}\}}
 &\le C\sum_{i<d}(2^i/\ell)^{3/4}(1+n/2^i)^{1/4}\\
 &\le C' s^{-3/4}.
 \end{aligned}
$$
If one of the visited lengths falls below half its nominal length, the sum through the preceding step is at least $1/4$. Indeed $2^i l_i/\ell$ is a product of factors $1\pm 2\xi_j$, bounded below by $1-2\sum_{j<i}\xi_j$. So at each level the expected fraction of addresses shorter than half nominal is at most $4C's^{-3/4}$.

Group the generations **from the bottom** into complete blocks of any fixed $h$ levels, dropping fewer than $h$ levels at the top. At each block start use (5) if the node has at least half nominal length and zero otherwise. The length test belongs to the ancestral history. The admitted lengths are at least $s/2$, so for fixed $h$ the error in (5) is uniformly $o(1)$. Summing, dividing by $n-1$, taking the lower limit and then letting $h\to\infty$ proves (11).

### The matching upper bound on a fresh root

**Paper.** In (11) the limit is exactly one and the free law already attains it. In fact, with $s=\ell/n$,
$$
         E_0 D_{\ell,n}\le n\big(1+O(s^{-1/4}\log^{2/3}s)\big)    \tag{13}
$$
uniformly in $n$ as $s\to\infty$. This controls the same capped charges. It gives no upper estimate on the full optimal pruning cost after continuing the selected frontier. The proof has not had independent AI review. No human has read this.

**Displacement.** Work in physical time. At a signed split let $l$ be the length, $x$ the cut, $y$ the midpoint and $D=|x-y|$. Multiplying the comparison with the midpoint by the radius and using $h=\sqrt{1-4D^2/l^2}$ gives
$$
 \frac{hD^2}{2(1+h)}
 \le B_I(x)-h B_I(y)
 \le |W(x)-W(y)|+C(D/l)\operatorname{osc}_I W,
$$
where $B_I$ is the noise above its chord. For $D\in[t,2t)$ we have $l\ge4t$. All such cut sites in a tree are spaced by at least $t$, since both endpoints of every interval of length at least $4t$ were already present when it was cut, and the cut is at least $t$ from either. Incomparable nodes have disjoint interiors.

Divide the root into cells of width $t\ge1$, allowing a shorter last cell. With $l\ge4t$ there are at most $2\ell/t$ cells. To have such a cut in a specified cell requires either an oscillation of at least $c t^2$ on the cell extended by $2t$ on either side, or an oscillation of at least $c t R$ on its extension by $2R$ for some $R=4t\,2^i$, $i\ge0$, with $l\in[R,2R)$. Truncate extensions at root ends. Reflection gives probability at most $C e^{-c' t^3}$ after summing over $i$, since the latter exponents grow as $t^2R$. Multiply by the cell count, using at most one cut per half-open cell. For $T$ a sufficiently large multiple of $(\log s)^{1/3}$, the expected sum of displacements at scales $t=T2^i$ is at most $C\ell e^{-c'T^3}\le C n$. The smaller displacements sum to at most $n T$.

For the $n$ final lengths $l_i$, the sum $\sum_i|l_i-s|$ is at most twice the sum of displacements. Indeed at every split the two deviations from half the nominal length have absolute values summing to at most the parent's absolute deviation plus twice its displacement. Consequently
$$
                       E_0\sum_i|l_i-s|\le C n(\log s)^{1/3}.    \tag{14}
$$

**Short leaves.** Stop a branch at length at most 1 if this comes before depth $d$. The omitted payments there are at most the stopping bias by the signed recursion. Pad each stopped interval with zero lengths to keep $n$ entries. This preserves the sum in (14) for $s>1$. Every nonempty leaf has length at least $1/4$. By the chord identity the remaining payments are at most the energy $\sum(\Delta_I W)^2/|I|$ on the nonempty leaves. Use $l_i$ for the padded list. The expected number of leaves shorter than $s/2$ is at most $C n(\log s)^{1/3}/s$ by (14). This controls the omitted bias too for $s>2$.

Here is the oscillation estimate used twice below. At scale $r$, the squared oscillation over any given cell of width $r$ extended by a fixed multiple of $r$, divided by $r$, has tail at most $C e^{-c u}$ at $u>0$. Hence for any selected multiset of cells of bounded multiplicity, the expected sum of these variables is at most $u$ times the expected count plus $C(1+\ell/r)e^{-c u}$ by integrating the excess at **all** cells. On the short nonempty leaves use dyadic scales $[r,2r)$ from $1/4$ up to $s/2$, classifying by left endpoint and extending by $2r$. The leaves are disjoint, so the multiplicity at each scale is bounded. Take $u$ a sufficiently large constant times $\log s$. Summing yields expected short-leaf energy $O(n(\log s)^{4/3}/s)$.

**Rounding the longer leaves.** Take $k=\lceil\sqrt s\rceil$, $a=s/k$. Round every endpoint $t$ to $a\lfloor t/a+U_0\rfloor$ with a single independent uniform $U_0$ on $[0,1]$. The outside endpoints remain exact. Write $j_i$ for the rounded lengths in grid steps, giving a nonnegative integer vector of sum $nk$. The shared shift gives
$$
               E\sum_i|j_i-k|=E_0\sum_i|l_i-s|/a .
$$
Indeed conditional on a fixed list, $j_i$ is one of the two nearest grid integers bracketing $l_i/a$, has that mean, and the absolute deviation from the integer $k$ is affine between those two grid integers.

For every deterministic such list $j$, let $G_j$ be the energy of the corresponding nonempty rounded intervals. It is chi-squared with at most $n$ degrees of freedom by independence of the Brownian increments. Give each list weight
$$
         w_j=(1+2/(s-1))^{-n} s^{-\sum_i |j_i-k|}.
$$
The weights sum to at most one even allowing all integer lists. For the random selected list $J$, use $w_J e^{tG_J}\le\sum_j w_j e^{tG_j}$ and Jensen. For $0<t<1/2$,
$$
          t E G_J\le-\tfrac n2\log(1-2t)+E\log(1/w_J).
$$
The last term is $O(n s^{-1/2}(\log s)^{4/3})$ by (14). Use $t=s^{-1/4}(\log s)^{2/3}$ for large $s$.

A leaf of length at least $s/2$ has rounded length at most $(1+2a/s)$ times its actual length and stays nonempty for large $s$. The squared errors in its Brownian increment from moving both endpoints, divided by its actual length and summed over these leaves, have expectation $O(n(a/s)\log s)$. Use the oscillation estimate at scale $a$ with at most $2n$ endpoints. Multiplicity is bounded since the long leaves have length at least $s/2$. Apply the triangle inequality in $L^2$ to the vector of increments divided by the original square roots of length. The rounded contribution to its norm is at most $\sqrt{(1+2a/s)E G_J}$ and the error norm is $O(\sqrt{n(a/s)\log s})$. Squaring and adding the short-leaf bounds proves (13).

Together, (11) and (13) identify the limiting least average charge as well as the free average when both $n$ and $s$ diverge. A bridge starting at a selected pin can be more expensive. To use this result near the equal-bin comparison one needs effective finite-length prices with $s$ bounded, or a comparison with the actual costs of the $n$ remaining subtrees. The present limit alone gives at most order $1/s$ after dividing by the root length.

## The large deviation rate of the signed payments

**Paper.** The universally valid lower tail of the first many generations has the **same exponential rate as independent squared normals**. On a fresh root the upper tail has that rate too. This holds at all relative growth rates of the two parameters below. The proof has not had independent AI review. No human has read this.

Let $n=2^d\to\infty$ and $s=\ell/n\to\infty$, and write $D=D_{\ell,n}$ for the sum of the capped signed payments in (6). Define
$$
  \Lambda(t)=-\tfrac12\log(1-2t)\quad(t<1/2),\qquad
  I(x)=\tfrac12(x-1-\log x)\quad(x>0).
$$
Then for every $0<x<1$,
$$
       \lim \frac1n\log\sup_U \Pr_U(D\le nx)=-I(x).             \tag{35}
$$
The same limit holds along **every** sequence of incoming histories with $E_U D/n\to1$. In particular this includes histories asymptotically attaining (11). For a fresh root, or for upper tests of free probability $e^{-o(n)}$, $D/n$ obeys the full large deviation principle at speed $n$ with rate $I$, setting $I=+\infty$ at nonpositive arguments.

These are statements about the actual continuous signed winners on a **single** tree. Its $n$ residual subtree costs can still be added for the lower bound on full pruning. There is no assertion of independence from those costs. The regime $s$ bounded, which matters for the constant 3, remains outside this theorem.

### A uniform bound for small sums

Write $Q_v$ for the summand at a node and $J_v=\sup_p V(p)_+$ for the residual from the midpoint decomposition in (12). For absolute constants $c,C>0$, conditional on the signed ancestors,
$$
      E_U e^{c J_v^2}\le C,\qquad
      l_v^3\xi_v^4\le 32(Q_v+J_v^2).                            \tag{36}
$$
For the first bound, under the free bridge the two midpoint residual processes have a Gaussian supremum tail by reflection of the two bridges on their half intervals and the lower bound on the search radii. They are independent of the midpoint. At each fixed midpoint the extra upper tests can only decrease that supremum in stochastic order by association. Pass to contacts by truncation. For the second bound, on saturation $l_v^3\xi_v^4\le Q_v$. Otherwise (12) gives $l_v^{3/2}\xi_v^2/4\le J_v+|Z_v|$.

Put $H=(\log s)^2$. Outside an event of probability at most $d C^n e^{-cnH}$, the sum of $J_v^2$ at **each** level is at most $nH$. Indeed the conditional laws given earlier signed pins are independent across a level. We use a union bound across levels since $J_v$ can depend on the descendants. On this event of high probability, when $D\le nH$, Hölder gives for level $i$
$$
      \sum_{|v|=i} l_v\xi_v
       \le (64nH)^{1/4}\Big(\sum_{|v|=i} l_v^{1/3}\Big)^{3/4}
       \le (64nH)^{1/4} 2^{i/2}\ell^{1/4}.
$$
Use the geometric sum and the pathwise length argument of (14). At every frontier of $k=2^i$ nodes, $i\le d$, we have
$$
           \sum_{|v|=i}|l_v-\ell/k|\le Cn(sH)^{1/4}.            \tag{37}
$$

Fix a block size $b=2^h$, $h\ge1$. Use the last $h$ generations, with $k=n/b$ starting intervals. By (37) all but $o(k)$ start at lengths at least $sb/2$. For a fixed $t<0$, uniformly in these lengths and their incoming histories, the conditional moment of the block payment is at most
$$
              \exp((b-1-D_b)\Lambda(t))+o(1).
$$
Indeed on any sequence with bounded scaled midpoint means the [fixed depth comparison](#from-the-grid-to-continuous-cart) and (33) give this by bounded convergence in probability of the difference of the exponentials. If the absolute midpoint means tend to infinity, the root payment tends to infinity in probability by the same convex mean argument. Subsequences prove the uniform assertion.

When bounding $E_U e^{tD}$ discard the exceptional event from (36) at its probability cost, and the part $D>nH$ at cost $e^{tnH}$. Enlarge the remaining event to just the stated count of long blocks. This event uses **only the earlier signed pins**, so one may multiply the conditional moment bounds. The earlier payments and the short blocks give factors at most one. Taking the upper limit and then $b\to\infty$ yields
$$
             \limsup\frac1n\log\sup_U E_U e^{tD}
                                  \le\Lambda(t),\qquad t<0 .      \tag{38}
$$

### The free upper tail

Here we prove the reverse side needed for positive moment parameters,
$$
      \limsup\frac1n\log E_0 e^{tD}\le\Lambda(t)
                                      \qquad (0<t<1/2).           \tag{39}
$$
Use Brownian motion since common linear trends cancel in the noise contrasts. Stop additionally at lengths at most $\delta=s^{-1/4}$, padding with zero lengths at that leaf to keep $n$ entries. As in (13) the omitted charge is at most $n\delta^3/12$, and (37) for the final list is unchanged when it holds. All nonempty lengths are at least $\delta/4$. The remaining sum of payments is bounded by the energy in the nonempty intervals by the chord identity.

We give the details of the exponential cost of rounding. Approximate the nonempty intervals by a deterministic list, using a radius $r_j$ for the possible error at each endpoint $j$. Use zero error at root ends. Suppose the error neighborhoods of the distinct endpoints are disjoint, with $r_j$ at most $\eta$ times each adjacent true length, $\eta=o(1)$. For each fixed list and radii the energy on any such true intervals is bounded by
$$
            (1+e)(1+2\eta) G + C(1+1/e)\eta\sum_j O_j ,
$$
where $e>0$, $G$ is the rounded energy and $O_j$ is the squared oscillation in the neighborhood divided by $r_j$ for positive radii. Indeed the increment changes by at most the sum of the two oscillations, and the rounded length is at most $1+2\eta$ times the actual length. The variable $G$ is chi-squared with at most $n$ degrees of freedom. The $O_j$ are independent across distinct neighborhoods with a common exponential moment bound by reflection. They need not be independent of $G$. At parameter $0<t<1/2$ take $e=\eta^{1/3}$ and apply Hölder with exponents $1+e$ and $(1+e)/e$. The log moment of the displayed bound divided by $n$ is at most $\Lambda(t)+o(1)$ uniformly over the lists. Indeed the coefficient of $G$ in the first moment tends to $t$, and the other exponential parameter is $O_t(\eta/e^2)=o(1)$.

First round every interior endpoint on a mesh $1/s$ with that error radius. This gives disjoint neighborhoods for large $s$. The number of nondecreasing lists with padding is at most $\binom{\lceil ns^2\rceil+n+2}{n}$ times $2^{O(n)}$, with the extra factor allowing the pattern of padding. The outside endpoints remain exact. Thus for fixed $0<u<1/2$,
$$
                 \log E_0 e^{uD}\le O_u(n\log s).
$$
In this count and below one sums the exponential bounds over all possible deterministic lists. For (39) take $t<u<1/2$. The part $D>nH$ is negligible on the exponential scale by the factor $e^{-(u-t)nH}$. The part exceptional in (36) is negligible too by Hölder with exponent $u/t$.

For the remaining paths take the common shift rounding of (13), with $k_0=\lceil\sqrt s\rceil$ steps per nominal length and step $a=s/k_0$. By (37) some shift gives a rounded integer list with
$$
           \sum_i |j_i-k_0|\le C n(sH)^{1/4}/a=o(n).
$$
The number of such lists is $e^{o(n)}$ by counting nonnegative integer deviations with this sum bound and assigning signs only at nonzero entries. Each determines the rounded positions without knowing the shift. Mark every entry of true length below $s/2$, including zeros. There are at most $C n(sH)^{1/4}/s$ of them. Record which are zero and refine both ends of each short nonempty interval to the mesh $1/s$. Refine a distinct endpoint only once and identify repeated endpoints across padding. The marks and choices still cost $e^{o(n)}$ in total, since there are $O(1+as)$ choices per refined endpoint and the proportion marked times $\log s$ tends to zero.

For a refined endpoint use error radius $1/s$, for the others $a$. The latter have only long neighbors, so both radii meet the conditions above with $\eta=O(s^{-1/2})$. Discard unrealizable lists. This proves (39) by summation, including the $o(n)$ omitted charge. Conditioning on any upper tests of probability $e^{-o(n)}$ preserves the bound simply by dividing by that probability.

### The matching conditional moments

Suppose $E_U D/n\to1$. For any fixed $b$ as above, with probability tending to one there are $k-o(k)$ long blocks. This follows from Markov's inequality at $nH$ and (36)–(37). By (5)–(6) and (33) the expected sum from those blocks alone is at least $k(b-1-D_b-o(1))$. Hence
$$
               E_U Q_{\rm root}=o(n),
$$
by first taking $n,s\to\infty$ and then $b\to\infty$. The incoming root midpoint pressure therefore satisfies $B_{\rm root}=o(\sqrt{\ell n})$. Indeed put $m_0=-E_U N$ for the standardized midpoint. We have $B_{\rm root}=\sqrt\ell\,m_0$. If $m_0$ diverges, convexity bounds the mean noise uniformly above by $-m_0/2$ on the search in standardized units, and the centered supremum is tight by (10). With probability tending to one the root pays at least $\min(m_0^2/16,\ell^3/96)$. This implies $m_0=o(\sqrt n)$, also covering bounded subsequences.

Stop at the block starts or on first going below length 6. The [joint midpoint estimate](cart-walls.md#averaging-the-change-at-both-midpoints) (97) gives
$$
         E_U\sum_{\text{long blocks}} B_j
                 \le B_{\rm root}+O(k)+O(E_U D).
$$
Use nonnegativity to drop stopped arms. Only an absolute finite constant in (97) is needed, which already follows from the comparison with the integrable parabolic maximum in its proof. Compare each long block, given all earlier pins, to a fresh bridge of its length. The middle $[4^{-h},1-4^{-h}]$ in relative time contains all searched ordinates of its first $h$ levels. Use [the enlargement estimate](cart-walls.md#pricing-all-the-terminal-costs) (92) on that block alone with the free reference. Its right side is at most $C_b B_j/\sqrt{sb}$ by the translation estimate preceding (91). Hence the **expected average** total variation on these middle intervals, counting short blocks as errors of one, tends to zero. In fact the pressure contribution is at most
$$
     \frac{C_b}{k\sqrt{sb}}\big(o(\sqrt{\ell n})+O(n)\big)=o(1).
$$

Write $D_j$ for the block charge, $D_*$ for the preceding charges and $\mathcal F$ for the signed history through the block starts. Fix $t<1/2$ and $\epsilon>0$. On all but an expected $o(k)$ blocks we have
$$
 \begin{aligned}
 E_U[D_j\mid\mathcal F]&\ge b-1-\epsilon,\\
 \log E_U[e^{tD_j}\mid\mathcal F]&\ge (b-1)\Lambda(t)-\epsilon .
 \end{aligned}
$$
Indeed truncate both nonnegative variables above at large fixed constants, using convergence to the free $\chi^2_{b-1}$ experiment at fixed depth and the total variation estimate. The log claim uses positivity of the limiting moment. Declare as good precisely the blocks satisfying these two inequalities. The expected total of $D_*$ and the bad block charges is at most $k(1+\epsilon+o(1))$ by the assumed mean limit.

By conditional independence and Jensen,
$$
 \log E_U e^{tD}\ge
 E_U\left[tD_*+\sum_j\log E_U(e^{tD_j}\mid\mathcal F)\right].
$$
On bad blocks use the conditional mean times $t$ by Jensen again. For $t\ge0$ the resulting terms and $tD_*$ are nonnegative. For $t<0$ the last total cost estimate controls their negative contribution. Divide by $n$, take the lower limit, then let $b\to\infty$. This proves the lower bound $\Lambda(t)$ for every $t<1/2$.

### From the moments to the rate

Equations (38) and (39) imply the mean hypothesis by Jensen and the derivatives at zero for every conditioning of free probability $e^{-o(n)}$. Thus the normalized log moments converge to $\Lambda$ on its full open domain in this case. At and above $1/2$ the limit is infinite by monotonicity in $t$. The Gärtner–Ellis theorem applies since the limit is differentiable on the interior containing zero and steep at the finite boundary. Its Legendre transform is the stated $I$.

For general histories with the mean hypothesis the same log moment convergence holds on $t<0$ by (38). To obtain the probability lower bound for $0<x<1$, exponentially tilt by $t=(1-1/y)/2$ with $0<y<x$. Under the tilt $D/n$ concentrates at $\Lambda'(t)=y$, by exponential Markov with small positive and negative changes of $t$. Undo the tilt on $|D/n-y|\le\epsilon<x-y$. The lower rate for $n^{-1}\log\Pr_U(D\le nx)$ is at least $-I(y)-|t|\epsilon$. Shrink $\epsilon$ and take $y\uparrow x$. The matching upper bound uses (38) directly at the optimizer for $x$, uniformly in $U$. This proves (35) since the free case is available.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the displacement algebra, a rounded increment estimate for $2\eta\le e$ and the negative-parameter summation in `Layers.rate_move`, `Layers.rate_round` and `Layers.rate_log`. The probability comparisons, counting and limits are on paper.

## What a cheap parent leaves to its children

**Paper.** At large lengths a single midpoint cutoff gets within $O(1/\ell)$ of the least possible one-split payment. The first correction has order $1/\sqrt\ell$. Moreover, along *any* sequence approaching the limiting least price at the parent, the two child noises jointly approach **independent standard normals**. Their expected payments tend to two in sum. Thus a history achieving the limiting minimum at the parent cannot achieve that minimum even once more in either child. These statements concern the first few levels of a large node. They do not assume the same behavior near the pruning scale. The proof has not had independent AI review. No human has read this.

Write $N=2Y(1/2)$, $Z_*$ for the signed winner's noise, $Q=D_{\ell,2}$ and $E_b$ for the free law given $N\le b$, where
$$
             (1-b^2)\Phi(b)=b\phi(b),\qquad 0<b<1 .
$$
Here $b^2=e_2$ as in (8). The equation has exactly one such solution since the left minus the right side starts positive, ends negative and has derivative $-2b\Phi(b)$. For a two-sided standard Brownian motion $B$ starting at 0, let $T$ maximize $B(t)-t^2/4$ on the real line. Then
$$
 \begin{aligned}
  0\le E_b Q-\inf_U E_U Q&=O(1/\ell),\\
  \inf_U E_U Q
   &= b^2-\frac{4\phi(b)}{\Phi(b)}\frac{E B(T)}{\sqrt\ell}
                +o(\ell^{-1/2}).                                  \tag{15}
 \end{aligned}
$$
The constant $E B(T)$ is finite and positive. The same two assertions hold for the payment $\min(G,Z^2)$ evaluated at the **absolute** winner. For either payment the child assertion above applies when its expectation tends to $b^2$.

### Stability of the midpoint test

Set $S=E_U N^2-b^2$. For $0<a<1/2$, consider a function $F$ of the path on $[a,1-a]$ with conditional fourth moment to the power $1/4$ at most $C(1+|n|^r)$ given $N=n$, under both the tested and the free laws. Assume $E_U N^2$ is bounded by a fixed constant. Then
$$
          S\ge0,\qquad |E_U F-E_b F|\le C'\sqrt S ,             \tag{16}
$$
where $C'$ depends only on the given bounds, $r$ and $a$. In particular the entire interior path has this total variation bound. Functions may depend on $\ell$.

Use positive-probability tests first. Write $g(n)=\Pr(U\mid N=n)/\Pr(U)$. It is decreasing by moving the pin with the two residual bridges fixed. By layers, for a probability measure $\pi$ on $(-\infty,\infty]$,
$$
        g(n)=\int\frac{1_{n\le t}}{\Phi(t)}\,\pi(dt),\qquad
        S=\int \left(1-\frac{t\phi(t)}{\Phi(t)}-b^2\right)\pi(dt)
$$
up to null sets, taking the fraction in the second integral as zero at infinity. The integrand is the excess second moment after truncation. It is at least $c\min((t-b)^2,1)$ for a constant $c>0$. Indeed multiply by $\Phi(t)$ to obtain the integral of $(n^2-b^2)\phi(n)$ through $t$. It is positive up to $-b$, decreases to zero at $b$ and increases thereafter, with strictly positive second derivative at $b$. The excess diverges at $-\infty$. This proves $S\ge0$.

Put $w(n)=1+|n|^r$, $g_b(n)=1_{n\le b}/\Phi(b)$. For $S\le1$ we have
$$
         \int w|g-g_b|\phi\le C_1\sqrt S .
$$
For thresholds within $b/2$ of $b$ this follows by integrating the difference of the two normalized truncated densities, bounded in weighted norm by a constant times $|t-b|$. The other thresholds have total mixing mass $O(S)$. Under the mixture all moments of $N$ are bounded by (10) and the second moment assumption. Cauchy–Schwarz on the joint law of threshold and ordinate suffices. For $S>1$ the asserted expectation bound is immediate from the moment assumptions.

It remains to compare the conditional laws given $n\le b$ at the same pin. For $g(n)>0$ their distance in total variation on $[a,1-a]$ is at most
$$
           \min\left(1,C_a\frac{g(n-1)-g(n)}{g(n)}\right).        \tag{17}
$$
Apply [the enlargement argument](cart-walls.md#lowering-the-parent-pin) of (21) separately on the two halves, with **no signed ceiling**, $q=1/2$, $\delta=1$ and revealed times from $2a$ towards the pin in half-interval units. Lowering $n$ by one raises the conditional bounds on each residual bridge by $t/\sqrt2$ at time $t$ measured from its remote end. The reference residual law is unchanged. Thus (23) holds by shifting the revealed ordinates and linearly interpolating to the endpoints, and (24) applies directly to free Gaussian inputs. The two ratios of passage probabilities multiply to $g(n-1)/g(n)$ when tests at the midpoint pass. The sum of their excesses bounds the distance up to the constant in (21), giving (17).

By coupling and Hölder the conditional expectation difference is bounded by $2Cw(n)$ times (17) raised to the power $3/4$. Integrate against $g\phi$ up to $b$. On $[0,b)$, $g(n)\le2$, and the layers contributing to $g(n-1)-g(n)$ have $n-1\le t\le n$ up to endpoints. Their weight after division by $\Phi(t)$ is at most $C_2 S/(b-n)^2$. The integral is bounded by a constant times
$$
       \int_0^b\min(1,S^{3/4}(b-n)^{-3/2})\,dn=O(\sqrt S).
$$
On $n<0$,
$$
             \int_{-\infty}^0 w(n)(g(n-1)-g(n))\phi(n)\,dn
                         \le C_3 S^{3/4}.
$$
Indeed keep only the first term with thresholds $t\le0$, of mixing mass $O(S)$. Changing variables $y=n-1$ introduces the factor $e^{-y-1/2}$. The fourth moment of $w(y+1)e^{-y-1/2}$ is bounded under the mixture by (10). Apply Hölder. Using Hölder again with $\int wg\phi$ bounds the integrated conditional difference on this half by $O(S^{9/16})$. On $n>b$ the marginal error bound already pays for everything. This proves (16).

For endpoint contacts one can take common positive inward gaps and subtract the linear interpolation of the shifted endpoint values, giving ordinary upper tests. The total variation bound for bounded functions passes first on continuous cylinders, then to all interior events by regularity. For the unbounded winner functions used below take the limit of the expectation inequalities themselves, using the [collar bounds](cart-walls.md#the-transfer-inequality), almost sure uniqueness and uniform integrability. All constants are uniform for bounded second moment of the midpoint.

### Size of the increase at a continuous winner

Let $I=Z_*-N$. At the winner $I\ge A(1-h)\ge0$. For $\ell\ge1$ and each $p\ge1$,
$$
   E_U[(\sqrt\ell I)^p\mid N=n]\le C_p(1+|n|^{2p}/\ell^p).       \tag{18}
$$
Use positive gaps as above. In the two Brownian motion coordinates of §1, the event $I\ge t>0$ requires a hit by one of the motions of
$$
 B(u)\ge\max(t,cA u^2)-|n|u/2,\qquad 0\le u\le2,\qquad c=1/18.
$$
Indeed $H(1-h)=H u^2/((H+1)^2(H^2+1))\ge c u^2$ there, since $(H+1)^2/H$ and $H^2+1$ increase for $H\ge1$ and the product at $\sqrt3$ is below 18. The hitting event is increasing, so the earlier tests only decrease its probability, by conditional bridge association. For $t\ge n^2/(cA)$ put $u_0=\sqrt{t/(cA)}$. The displayed boundary is at least $(t/2)\max(1,u/u_0)$. Extend each free motion to positive times, reflect before $u_0$ and invert time and reflect afterwards. The probability is at most $8\bar\Phi((cA)^{1/4}t^{3/4}/2)$. Integration proves (18).

Consider lengths tending to infinity and tests with $E_U Q\le2$. The argument after (10) gives a uniform bound on $E_U N^2$ and on all moments of $\sup|Y|$. In fact the latter has a uniform Gaussian tail by the dyadic union bound there, using thresholds $v\sqrt{1+j}\,2^{-j/2}$ for large $v$. Clipping the signed square changes the expectation by $O(e^{-c'\ell^3})$. The same holds for replacing it by the clipped absolute-winner payment, since disagreement requires $\sup |Y|\ge c''\ell^{3/2}$. Conversely that payment dominates $Q$ by [the signed comparison](cart-walls.md#a-capped-payment-on-the-signed-tree), or directly since on disagreement the absolute winner has noise magnitude at least the minimum signal if its score is negative.

Apply (16) with $a=1/4$ to $N\sqrt\ell I$ and $\ell I^2$, using (18). Subtracting the expansion of $(N+I)^2$ under the two laws gives
$$
       E_U Q-E_b Q\ge S-C\ell^{-1/2}\sqrt S-O(e^{-c'\ell^3}).      \tag{19}
$$
Completing the square gives the first assertion of (15) since $E_b Q\to b^2$ by (18). Laws with $E_U Q>2$ cannot improve the infimum. If $E_U Q\to b^2$, then $S\to0$. By (16) the interior path is close in total variation to the free path conditioned only at the midpoint. As in (6), the contrasts at any fixed number of levels differ by $o_P(1)$ from the dyadic ones. The latter, except for $N$, are independent standard normals independent of $N$ under the midpoint test. Uniform moments give convergence of the expected payments too. Switching to the actual absolute rule at any fixed number of levels makes a vanishing difference by the same tail estimate.

### Identifying the first correction

It remains to evaluate $E_b[N\sqrt\ell I]$. On each side at physical distance $|d|$ from the midpoint use $u=4|d|/(\ell-2|d|)$ and couple the two free residual motions to the two sides of $B$ by taking their values as $2B(\operatorname{sgn}(d)\ell u/4)/\sqrt\ell$. Uniformly on compact sets of $d$,
$$
   \frac{\sqrt\ell}{2}(Z(d)-N)\to B(d),\qquad
   \frac{\sqrt\ell}{2}(Ah(d)+Z(d)-A-N)\to B(d)-d^2/4
$$
almost surely. The winning displacement satisfies $d^2\le2\sqrt\ell I$, so it is tight by (18). The [parabolic maximum](greedy-entrance-audit.md#1-a-random-monotone-map) is almost surely unique and finite. Hence $\sqrt\ell I$ converges jointly with $N$ to $2B(T)$ independent of $N$. Uniform integrability follows from (18). Positivity follows from Brownian oscillation at zero. Finally $E_b N=-\phi(b)/\Phi(b)$. Expanding the square gives the second assertion of (15).

## Full pruning under arbitrary incoming upper tests

**Paper, conditional on the fixed-root estimates.** An arbitrary incoming history cannot lower the leading risk, even if it is chosen separately at every length and has arbitrarily small passage probability. The entire phase profile survives. This result includes the subtrees below the first large generations. It has not had independent AI review. No human has read this.

Write $K_R$ for actual optimal pruning cost **excluding** common root noise, and $P$ for the [fresh periodic profile](cart-long.md#1-statement-and-consequence-for-equal-bins) in physical units. Put $B>1+\max P$ and allow $B=\infty$. For the incoming tests of (5), for all $0<\gamma<2/5$,
$$
       \inf_U E_U\min(K_R/R,B)=P(\log_2 R)+O_\gamma(R^{-\gamma}).  \tag{20}
$$
In particular one can take a single set of arbitrary upper tests at a large root. One cannot renew that freedom at every small descendant when computing the left side.

The input is [the uniform placement estimate (U)](cart-status.md#how-much-can-unrestricted-placement-save) with every exponent $\beta<1/2$, including its arbitrarily high polynomial probability, and Hölder continuity of $P$ of every order below $1/2$. These follow on paper from the [fixed-root estimates](cart-recovery.md#1-conclusions) as explained there. Only the lower half of the placement estimate is needed. The proof uses windows with sizes chosen from the *deterministic mean path*. Conditional concentration alone at a fixed location would be insufficient, because both endpoints of a selected subtree are random.

### Testing a whole window

In physical time write $W$ for the root noise bridge and $\mu=E_U W$. Consider a fixed window $[x-2t,x+2t]\subseteq[0,R]$. Subtract the chord on this window and divide by $2\sqrt t$ in unit time, obtaining a bridge $Y$. Write
$$
        d_t(x)=\frac{\mu(x-2t)+\mu(x+2t)-2\mu(x)}{2\sqrt t}
                     =-E_U[2Y(1/2)]\ge0 .
$$
Call the window admissible if $d_t(x)\le1$. On such a window the following holds for any $D>0$ and $0<\beta<1/2$. Except with probability $O_{D,\beta}(t^{-D})$ under $U$, **every** subinterval $I$ containing $x$, $t/16\le |I|\le t$, satisfies
$$
             K_I/|I|\ge P(\log_2|I|)-C_{D,\beta}t^{-\beta} .      \tag{21}
$$
Here $K_I$ excludes its own common noise. In particular it is invariant under the chord removal. Constants are independent of $U,R,x$.

Under a free window bridge this is (U) at three scales $t,t/2,t/4$, translated and with the fixed change of units. Use a free Brownian motion before chord removal. The discarded common energy per length is at most $O_D((\log t)/t)$ outside a set of probability $O_D(t^{-D})$ by reflection on the whole window. The event in (21) only uses the middle half of the window bridge.

Here is a useful change of law for this event. Under the tests the mean of $Y$ is convex and has norm at most one by the midpoint bound. Its centered supremum has a uniform Gaussian tail as after (18), since (10) applies to the window contrasts with their free bridge variances. Thus, off an event of probability $O_D(t^{-D})$, the whole middle half is above $-v$, where $v=C_D\sqrt{\log t}$ for $t\ge2$. On paths above $-v$ the density on the middle half relative to the free bridge is at most
$$
       1/\Pr_0\{Y\le -v\text{ throughout the middle half}\}
                        \le C\exp(C(v+1)^2).                    \tag{22}
$$
Indeed on any finite set of middle ordinates including the two ends of that half, the likelihood is decreasing. Under the original free bridge the residual window is independent of the exterior and the window pins. Given the revealed ordinates interpolate between them, adding independent bridges. Raising the ordinates only tightens the tests on the innovations, also when integrating over the exterior. A decreasing density is bounded at a vector above $-v$ by the reciprocal of the mass below $-v$. For the last inequality put both end ordinates of the middle half in $[-v-2,-v-1]$ and use pinned reflection between them. For a cylinder event require also that the revealed ordinates exceed $-v$. This gives the upper bound by the constant in (22) times the free cylinder probability. Pass to contacts first for open cylinders by weak convergence, then by regularity. Restricting the tested measure to paths strictly above $-v$ only reduces the left side. Extend the resulting domination on cylinders by the monotone class theorem and use the tail estimate for the discarded mass. The tests need no uniform lower bound on their own probability. Take a sufficiently large free failure exponent in (U) to absorb (22), proving (21). Use completed measures for the simultaneous statement as in (U).

### How much of the root admits a given size?

Let $M=\|\mu\|_\infty$, and set
$$
                p=1/R+M^2/R^2,\qquad T=R^{2/3}p^{-1/3}\le R .
$$
For large $R$ and $M\le C_0 R$ we have $T\to\infty$ uniformly. For each $x$ take $s(x)$ to be the largest admissible dyadic size $t=2^j\ge1$, or zero if none exists. It depends on the law only. For dyadic $1\le t\le T$,
$$
                |\{x:s(x)<t\}|/R\le C(t/T)^{3/4}.               \tag{23}
$$
Indeed exclude distances less than $a\ge4t$ from the ends. On $[a-2t,R-a+2t]$ the derivative of the convex mean ranges over an interval of length at most $4M/a$ by the secant bounds. The numerator of $d_t(x)$ is the integral of $(2t-|y-x|)_+$ against the second derivative measure of $\mu$. Hence the integral of $d_t(x)$ over the retained part is at most $C t^{3/2}M/a$. Divide by $R$ and take $a=4R(t/T)^{3/4}\ge4t$. The discarded fraction and the bound from this integral are both $O((t/T)^{3/4})$. When $a\ge R/2$ use the trivial bound.

Moreover if $s(x)=t\ge4$ and $|y-x|\le t/4$, then $s(y)\ge t/4$. The smaller triangular kernel divided by $2\sqrt{t/4}$ is bounded by the larger one divided by $2\sqrt t$, since its support lies within $3t/4$ of $x$.

Grow the signed tree and stop a branch at the first interval $I$ with
$$
         |I|\le1 \quad\text{or}\quad 4|I|\le\max_{y\in I}s(y).
$$
All tests on a proposed interval are measurable since the windows of each admissible size form a closed set. The root splits for $R>1$. For $s(x)=t\ge16$, the stopped interval containing $x$ has length in $(t/16,t]$. The lower bound uses the parent which failed the test and the quarter rule. For the upper bound take a maximizing $y$ and use the triangular comparison. Boundary points shared by two intervals have no effect on spatial integration.

### Accounting for the phase at the frontier

For a signed node of length $l\ge1$ write $D$ for its physical displacement, $\xi=D/l$ and $Q$ for its capped payment. There is a pathwise bound
$$
             D^2\le C(Q/l+J),\qquad E[J\mid\text{signed history}]\le C,       \tag{24}
$$
with $J\ge0$. On saturation $D^2\le 6Q/l$. Otherwise $D^2\le2\sqrt l I$ with $I$ as in (18). The excess of $2\sqrt l I$ over $C N^2/l$ has positive part of bounded conditional mean by the tail proof of (18). For $N\ge0$, $N\le Z_*$, and for $N<0$, $|N|\le\sqrt3(|Z_*|+\sup V_+)$ by the regression in (12). The squared residual supremum has bounded expectation as there. These terms give $J$. Use the signed pin law to condition at each address. Positive gaps followed by the contact limit suffice for the expectation of the continuous-path bound with its unique winner.

Fix a constant $B_0>1+\max P$ no larger than $B$. Write $E$ for the event $K_R\le B_0 R$. Put
$$
            H_u(x)=\sum_{I\ni x,\ |I|\ge u}\xi_I
$$
in the entire signed tree. For $u\ge1$,
$$
         \left(E_U\frac1R\int 1_E H_u(x)^2\,dx\right)^{1/2}\le C/u.          \tag{25}
$$
At lengths in $[v,2v)$ almost every point belongs to at most three nodes, by balance. There are at most $3R/v$ nodes in that range. The sum of their $Q$'s is at most $K_R$ pathwise by the signed recursion. In the sum of (24) use $E$ on the first term only, dropping it from the nonnegative $J$ terms **before** taking conditional means. The length test is in the signed history. Hence $E_U[1_E\sum D^2]\le C R/v$ in this range. Integrating the squared displacement fractions with multiplicity at most three gives a bound $C/v^2$ after division by $R$. Sum the norms over $v=u2^j$.

On the set $s(x)=t\ge16$ the stopped length $l$ has phase differing from $\log_2 R$ modulo one by at most $C H_{t/16}(x)$, by adding $\log_2(1\pm2\xi_I)$ along the address. Let $f_t$ be this set's fraction of the root. By (25), Hölder continuity of order $\beta$ and Hölder's inequality, the expected spatial average of the absolute profile change there, with indicator $1_E$ and denominator $R$, is at most
$$
                         C f_t^{1-\beta/2}t^{-\beta}.
$$
By (23) at size $2t$, or the trivial fraction one for $2t>T$, the sum over dyadic sizes is $O(T^{-\beta})$, since $(3/4)(1-\beta/2)>\beta$ for $\beta<1/2$. The error in (21) integrated on these same sets, including the bounded loss of the profile on exceptions, is also $O(T^{-\beta})$. Indeed the sizes here are deterministic at a given $x$ even though its stopped interval is random. The remaining set $s(x)<16$ costs $O(T^{-3/4})$ in the profile by (23).

### Paying for a strongly bent mean

Pathwise $K_R$ is at least the first signed payment $Q_R$ plus the sum of all stopped residual costs. On $E$ distribute each stopped cost uniformly over its interval and use (21) and (25). On the complement the clipped cost per length is at least $B_0$, enough to pay the profile and one more unit. We obtain for $M\le C_0 R$
$$
 E_U\min(K_R/R,B)\ge P(\log_2 R)+E_U\min(Q_R/R,1)-C T^{-\beta}.   \tag{26}
$$
On the middle half $\mu\le-M/4$ by convexity. With probability at least $1/2$ the centered path has norm at most $C\sqrt R$ by (10). Thus for $M$ larger than $8C\sqrt R$ the signed winning noise has magnitude at least $M/(4\sqrt R)$ on that event. Consequently
$$
                    E_U\min(Q_R/R,1)\ge c_{C_0}p-C'/R .
$$
If $M>C_0 R$, take $C_0$ sufficiently large depending on $B_0$. The same argument with probability at least $1-1/(2B_0)$ gives $Q_R/R\ge B_0$ on that event for large $R$, enough by itself.

Finally $T^{-\beta}=R^{-2\beta/3}p^{\beta/3}$. Minimizing $c p-C R^{-2\beta/3}p^{\beta/3}$ over $p\ge0$ costs at most $O(R^{-2\beta/(3-\beta)})$. This proves the lower bound for every $\gamma<2/5$. The free bridge gives the matching upper bound by the fixed-root mean estimate, subtracting the common unit and dropping clipping for that direction. This proves (20).

### A bounded length range is enough

**Paper, with the same inputs for necessity.** The strict long-root inequality is equivalent to the existence of $r>0$ and $c>3/L$ such that
$$
       E_U K_l\ge c l \qquad (r\le l\le4r,\ \text{all incoming }U).          \tag{27}
$$
For sufficiency, from a larger root use the signed frontier first reaching length at most $4r$. Every length there exceeds $r$. Drop the earlier nonnegative payments and apply (27) at each address. The sum of the lengths is the original length. For necessity apply (20) with the positive gap above $3/L$ and take $r$ sufficiently large. One may even require the clipped version of (27) with some finite $B$.

This criterion permits **arbitrary** histories at the starting scale, then requires genuine selected laws in the subtrees. A pointwise propagation using a fresh adversarial history at every small node is stronger. The [finite calculation](cart-finite.md#a-finite-test-with-arbitrary-incoming-laws) gives explicit allowances for reducing (27) to finitely many tests. The argument gives no numerical $r$ and does not settle whether (27) holds.

## The excess risk from the incoming mean path

**Paper, conditional on the fixed-root estimates.** There is a two-sided comparison for the **actual** optimal cost, uniform over (5). Earlier tests affect the answer to leading order through a second pruning problem on the same tree. Score this second problem using the deterministic mean path in place of the noise. This characterizes precisely when the cost per length agrees with the free profile. The proof uses both sides of (U). It has not had independent AI review. No human has read this.

In physical coordinates let $\mu=E_U W$ for the whole noise bridge. For a partition $\pi$ of $[0,R]$ set
$$
    G_f(\pi)=\sum_{I\in\pi}(\Delta_I f)^2/|I|,\quad
    B(\pi)=\sum_{I\in\pi}|I|^3/12,\quad
    H=\inf_{\pi}\{G_\mu(\pi)+B(\pi)\}.                           \tag{40}
$$
Take all finite interval partitions in $H$. Write $\mathcal T$ for the actual tree maximizing the absolute score with noise $W$ and let $D$ be the same infimum restricted to finite prunings of $\mathcal T$. The tree for $D$ is still random. In particular we do not rebuild it with $\mu$. As in (20), $K_R$ omits common noise. The bridge has zero total increment.

For every $0<\gamma<1/13$ there are constants independent of the incoming tests such that
$$
 \begin{split}
     H&\le D\le C H,\\
 E_U\left|K_R-RP(\log_2 R)-D\right|
             &\le C_\gamma R^{-\gamma}(R+H) \qquad(R\ge 2).
 \end{split}                                                     \tag{41}
$$
Thus along **any** sequence of histories with $R\to\infty$,
$$
       E_U K_R/R-P(\log_2 R)\to0
        \quad\Longleftrightarrow\quad H=o(R).
$$
The same equivalence holds for convergence of the random difference to zero in probability or in $L^1$. For necessity, on a subsequence with $H\ge c R$ the error in (41) divided by $H$ tends to zero in $L^1$, whereas $D/H\ge1$. For example $M=\|\mu\|_\infty=o(R^{2/3})$ suffices. The estimate for the least expected risk in (20) is more precise for the lower bound alone.

The comparison also applies to **averaging over conditional laws**. For a finite random frontier whose bridge laws given the history are of type (5), suppose every length $l_j\ge r\ge2$ and the conditional costs use the ordinary pruning problem in the remaining intervals. Sum the expected errors in (41). After division by $\sum l_j$, the bound is
$$
          C_\gamma r^{-\gamma}
              \left(1+\frac{\sum H_j}{\sum l_j}\right).
$$
Each $H_j$ uses the conditional mean given the exposed history. Thus vanishing average excess over the length-weighted profile, in conditional expectation along such frontiers with $r\to\infty$, is equivalent to $\sum H_j=o(\sum l_j)$. No independence between remaining intervals is needed for this implication. The statement concerns the remaining costs. A signed frontier for an absolute tree gives the [separate lower comparison](cart-walls.md#a-capped-payment-on-the-signed-tree) with those costs.

### Comparing deterministic partitions on any balanced tree

For any continuous convex zero-endpoint $\mu$, the first line of (41) holds on **every** tree with cuts in the middle half. To see this, take a comparison partition with cost $h>0$ and let $s=(12h)^{1/3}$. Its mesh is at most $s$. If $R\le32s$ the root alone suffices. Otherwise
$$
        \int_{3s}^{R-3s}|\mu'(x)|^2\,dx\le 6h .
$$
Indeed, when the derivative is negative, take the last comparison endpoint at or before each of $x-2s$ and $x$ respectively, giving two endpoints. Their separation is at least $s$, both are in $[x-3s,x]$ and the absolute secant slope is at least $|\mu'(x)|$ by convexity. Cauchy–Schwarz bounds its square by $1/s$ times the sum of comparison energies on this strip. Integrate, charging each energy for at most $3s$ of $x$. Use the reflected argument when the derivative is positive.

Stop the given tree at first lengths at most $12s$. Now all lengths exceed $3s$. The interior energies together are at most the integral above. At the first endpoint $v\le12s$, take the next comparison endpoint $w\in[v,v+s]$. Concavity of $-\mu$ gives $|\mu(v)|\le2|\mu(w)|$ and $\mu(w)^2/w\le h$ by Cauchy–Schwarz. The same holds from the other end. To avoid paying a bias on every interval, stop **only** the two boundary branches at this scale. On the rest refine arbitrarily far, still using the integral to bound the total energy. The two biases cost $O(s^3)$ together. Let $h$ tend to $H$. If $\mu$ is identically zero use arbitrarily small leaves. This proves the first line of (41).

We will use two consequences. If $H<cR^3$ for a sufficiently small absolute $c$, then $M^2\le C R H$. Indeed for $s<R/32$ a comparison endpoint in $[R/3,2R/3]$ has magnitude at least $M/3$. Also $H\le C M^{3/2}$ always. If $R\le4\sqrt M$ use the root. Otherwise use two boundary lengths $\sqrt M$ and refine in between. Convexity bounds the interior derivative by $\sqrt M$ in magnitude and the total variation by $2M$.

### Testing the conditional mean at one scale

For $0<a<R/2$ define
$$
      A(a)=\frac{\mu(a)^2+\mu(R-a)^2}{a}+
                     \int_a^{R-a}|\mu'(x)|^2\,dx .
$$
Then the exact criterion $H=o(R)$ is equivalent to
$$
                         A(R^{1/3})=o(R).                         \tag{45}
$$
Indeed $A(a)$ is nonincreasing by Cauchy–Schwarz. The proof with the comparison mesh above gives $A(3s)\le C h$ when $32s<R$. If $H=o(R)$ take $h=o(R)$ and eventually $3s<R^{1/3}$.

Conversely, for $0<b<a\le R/4$ one has $A(b)\le C(a/b)A(a)$. On $[b,a]$ the magnitude of $\mu$ is at most $2|\mu(a)|$ by concavity of $-\mu$ and its zero value at $R$. Comparison with the two end secants gives $|\mu'(x)|\le 2|\mu(a)|/x$ almost everywhere there. Apply the reflected bound at the other end. On taking boundary lengths $b$ and refining in between, $H\le b^3/6+A(b)$. Set $b=\epsilon R^{1/3}$ for any fixed $0<\epsilon<1$, divide by $R$, take the upper limit and let $\epsilon$ decrease to zero.

The power $2/3$ in the sufficient condition on $M$ is sharp. For example, impose just $W(x)\le -R^{2/3}$ at $x=1$ or at $x=R/2$. In either case the mean path is triangular with depth $M\sim R^{2/3}$ at $x$, by Gaussian regression and the normal tail ratio since the standard deviation is at most $\sqrt R/2$. For the central pin $A(R^{1/3})\le4M^2/R=o(R)$, so even this rare test leaves the leading risk unchanged. For $x=1$ the first term alone is asymptotic to $R$. In fact $H$ is bounded below by a positive multiple of $R$, by the necessity argument on every subsequence. The expected cost per length therefore stays strictly above its free profile by (41). This example concerns allowed starting tests, with no claim about how often either occurs in a CART ancestry.

### Removing the small biases from the mean cost

Stop the actual tree at first lengths at most $4t$, for $1\le t\le u$ with $R>4u$. Call these intervals the frontier. Minimize on this finite tree with the same deterministic mean energies and ordinary biases, except that **at the frontier** set the bias to zero. Write $D_t$ for the minimum. Then
$$
                0\le D-D_t\le C(u^3+(t/u)D_t).                    \tag{42}
$$
Collapsing deeper partitions decreases increment energy. Conversely, in a minimizing partition for $D_t$, stop the two boundary branches at first length at most $4u$ if they have not already stopped. Energy can only decrease and the added bias is $O(u^3)$. Every remaining frontier interval is at distance at least $u$ from both ends of the root. At any endpoint $x$ of this modified partition,
$$
               |\mu(x)|^2\le D_t\min(x,R-x)
$$
by summing increments from each end. Consequently the slopes on every remaining frontier interval lie in $[-\sqrt{D_t/u},\sqrt{D_t/u}]$ by comparison with the outer secants at its two endpoints. Refining these intervals to arbitrarily small mesh increases the energy on each by at most its length times the squared range of the derivative there, by subtracting its average. The sum of the ranges is at most $2\sqrt{D_t/u}$ by monotonicity. The total increase is at most $16tD_t/u$. This proves (42) including the case where no frontier interval remains.

### The contribution from the selected small intervals

The following estimates concern actual absolute winners. At a deterministic root under (5), all winners are almost surely unique by the [local perturbation argument](cart-finite.md#why-the-lower-approximation-converges). For contacts use the same argument on an interior rational interval. Conditional on its exterior and pins, the interior is an ordinary bridge under upper tests. The perturbation can be supported inside the selected node and away from all ancestral pins. Thus we may use (U) with its cheapest tie convention when estimating the costs on these random intervals.

Let $t=R^{2/13}$ and $u=(Rt)^{1/4}$, taking $R$ sufficiently large. For a frontier interval $J$ let $K_J$ be its actual cost after removing its own chord energy. We claim
$$
        E_U\sum_J \left|K_J-|J|P(\log_2 R)\right|
                  \le C_\gamma (R+H)R^{-\gamma}.                 \tag{43}
$$
For $H\ge cR^3$ this follows from $0\le K_J\le |J|^3/12$ and $|J|\le4t$. In the other case first compare at each interval's **own** phase. At a spatial point $x$ with admissible size $4t$, the two-sided version of (21) holds for the interval containing $x$. Indeed (U) is two-sided, the common energy removed from the free path has the stated tail and the domination (22) applies to either exceptional event. The fraction without this admissibility is bounded directly by the proof of (23), applied at $4t$, by
$$
                C t^{3/4} R^{-1/2}(1+H/R)^{1/4}.
$$
Here we used $M^2\le C R H$, and when $4t>T$ the bound holds trivially after increasing the constant. On this fraction and the exceptional sets use $C t^2$ per length. The expected error divided by $R$ is therefore at most
$$
       C_\beta\big(t^{-\beta}+t^{11/4}R^{-1/2}(1+H/R)^{1/4}\big)
                 \qquad (0<\beta<1/2).
$$
Choose $\beta>13\gamma/2$.

For the change of phase write $V=W-\mu$. On every deterministic interval of length at most $3q$, the expected squared oscillation of $V$ is $O(q)$ by (10) and dyadic chaining. In each size band $[q,2q)$ the sum of squared oscillations of $V$ over **all** tree nodes there has expectation $O(R)$. Group by the cell of width $q$ containing the left endpoint, using the cell and its next two neighbors. Each group has bounded size, since all intervals are in the enlarged cell, have length at least $q$ and overlap with multiplicity at most three. The analogous sum of oscillations of $\mu$, without squares, is at most $6M$ by total variation.

For an enlarged cell of length at most $3q$ let
$$
              Z=1+\sup_{x,y}\frac{|V(x)-V(y)|}{\sqrt{1+|x-y|}} .
$$
Then $\Pr_U(Z>z)\le C q^2 e^{-c z^2}$ for $q\ge1$. Use (10) on every pair of unit mesh points, and on the oscillations inside each unit cell by the dyadic chaining after (18). At an absolute winner on $I$ of length $l\in[q,2q)$, the physical displacement $d$ satisfies
$$
                 d\le C\left(Z^{2/3}+\frac{\operatorname{osc}_I\mu}{l}\right).
                                                                    \tag{44}
$$
If $\operatorname{osc}_I\mu$ exceeds a small constant times $l^2$, or $Z$ exceeds a small constant times $l^{3/2}$, use $d\le l/4$. Otherwise all scores are positive and we can compare with the midpoint without absolute values. The signal loss multiplied by $\sqrt l$ is at least $d^2/2$. The noise increment after this multiplication is bounded by
$$
        C\left(Z\sqrt{1+d}+(d/l)\operatorname{osc}_I\mu\right).
$$
Indeed the normalizing factor in fraction coordinates has bounded derivative on the search, the mean is $4\operatorname{osc}_I\mu/l$-Lipschitz there by convexity and $d/\sqrt l\le\sqrt d$. This proves (44).

Sum (44) over the ancestors of the frontier, counting each once, and use the enlarged cells and total variation as above. Then
$$
 \frac{1}{R}E_U\sum_{\text{above frontier}} d
       \le C\sum_{q=2^jt,\ j\ge0,\ q\le R}
             \frac{M/R+\log^{1/3}(2q)}{q}
       \le C\frac{M/R+\log^{1/3}(2t)}{t}.
$$
The left side bounds the expected spatial average of phase distances up to an absolute factor. Indeed the logarithmic step error along either arm is at most $C d/l$. Use Jensen and the Hölder exponent $\beta$ of $P$. Since $M/R\le C\sqrt{H/R}$ in the case under consideration, this proves (43) with the stated strict inequality on $\gamma$.

### Comparing the two minima

Take any pruning $\pi$ on the finite tree through the frontier. Let $B_*$ denote the bias of its leaves strictly above the frontier. Its actual cost with optimal continuation at each surviving frontier interval equals
$$
       G_W(\pi)+B_*+\sum_{J\in\pi\ \text{on frontier}}K_J .
$$
The last sum differs from $RP(\log_2 R)$ by at most the random error summed in (43) and $C B_*/t^2$, since every earlier stop has length above $4t$. Uniformly in this pruning,
$$
        |G_W(\pi)-G_\mu(\pi)|\le
                  \epsilon G_\mu(\pi)+(1+1/\epsilon)G_V(\text{frontier}).
$$
This uses Cauchy–Schwarz and monotonicity of energy under refinement. The expected last energy before its multiplier is $O(R/t)$ by the enlarged cells, as only a bounded number of size bands occur. Use $\epsilon=t^{-1/2}$. Now minimize on both sides. The mean objective is $G_\mu(\pi)+B_*$, so the two multiplicative errors act on $D_t$, bounded by $C H$. The additive errors are independent of which pruning is chosen. Finally (42) costs $O(u^3+(t/u)H)=O((R+H)R^{-7/52})$. This proves (41) for large $R$. For bounded $R\ge2$ use the root bias and boundedness of the profile.

**Lean, conditional.** [CartFinite.lean](../lean/HaarRisk/CartFinite.lean) checks the increment comparison after multiplication by the error parameter in `Long.mean_increment`, the passage through minimization in `Long.mean_minima` and the summation of the conditional-cost estimates in `Long.mean_frontier`. The input estimates, geometry of the mean path and probability argument are outside Lean.

## Keeping just the two cuts at the ends

**Paper.** In the signed tree from a fresh root, one can discard all but the two incident ancestral cuts when pricing a long selected interval, at an **exponentially small average error**. In addition the incoming midpoint pressure has a stretched exponential tail, giving an ordinary exponential bound for the costs in (40). Neither assertion needs the fixed-root profile. The lengths here are in physical units. The proof has not had independent AI review. No human has read this.

Let $r\ge2$, $R\ge4r$. Grow by the continuous signed rule from the free root and stop at first lengths below $4r$, or use any finite stopping rule based on the observed signed pins with all terminal lengths in $[r,4r]$. For each terminal $J$, given the pins, write $\nu_J$ for the law of the bridge in $J$ and $\nu_J^e$ for the law keeping only the exact ceilings created by the cuts at the two ends of $J$. Use no test from an original root end. Both laws use the **observed** pins, with the local chord removed and the [contact convention](cart-walls.md#the-measure-at-the-winning-cut) at cut ends. Put $B_J=-2\mu_J(|J|/2)$ in local coordinates, where $\mu_J$ is the mean under $\nu_J$. Write $H_J$ for (40) with this mean. For absolute constants $c,C>0$,
$$
 \begin{aligned}
      E_0\sum_J \|\nu_J-\nu_J^e\|_{\rm TV} &\le C(R/r)e^{-c r^3}, \\
      E_0\sum_J \exp\{c(B_J^{3/2}+H_J)\}&\le C R/r .
 \end{aligned}                                                     \tag{46}
$$
Total variation here is the supremum over events. Thus the sum of any conditional residual pruning prices, divided by $R$, changes by at most $C e^{-c' r^3}$ in expected absolute value under the deletion, since each price is in $[0,|J|^3/12]$. The estimate applies to the sum of the **absolute** changes too. The second line and (41) bound the expected contribution of the mean-path pruning problems by $C/r$ per length. The other errors of (41) can be larger. There is no numerical assertion for small $r$ in (46). The [recursive comparison](#a-quantitative-recursion-with-only-two-ancestral-cuts) below also allows the distribution of the pins to change.

### Displacements and slopes on the whole tree

Work with the original Brownian motion $W$, adding independent common noise to the root bridge. Write $l_i$ for the length of an internal interval $I_i$, $x_i$ for its cut and $d_i$ for its physical displacement from the midpoint in absolute value. For a sufficiently large absolute $C_0$ put
$$
             a_i=C_0\left(d_i+\operatorname{osc}_{I_i}W/l_i\right).
$$
For all $u\ge1$,
$$
        E_0\#\{i:a_i\ge u\}
                \le C(R/r)\exp[-c\min(u^3,r u^2)].                 \tag{47}
$$

Here are the details of the displacement tail used in this estimate. The comparison before (12) gives
$$
      d_i\le C\sqrt{Q_i/l_i}+J_i,\qquad
      \Pr(J_i>v\mid\text{previous signed pins})\le C e^{-c v^3}
                 \quad(v\ge1).                                    \tag{48}
$$
Take $J_i$ to be the positive excess. On saturation $d_i\le l_i/4$ suffices. Otherwise, in the notation there, $1-r_p\le 2\xi$ and $r_p\ge1/\sqrt3$. When $d_i>C|Z|/\sqrt{l_i}$ the inequality forces $\sqrt{l_i}V(p)\ge c d_i^2$. For $v\le d_i<2v$ bound the probability of a residual above $c v^2$ in these units. Conditional on the midpoint, the event is increasing in the two residual bridges, so the earlier upper tests can only lower its probability, by association. The free residuals in physical units are pinned Brownian bridges from the midpoint on either side, divided by $\sqrt{p(1-p)}$ on the search. Their maxima up to distance $\min(2v,l_i/4)$ have tails at most $C e^{-c v^3}$ at that level by Brownian reflection, using the bridge time change up to half its length. Sum over dyadic $v$ and pass to contacts as in (12). This proves (48).

For $l_i\in[q,2q)$, $\sqrt{Q_i/l_i}\le C\operatorname{osc}_{I_i}W/l_i$. Group these nodes by the cell of width $q$ containing the left end, extending each cell to length $3q$. Multiplicity is bounded as for (44). On all these deterministic cells the expected count with oscillation above $u q$ is at most $C(R/q)e^{-cqu^2}$. Sum on dyadic $q$ starting from $r$, and use (48) at the at most $R/r$ internal nodes by conditioning before each cut. This proves (47).

### Geometry of the omitted inequalities

Use $b$ for either endpoint of a terminal $J$. Define
$$
        S_J=\max_{b\in\partial J}\sup_{y\in[0,R],\,|y-b|\ge r}
                         \frac{|W(y)-W(b)|}{|y-b|}.
$$
This includes the absolute slope of the chord $L_J$ of $W$. At dyadic distances $[q,2q)$ starting at $r$, group the sites $b$ into cells of width $q$, extending them by $2q$ on either side. At most $Cq/r$ sites fall in each cell, counting both ends. Reflection and the sum over $q$ give
$$
                 E_0\#\{J:S_J\ge u\}\le C(R/r)e^{-c r u^2}
                  \qquad (u\ge1).                                \tag{49}
$$

For any ancestor $I_i$ of $J$, write its ceiling in original path coordinates as $L_{I_i}+C_i$ on its middle half. At a point $y$ there set $v=|y-x_i|$. The [physical ceiling formula](cart-walls.md#two-slopes-at-the-winning-pin) implies, with an absolute $\kappa>0$,
$$
       L_{I_i}(y)+C_i(y)-W(x_i)\ge\kappa v^2-a_i v .               \tag{50}
$$
In detail, with $h$ in (86), $T=M-A$ there, the second derivative is $1-(1+T/A)/(2h^3)$. At $T=0$ it is bounded below by $1-4/(3\sqrt3)>0$, and the first derivative vanishes at the midpoint. The contribution of $T$ to the first derivative on the search is bounded by $C|T|/\sqrt{l_i}\le C\operatorname{osc}_{I_i}W/l_i$, comparing the winning height with the midpoint and the maximum possible signal. Expand from the winning site for the $T=0$ part and use the slope bound for the rest, including the chord. This proves (50).

If $x_i$ is an endpoint of $J$, subtracting $L_J(y)$ costs at most $S_J v$ in (50). Otherwise the nearer end of $J$ is at distance at least $r$ from $x_i$, since both are frontier endpoints. Replacing $W(x_i)$ by the chord value at that nearer end and then at $y$ costs in total at most $S_J v$. Thus the actual test in bridge coordinates dominates $\kappa v^2-(a_i+S_J)v$ in both cases.

Put
$$
       A_J=1+S_J+\max_{i\text{ ancestor of }J}
            \left(a_i-\tfrac12\kappa\operatorname{dist}(x_i,J)\right)_+,
$$
using zero for an empty maximum. Then
$$
       E_0\#\{J:A_J>u\}\le C(R/r)e^{-c\min(u^3,r u^2)}
                    \qquad (u\ge1).                              \tag{51}
$$
Indeed one cut can contribute a positive part for at most $C(1+a_i/r)$ terminals, by disjointness. Integrate (47) with this weight and use (49), decreasing $c$.

On $A_J\le\epsilon r$ with $\epsilon$ sufficiently small, every omitted restriction is at least $\kappa r^2/4$ throughout its active domain, since $v\ge r$. Under $\nu_J^e$ the probability of exceeding this height is at most $e^{-c r^3}$ by comparison with a free bridge and reflection. The comparison follows from association before taking contact limits. Restoring the omitted tests is conditioning on their intersection, also at contacts by positive gaps and the null touching probability for these separated smooth tests. Thus the total variation is at most the discarded probability. Use (51) and the trivial bound one on the other terminals. This proves the first line of (46).

### Pressure with a quadratic lower wall

Write $l=|J|$ and $w(y)=\min(y,l-y)$ in local coordinates. On the same good event every surviving or omitted ceiling is at least
$$
                     b w(y)^2-A_J w(y)
$$
for some absolute $b>0$. Indeed $v\ge w(y)$ and the lower bound $\kappa v^2/2-A_J v$ is increasing past $A_J/\kappa$. For an incident test measured from the nearer end $v=w$, and in every other case $v\ge l/2$ or $v\ge r$, sufficient after decreasing $\epsilon$. By association the pressure is at most that at the displayed wall, with contacts at both ends. Use a common positive gap before taking limits.

For completeness we bound this last pressure by $C(1+A_J)^2$. Write $a=A_J$, and $F(z)$ for the probability that a free bridge stays below
$$
                \delta+bw^2-a w+z w,\qquad 0<\delta<1 .
$$
The logarithm is concave in $z$, and its derivative at zero is the midpoint pressure by Gaussian translation. Therefore
$$
         (\log F)'(0)\le\frac{\log F(0)-\log F(-a-1)}{a+1}.
$$
For large $r$, $F(0)\le C\delta^2$. Indeed the tests through one unit at each end imply staying below $\delta+bw$ there. The law on those units has bounded density relative to two independent motions by the remaining Gaussian transition, and linear survival is $O_b(\delta)$ by reflection with drift.

For a lower bound put $a'=2a+1$, $h=(a'+1)/b$, taking $b\le1$. Decrease $\epsilon$ and take $r$ large so $h\le l/4$. On either side use slope $-a'$ up to $h$, continued with slope one. These lines starting with gap $\delta$ are below the test at $z=-a-1$. At distance $h$ from each end restrict the bridge ordinate to
$$
               [-a'h-2\sqrt h,-a'h-\sqrt h].
$$
Each end motion has mass at least $c e^{-C(1+a)^3}$ there and conditional survival up to that time at least $c\delta/\sqrt h$ by pinned reflection. For the middle piece restrict the midpoint to $[-a'h-\sqrt l,-a'h]$. The two transition densities are each at least $c/\sqrt l$, and integration over this midpoint range and division by the unconstrained root density give a constant lower bound. Both remaining bridge pieces have survival bounded below by a positive constant by reflection against their lines, with initial gaps at least $\sqrt h$ and final gaps at least $l/2-h$. Consequently
$$
                  F(-a-1)\ge c\delta^2 e^{-C(1+a)^3}.
$$
This proves the desired pressure bound on letting $\delta$ decrease to zero.

Finally, without any good event, $E_0\sum_J\exp(c B_J^2/r)\le C R/r$. Indeed apply conditional Jensen to the observed terminal chord residual at the midpoint, then bound it by the oscillation on a deterministic enlargement of the cell of width $r$ containing the left endpoint. Each cell has bounded multiplicity. For $B_J\ge r^2$ this already pays the required exponential in $B_J^{3/2}$. For smaller $B_J$ on the bad event use (51) at $\epsilon r$. On the good event use (51) with the quadratic pressure estimate. This proves the second line of (46) by $H_J\le C B_J^{3/2}$ from the deterministic comparison. Bounded $r$ is covered directly by the Jensen estimate.

## A quantitative recursion with only two ancestral cuts

**Paper.** The omission in (46) can be made **recursively**, starting again after every split with only the two endpoint constraints. For $r\ge48$ let $\widehat K_R$ be the expectation in the following experiment, omitting the common root noise. Start at $R\ge4r$ with a free bridge.

* At a node of length $l$, use the two incident signed ceilings only, as in (46). The state consists of the length and the two actual curves in local chord coordinates, including the extent of their domains. A curve at an original root end is absent.
* At $l\ge4r$ use the joint signed pin distribution under this law. Pay $Q=\min(Z_*^2,l^3/96)$. Average **both** child values at this same pin. Give each child the new incident curve and the one at its surviving end, restricting to the new interval and subtracting the new chord. Forget the other old curve. Iterate under the resulting laws.
* At $l<4r$ pay the expected **actual** optimal residual pruning cost under the indicated law. No deletion is used inside this last calculation.

Then
$$
 \frac{L}{R}|E_0 K_R-\widehat K_R|
       \le 50\cdot750\,\frac{16L}{3} r^2 e^{-0.00027 r^3},
                      \qquad L=\sqrt[3]{48}.                      \tag{52}
$$
In particular the errors at $r=48,64,96$ are respectively below $0.000181$, $6\cdot10^{-22}$ and $2\cdot10^{-94}$. This compares the actual Brownian risk with one specified integral recursion. It gives no numerical value for that integral. The [earlier calculation](cart-propagation.md#8-one-long-root) uses lower prices on much coarser descriptions of incoming constraints. No human has read this and the proof has not had independent AI review.

### A simultaneous estimate of the discarded mass

Here are explicit constants including the effect of choosing the intervals from the path. In the **genuine** signed tree consider any disjoint collection of nodes $J$ of length in $[s,8s]$, $s\ge48$. Assume all their strict ancestors have length at least $4s$, and that every nonincident ancestral cut site is at distance at least $s$ from its corresponding $J$. We use either terminal intervals with $s=r$, or collections of internal intervals with lengths in $[4s,8s)$. In the latter case the distance is in fact at least $4s/3$. Indeed when an endpoint cut ceases to be incident, the child on its side has length at least a third of the other child, which contains $J$. In the terminal case disjoint covering by intervals of length at least $r$ gives the distance bound.

Use a fresh Brownian motion $W$ as in (47), including the common root term. Write $l$ for an ancestor length and $v$ for the distance of a tested point of $J$ from the ancestor's cut. Consider these failures.

1. A chord from either endpoint of $J$ to any site at distance at least $s$ has absolute slope above $0.026s$.
2. Some ancestor has oscillation above $0.013 s l$. Also count such a failure for $J$ itself when $|J|\ge4s$.
3. Neither of the preceding failures occurs, but for some nonincident ancestor cut and some point of $J$ in its test, the displacement $d$ of that cut exceeds $0.30v$.

In the absence of failures, every omitted test in bridge coordinates above $J$ has height at least
$$
                            0.0235 v^2.                            \tag{53}
$$
Indeed in the physical ceiling of (50) the term at $T=0$ at signed displacement $x$ is $x^2 h/(2(1+h))$, between $0.23 x^2$ and $0.25x^2$. The derivative of the $T$ term is bounded by $4\operatorname{osc}_{I}W/(3l)$ since $|T|\le4\operatorname{osc}_{I} W/\sqrt{3l}$ and the radius has derivative at most $1/\sqrt{3l}$ in absolute value. Use also the ancestor chord slope and the two slope comparisons at the nearer end of $J$ used for (50). Orient towards the tested point and use $|x|=d$. The height is at least
$$
    0.23(x+v)^2-0.25 x^2-(7\cdot0.013/3+0.026) s v
                   \ \ge\ 0.0235 v^2 .
$$
Under the retained tests, pinned reflection and association now bound the probability of violating any omitted test by $e^{-0.00027s^3}$. Indeed a single maximum must reach $0.0235 s^2$ if $|J|\le4s$. At larger lengths use $0.0235(4s/3)^2$ and $|J|\le8s$. In either case the exponent is at least $0.00027s^3$. There is no factor counting omitted curves.

### Paying for the three failures

For any distance in $[q,9q/8)$ cover both sites by taking the cell of width $q/8$ containing the left site and extending to the right to total length $5q/4$. There are at most $9R/q$ such deterministic enlarged cells when $q\le R$. Truncate at the ends. The probability of an oscillation at least $z$ on one is at most $4\exp(-z^2/(2.5q))$. Indeed the range reaches $z$ only by a drawup or a drawdown of at least $z$. Brownian motion reflected at its running minimum has the law of absolute Brownian motion. Use reflection and $2\bar\Phi(t)\le e^{-t^2/2}$ for $t\ge0$.

Use geometric ranges $q=q_0(9/8)^j$, $j\ge0$, in each of the following counts. Put $x_s=0.00027s^3$.

* For failure 1 start at $q_0=s$ with $z=0.026 s q$. At most $2+5q/(4s)\le(13/4)q/s$ disjoint intervals can have an end in the enlarged cell. The expected count at this scale is at most $117(R/s)e^{-x_s(9/8)^j}$.
* For failure 2 apply the same construction to the entire ancestor, or the node itself, starting at $q_0=4s$ with $z=0.013s q$. Each affected $J$ lies entirely in the enlargement. Use $5q/(4s)$ in the count, giving the coefficient $45$ in place of $117$.
* For failure 3 compare with the midpoint as in (13). The increment from the midpoint to the cut must have magnitude at least
$$
       0.23 d^2 - 1.54(d/l)\operatorname{osc}_I W
                  \ \ge\ 0.16 d^2,
$$
since $d\ge0.30s$. The multiplier $1.54$ includes the chord and the factor $1-h\le0.54d/l$ in that comparison. Use $q_0=0.30s$ for $d$ and $z=0.16 q^2$. The exponential coefficient is at least $0.16^2\cdot0.30^3/2.5>0.00027$ and grows as $(9/8)^{3j}$. Some point of $J$ is within $d/0.30\le3.75q$ of the cut. The enlargement with this extra distance on both sides meets at most $2+8.75q/s\le(185/12)q/s$ intervals. The count coefficient is $555$.

By disjointness these counts apply even to collections chosen after seeing the path. Since $(9/8)^j\ge1+j/8$, the sum of all three estimates plus the no-failure bound is at most
$$
      \left(1+\frac{117+45+555}{1-e^{-x_s/8}}\right)
                                     (R/s)e^{-x_s}.
$$
For $s\ge48$ use $x_s/8>3.7$, $e^{-3.7}<1/40$. We will use **750** as an upper bound for the parenthesis.

### Accounting for repeated changes of law

The exact signed recursion with the true conditional terminal costs gives a lower bound on $E_0 K_R$ by the [signed-tree inequality](cart-walls.md#a-capped-payment-on-the-signed-tree). The difference at an internal node, before continuation, is zero unless failure 2 occurs there. Indeed if $\operatorname{osc}_I W\le0.013 s l$ and $l\ge4s$, every searched score is positive. The standardized noise magnitude is bounded by $4\operatorname{osc}_I W/\sqrt{3l}$, its square is less than $l^3/96$, and even the two child stops plus that square cost less than the parent bias. Splitting is optimal. At any other node the local difference is at most $l^3/12$. These differences telescope over the true signed tree.

For the second comparison, let the new values be computed with deletion at every step. They are all in $[0,l^3/12]$ by induction, since the gap between parent and child biases is at least $3l^3/64$. Evaluate the new children and the capped payment first under the true current pin law. Their expected sum changes by at most $l^3/12$ times the total variation in (46) upon replacing the current law. This follows by mapping the bridge to its signed pin. The remaining two child errors are averaged under the **true** law. The same comparison at a terminal uses the actual cost function directly. The recursion with deletion is well defined by the signed pin law, since removing a test preserves feasibility and discards no required incident contact. Conditioning on the new pins and subtracting the child chords gives exactly the two curves in the child state. Thus all error charges can be integrated on the original tree.

At the terminals use one collection with $s=r$ and bias bound $(4r)^3/12$. At internal lengths $[4s,8s)$, for $s=2^j r$, split into at most three disjoint collections by visit number along the address, using balance. Use bias bound $(8s)^3/12$ and count twice for the two comparisons. Relative to the terminal bound, including the volume factor, the multiplier is at most
$$
        1+48\sum_{j\ge0}4^j\exp[-(8^j-1)x_r]<50 .                        \tag{54}
$$
Here $8^j-1\ge7j$. This proves (52). The [rational check](../sim/cart/gate/test_cut_pressure.py) uses lower Taylor sums for the exponentials in the numerical consequences of (52).

**Lean, conditional.** [CartFinite.lean](../lean/HaarRisk/CartFinite.lean) checks (53) after the two slope comparisons, the large increment implication, the bias budget and the local error addition in `Long.remote_separation`, `Long.remote_increment`, `Long.remote_bias` and `Long.remote_replace`. The geometric, probabilistic and counting inputs are outside Lean.

## Continuing the averaging down to length 12

**Paper.** To price smaller intervals retain a bounded number of additional nearby curves. The following estimate reaches shorter terminal lengths. Even with this reduction the [ceilings at 40, 44 and 48](cart-propagation.md#a-ceiling-using-all-nearer-candidates) require stronger terminal prices than the current table. It has not had independent AI review. No human has read this.

In (52) allow $r\ge8$. Choose $S\ge56$ and at every node retain precisely the ancestral cuts at distance **less than** $S$ from its closed interval. Pass on their exact curves with the new chord subtracted. One may omit any test with empty intersection. This rule needs only the stored curves, their pin positions and the new split, since distances cannot decrease on descent. Write $\widehat K_R(S,r)$ for the resulting expectation using the same terminal rule, for $R\ge4r$. Then
$$
 \frac L R |E_0 K_R-\widehat K_R(S,r)|
 \le L\left(150000 S^2 e^{-0.00016 S^3}
                   +576 r^2 e^{-0.04096 r^3}\right).             \tag{60}
$$
In the lower-bound direction alone, $E_0 K_R\ge\widehat K_R(S,r)$ minus the first error in the corresponding units. That direction works for **every** $r>0$. The second error pays for replacing the actual rule at the upper nodes by the signed rule. Terminal expectations use full optimal pruning under the retained curves. If replacing these by lower bounds, only the lower-bound direction is asserted.

| $r$ | $S$ | Terminal lengths | Maximum stored curves | Upper bound on normalized absolute error |
|---:|---:|---:|---:|---:|
| 8 | 64 | $[8,32)$ | 11 | 0.000105 |
| 10 | 64 | $[10,40)$ | 11 | $1.36\cdot10^{-9}$ |
| 12 | 72 | $[12,48)$ | 10 | $4\cdot10^{-17}$ |
| 12 | 80 | $[12,48)$ | 11 | $7\cdot10^{-26}$ |

For the storage bound let the current length be $l$ and go up the tree. At each step one crosses a cut and adds a sibling interval at that side. At step $j\ge1$ the sibling length is at least $(l/3)(4/3)^{j-1}$ by balance. If there are $m\ge2$ retained cuts, omit the last retained cut on each side used. On each side, the siblings of all the other retained cuts fit within distance $S$ because they were already added before the last retained cut there. This leaves at least $m-2$ siblings, so
$$
                     l\big((4/3)^{m-2}-1\big)<2S.
$$
Thus $m\le 1+\lceil\log_{4/3}(1+2S/l)\rceil$. For $l\ge3S$ only the two incident cuts can matter by the one-third separation.

### Repeating the omission estimate on smaller nodes

Take disjoint nodes with lengths in $[u,2u)$, and put $s=\max(S,u/3)$. Every omitted cut is at distance at least $s$ by the one-third separation. Its ancestor has length at least $4s/3$ since the cut is in the middle half. In failure 1 of (53) use slope threshold $0.0205s$ and distances at least $s$. Even if the current interval is shorter than $s$, the needed bound still holds. For an omitted pin $x$ and tested point $y$ the difference between $W(x)$ and the interval chord evaluated at $y$ is bounded by $0.0205s|x-y|$. Indeed use the two endpoint inequalities against $x$ with the interpolation weights, since $x$ is outside the interval. In failure 2 test only the relevant ancestors, using oscillation threshold $0.0175s l_i$. In failure 3 use displacement threshold $0.29v$.

Without failures the same proof as (53) gives a height at least $0.023 v^2$. Indeed the coefficient is at least
$$
      0.23-0.46\cdot0.29-0.02\cdot0.29^2
                     -(7\cdot0.0175/3+0.0205)>0.023.
$$
The current length is at most $6s$. The bridge violation exponent is therefore at least $0.023^2 s^3/3>0.00016s^3$.

Repeat the three counts with $q=q_0(9/8)^j$ as before. For failure 3 the necessary increment is now at least $(0.23-1.54\cdot0.0175/0.29)d^2>0.136 d^2$. The following table gives the coefficient of $s^3$ in the initial exponent and the multiplicity of affected intervals per enlarged cell in units of $q/u$.

| Failure | $q_0$ | Initial coefficient | Multiplicity bound |
|---:|---:|---:|---:|
| 1 | $s$ | $0.0205^2/2.5$ | $6+5/4$ |
| 2 | $4s/3$ | $0.0175^2(4/3)/2.5$ | $5/4$ |
| 3 | $0.29s$ | $0.136^2\cdot0.29^3/2.5$ | $30$ |

Indeed the multiplicity in the last row uses $2u/q+5/4+2(9/8)/0.29\le 30$. Each exponent is at least $x=0.00016s^3$ and grows by at least $9/8$ per step. With $x/8>3.5$ and $e^{3.5}>32$, the resulting expected sum of total variations is bounded by
$$
          \big(1+36(7.25+1.25+30)32/31\big)(R/u)e^{-x}
                             \le1500(R/u)e^{-x}.
$$
Now use $u=2^j r$, $j\ge0$. At most three collections suffice on each band and each cost is at most $(2u)^3/12$. The normalized price change is at most $3000 L\sum_u u^2 e^{-0.00016s^3}$ by the telescoping in (54). For $u<3S$ the squared lengths sum to at most $12 S^2$. Starting at the first $u\ge3S$ the terms decrease by a factor at most $4e^{-7\cdot0.00016 S^3}<1/37$, and that first $u$ is below $6S$ if $r<6S$. If $r\ge6S$, use monotonicity of $u^2e^{-0.00016(u/3)^3}$ from $3S$ to bound the first term by its value at $3S$. Thus the whole sum is at most $50 S^2 e^{-0.00016 S^3}$.

### Switching to signed splits

At an internal node of length $l$, oscillation at most $0.04l^2$ guarantees every score is positive and the winning noise square is at most $(16/3)0.04^2 l^3<l^3/96$. As before the signed step is exact there. For $q=4r(9/8)^j$ group the lengths in $[q,9q/8)$ into the same enlarged cells. Each cell contains at most four such nodes by the length lower bound and overlap multiplicity at most three. Reflection at threshold $0.04 q^2$ gives expected count at most $144(R/q)e^{-0.00064 q^3}$. Multiply by $(9q/8)^3/12$ and normalize. For $r\ge8$ successive bounds in the sum decrease by a factor below $1/2$, so the total is at most $2\cdot18 L(4r)^2 e^{-0.00064(4r)^3}$. This proves (60).

The [rational checks](../sim/cart/gate/test_cut_pressure.py) use lower Taylor sums for the exponentials. In particular one sufficient remaining test is a uniform lower bound above $3+4\cdot10^{-17}$ with a fixed positive margin on $L(1+\widehat K_R(72,12))/R$ for all sufficiently large $R$. This still requires the distribution of the stored curves and prices for the selected intervals. The fresh-block calculation does not supply them.

## Only two curves down to 48

**Computer-assisted.** We can run **exactly the two-curve recursion of (52)** down to the first length below 48. In fact let $T=4r$ denote the stopping threshold, $R\ge T$ and $\widehat K_R$ the two-curve expectation. With continuous cuts, the absolute search at the original root and full hindsight pruning, we obtain
$$
               |LC(R)-L(1+\widehat K_R)/R|<\epsilon_T.              \tag{61}
$$

| $T$ | Terminal lengths | $\epsilon_T$ |
|---:|---|---:|
| 48 | $[12,48)$ | $1.5\cdot10^{-12}$ |
| 44 | $[11,44)$ | $9.4\cdot10^{-9}$ |
| 40 | $[10,40)$ | .000015 |
| 38 | $[9.5,38)$ | .00037 |
| 36 | $[9,36)$ | .007 |

Only the lower-bound direction is needed when using lower prices on the terminal laws. The [ceiling for the current terminal table](cart-propagation.md#a-ceiling-using-all-nearer-candidates) continues to apply at 48 on $36\cdot2^k$ with either rule on the labels. Use the same transfer to capped payments and the maximum eligible terminal prices, since the latter depend only on the two incident curves and are at most the stopping bias. The bound on the induced two-curve score has room for (61). This result reduces the state for averaging new prices. It leaves their expectation open. The calculation has not had independent AI review. No human has read this.

### Changing the incident cut

Work on the genuine signed tree, with ordinary Brownian motion $W$ restored. An incident test at an endpoint $x$ of an internal interval $B$ was created by a strict ancestor $A$. Write $a,b$ for their lengths, $a\ge4b/3$, orienting $B$ from $x$ inwards. For the other orientation reverse both the time coordinate and the signs of chord slopes, keeping the path ordinates unchanged. Write $S_A,S_B$ for the chord slopes, $c$ for the midpoint of $A$, $d=|x-c|$, and $M_A,M_B$ for the signed maxima divided by the signals $a^{3/2}/4,b^{3/2}/4$. Use the following sufficient conditions for the comparison.
$$
 \operatorname{osc}_B W\le .028 b^2,\qquad
 |S_A|\le .025 b,\qquad M_A\le1.09,\qquad d\le b/4 .               \tag{62}
$$
Call $B$ bad if any required comparison fails at either incident cut. No comparison is needed at the original ends.

If the branch takes the **far** child, the new cut $y$ replaces $x$ as its near endpoint. In the overlap of the two searches on this child, the old ceiling lies above the new one. Indeed at $y$ this holds by the old test. If the old test is active further along, it is active at $y$ too. We show that its derivative is larger throughout the overlap.

The derivative at a point $w$ of the old search, including its chord, is
$$
 S_A+(w-c)(1-M_A/(2h_A)),\qquad h_A=\sqrt{1-4(w-c)^2/a^2}.
$$
The analogous formula holds for $B$. Write $t=(w-x)/b-1/2$, so $|t|\le1/4$ and $w-c\ge b(t+1/4)$. The old derivative divided by $b$ is at least $.37(t+1/4)-.025$ since both radii $h$ are above .866. Put $s=|S_B|/b\le.028$. The midpoint differs from the chord by at most the oscillation less half the absolute endpoint difference. Hence
$$
       .776+4s\le M_B\le1+8(.028)/.866 .
$$
For $t\le0$ the new derivative divided by $b$ is at most $s+.27t$, sufficient. For $t\ge0$ use $1/h_B\ge1+2t^2$. The resulting upper bound
$$
       s+t(1-(.388+2s)(1+2t^2))
$$
is largest at $s=.028$. Subtracting this from the old lower bound leaves at least $.37/4-.053-.186t+.888t^3$, decreasing to a positive value at $1/4$. This proves the comparison without differentiating the maximum with respect to its location.

### Beyond the overlap

The remaining part of the old search in that child has $w-x\ge3b/4$. Let $H$ be any descendant in that child containing $w$, allowing the child itself. We claim that the absolute old ceiling at $w$ is at least $.01125 b^2$ above **the chord of $H$** under (62).

If $c$ lies in $B$, use the midpoint candidate of $A$. With $v=(w-c)/b\ge1/2$ and $h=h_A(w)$ the old ceiling at $w$ is at least
$$
 W(c)+S_A(w-c)+\frac{h-(M_A-1)}{2(1+h)}(w-c)^2 .
$$
Indeed the ceiling above its chord is $a^2(M_A h-h^2)/8$. At $c$ this majorizes the observed ordinate above the chord. The coefficient in the display is greater than .207. The chord of $H$ exceeds $W(c)$ by at most the oscillation of $B$. Thus the gap in units of $b^2$ is at least $.207v^2-.025v-.028\ge.01125$.

If $c$ is outside $B$, move away from it starting at $x$ and take $v=(w-x)/b\ge3/4$. The [secant formula](cart-propagation.md#terminal-prices-with-two-credits) has coefficient at least $.5-1.09/(4\cdot.866)>.185$. This time compare to $W(x)$ to get at least $.185v^2-.025v-.028$, also sufficient.

To bound the total variation at $H$, draw a bridge with just its incident tests. Any violation of an omitted test at a point propagates along the successive changes of that endpoint, until either a retained test is violated or the point is beyond an overlap. Indeed the nearer child leaves its old endpoint unchanged, and at each replacement the comparison above holds wherever both searches apply. The retained tests hold almost surely. Thus we can charge every possible loss to a separating $B$ above $H$. Pay one for a bad $B$. Otherwise a violation charged there requires a bridge supremum of at least $.01125 b^2$. By association with the retained upper tests and free bridge reflection, its probability is at most
$$
     \exp\left(-\tfrac83(.01125)^2 b^3\right)
$$
since $|H|\le3b/4$. There is no factor counting the older curves in this last probability for a given $B$. This argument applies to each realized genuine path. Its oscillations only witness the chord inequalities. The law of the replacement bridge conditions on the retained tests alone.

### Cost of all the replacements

Let $\rho=17/16$ and group $b$ in shells $[q,\rho q)$ for $q=T\rho^j$. Count bad $B$ in units of $R/q$. For each $A$ with $a\ge4q/3$ at most two such $B$ use its cut since they have disjoint interiors. Define
$$
 E(f)=e^{-f q^3},\qquad D(f,r)=E(f)/(1-E(f(r-1))).
$$
For the first three failures in (62), respective upper bounds for the expected counts are
$$
 68 E\left(\frac{.028^2}{4\rho-2}\right),\quad
 102 D\left(\frac{4\cdot.025^2}{3(4\rho-2)},\rho\right),\quad
 \frac32 D\left(\frac{3\cdot.09^2}{128}(4/3)^3,\rho^3\right).
$$
For the first, the [range cover](#paying-for-the-three-failures) uses starting cells of length $q/16$ extended to $9q/8$, at most $17R/q$ cells. For the second use this cover at lengths $(4q/3)\rho^i$, with oscillation threshold $.025q$ times the lower length. For the third use association under the genuine history and reflection before observing the winning pin of $A$. A high maximum needs an ordinate at least $.09\sqrt3\,a^2/16$ above the chord. There are at most $R/u$ trials at lengths $[u,\rho u)$. The factor $3/2$ in both ancestor bounds allows the two uses of a cut and the change of length unit.

For the last failure use [the record estimate (E)](cart-propagation.md#a-record-on-one-side-of-the-midpoint) at distance $q/4$ in $A$. Write $\alpha=(-Z_0/\sqrt a)_+$ there. Split $\alpha/q$ at $.010,.011,\ldots,.045$, numbering the resulting bins $9,\ldots,45$. In each bin take the following product of upper bounds on the count and the conditional record probability. Sum over bins and double for the two uses of each cut.

* For $i=9$ count all ancestors, at most $27/16$ in our units by the leaf count for first length below $4q/3$. Otherwise use the [reflected midpoint excess](cart-propagation.md#integrating-the-displacement-over-the-tree) at threshold $(i-1)q/1000$ with drift half the threshold, starting shells at $4q/3$ and using ratio $4/3$. Divide the excess by $q/1000$ and multiply by $q/R$. With $x=(i-1)^2 q^3/(3\cdot10^6)$ this gives
$$
                 \frac{3(i-1)e^{-x}}{4(1-e^{-x})(1-\tfrac34e^{-x/3})}.
$$
* For $i=45$ use probability one. Otherwise set $z=q^{3/2}(1/16-(i+1)/1000)/2$. Use $R_0(z)\le3.2e^{-z^2/2}/z^3$ since $R_0(z)=4 E[(N-z)_+^2]$ for standard normal $N$ and $\phi(z+t)\le .4e^{-z^2/2-zt}$ for $t\ge0$. Equivalently apply these step bounds to the integrated conditional inequality for the continuous record bound capped at one.

Use the [telescoping comparison](#accounting-for-repeated-changes-of-law) at every $H$, including terminals. The sum of $|H|^3$ over all strict descendants of $B$ is at most $b^3$ since the child ratio for cubes is at most $7/16$ and $\sum_{i\ge1}(7/16)^i<1$. Thus if $P(q)$ is the sum of the preceding four bounds plus $E(\tfrac83(.01125)^2)$ for good histories, the normalized deletion cost is at most
$$
            \frac{L\rho^3}{12}\sum_q q^2 P(q).
$$
Every exponential in the numerators, combining the two factors in each displacement bin, has rate at least .0003 times $q^3$. The other factors are nonincreasing. Take the first term and sum geometrically with ratio $\rho^2\exp(-.0003 T^3(\rho^3-1))$. Add $36 LT^2\exp(-.00064T^3)$ for [switching](#switching-to-signed-splits). This proves (61).

The [rational test](../sim/cart/gate/test_cut_pressure.py) rounds square roots down to billionths, uses $L<3.635$ and bounds exponentials from below by Taylor sums of degree 19 on $[0,1]$ with repeated squaring of their reciprocals rounded up. Run `python3 -B -m unittest oracle.sim.cart.gate.test_cut_pressure.CutPressure.test_incident_overlap`.

**Lean, conditional.** [CartFinite.lean](../lean/HaarRisk/CartFinite.lean) checks the derivative comparison, the two lower bounds beyond the overlap and the contraction for cubed lengths in `Long.incident_overlap`, `Long.incident_far` and `Long.incident_children`. The derivative inputs, counting, probability bounds and numerical estimates remain outside Lean.

## Exponential concentration of the actual pruning cost

**Paper, conditional on the fixed-root estimates.** Under the hypotheses of (20) one can obtain exponential tails for **full pruning**, including the cost of the remaining subtrees. This strengthens the polynomial probability in (U). It has not had independent AI review. No human has read this.

On a two-sided Brownian motion let $X_R$ be the supremum over intervals of lengths $l\in[R,4R]$ meeting $[0,R]$ of the absolute difference between full pruning cost per length, including common noise, and $P(\log_2 l)$. Use the cheapest tie rule as in (U). For $R\ge1$ and $0<\delta\le1$,
$$
        \Pr(X_R>\delta)\le C_\beta\exp(-c_\beta R\delta^{1/\beta})
                    \qquad (0<\beta<1/2).                       \tag{55}
$$
For a single interval of length $R$, with residual cost as in (20), put $Y_R=(P(\log_2 R)-K_R/R)_+$. Uniformly over incoming upper tests,
$$
        \sup_U \Pr_U(Y_R>\delta)\le C_\beta\exp(-c_\beta R\delta^{1/\beta})
                    \qquad (0<\beta<2/5).                       \tag{56}
$$
The second result is one-sided, as it must be by (45). In particular for fixed positive error the bounds remain exponentially small after further selection on any event of probability $\exp(-o(R))$ under the corresponding law. The lengths and costs in (55) use physical units.

### Small first moments

Fix $\beta$ in the range of the desired estimate. In each case there is $\eta>\beta$ for which the mean of the corresponding variable is $O(R^{-\eta})$. For $X_R$ this follows from (U) on finitely many translated windows. On the exceptional event use the root bias and common noise, with second moment growing at most polynomially by reflection.

For $Y_R$ strengthen the proof of (26) as follows. On $E$ in that proof the deficit is at most $(F-Q_R/R)_+$ where $F$ is the sum of the averaged absolute phase errors and one-sided window errors there. Set $F=0$ off $E$, where there is no deficit. For $M\le C_0 R$ and every $\alpha<1/2$, $\alpha>0$, the same argument gives
$$
                     \|F\|_2\le C T^{-\alpha}.
$$
Indeed on the set of spatial fraction $f_t$ in (25), use spatial Hölder first. The error is at most $C f_t^{1-\alpha/2}$ times the power $\alpha/2$ of the spatial mean of $1_E H_{t/16}^2$. Its probability $L^2$ norm is bounded by (25). For the exceptional points in (21) use Minkowski's inequality, taking the square root of the pointwise failure probability before integration. The polynomial exponent can be chosen arbitrarily large. The remaining sums are unchanged.

When $M\le\sqrt R\log R$ this already gives $E_U Y_R=O(R^{-\alpha}\log^{2\alpha/3}R)$. For larger $M$ up to $C_0R$, the estimate after (26) gives $Q_R/R\ge c p$ except with arbitrarily small polynomial probability by the centered supremum tail. Use boundedness of $Y_R$ on the exceptional event. The remaining expectation is at most
$$
 C\min(T^{-\alpha},T^{-2\alpha}/p)
       \le C R^{-2\alpha/(3-\alpha)}
$$
by the second moment bound and splitting at $p=R^{-2\alpha/(3-\alpha)}$. When $M>C_0R$ the first payment alone covers the profile with the same probability for sufficiently large $C_0$. Taking $\alpha$ close enough to $1/2$ gives the required first moment. In what follows increase the Hölder exponent of the profile to a fixed $\alpha$ strictly between $\beta$ and $1/2$ if necessary.

### A uniform exponential moment at the ordinary scale

There exists $a>0$ such that
$$
       E\exp(a R^\beta X_R)\le2
       \quad\text{or respectively}\quad
       E_U\exp(a R^\beta Y_R)\le2                                  \tag{57}
$$
in the indicated ranges. We use induction in length, with the following observation. Given the bound at a shorter length tending to infinity, the exponential moment there with $a$ replaced by $\theta a$, for any fixed $\theta<1$ in $(0,1)$, tends uniformly to one for $0<a\le1$. Indeed the scaled variable tends to zero in probability by the first moment, and the exponentials have bounded $1/\theta$ moment. This also holds uniformly over the incoming laws in the second case.

For $X_R$ fix an integer $b>4$ so large that $20 b^{\beta-1}<1$ and put $s=R/b$. Stop each actual tree at first lengths at most $4s$. The full cost is at most the sum of the terminal full costs and at least their sum less all terminal common energies. The latter follows by dropping nonnegative split energies in the residual recursion, since stopping bias covers the two child biases. The same inequalities hold with cheapest ties by choosing the upper tree to minimize the total for the lower bound and allowing optimal continuation for the upper bound. There are only finitely many upper shapes and the uniform inequalities persist under infima.

Let $Z$ be the normalized increment supremum as in (44) with $V=W$ on $[-4R,5R]$. All the intervals and trees are in this domain. The total common energy on the frontier is $O_b(Z^2)$. By (44) the total physical displacement above it is $O_b(Z^{2/3})$. Integrate the phase errors as after (44). Cover the domain by $9b$ cells of length $s$, and write $X_{s,j}$ for the translated envelope at each cell. At any point of the root the terminal interval there meets its cell. Consequently
$$
   X_R\le C_b\{Z^2/R+(Z^{2/3}/R)^\alpha\}
                     + b^{-1}\sum_{j=1}^{9b} X_{s,j}.             \tag{58}
$$
The first term scaled by $R^\beta$ has exponential moments tending to one at each fixed parameter, since $\Pr(Z>z)\le C R^2 e^{-c z^2}$ and $\beta<\alpha$. For example split at a large multiple of $\sqrt{\log R}$ and integrate the tail. Apply Hölder with exponent two for this term and exponent twenty for each of ten residue classes of cells. Within a class the variables are independent, as their enlarged windows have disjoint interiors. The parameter for each shorter exponential is at most $20 b^{\beta-1}a$. The observation above gives a bound tending to one for the entire product, hence at most two for all sufficiently large $R$ independently of $a$ subject to the induction hypothesis.

For $Y_R$ condition on the first signed pin. Write $l_i$ for the two child lengths. By (48), on $Y_R>0$ the displacement is bounded by $C+J$ since $Q_R\le K_R\le C R$. The signed recursion gives everywhere
$$
       Y_R\le C ((1+J)/R)^\alpha+\sum_i(l_i/R) Y_{l_i}.
$$
Take a Hölder exponent $p>1$ for the sum term with $p(3/4)^{1-\beta}<1$. Given the pin the child bridges are independent with admissible upper laws. The two exponential moments at parameters $p(l_i/R)^{1-\beta}a$ tend uniformly to one by induction. The conjugate exponent for the first term causes no problem by (48). This closes the large-length step in both cases. On the remaining compact range of lengths $R\ge1$ take $a$ small using boundedness of $Y_R$ or the root stop with the Brownian oscillation bound for $X_R$. The induction is valid since every shorter length used is at most a fixed fraction of the preceding one.

### Passing from a fixed ratio to large deviations

Use $1\le s<R/4$, now with arbitrary $R/s$, and stop as before at lengths in $(s,4s]$. For the free estimate the envelope term in (58), now with at most $9\lceil R/s\rceil$ cells and coefficient $s/R$, is at most $C s^{-\beta}$ outside probability $C e^{-cR/s}$. This follows from (57) by grouping the same ten classes and using the exponential Markov bound.

For clarity, control the other terms without a factor depending on the number of levels. On each dyadic band $[q,2q)$ starting at $q=s$ through $4R$, cover $[-4R,5R]$ by cells of width $q$ enlarged to the right to width $3q$. For the normalized increment variables $Z_i$ of (44), $E e^{c Z_i^2/\log(2q)}\le C$ by their tail. A bounded coloring and independence therefore give
$$
                  \sum_i Z_i^2\le C (R/s)\log(2q)
$$
on all bands together outside probability $C e^{-c R/s}$, since each has $O(R/q)$ cells and the number of bands is $O(1+\log(R/s))$. The terminal common energies total at most $C(R/s)\log(2s)$, using just the lowest bands. By bounded multiplicity, (44) and Hölder the total displacement above the frontier on any candidate tree is at most
$$
         C\sum_q (R/q)^{2/3}((R/s)\log(2q))^{1/3}
                \le C(R/s)\log^{1/3}(2s).
$$
Dividing by the root length and applying the profile exponent $\alpha$ bounds the phase error by $C s^{-\beta}$.

For the incoming-law estimate, first expose the signed pins through the frontier. By (57), conditional independence and the exponential Markov bound with coefficient $a/(4s)^{1-\beta}$ on $\sum_j l_j Y_{l_j}$, the length-weighted average is at most $C s^{-\beta}$ outside probability $C e^{-cR/s}$. On $Y_R>0$ the sum of all $Q$ above the frontier is at most $C R$. For each dyadic size band $[q,2q)$, (48) gives $\sum J_i^2\le C R/s$ except with probability $C e^{-cR/s}$. Indeed expose splits in tree order. Membership of a node in the band is known before its own pin, the conditional moment at a small positive parameter is bounded, and at most $3R/q$ such nodes occur. Multiply the exponentials divided by that bound at every such visit and use iterated expectation. This estimate precedes any restriction to $Y_R>0$. Sum the failure probabilities as before. On the good event (48) and Cauchy–Schwarz give total displacement at most
$$
             C\sum_q\big(R/q+\sqrt{(R/q)(R/s)}\big)\le C R/s .
$$
The signed recursion and the phase estimate complete the same bound for $Y_R$.

Finally set $s=(C/\delta)^{1/\beta}$ with a sufficiently large constant. If $R\le4s$ enlarge the probability prefactor. This proves (55) and (56).

### A bounded exponential test for the strict inequality

For every $0<\beta<2/5$ and $0<t\le1$, (56) implies
$$
  \inf_U \frac{-\log E_U e^{-tK_R}}{tR}
     = P(\log_2 R)+O_\beta\left(R^{-\beta}+t^{\beta/(1-\beta)}\right)
                               \qquad(R\ge1).                    \tag{59}
$$
Indeed put $Z=R^\beta Y_R$. Its tail is bounded by $C\exp(-c z^{1/\beta})$ also beyond $R^\beta$, by boundedness of the profile and using (56) at a fixed error there. For $u=tR^{1-\beta}\le1$, $\log E e^{u Z}\le C u$ by convexity. For $u>1$ use $u z\le c z^{1/\beta}/2+C u^{1/(1-\beta)}$ to get a bound $C u^{1/(1-\beta)}$. Divide by $tR$. This gives the lower bound in (59), and the fresh law and Jensen give the upper bound.

Consequently a strict long-root gap is equivalent, with the same inputs for necessity, to the existence of **fixed** $t>0$, $a>3/L$ and $r\ge1$ with
$$
               E_U e^{-tK_l}\le e^{-tal}
                  \qquad(r\le l\le4r,\ \text{all }U).
$$
For necessity take $t$ sufficiently small and then $r$ sufficiently large in (59). For sufficiency one may either use Jensen and (27) or propagate the bounded test directly. The signed pin law bounds its expectation above by the pin average of $e^{-tQ}$ times the **product** of the two conditional child expectations. At every terminal the statistic is in $[0,1]$. The strict gap has not been established by this test.

## The sharp large-length midpoint transfer

**Paper.** The price transfer using [both conditional midpoint means](cart-walls.md#averaging-the-change-at-both-midpoints) has a limiting slope threshold. We can identify the entire tradeoff for an allowance with a constant and an inverse square root term. The argument does not use the fixed-root profile. It has not had independent AI review. No human has read this.

Use $B=-2E_U W(l/2)$ in physical coordinates, and $B_j$ the same quantity under the actual conditional law of signed child $j$ of length $l_j$. Let $Q=D_{l,2}$. Take $c>0$ and $b\ge0$ and set $c_l=c-b/\sqrt l$. With the two-sided Brownian motion and maximizing time from (15), put $J=2E B(T)$, using $B(t)$ for Brownian motion only when it has a time argument. Then
$$
 \lim_{l\to\infty}\inf_U
 \left\{ E_U Q + c_l B - E_U\sum_{j=1}^2 c_{l_j} B_j\right\}
          = H((\sqrt2-1)b) - cJ .                                \tag{28}
$$
Here $H(\eta)$ for $\eta\ge0$ requires just **two equal cutoffs**. With $Y$ a free unit bridge, $N=2Y(1/2)$,
$$
 H(\eta)=\min_t E_0[N^2-\eta N\mid Y(1/4)\le t,\ Y(3/4)\le t].                 \tag{29}
$$
The minimizer is unique. In particular a positive constant allowance buys $H(0)$ instead of $e_2$ before the debit $cJ$. The right side of (28) is positive below its critical $c$ and negative above. There is no claim about the sign at equality. When positive, the two child prices for $E K+c_{l_j} B_j$ can be averaged and passed to the parent for all sufficiently large $l$ by the signed recursion. Above the threshold it is this payment and allowance test that fails. This gives no upper bound on the actual pruning risk.

### The local fluctuations at three sites

Suppose $l\to\infty$ with $E_U Q$ bounded. At the physical sites $l/4,l/2,3l/4$, the noise increments as functions of signed physical distance converge jointly on compact sets to three independent two-sided Brownian motions, uniformly in the sense that this holds along every such sequence of tests. This remains true when one of the sites is itself under a sharp test.

Here are the details. By the proof of (6) the mean in physical coordinates has norm $O(\sqrt l)$ and Lipschitz constant $O(1/\sqrt l)$ in the middle three quarters. Take disjoint deterministic intervals of length $r=\sqrt l$ centered at the three sites. Condition on the exterior and pins. On each interval compare its chord residual to an ordinary free bridge, and keep the same exterior in both laws. The mean of the sum of the three total variation distances is $O(\sqrt{r/l})$. Indeed raising the original tests by $\delta d$, where $d$ is the physical root tent, raises the interior tests by at least $\delta l/8$ everywhere in these intervals for large $l$. The free residual standard deviations are at most $\sqrt r/2$. Thus use the enlargement calculation of [the frontier comparison](cart-walls.md#pricing-all-the-terminal-costs) with $\lambda=\delta l/(4\sqrt r)$ on the **entire** three residuals separately. On each interval use the ratio of passage probabilities on relaxing the inside tests by $\delta l/8$. Average their excesses as in (91) there, since the original exterior remains admissible and the factors multiply. Divide by $\delta$ and let it decrease to zero. The result is bounded by $4\sqrt{\pi/8}\,B\sqrt r/l$. One can first use positive gaps and pass on continuous cylinder tests. This argument compares only the inside residuals with the same exterior in both measures.

Each chord slope tends to zero in probability by the mean estimate and (10). The three replacement bridges are independent of one another and of these slopes. Their increments at the centers converge to the stated motions by subtraction of their own chords from free motions. This proves the assertion. Any bounded test of the exterior may be included in the comparison.

Write $X$ for the signed winner, $y=l/2$, $D=|X-y|$ and $F_x$ as in (98) of [the two-midpoint argument](cart-walls.md#the-two-child-midpoints-as-one-process). As in (15), on bounded sets of displacement the scaled score difference converges to $B(t)-t^2/4$. Indeed the contribution from changing the denominator on the middle increment is $o_P(1)$ by the root supremum bound. The displacement has all fixed moments bounded by (18). Thus
$$
                       E_U(F_X-F_y)\longrightarrow J.             \tag{30}
$$
The two outer increments are evaluated at half the signed displacement. Their limiting conditional means given the middle motion vanish. For uniform integrability, up to radius $a\le l/4$ the supremum of the centered increments at the three sites has $L^p$ norm $O_p(\sqrt a)$ by (10) and dyadic chaining, for each fixed $p\ge1$. For the outer sites only use radius $a/2$. The deterministic mean changes there by $O(a/\sqrt l)$. Sum over dyadic ranges of $D$ using Cauchy–Schwarz and the moment bounds. This also justifies using the unbounded displacement in (30).

### Which earlier tests survive?

Let $S=B-E_U F_y\ge0$ be the pressure left over at a **fixed bisector**. All sequences approaching the infimum in (28) have bounded $E_U Q$. Indeed (97) bounds the expression from below by $(1-16c/l)E_U Q-9.16c$ since $c_l\ge c_{l_j}$ and $c_l\ge0$ for large $l$. The free law gives a bounded comparator by (30) and nonnegativity of the child pressures. Therefore the uniform moments of (6) apply. Since $l_j/l\to1/2$ in probability and $B_j/\sqrt l$ have uniformly bounded second moments by conditional Jensen and the supremum bound,
$$
 \begin{aligned}
   E_U Q + c_l B - E_U\sum_j c_{l_j}B_j
    &= E_U(N^2-\eta N) + (c-\sqrt2 b/\sqrt l) S - cJ + o(1),\qquad
       \eta=(\sqrt2-1)b.                                      \tag{31}
 \end{aligned}
$$
Use $B/\sqrt l=-E_U N$, $E_U\sum B_j=E_U F_X$ and (30). In particular $S$ is bounded for the minimizing sequences.

In unit coordinates let $w$ be the tent on $[1/4,3/4]$ with slopes $1,-1$ and zero outside. Then $B_U(w)=S/(2\sqrt l)$ by direct subtraction of the two child tents from the parent tent, with pressure on the left in unit coordinates. For $0<\delta<1/4$ drop only tests inside $[1/4+\delta,3/4-\delta]$. The total variation distance on the whole path is at most
$$
                    \sqrt{\pi/8}\,\frac{S}{4\delta\sqrt l}.        \tag{32}
$$
Indeed use the enlargement argument with the remaining tests as reference and the removed ones as extra tests. On the latter sites $w\ge\delta$, the free standard deviation is at most $1/2$ and the constrained reference has the same coordinate Lipschitz bounds as in [the proof of (24)](cart-walls.md#enlargement-under-the-restricted-bridge). Apply the argument to the acceptance event itself. Raising those tests by $\epsilon w$ includes the normal input neighborhood of radius $2\epsilon\delta$ on every finite grid. The total variation distance is the conditional failure probability before imposing the extra tests. Its bound uses the derivative for raising all tests by $w$, at most $B_U(w)$, as in (91). Pass using positive gaps. The midpoint moments after dropping are uniformly bounded by (10) and mean order, so (32) suffices for convergence of the expectation in (31) at fixed $\delta$.

Only exterior tests remain. As in [the end-strip calculation](cart-finite.md#removing-the-two-end-strips), the law of the interior is now a mixture of ordinary laws with two upper cutoffs at $1/4+\delta,3/4-\delta$. Each comes from the two independent exterior pieces given their inner pins. As $\delta\downarrow0$ the infimum of their prices tends to the infimum for two arbitrary quarter cutoffs. Indeed a cutoff going to $-\infty$ forces the mean of $N$ to $-\infty$ by regression and mean order, uniformly for sites near the quarters. Otherwise extract limits of the cutoffs, allowing $+\infty$, and use Gaussian continuity and positive limiting mass. Conversely quarter tests themselves have $S=0$, because the tent vanishes there. This proves (28) with arbitrary quarter cutoffs. It remains to show that equal cutoffs suffice.

### The two optimal quarter tests

Let $A=Y(1/4)$, $D'=Y(3/4)$, $Z=A+D'$. The two ordinates have variance $3/16$ and correlation $1/3$. Given them, $N$ has law $N(Z,1/2)$, using the second argument for variance. Thus for cutoffs $a\ge b'$ we minimize
$$
                1/2+u,\qquad u=E[Z^2-\eta Z\mid A\le a,D'\le b'].
$$
Always $u\ge e_2/2>0.35$ since $Z$ has variance $1/2$, the acceptance probability given $Z$ decreases by regression, and $E[Z\mid\mathrm{accepted}]\le0$. Use the same mixture as in (16). The bound $e_2>0.7$ also follows directly by substituting $\sqrt{0.7}$ in its defining equation, or by (8).

A minimum exists by the compactness just used. Both cutoffs are finite there. With one cutoff fixed, the boundary expectation as the other tends to $+\infty$ diverges, so decreasing a sufficiently high cutoff improves the price. Indeed at $D'=x$ the conditional sum is normal with mean $4x/3$, variance $\sigma^2=1/6$, truncated above at $a+x$. Both the mean and cutoff tend to infinity, also if the other cutoff is absent. The normal mass below any fixed value relative to that below the cutoff tends to zero by a Gaussian tail ratio. At two infinite cutoffs the price is one and lowering just one sufficiently high cutoff improves it.

At any critical point, each boundary expectation of $Z^2-\eta Z$ equals $u$. Put $C=a+b'$ and
$$
       f_C(m)=E[Z^2-\eta Z\mid Z\le C],\quad Z\sim N(m,\sigma^2).
$$
The smaller face has $m=4b'/3$. First $m>\eta/2$. If $a\ge0$ and $4b'/3\le\eta/2$, the function $f_{a+x}(4x/3)$ is strictly decreasing through $x\le b'$. To see this write $m_x=4x/3$, $d=(a-x/3)/\sigma$, $q=\phi(d)/\Phi(d)$. The function is
$$
     \sigma^2+m_x^2-\eta m_x-\sigma(m_x+a+x-\eta)q .
$$
Its derivative is
$$
      (4/3)(2m_x-\eta)-(7/3)\sigma q-(m_x+a+x-\eta)q(d+q)/3.
$$
Use $0<q(d+q)<1$ from the truncated normal mean and variance and $a+x\ge m_x$. If $a<0$, both cutoffs are negative. In that case a critical point is also impossible. At the smaller face and throughout $x\le b'$, the conditional sum is $a+x$ minus a nonnegative gap. As $x$ increases, the conditional sum increases strictly in stochastic order since both its untruncated mean and upper cutoff increase. It stays negative, where the quadratic loss decreases strictly. In either case strict decrease makes the boundary price smaller than its integral average, a contradiction.

Consequently $C\ge3m/2>0$ and $\eta<4C/3$. We have
$$
           f_C(0)=\sigma^2-\sigma(C-\eta)\phi(C/\sigma)/\Phi(C/\sigma)
                         < 4\sigma^2/3<u ,
$$
using $x\phi(x)<\Phi(x)$ for $x\ge0$. There can be at most one positive solution of $f_C(m)=u$. Indeed if $0<m_1<m_2$ are solutions, set $z=\exp(m_2 Z/\sigma^2)$. The function $z^{m_1/m_2}$ lies above its chord between the $z$ values at the two zeros of $Z^2-\eta Z-u$, and below the extended chord outside. The chord has positive intercept and slope. Multiply by $Z^2-\eta Z-u$ and integrate against the centered density through $C$. The integral for $m_1$ is at most a positive linear combination of the strictly negative centered integral and the zero integral for $m_2$, a contradiction. This proves symmetry.

At a symmetric critical point $a=b'=t$, the positive zero of $Z^2-\eta Z-u$ is below $C$. Otherwise tilting the strictly negative centered integral towards larger $Z$ leaves it negative, by splitting at the negative zero. Thus $\partial_C f_C(m)>0$. Also $\partial_m f_C(m)>0$. Apply the chord argument again, now to the strictly convex function $z\log z$ with $z=\exp(mZ/\sigma^2)$. Its chord has negative intercept. The integral with the signed quadratic is at least the chord integral, which is strictly positive. This gives the derivative sign at equality. Along the diagonal the price derivative is a strictly positive factor times $f_{2t}(4t/3)-u(t)$. Hence at each critical point it crosses strictly upwards. There can only be one such point, proving uniqueness and (29).

### How large an allowance is possible?

**Paper.** Write $M=E\sup_t(B(t)-t^2)$. Then $J=(8/3)4^{1/3}M$. Indeed $E\sup_t(B(t)-a t^2)=a^{-1/3}M$ for $a>0$ by scaling. Using the maximizing time at $a=1/4$ gives a supporting line of slope $-E T^2$ by taking expectations, and its slope equals the derivative. Adding back $E T^2/4$ proves the identity.

For constant coefficients the supremum of admissible slopes in (28) is $H(0)/J$. Over **all** coefficients converging to a finite limit the supremum of admissible limits is $1/J$. Here admissibility means the mean payment plus the change in midpoint allowance, as in (28), is nonnegative under all incoming tests above some length. For the upper bound take the free law, where $B=0$, $E Q\to1$ and $E(B_1+B_2)\to J$ by (30). The child lengths are at least $l/4$. For sufficiency below $1/J$ take $b$ large in (28). Indeed $H(\eta)\to1$, since the free test gives one and every midpoint mixture in (16) has price at least
$$
         1-\sup_{t\ge\eta} (t-\eta)\phi(t)/\Phi(t)
$$
for $N^2-\eta N$. Coefficients below the length range used may be changed arbitrarily. These asymptotic statements have not had independent AI review. No human has read this.

### Numerical values of the limiting credit

**Computer-assisted.** The entries are strict lower bounds, with upper bounds given by adding one unit in the last place of each entry. This check has not had independent AI review. No human has read this.

| $\eta$ | Quarter cutoff $t$ | $H(\eta)$ |
|---:|---:|---:|
| 0 | 0.5056270661 | 0.87578101 |
| 1/4 | 0.6158014183 | 0.92542010 |
| 1/2 | 0.7332716657 | 0.95889690 |
| 1 | 0.9938727618 | 0.99106526 |

Write $G(t)$ for the joint probability below the two equal cutoffs, $p(t)=4\phi(4t/\sqrt3)/\sqrt3$, $m=4t/3$ and $d=2t\sqrt6/3$. Then
$$
 \begin{aligned}
 G(t)&=\tfrac14+\arcsin(1/3)/(2\pi)+2\int_0^t p(x)\Phi(2x\sqrt6/3)\,dx,\\
 1/2+u(t)&=1-\frac{p(t)}{2G(t)}
                     ((m-\eta)\Phi(d)-\sigma\phi(d)).
 \end{aligned}
$$
The first line uses the angle of the Gaussian quadrant and differentiation at the two faces. The second follows by Gaussian integration by parts with $\operatorname{Cov}(Z,A)=\operatorname{Cov}(Z,D')=1/4$.

The [rational check](../sim/cart/gate/test_cut_pressure.py) `test_quarter_thresholds` checks the opposite derivative signs at the two cutoff endpoints. It encloses the boundary price $1/2+f_{2t}(4t/3)$ between them using monotonicity of $\phi(d)/\Phi(d)$ and interval bounds on the remaining factors. It bounds $\pi$ by Machin's formula and the inverse square roots to $10^{-18}$, uses 25 terms of the arcsine series with tail below $9^{-25}$ and integrates Taylor lower and upper polynomials of degrees 25 and 26 in the argument of $e^{-x}$. The lower polynomials are positive for $0\le x\le8/3$ by the next-term error.

Together with [the bound on the parabolic maximum](cart-walls.md#a-numerical-bound-on-a-parabolic-maximum), the first entry permits every positive constant coefficient through $0.2495$, and a varying coefficient can have any positive limit through $0.2849$. Indeed $(8/3)4^{1/3}(0.829)<3.51$. These are eventual statements. The [explicit calculation](cart-walls.md#averaging-the-change-at-both-midpoints) from length 384 uses $0.0635$.
