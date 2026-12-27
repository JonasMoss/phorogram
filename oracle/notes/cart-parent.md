# The parent constraint on the longer CART child

*Brownian model, computer-assisted proof draft awaiting review. The strict comparison with equal bins remains open.*

The signed search at a parent imposes an upper bound on the longer child's bridge **through its midpoint**. We can keep this information in the [child-dependent payment calculation](cart-shape.md). Even the constraint before the first point searched by the child changes the distribution throughout the search.

## 1. Geometry at the common endpoint

Take an interval of length $l$. Split at the [signed winner](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees) with standardized winning noise $z$. Let the longer child have length $s=pl$, $1/2\le p\le3/4$. Measure $x\in[0,1]$ as a fraction of that child, starting at the cut. The corresponding parent fraction from the remote end is $p(1-x)$, which lies in $[1/4,3/4]$ for all $0\le x\le1/2$. This works whichever side is longer.

Set $R_0=\sqrt{1-p}$, $R=\sqrt{(1-x)(1-p+px)}$ and $A=s^{3/2}/4$. Divide the child's chord residual by $\sqrt{s}/2$ and write it as $Y(u)$ in time $u=4x$. Before selection this is a duration-four standard bridge. The parent radii are $\sqrt s\,R_0$ and $\sqrt s\,R$. The parent comparison is
$$
 \frac{2A}p R + \frac{(1-x)R_0 z + Y(u)/2}{R}
 \ \le\ \frac{2A}p R_0+z .
$$
Consequently
$$
 Y(u)\le 2[R-(1-x)R_0]z+\frac{4A}p R(R_0-R).
$$
The bracket is nonnegative since $R^2-(1-x)^2R_0^2=x(1-x)$. Dividing this identity by $R+(1-x)R_0$ bounds it by $x/(2R_0)$. Also
$$
 2R(R_0-R)\le R_0^2-R^2=x(1-2p+px).
$$
For any $T\ge0$ and $z\le T$ we have proved
$$
 Y(u)\le u\left[H+\frac{A(u-1)}8\right]\quad(0\le u\le2),
 \qquad H=\frac{T}{4\sqrt{1-p}}+\frac A2\left(\frac1p-\frac74\right). \tag{1}
$$
Use the line $Hu$ up to time 1. On $[1,2]$ we will also use individual point constraints from (1). Rounding $H$ up is safe in both comparisons. For example at $p=3/4$ the signal term in $H$ is $-5A/24$, so an off-center parent can impose a particularly low ceiling.

## 2. Changing the measure on the search

Write $W=\max_{[1,3]}Y$. The statistic $Y(1)$ is the first search ordinate measured from the common cut. Define
$$
 I_H(c)=E_0[(H-Y(1))_+\,1_{\{W\le c\}}],
$$
using a free bridge. Under **all** inherited restrictions, including (1), and inside an extra cap $W\le c$, we have for $r>0$, $c\ge0$
$$
 \Pr(W\le-r\mid\text{restrictions},W\le c)
 \ \ge\ \frac{I_H(-r)}{I_H(c)}. \tag{2}
$$

Here is the selection argument. On the free bridge first impose the weaker line $Y(u)\le\epsilon+Hu$ up to time 1 and the cap. Given $Y(1)=y$, reflection gives passage probability
$$
 1-\exp[-2\epsilon(\epsilon+H-y)_+] .
$$
By [association inside upper tests](cart-signed.md#2-an-upper-restriction-and-an-increasing-event), imposing all the omitted upper restrictions can only increase the chance of the decreasing witness $W\le-r$. Divide numerator and denominator of the free comparison by $2\epsilon$ and let $\epsilon\downarrow0$. The integrable bound $1+|H|+|y|$ gives (2).

For an actual random node do this in the [exterior construction](cart-signed.md#3-why-this-applies-at-a-selected-node). The length pair, parent split, $z$ and the chosen state are exterior data when reconstructing the child. At fixed $\epsilon>0$ impose the weaker line only inside the deterministic core. It is redundant on acceptance. Multiply the comparison by the mass of acceptance with the cap before summing, counting zero when this mass vanishes. As the core expands, its outer pins in child coordinates approach zero on the realized address. Coupling the free pinned bridges gives convergence of the free comparison, since the lifted line starts with positive slack and the remaining boundaries are null by reflection. The denominator is positive in the free limit. Use bounded convergence first for this core limit and only then send $\epsilon$ to zero. For terminal contact states the [original lifting argument](cart-signed.md#3-why-this-applies-at-a-selected-node) applies after proving the estimates with the terminal walls lifted. No positive probability is assumed for a free bridge staying under a line starting at zero.

## 3. An additional point inside the search

Take $v\in\{9/8,5/4,3/2,2\}$ and let
$$
 h_v=\max(0,v[H+A_+(v-1)/8])
$$
where $A_+\ge A$. The restriction $Y(v)\le h_v$ is implied by (1). Add it to the comparison in Section 2. The numerator is unchanged because $W\le-r$ already implies it. The denominator decreases by
$$
 B_H(c,v)=E_0[(H-Y(1))_+\,1_{\{W\le c,\ Y(v)>h_v\}}].
$$
Use the largest individual lower bound on this removed mass. Summing them would count some paths repeatedly.

To compute $B_H$, condition on $Y(v)=z$. Its variance is $v(4-v)/4$. The two search endpoints $y=Y(1)$ and $w=Y(3)$ are conditionally independent normals with respective means $z/v,z/(4-v)$ and variances $(v-1)/v,(3-v)/(4-v)$. Integrate over $h_v<z<c$ the product of the $z$ density and the two conditional expectations
$$
 E[(H-y)_+\,1_{y\le c}\,R_{v-1}(y,z)],\qquad
 E[1_{w\le c}\,R_{3-v}(w,z)],\qquad
 R_b(y,z)=1-\exp[-2(c-y)(c-z)/b].
$$
The last factors are bridge passage probabilities. Each expectation is nonincreasing in $z$ by translation of the conditional normals. These formulas apply to either child orientation by reversal of a free bridge.

## 4. Returning the improvement to the parent

For the child use the [coupled layers](cart-layers.md#1-allocating-the-layers) with the [two radii from child costs](cart-shape.md#1-which-splits-can-still-miss-a-layer). At layer $j$ inside earlier cap $i$, the low witness $W\le-r_j$ rules out failure on agreement. Here $r_j$ is the rounded **witness** radius, which may differ from the radius used to generate the cap $c_i$. Thus take the larger of the previous coefficient and
$$
 \frac{I_H(-r_j)}{I_H(c_i)-\max_v B_H(c_i,v)}-\rho_j . \tag{3}
$$
Use zero removed mass for the line alone. The allowance $\rho_j$ is zero when a small switch already pays the layer. Otherwise the [small switch test](cart-wedge.md#2-the-joint-test) requires $W\le-A/2$ and $-\min Y\le1.289A$. Use the upper strip ratio $J(-1.289A_+,-A_-/2)/F(-A_-/2)$ rounded outwards, capped at one. This bound still holds **inside** cap $i$ since that cap is another upper test. The denominator in (3) is positive since the original comparison allows paths strictly below the walls. The array assignment and final fractional step are unchanged.

Store values for no additional information and for each of twelve upper bounds $H$. A state can take any complete bound valid for a larger slope. Only children of lengths $[2.5,7)$ use these extra states in this implementation. A state asserts that the inherited tests imply (1), with the rounded slope and true child signal. We never assume a new conditioning event holds merely because it would give a better bound.

At a parent, for each possible child pair let $k$ be the unrestricted sum of child table values and $k^+\ge k$ the sum using (1) on the longer child. Compute lower values for both alternatives for the longer child's cell, taking the minimum in each case. Let $g$ be the lower bias gain for the pair. Choose
$$
 b=\min k^+,\qquad b+c=\min\{k+\min(g,T^2)\}
$$
over the candidate pairs, skipping this calculation if $c\le0$. At the realized split assign the longer child the extra state only for $z\le T$. For $z>T$ the parent signed height exceeds the small-switch threshold. On agreement the parent pays at least $\min(g,T^2)$ and on a large switch it pays at least $g$. Thus even the unrestricted child sum covers every layer up to $c$ with the parent payment. For $z\le T$, use $k^+$ in the displacement groups, since $b+c\le k+g\le k^++g$. The small-switch test is still valid since $k^+\ge b$ and $G\ge3A^2/4$.

This is why the same cost cannot pay both for high parent noise and for a stronger child constraint. The failure event for the combined payment implies the usual low-noise tests on the parent path. We apply the layer calculation on the **whole** selected parent cell, without conditioning it on $z\le T$. Always keep the previous unrestricted calculation as an alternative, choosing between complete bounds before seeing the split.

At each address subtract the assigned child table values from the signed child scores. Both errors transfer with coefficient one. The incoming state of a child, including the threshold decision by its parent, is exterior in the child's reconstruction. Consequently the integrated error proof applies separately on each cell and state, and the sum telescopes. This also explains why only signed ancestor searches enter the state. Testing which sign actually won at the parent would constrain both sides of the child's path.

## 5. Computation and checks

Use the same length grid, 256 layers and cutoff as in [the child-length calculation](cart-shape.md). For parent cell $i$, shorter cell $j$ and $k=i-j$, use
$$
 p\ge\max(k-1,\lfloor i/2\rfloor)/i,\quad
 1-p\ge j/(i+1),\qquad
 (k-1)/192\le s\le(k+1)/192 .
$$
Round the signal according to the sign of the upper coefficient of $A$ in (1). Round the resulting slope upwards to the next [tabulated slope](../sim/cart/gate/collar.py), or drop the new constraint above the table. Use $T=5/4$. Trials with $T=3/4,1,5/4$ gave full minima with offset of 1.009208, 1.019450 and 1.021464 respectively. These are choices of valid lower bounds.

For the [weighted integral](../sim/cart/gate/collar.py), on $y\le c$ reflection between times 1 and 3 gives the density of $Y(1)=y$ with $W\le c$,
$$
 \sqrt{\frac{2}{3\pi}}\left[
 e^{-2y^2/3}\Phi((3c-y)/\sqrt6)-
 e^{-2(y^2-yc+c^2)/3}\Phi((c+y)/\sqrt6)\right].
$$
The second term reflects the starting ordinate about $c$ in the middle transition. Multiply by $H-y$ and integrate up to $\min(H,c)$. Round $c$ down for the numerator and up for the denominator on the $1/64$ grid. Below $-3$ use zero for the lower bound. Above 4 use the unconditioned density for the upper bound.

The density factors use integer binomial enclosures $(1-x/n)^n\le e^{-x}\le(1+x/n)^{-n}$ with $n=2^{36}$, outward squaring and the [same bounds for $\pi$](../sim/cart/gate/README.md#strip-arithmetic). Use units $10^{-9}$. Compute $\Phi(v/\sqrt6)$ by composite Simpson integration of $e^{-v^2/12}/\sqrt{12\pi}$ from zero over length at most 18 with step $1/256$. Its fourth derivative is bounded by one, so one extra unit suffices. The outer Simpson integral starts at $-6$, with step $1/128$ and length at most 8. Bounds for derivatives of orders zero to four of either exponential factor are $1,2,3,6,12$ by Gaussian Fourier moments and completing the square. For either cdf factor one suffices at each order. The product rule including the weight bounded by 8 gives a fourth derivative bound of 1200. The Simpson error is at most $8\cdot1200/(180\cdot128^4)$, and the omitted lower tail is below $10^{-9}$ by the first truncated normal moment and Mills' inequality. Allow 256 units together. Cumulative quadrature sums are formed with the lower and upper density at each site separately, so the weights $H-y$ are nonnegative throughout.

For the [optional point tests](../sim/cart/gate/probe.py) round $h_v$ upwards and $c$ downwards to a $1/16$ grid, also restricting $c$ to at most 2. Use the right endpoint in each $z$ bin for both conditional expectations and the density. Integrate $y,w$ from $-4$ using the smaller endpoint density and the right endpoint for the decreasing factors in each bin. Dropping the tails is conservative. Use the same lower binomial approximation for the Gaussian densities with $n=2^{30}$ and $1-(1+x/16)^{-16}$ as a lower bound for $1-e^{-x}$. Round all removed mass down.

### Results

| Normalized lower bound | [Without parent state](cart-shape.md) | With parent state |
|---|---:|---:|
| Full pruning, $\liminf_{R\to\infty}LC(R)$ | 1.0016 | 1.0214 |
| Eight cuts, all contact states | 0.6589 | 0.6836 |
| Eight cuts, all states at length 33 | 0.8120 | 0.8420 |

The full table with offset 0.259 has minimum 1021464 millionths at cell 13819. The extra point tests leave that minimum unchanged at this precision. The unshifted minimum from 3 is 948286. By the [same extension above length 96](cart-shape.md#3-full-pruning), $LC_0(R)\ge1.0214-0.259L/R$ for $R\ge24$. Restoring the common noise gives **$LC(R)>1.0214$ for every $R>0$**, using $0.9482+3.63/24$ on $[3,24]$ and the common noise alone below 3. The eight-cut calculation with the line alone gives 683603 millionths at cell 18431 and 842027 at length 33. Its plain and slope-indexed child tables both use the previous depth. The equal-bin benchmark 3 and the sufficient eight-cut target 3.001 remain open.

Run from the repository root

```sh
python3 -B oracle/sim/cart/gate/parent.py --eight
python3 -B oracle/sim/cart/gate/parent.py --probes
python3 -B oracle/sim/cart/gate/check_parent.py
lake build HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

The first two runs use only standard Python. The third is a separate floating-point diagnostic using NumPy and SciPy. It checks 614,016 rounded slope bounds, compares all 5,400 weighted integrals with Gauss–Legendre quadrature and checks 22,221 positive point-test lower sums by integrating the two conditional endpoints analytically. These diagnostics are not inputs to the proof.

[CartParent.lean](../lean/HaarRisk/CartParent.lean) checks the search geometry, (1), the high-noise alternative, cap and mass inequalities, and the risk implication under the numerical hypotheses. The Brownian selection, conditional distributions, quadrature enclosures and whole-tree computation remain outside Lean.
