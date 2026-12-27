# One history for all CART payment thresholds

*Computer-assisted paper argument in the Brownian model, awaiting review. The strict comparison with equal bins remains open.*

At length 3 the [joint extrema calculation](cart-wedge.md) guaranteed about 0.177 of unscaled payment for a cap of $3A^2/4$. The calculation below gives 0.262 at the same cap. It uses the fact that the paths failing different thresholds are subject to the **same inherited upper tests**.

| Lower bound in units of $L=2\sqrt[3]6$ | [Previous](cart-midpoint.md) | Coupled layers |
|---|---:|---:|
| Eight-cut mean, all contact states | 0.4747 | 0.5836 |
| Same at length 33 | 0.6349 | 0.7509 |
| Same at length 33, pilot states 9 and 12 | 0.6802 | 0.7976 |
| Full pruning, $\liminf_{R\to\infty}LC(R)$ | 0.7919 | 0.9228 |

Only lengths below 7 have changed. In particular the last two eight-cut improvements come entirely from descendants. The sufficient uniform eight-cut target is 3.001.

## 1. Allocating the layers

At one node let $Q$ be the [capped partial payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch), before the compensation for the child lengths. Let $x_j$ increase up to the cap. Suppose failure $Q<x_j$ implies a nested upper test $A_j$, with $A_i\subseteq A_j$ for $i\le j$. Write $p_j$ for its probability under the inherited restrictions, $q_j$ for the probability of earning layer $j$. Suppose we have lower bounds $\alpha_{ji}$ on the success probability inside $A_i$ for $i\le j$. Then
$$
 q_j\ \ge\ 1-p_j+\alpha_{ji}p_i. \tag{1}
$$
The two terms count disjoint paths. Use the multiplied form even when $p_i=0$. The old calculation took only $i=j$ and minimized the result over $p_j$ separately at every layer.

To combine (1) for widths $w_j\ge0$, take nonnegative arrays $u_{ji},v_{ji}$ supported on $i\le j$ with
$$
 \sum_i u_{ji}\le w_j,\qquad
 v_{ji}\le u_{ji}\alpha_{ji},\qquad
 \sum_j v_{ji}\le w_i.
$$
Then
$$
 \sum_j w_j q_j \ \ge\ \sum_{j,i} v_{ji}. \tag{2}
$$
Indeed the first constraint and (1) give $\sum_i v_{ji}p_i\le w_j(q_j-(1-p_j))$. The last gives $\sum_j v_{ji}(1-p_i)\le w_i(1-p_i)$. Sum both inequalities and cancel. This also works for every prefix by deleting later rows and columns.

The [script](../sim/cart/gate/layers.py) assigns row $j$ to the earliest column with unused capacity, fills as much as possible, then continues to the next column. Widths are $2j-1$ in units of $i_{\rm cell}^3/(16 n^3 K^2)$ with $n=192$ length cells per unit and $K=96$. Store assignments in multiples of $1/P$, $P=10^7$. Round $v$ down and the required $u$ up. The returned rate is the row sum of $v$ divided by the width, rounded down.

**The returned rates need not lower bound individual probabilities.** Their weighted sums certify all prefixes. At a cap falling partway through the final layer, apply (2) to the preceding prefix and to the prefix including that layer at full width, using the *actual* truncated threshold for its event in both calculations. Interpolate to the actual width. All tests for that layer use upper estimates from the full step and remain valid for the truncated event.

## 2. Success inside a smaller cap

Use $Y=2B$, $W=\max Y$, $S=-\min Y$ in the middle half of the normalized bridge. Let $A_+$ bound $A=l^{3/2}/4$ in the current length cell. With $r_j$ rounded up from $jA_+/K$ the upper test $A_j$ is $W\le c_j$, where $c_j$ rounds up
$$
 \max_{0.866\le h\le1} h(r_j+A_+(1-h)).
$$
Use $h=0.866$ if $r_j\le0.732 A_+$ and the vertex otherwise. On agreement this follows from $D\le A+r_j$ everywhere, and on a small negative switch $W\le-A/2$. The caps are nested.

As in the [two-peak bound](cart-wedge.md#2-the-joint-test), let $I_j$ be the increasing event
$$
 W>-r_j,\qquad S\le A_++\max(A_++W,\gamma A_++W/\gamma),
 \qquad \gamma=\sqrt{3/4}.
$$
When a small negative switch can miss layer $j$, enlarge $I_j$ by union with $\{S\le s\}$, $s$ rounded up from $1.289 A_+$. Use the [same test on the cell endpoints](cart-wedge.md#3-integer-integration) to decide when this enlargement is needed. In either case failure implies $I_j$. Given the smaller cap $A_i$, the decreasing event $I_j^c$ can only become more probable under further upper restrictions, by [bridge association](cart-signed.md#2-an-upper-restriction-and-an-increasing-event). Thus take
$$
 \alpha_{ji}=\frac{\Pr_0(I_j^c,\ W\le c_i)}{F(c_i)},\qquad
 F(y)=\Pr_0(W\le y). \tag{3}
$$
For a selected node use the [exterior proof](cart-signed.md#3-why-this-applies-at-a-selected-node). On the free core use the ratio in (3) for its own pins, multiplied by the acceptance probability including $A_i$. In the limit these ratios converge to the free whole-node ratios for the step tests below. All step boundaries are null by reflection. This proves (1) after averaging over selected addresses in a length cell. Equivalently apply the calculation before the limit to the finitely many terms and use bounded convergence. It requires no independence between parent and child payments.

The numerator separates into a term depending only on $j$ on $W\le0$ and a term depending only on $i$ on $0<W\le c_i$. On the positive part the negative-switch enlargement is redundant since $2A_+\ge s$ with the grid rounding used here. On $-r_j<W\le0$ the boundary for $S$ is $2A_++W$, raised to at least $s$ in the enlarged version. Use the [strip enclosures](../sim/cart/gate/README.md#strip-arithmetic) to upper bound the failure mass in successive bands using the right endpoint of each boundary. On the negative part subtract the failure mass over $(-r_j,0]$ from $F(0)$, or use $F(-r_j)$ if larger. In the enlarged version then subtract $J(-s,-r_j)$ for failures further left. On the positive part subtract the corresponding failure mass from $F(c_i)-F(0)$. Clip each lower mass at zero. This needs just two cumulative sums and their enlarged negative variant, without a two-dimensional table of strip integrals.

## 3. Scope and checks

Keep the [tree recursion and large nodes](cart-midpoint.md#3-paying-for-the-two-children) as before. Adding 0.181 to the unnormalized table gives a normalized minimum of 922889 millionths over $[24,96]$. The lower value above 96 is therefore $0.9228\,l/L-0.181$ excluding the common noise. Restoring the unit of expected root noise gives $LC(R)>0.9228$ for $R\ge24$. Below 24 the table minimum from 1.75 is 804164 millionths before adding $L/R$, and below 1.75 that term suffices by itself. Thus the original cost satisfies this strict bound for every $R>0$.

Run from the repository root

```sh
python3 -B oracle/sim/cart/gate/layers.py
lake build HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

The eight-cut minimum is 583672 millionths at length cell 18431. Length 33 gives 750995, or 797673 under the stronger zero-reach hypotheses of the [Gaussian calculation](cart-midpoint.md#4-keeping-an-actual-pair-of-endpoint-constraints-at-length-33).

[CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the quadratic cap, the probability multiplication, (2) for arbitrary finite arrays and the interpolation. The Brownian comparisons, integer evaluation and numerical lower bounds remain outside Lean.
