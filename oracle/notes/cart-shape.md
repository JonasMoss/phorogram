# Pricing the child lengths before testing CART noise

*Computer-assisted paper argument in the Brownian model, awaiting review. The equal-bin question remains open.*

The lower bound on normalized expected cost for middle-half CART with perfect pruning is now
$$
 LC(R)>1.0016\quad(R>0),\qquad \liminf_{R\to\infty}LC(R)\ge1.0016
$$
with [the original definition of cost](cart-long.md#1-statement-and-consequence-for-equal-bins), including common noise. The equal-bin benchmark is **3**. The bound leaves substantial room below the simulated costs.

## 1. Which splits can still miss a layer?

Use the [signed tree](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees) with the [partial payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch) $q$. At each possible pair of child cells write $k$ for the sum of their lower values, taking the smaller of the two possible longer-child values as in the [length recursion](cart-signed.md#4-summing-the-charges). Let $g$ be the lower bias gain at this pair and put
$$
 b=\min k,\qquad c=\min(k+g)-b .
$$
Use the actual signed split to select $k$. Test the combined quantity $k+q-b$ up to $c$. The two child errors still enter with coefficient one. We only need the expected combined quantity on a length cell, with no restriction on ancestor prices.

At a layer $0<x\le c$, failure on agreement implies
$$
        Z_*^2<x-(k-b),
$$
since $k+G\ge b+c$. A group of child pairs with $k-b\ge x$ is therefore excluded entirely on agreement. Write $d$ for a lower bound on $y=2|p-1/2|$ in a remaining group and $e$ for a lower bound on $k-b$. Set $r=\sqrt{x-e}$ and $a\le A=l^{3/2}/4$. The winning ordinate and contrast then satisfy
$$
 Y_*=h_*Z_*>-(1-d^2/2)r,\qquad
 m=A h_*+Z_*< A+(r-a d^2/2).
$$
Indeed $h_*=\sqrt{1-y^2}\le1-d^2/2$. Take maxima over all remaining groups for the two radii
$$
 v=\max (1-d^2/2)r,\qquad w=\max(r-a d^2/2)_+.
$$
These maxima can come from different groups. The [coupled thresholds](cart-layers.md#2-success-inside-a-smaller-cap) now use the witness $W=\max Y>-v$ and the cap $W\le\max_{0.866\le h\le1}h(w+A_+(1-h))$. In particular a cheap child pair far from the midpoint cannot be combined with the signal of a balanced cut.

On a negative switch, $k+q\ge b+c$ for the large switch and $k+q\ge b+c-7A^2/12$ for the small one. In deciding whether to include the small-switch failure strip use the original layer $x$, even when both radii have been reduced. On that switch $W\le-A/2$ so the nonnegative upper cap still holds. For each pair of layers $i\le j$ the numerator in the [assignment coefficient](cart-layers.md#2-success-inside-a-smaller-cap) still separates at $W=0$. Its nonpositive part uses the radius $v_j$, and its positive part uses the upper cap for $w_i$. Therefore we can reuse the two parts of the table separately.

## 2. Integer bounds

The [calculation](../sim/cart/gate/shape.py) uses $n=192$ length cells per unit, $K=256$ layers, and the same integer cost unit as [signed.py](../sim/cart/gate/signed.py). For parent cell $i$ and shorter child cell $j$ use
$$
 a^2=\frac{i^3}{16n^3},\qquad
 d=\frac{\max(0,\lfloor D(1-2(j+1)/i)\rfloor)}D,\qquad D=32 .
$$
Group by $d$, keeping the least $k$. A smaller displacement bound with no greater child cost dominates a larger one in **both** maxima. We may drop a group with $k\ge b+c$.

At step $t$ the layer endpoint is $\min(c,a^2t^2/K^2)$. With $e=k-b$ for the group minimum, form $m_0=t^2-\lfloor e K^2/a^2\rfloor$ and skip nonpositive results. In units of $a/K$ the two upper radii can be rounded up from
$$
 (1-d^2/2)\sqrt{m_0},\qquad \sqrt{m_0}-K d^2/2 .
$$
Clamp the maxima below by one grid step and convert to the upper signal grid of the strip calculation. Both indices are nondecreasing and at most $t$. If the original layer needs the small-switch strip, increase the first index at least to the first step including it. This can only enlarge the failure bound. Use the [prefix interpolation](cart-layers.md#1-allocating-the-layers) at the last step. The old table unit uses 96 layers, so the script multiplies costs by $K^2$ before the new integration and divides only at the end.

Below length 7 use both extrema. On $[7,12)$ also run the calculation with just $F(-v_j)$ in the numerator if a small switch cannot fail and zero otherwise. Throughout the overlap take the better **complete** lower bound from this calculation and the [midpoint barrier method](cart-barrier.md). Above it use the latter alone. All choices are deterministic functions of the length cell and remaining depth.

## 3. Full pruning

At and above 96 the barrier calculation guarantees more than 0.259 in unscaled payment. As in the [linear extension](cart-midpoint.md#3-paying-for-the-two-children), add 0.259 before normalizing the full table on $[24,96]$. Its minimum is 1001666 millionths at cell 12671. The [two-child recursion](../lean/HaarRisk/CartMidpoint.lean) gives
$$
 LC_0(R)\ge1.0016-0.259L/R,\qquad R\ge24,
$$
where $C_0$ excludes the common noise. Adding $L/R$ recovers the original risk. On $[3,24]$ the unshifted table gives at least 0.9408 before adding $L/R$, and $L/R$ alone suffices below 3. The nonvanishing asymptotic bound comes from the table and the large-node payment. Common noise contributes only a vanishing term.

## 4. Reproduction and scope

Run from the repository root

```sh
python3 -B oracle/sim/cart/gate/shape.py
lake build HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

The unshifted full table from 24 gives 973074 millionths. The eight-cut calculation gives 658939 uniformly at cell 18431 and 812082 at length 33. At length 33 the two [endpoint classes](cart-midpoint.md#4-keeping-an-actual-pair-of-endpoint-constraints-at-length-33) give 845225 and 850526. The second includes pilot states 9 and 12.

[CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the child-cost implication, switch floor, displacement estimates and the implication for full risk assuming the numerical bounds. It also proves the [assignment inequality](cart-layers.md#1-allocating-the-layers) used when integrating the thresholds. The conditional probability argument and the integer arithmetic in the scripts are outside Lean.

The new estimate still minimizes over arbitrary inherited upper restrictions. The [parent calculation](cart-parent.md) retains a bound on the immediate parent's wall for the longer child. Its active portion always includes the half of the search interval closest to the parent split, since that child has length at least half its parent's length.
