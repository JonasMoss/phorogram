# Passing the signed parent noise to both CART children

*Computer-assisted argument in the Brownian model, awaiting review. The comparison with optimal equal bins remains open.*

The [single-threshold calculation](cart-parent.md) used the longer child's extra information up to one fixed parent-noise threshold. The new calculation uses both the sign and size of that noise. It also keeps the shorter child's constraint whenever the parent's search reaches the start of that child's search.

For [full pruning from one root](cart-long.md#1-statement-and-consequence-for-equal-bins), including the common root noise, the draft gives
$$
 LC(R)>1.0420\quad(R>0),\qquad
 \liminf_{R\to\infty}LC(R)\ge 1.0420.
$$
Here $L=2\sqrt[3]6$ and the equal-bin benchmark is **3**. These figures are lower bounds on expected cost. They do not estimate the true size of the gap.

## 1. A signed bound on either child

Use the [signed auxiliary winner](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees). Let $z$ be the standardized noise there. For either child with length fraction $p\ge1/3$, the parent comparison remains valid for the first quarter measured from the cut. Indeed $p(1-x)\in[1/4,3/4]$ for $0\le x\le1/4$. A balanced split therefore gives information on **both** children.

In the [chord coordinates](cart-parent.md#1-geometry-at-the-common-endpoint), let $A_s=s^{3/2}/4$ for child length $s$, $u=4x$, $R_0=\sqrt{1-p}$ and $R=\sqrt{(1-x)(1-p+px)}$. For a range with upper endpoint $T$ and $z\le T$, the inherited comparison gives
$$
 Y(u)\le u H(T),\quad 0\le u\le1,\qquad
 H(T)=\frac{A_s}2\left(\frac1p-\frac74\right)+
 \begin{cases}
 T/4 & T\le0,\\
 T/(4R_0) & T>0.
 \end{cases} \tag{1}
$$
The nonnegative case is the previous first-quarter inequality. For the other sign note that $p\ge1/3$ and $x\le1/4$ imply $R\le1-x$. Therefore
$$
 R-(1-x)R_0=\frac{x(1-x)}{R+(1-x)R_0}\ge x/2.
$$
So $2[R-(1-x)R_0]z\le xT$ when $z\le T\le0$. The same signal estimate gives (1). We use only the line up to $u=1$ here. The extra interior points of the longer-child calculation are omitted.

The [bridge comparison](cart-parent.md#2-changing-the-measure-on-the-search) now uses the weight $(H-Y(1))_+$ separately for each eligible child. The expected child errors add by linearity. There is no product of the two probabilities and no assumption that the selected children are independent.

## 2. A common floor before testing the layers

Fix an incoming state and parent length cell. For each possible child pair write $g$ for its lower bias gain, $k_*$ for its unrestricted sum of child values and $k_I$ for its sum with (1) in signed noise range $I$. Partition at spacing $1/Q$ between $-2$ and $3$, with both tails included. We use $Q=16$ for full pruning (82 ranges) and $Q=8$ for the eight-cut score (42 ranges). Each finite upper endpoint belongs to the range on its left. For $z>3$ use $k_*$. Since the available wall bounds can always be weakened, $k_I$ decreases weakly as $z$ increases and $k_I\ge k_*$.

Let $l_I=\inf_{z\in I}|z|$. Use
$$
 b+c=\min_{\rm pairs}(k_*+g),\qquad
 b=\min\left(b+c,\min_{\rm pairs,\ I}(k_I+l_I^2)\right). \tag{2}
$$
First compute $b+c$ from the child sums and gains. In computing $b$ it suffices to consider positive ranges because the first positive range has $l_I=0$ and every nonpositive range has at least its child value for the same pair.

For the [signed payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch) $q$, agreement gives $k_I+q\ge k_I+\min(g,z^2)\ge b$. A large negative switch covers $b+c$. On a small switch $Ah_*+z\le0.289 A$ with $h_*\ge0.866$ and $A$ the **parent** signal, so $z\le0$ and $k_I\ge b$. The reserve $G-7A^2/12$ is at least $A^2/6$. Thus $k_I+q-b$ is nonnegative and the old small-switch enlargement is still sufficient. Ties have zero probability as in the signed argument.

For $0<x\le c$, failure $k_I+q<b+x$ on agreement requires
$$
 l_I^2 < x-(k_I-b),\qquad z^2 < x-(k_I-b) \le g. \tag{3}
$$
In particular $k_I-b$ can be negative on the positive side. Replacing it by zero would overstate the payment. The cap on the positive maximum can require an index **above** the current layer. We retain all 256 rows when looking up that cap.

## 3. Testing failure without conditioning on the winning range

For a displacement group $d\le2|p-1/2|$, take the smallest $k_I$ over its pairs in each range. Test (3) separately for each sign, with the group minimum in place of $k_I$. Among ranges of one sign still possible, take the outermost, ordered by magnitude. Its admissible radius
$$
 r=\min\left(\sup_{z\in I}|z|,\sqrt{x-(k_I-b)}\right)
$$
covers all earlier ranges since both arguments are at least $l_I$. For an unbounded range omit the first argument. We may also cap at $a$, where $a^2$ is the lower parent signal squared on the cell, since the lower gain $g=a^2\max(3/4,4j(i-j)/i^2)$ never exceeds $a^2$ for any shorter cell $j$ in parent cell $i$ and (3) holds at the actual pair. This last assertion uses the chosen **lower** gain for that pair. For the finite-endpoint statement in Lean we may therefore give an unbounded range the endpoint $\max(a,l_I)$ on a failure.

For negative noise a failure implies $W=\max Y>-(1-d^2/2)r$ in the parent's own bridge. The outer magnitude endpoint of a finite negative range is open. At a tail or a gain truncation the strict inequality follows from (3). For positive noise the signed contrast is at most $A+(r-ad^2/2)$. Use the largest witness radius and the largest nonnegative contrast increment over the groups, separately. Each inequality for the opposite sign follows already from the sign of $z$, using a positive witness radius. These are the [two child-dependent tests](cart-shape.md#1-which-splits-can-still-miss-a-layer). Keep the small-switch enlargement at the original layer whenever required.

The tests cover the union of all failure ranges. Apply the [coupled probability calculation](cart-layers.md#2-success-inside-a-smaller-cap) on the whole incoming state. Conditioning that calculation on the winning range could impose lower tests on the parent's path and invalidate the comparison. In the child's [exterior reconstruction](cart-signed.md#3-why-this-applies-at-a-selected-node), the winning location, its noise and both lengths are exterior. The extra child state is therefore fixed there. For each complete pricing rule the two child errors still have coefficient one. Sum over the states at the next depth to cancel those errors. Choose among the unrestricted, single-threshold and range calculations for each incoming cell and state before observing the current split.

## 4. Integer calculation

The [implementation](../sim/cart/gate/ranges.py) reuses the previous layer and slope tables. In parent cell $i$ and shorter cell $j$ put $k=i-j$. For the longer child use $p\ge\max(1/2,(k-1)/i)$ and $1-p\ge j/(i+1)$. For the shorter child require $3j\ge i+1$ and use $p\ge j/(i+1)$ and $1-p\ge1/2$. Round the signal to the appropriate endpoint of its cell interval according to the sign of the coefficient. Round the resulting intercept up in units of $1/(Q\cdot2^{16})$ and the positive noise coefficient up in units of $2^{-16}$. Use the next available upper slope or the unrestricted value. The enhanced tables apply to child lengths in $[2.5,7)$.

For layer $n$ use $x\le a^2n^2/K^2$ with $K=256$. A range is possible only if
$$
 n^2>\left\lfloor (k_I-b+l_I^2)K^2/a^2\right\rfloor .
$$
Discard a range when a later one of that sign passes at least as early. A displacement group may be skipped if every entry is already covered at smaller displacement or costs at least $b+c$. Choose the outermost surviving range **before rounding** its radius. Round its finite outer endpoint up in units of $a/K$, and bound the squared radius in those units by $n^2-\lfloor(k_I-b)K^2/a^2\rfloor$. Use the smaller bound, with the [same displacement rounding](cart-shape.md#2-integer-bounds). Check that the resulting positive caps stay nested. The last step uses the [fractional layer rule](cart-layers.md#1-allocating-the-layers).

## 5. Results

| Lower bound | [One threshold](cart-parent.md) | $Q=8$, longer only | $Q=8$, both eligible children |
|---|---:|---:|---:|
| Full pruning, $\liminf_{R\to\infty}LC(R)$ | 1.0214 | 1.0347 | 1.0418 |
| Eight cuts, all contact states | 0.6836 | 0.7057 | 0.7107 |
| Eight cuts, all states at length 33 | 0.8420 | 0.8676 | 0.8712 |

With both children the full table including the offset has minima of 1041585, 1041844 and 1042030 millionths at $Q=4,8,16$ respectively. The change from using both children at $Q=8$ is larger than the gain from doubling the number of steps per unit again.

For $Q=16$ the unshifted minimum from length 3 is 956029 millionths at cell 797. From length 24 it is 1016480 at cell 6503. Adding 0.259 before normalization gives 1042030 at cell 13043. Hence the [same extension above 96](cart-shape.md#3-full-pruning) gives $LC_0(R)\ge1.0420-0.259L/R$ for $R\ge24$. Restoring the common noise adds $L/R$. On $[3,24]$ use $0.9560+3.63/24>1.0420$, and below 3 use the common noise alone.

For eight cuts at $Q=8$ the minimum is 710751 millionths at cell 18431 and the length-33 entry is 871210. The finite calculation takes both sets of child values from the preceding depth. The sufficient eight-cut target of 3.001 is still open.

[CartRanges.lean](../lean/HaarRisk/CartRanges.lean) checks the geometry, signed coefficient, payment floor, selection of the outermost feasible range from a finite partition (also for a fractional last layer), switch and displacement inequalities, and the full-risk implication given the table bounds. The selection argument, bridge probabilities, recursion and integer computation remain outside Lean.

## 6. Reproduction

From the repository root run

```sh
python3 -B oracle/sim/cart/gate/ranges.py --steps 16
python3 -B oracle/sim/cart/gate/ranges.py --eight
python3 -B oracle/sim/cart/gate/ranges.py --long-only --eight
python3 -B oracle/sim/cart/gate/ranges.py --steps 4
python3 -B oracle/sim/cart/gate/check_ranges.py --steps 16
python3 -B oracle/sim/cart/gate/check_ranges.py
lake build HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

The [diagnostics](../sim/cart/gate/check_ranges.py) compare the rounded slopes to the real-valued formula using floating point over 490,112 longer-child and 327,408 shorter-child rows. A separate integer check uses synthetic monotone child values on 12 parent cells, with and without the shorter child. It tests 4,138,077 feasible combinations at $Q=16$ and 2,122,709 at $Q=8$ directly against the squared radii, including the final fractional layers. These checks do not enter the probability calculation.
