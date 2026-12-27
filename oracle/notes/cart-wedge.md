# Integrating the two CART tests with both raw extrema

*Computer-assisted paper argument, Brownian model, awaiting review. The equal-bin comparison is open.*

The [two-test score](cart-signed.md#6-a-sharper-integral-using-the-height-of-the-negative-peak) admits a lower integral using ordinary bridge strip probabilities. The key is to keep the dependence of one peak on the other when bounding the probability that a layer fails. A slightly stronger payment needs exactly the same two tests.

| Lower bound in units of $L=2\sqrt[3]6$ | Original two tests | With partial credit |
|---|---:|---:|
| Eight levels, all [terminal states](cart-contact.md#1-state-and-score) | 0.3102 | 0.3861 |
| Eight levels, all states of length 33 | 0.5256 | 0.5969 |
| Full pruning, $LC(R)$ for every $R\ge1.75$ | 0.6921 | 0.7508 |
| Full pruning, $LC(R)$ for every $R\ge1.5$ | 0.6441 | 0.6441 |

The small absolute values reflect how conservative the estimates still are. In particular **0.3861 falls short of 3.001**. The full-pruning argument starts from the actual root, with no comparison of different trees or cutoff at 0.67.

## 1. A payment for a small negative switch

Use the [signed-tree notation](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees). At length $l$ put
$$
 A=l^{3/2}/4,\quad \gamma=\sqrt{3/4},\quad a=\gamma A,\quad
 b=4A^2/3,\quad \tau=\sqrt b-a=A/(4\gamma).
$$
On the middle half write $h=2\sqrt{p(1-p)}$, $Y=2B$ in normalized chord coordinates and $D=Ah+Y/h$. Write $m=\max D$, $v=-\min D$, and $n$ for the squared noise **at the signed winner**, with bias gain $G=A^2h^2$ there.

On agreement ($v<m$), pay $\min(G,n)$. On a large negative switch ($v>\max(m,\tau)$), pay $G$. On a small switch ($m<v\le\tau$), the earlier score pays zero. We can instead pay
$$
                    G-7A^2/12 \ \ge\ A^2/6 .
$$
Indeed the actual squared split noise is at least $3A^2/4$, and the two signed child biases sum to $b-G$. Even paying both in full leaves the displayed reserve. Use zero at a tie. Sign ties have probability zero on a fresh node since adding a multiple of $h$ throughout the middle half is a Cameron–Martin shift changing $m-v$ strictly. The same holds on a selected node by the interior bridge exposure in [the selection argument](cart-signed.md#3-why-this-applies-at-a-selected-node). These payments are still below the full-budget prefix score and the analogous charges for unrestricted pruning.

For the computation choose a cap $C$ common to a length cell. Add $\min(0,G-C)$ and in the payment replace $G$ by $C$, taking the positive part of the small-switch reserve. This is a lower bound for either rule, including if $C<G$ and the replacement reserve vanishes. Call the capped payment **before** the addition $Q$.

## 2. The joint test

Put $R_+=\max Y$ and $R_-=-\min Y$, using only the middle half. Let $x\in(0,C]$, $r\ge\sqrt x$ and $A\le A_+$, with $r\le A_+$. If $Q<x$ on agreement, then
$$
 -r<R_+\le w=r+0.134(A_+-r),\qquad
 R_-\le \min(2A_++r,\ A_++H(R_+)),
 \quad
 H(y)=\max(A_++y,\ \gamma A_++y/\gamma). \tag{1}
$$
At the signed winner the noise exceeds $-r$ and $m\le A+r$. Every ordinate is at most $h(r+A(1-h))\le w$. Also $m\le H(R_+)$ by maximizing $A_+ h+R_+/h$ on $[\gamma,1]$. The maximum is at an endpoint by convexity for $R_+\ge0$ and monotonicity otherwise. Agreement gives $R_-\le A+m$.

The bad event on a small switch lies in
$$
          R_+\le-A/2,\qquad R_-\le(1+1/\sqrt{12})A . \tag{2}
$$
Indeed $|D|\le\tau$, hence $Y\le h\tau-Ah^2\le\gamma\tau-A\gamma^2=-A/2$ and $Y\ge-\tau-A$. In the partial version we can omit (2) if $x\le C-7A^2/12$.

Remove the upper cap $R_+\le w$ from (1). The remaining event is increasing in the whole path, because $H$ is increasing and $R_-$ decreases when the path rises. So is its union with $\{R_-\le s\}$, where $s\ge(1+1/\sqrt{12})A$. Both failure events have $R_+\le w$. The [clipping inequality](cart-signed.md#2-an-upper-restriction-and-an-increasing-event) gives an upper bound for their union under **any** inherited upper restrictions. Compute the fresh probability of the increasing union inside the cap and divide by $F(w)=\Pr(R_+\le w)$. Alternatively bound (1) alone by clipping at $w$, and add the separate upper bound $J(-s,c)/F(c)$ from (2), with $c\ge-A/2$ and $J(u,v)=\Pr(u\le Y\le v)$ throughout the middle half. Take the smaller bound. As before, all such comparisons apply in expectation on each selected length cell. No signed history is conditioned on the outcome of the competing negative test.

## 3. Integer integration

[The script](../sim/cart/gate/wedge.py) uses the integer enclosures of [the strip calculation](../sim/cart/gate/README.md#strip-arithmetic). For each step $u<R_+\le y$ of a staircase lying above the allowed lower-peak boundary, let $z$ be its value at the right edge, rounded up. Charge at most
$$
                      J(-z,y)^{\rm upper}-J(-z,u)^{\rm lower}.
$$
Use $z=A_++H(y)$ for (1), or its maximum with $s$ for the union. Below $-r$ the union costs at most $J(-s,-r)$. Each new layer adds one step on each side. As independent alternatives use the constant ceiling $2A_++r$ on $(-r,w]$, and for (1) alone the bound $1-F(-r)/F(w)$. These avoid summing many small quadrature errors at wide strips.

Take $A_-$ and $A_+$ rounded outwards on a grid of spacing $1/1024$, $c$ rounded up from $-A_-/2$, $s$ rounded up from $1.289 A_+$. The code uses $\gamma<0.867$ and $\gamma>0.866$ in $H$ for positive ordinates. Use one for the probability bound if a denominator has no positive lower bound.

The [length update and layer widths](cart-signed.md#4-summing-the-charges) are unchanged. With $n=192$ length cells per unit and $K=96$ layers, $r$ rounds up $A_+j/K$ in layer $j$. For length cell $i$, the small-switch term can be omitted for partial credit whenever
$$
                 12i^3 j^2 < (9i^3-7(i+1)^3)K^2 .
$$
This uses the lower bound $C\ge(3/4)i^3/(16n^3)$ and the upper bound on $A^2$ in the cell.

The direct calculation updates through length 7, dropping larger-node payments. Children entering below 7 have lengths at least 1.75. The eight-level calculation uses zero above that cutoff for the original tests. For partial credit use layers up to $(7/4)^2<A^2/6$ at those lengths. Negative switches pay all such layers. Agreement failures have probability at most $1-F(-r)/F(w)$ as before, with $A_+$ taken at the upper end of the unit length interval. The lower bounds transfer to the contact law by lifting its endpoint walls and passing to the limit as in [the signed-tree argument](cart-signed.md#3-why-this-applies-at-a-selected-node).

From the repository root run

```sh
python3 -B oracle/sim/cart/gate/wedge.py --children /tmp/cart-children
lake build HaarRisk.CartWedge HaarRisk.CartMidpoint HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

The optional file contains both seven-level rows, in the same cost units as [signed.py](../sim/cart/gate/signed.py). The output gives normalized millionths and the minimizing cell index. For the two rules the direct minima are 692118 at cell 1003 and 750890 at cell 967. The eight-level uniform minima are 310211 and 386136. At 33 the results are 525635 and 596938.

[CartWedge.lean](../lean/HaarRisk/CartWedge.lean) checks the reserve, the cap compensation and the pointwise extrema inequalities. [CartSigned.lean](../lean/HaarRisk/CartSigned.lean) handles finite-grid correlation and charge transfer. The continuous probability argument, integer integration and tree recursion remain outside Lean.
