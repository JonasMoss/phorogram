# Reducing a long CART tree to one interval with two endpoint constraints

*Brownian model, paper argument awaiting review. The uniform integral below is open. The reduction does not use the octave experiment or the alignment estimates.*

Write $L=2\sqrt[3]6$ and use the [single-root conventions](cart-long.md#1-statement-and-consequence-for-equal-bins). The target is $\liminf LC(R)>3$, allowing every finite pruning of the middle-half CART tree. Here is a sufficient test involving intervals of lengths **32 to 96**, with at most **18 cuts on a branch**. It would give
$$
                     LC(R)>3.0005\qquad(R>96).
$$
A [contact limit](cart-contact.md) removes the four strip and pin parameters from the test and allows shorter prefixes. The price for removing the whole early history is uniformity over some potentially unusual inherited constraints. We give the test in Section 4.

## 1. A lower bound that can be averaged along one branch

At length $l$ write $b=l^3/12$ and $K_0=K-(\Delta W)^2/l$. If the chosen cut has fraction $p$ and standardized noise $z$, the split charge is $N=z^2$. The chord identity and the bias identity give
$$
 K_0=\min(b,N+K_{0,l}+K_{0,r}),\qquad G=b-b_l-b_r=l^3p(1-p)/4 .
$$
Here subscripts $l,r$ on costs refer to children. In particular $K_0\ge0$ by the same identity for every finite pruning. At **any** finite stopping frontier, $K_0$ dominates the sum of the frontier $K_0$'s. Indeed stopping above costs $b\ge b_l+b_r$ and splitting pays a nonnegative charge. Take the first intervals of length at most 96 on the actual tree.

In each of these intervals $I$ force stops at the first lengths at most $s=0.67$. Denote this more expensive optimum by $U$. We can pay for the difference once over the whole root,
$$
 \frac{L}{R}E\sum_I(U(I)-K_0(I)) < 0.000184. \tag{1}
$$
For this, mark the **first** nodes on each branch of length at most $s$ with $N<G$, ignoring any larger ancestors. The marked nodes have disjoint interiors. In the short region, any split before such a mark costs at least the bias it removes. At a mark, all possible savings below it including that split are at most its bias. Apply this to every finite pruning and take the infimum. Equivalently the extra restriction propagates up through the minimum recursion with at most the sum of the two child errors.

Group the marks by $l=q l'$, $q=2^{-k}$, $s/2<l'\le s$, $k\ge0$. At a mark $|z|$ is less than the signal at the winner. The winning absolute contrast is at most $l\sqrt l/2$. Thus $W(t)-t^2/2$ stays within $l^2/4$ of its chord throughout the middle half. Use the [fixed-window argument](cart-short.md#3-a-fixed-grid-of-tests) at mesh $q/100$. Take the first grid start in the middle half and length $qh$, $h=(\lfloor50l'\rfloor-1)/100$. After subtracting an affine function and dividing by $\sqrt{qh}$ the tube radius is at most
$$
 q^{3/2}\frac{(l')^2/4+h^2/16}{\sqrt h}\le0.213.
$$
There are at most $100R/q$ positive starts and at most 35 lengths per start. Marks in this group use distinct starts and have length at most $0.67q$. The same $24^2$ line tests and bridge survival bound give expected marked length divided by $R$ at most $0.001$ in each group. Sum the nonnegative contributions, using
$$
 \sum_{k\ge0}0.001\cdot 3.64\,(0.67\cdot2^{-k})^2/12<0.000184 .
$$
This pays for the **full** short stopping bias, including any potential benefit of much deeper refinement.

For a cheaper integral than $U$ use an incoming budget $t\ge0$. Define $B=\min(t,b)$. At a forced stop put $V(t)=B$. Otherwise put
$$
 a=\min(B,N),\qquad t_i=(B-a)\frac{b_i}{b_l+b_r},\qquad
 V(t)=a+V_l(t_l)+V_r(t_r).
$$
Induction gives $0\le V(t)\le\min(t,U)$. The payments sum to at most $B$ and the split pays at most $N$ plus the two child optima. Other nonnegative shares adding to one also work. Define
$$
 H(I)=L V_I(b_I)/|I|.
$$
For fixed noise this is the spatial mean of $La/l$ along a uniform branch, summed down to and including the last $LB/l$ payment. Computing one path of payments needs no sibling searches. There are at most 18 cuts since $96(3/4)^{18}<0.67$. Also $0\le H\le 3.64\cdot96^2/12<2800$ for the **spatial mean**. We have proved
$$
             E\sum_{I\ \mathrm{actual}}\frac{|I|}R H(I)
               \le LC(R)+0.000184. \tag{2}
$$

## 2. Restricting the searches above 96

At each length $l>96$ let $S=96\cdot2^k$ with $S\le l<2S$. In the modified coarse tree maximize the **signed** contrast on the centered interval of radius
$$
 w_k=16\quad(0\le k<24),\qquad w_{24+j}=16(j+2)\quad(j\ge0).
$$
Keep the leftmost convention and stop the coarse tree at the first lengths at most 96. Each radius is at most $l/6$, so every terminal length is in $[32,96]$. Inside a terminal interval use ordinary absolute middle-half CART for $H$.

Let $X$ be independent uniform on the root. For each scale require on $[X-2S,X+2S]$ that
$$
 |W(v)-W(u)|\le A(\sqrt{|v-u|}+3/8),\qquad A=\sqrt{78+3.2k}. \tag{3}
$$
Extend the motion beyond the root if necessary. Conditional on $X$, round both ends down on a grid of spacing $1/64$. There are at most $258S$ grid starts. Require every grid pair to satisfy the bound without the $3/8$ and the oscillation from each left endpoint within its cell to be at most $A/8$. Rounding changes the square root by at most $1/8$. Gaussian tails for unordered pairs and reflection for the cells give total failure probability at most
$$
 \sum_{k\ge0}2^{17}(96\cdot2^k)^2 e^{-39-1.6k}<10^{-7}.
$$

On (3) the actual and modified coarse trees agree along the path to $X$. For any candidate interval containing $X$ let $x$ measure displacement from its center, $v=\sqrt{1-4x^2/l^2}$ and $B_x$ be its noise chord residual. The signed contrast times $\sqrt l/2$ is
$$
 l^2 v/8+B_x/v.
$$
Weighting the increments from the two endpoints and using concavity gives $|B_x|\le A(\sqrt{l/2}+3/8)$. Throughout the middle half $v\ge\sqrt{3/4}>0.866$, and $A/\sqrt l\le\sqrt{78/96}<0.902$, so the contrast is positive. Beating or tying the center requires
$$
 0.232x^2\le\frac{v x^2}{2(1+v)}\le B_x-vB_0.
$$
Since $1-v\le2.15x^2/l^2$, the right side is at most
$$
 A\left(\sqrt{|x|}+\frac38+\frac{|x|}l(\sqrt l+3/8)
              +\frac{2.15x^2}{l^2}(\sqrt{l/2}+3/8)\right).
$$
After dividing by $x^2$ the bound is nonincreasing in $|x|$ and $l$. At $|x|=w_k$, $l=S$ the undivided bound is below $57.466$ for the first 24 scales, versus $0.232\cdot16^2=59.392$. For $k=24+j$, $m=j+2$, use $S\ge8\cdot10^8m$ and $A\le13\sqrt m$. The same bound is below $57m$ versus $59.392m^2$. Thus the winner lies inside the modified search. All these comparisons are simultaneous along the branch.

## 3. Which ancestors can still constrain the path?

For the modified tree discard a terminal interval meeting any ancestor search window with $k\ge24$. A branch meets at most three nodes per scale since $(3/4)^3<1/2$. Integrating multiplicity over locations gives at most $3R/S$ nodes per scale. Every discarded interval lies within 96 of such a window. The discarded fraction is bounded pathwise by
$$
 \sum_{j\ge0}\frac{3(64(j+2)+192)}{96\cdot2^{24+j}}
      =24/2^{24}<0.0000015 .
$$
Every other ancestor window extends at most 32 beyond its winning cut. If that cut is not an endpoint of the terminal interval then at least one whole terminal interval separates it from the interior. Consequently **at most one window at each endpoint** can reach inside. This is where the minimum terminal length matters.

To condition at deterministic sites, take $\delta=2^{-20}$. For each terminal $[a,b]$ choose its core
$$
 [u,v]=[\delta(\lceil a/\delta\rceil+1),\ \delta(\lfloor b/\delta\rfloor-1)].
$$
There are finitely many possible cores at each fixed $R$. For one fixed core expose the path outside $(u,v)$, including both core endpoint values. Run the modified coarse searches omitting $(u,v)$, following the child containing the open core. Reject an empty search or a final interval that does not map back to this core. Also reject the large-window discards above. This produces at most one candidate. All its cuts, lengths, winners and noise chords are exterior data.

If this core occurs in the tree, its ancestors' winners are exterior, so the procedure recovers them by induction. Conversely the candidate occurs exactly when every omitted comparison loses to its exterior winner. Use strict inequality at sites to the left of the winner and weak inequality to its right. The choice of closed exterior sets includes $u,v$ in the initial searches. The tests over the open core are measurable by exhaustion with compact intervals. The exterior procedure avoids conditioning at a maximizer of a continuous process. Before imposing the omitted comparisons, the core has the ordinary Brownian bridge law given its endpoints, by independence of its chord residual from the exterior.

Subtract the terminal noise chord and translate to $[0,s]$, now writing $s=b-a$. Write $Y$ for the resulting path, $Y(0)=Y(s)=0$. At a cut endpoint use inward distance $t$. Let $l$ be its ancestor length, $d$ the cut's displacement from that ancestor's center in the inward direction, $z$ the standardized winning noise and $\beta$ the slope of the ancestor noise chord minus that of the terminal chord, measured in the same direction. Write $Y_e(t)=Y(t)$ at the left and $Y_e(t)=Y(s-t)$ at the right. With $r_t=\sqrt{l/4-(d+t)^2/l}$, the omitted comparison is
$$
 \frac{lr_t}2+\frac{Y_e(t)-\beta t+r_0 z}{r_t}\le\frac{lr_0}2+z .
$$
Equivalently require
$$
 Y_e(t)\le U_e(t)=\beta t+(t^2+2dt)\frac{r_t/2-z/l}{r_t+r_0},
                 \qquad t\le16-d, \tag{4}
$$
only inside the open core. Use strict inequality for the right endpoint. An ancestor cut producing the last child of length $s$ necessarily has $l=2(s+d)$.

Retain only candidates satisfying the parameter bounds below. On (3), all ordinary cut winners have $|z|\le20$ by the residual bound and $r_0\ge0.471\sqrt l$. Each ancestor slope has magnitude at most 1, and the terminal slope at most 2 by (3) at $k=0$. Thus $|\beta|\le3$. To bound the pins $Y(u-a),Y(v-a)$, require deviations at most $0.019$ on forward windows of length $3\delta$ from the $\delta$-grid starts within 97 of $X$. Reflection bounds the additional failure probability by
$$
 4(200/\delta)\exp(-0.019^2/(6\delta))<10^{-10}.
$$
The increments across the two strips have magnitude at most $2\cdot0.019$ by rounding their left ends down, and the terminal chord adds at most $4\delta$. This gives pin magnitudes below $0.04$. These good events are used only to estimate lost mass and disagreement. **Do not condition the core on them.** Retention tests only exterior data, followed by the omitted comparisons.

## 4. The remaining test

Take the following deterministic data.

* A terminal length $32\le s\le96$ and two strip widths $\eta_l,\eta_r\in[\delta,2\delta]$. The core runs from $\eta_l$ to $s-\eta_r$. Give it an ordinary Brownian bridge with two specified pin values in $[-0.04,0.04]$.
* At each end take zero or one wall (4) with $96\le l\le96\cdot2^{24}$, $|d|\le16$, $|z|\le20$, $|\beta|\le3$. Require at least one end to have the last-parent relation $l=2(s+d)$, even if its wall ends in the strip. This is a superset of the retained states. For example, it ignores further relations between the two slopes.
* Let $A$ be passage below the specified walls in the open core, with the tie convention above. Compute $H$ by ordinary middle-half searches with zero terminal endpoint values. Every queried interior site is at least $0.67/4$ from both terminal endpoints since the searched nodes are longer than $0.67$. No values inside the two omitted strips are needed. Subtracting an affine function leaves every noise contrast unchanged.

A sufficient inequality for **every** such state is
$$
                      E[(H-3.001)1_A]\ge0. \tag{5}
$$
This form also covers zero passage probability. It is enough to test exterior-realizable states. One can also replace $V$ throughout by $U$ at the cost of searching both children. Either version still requires a proof.

Indeed, for each possible core let $w$ be the candidate length divided by $R$ on acceptance and zero otherwise. Let $g=wH$ there and zero elsewhere. In the conditional expectation of $g-3.001 w$ given the exterior, all factors except $(H-3.001)1_A$ are nonnegative exterior data. Thus (5) implies $E\sum g\ge3.001 E\sum w$ by conditioning separately for each core. Many cores can occur on one realization. The weights are spatial fractions of distinct terminal intervals.

The expected retained fraction is at least $1-0.000002$ by the three discard bounds using the independent tag. On agreement the actual interval at the tag has the same $H$ as the modified one. Else the retained spatial score at that tag exceeds the actual one by at most 2800. Averaging and using (2) gives
$$
 LC(R)\ge 3.001(1-0.000002)-2800\cdot10^{-7}-0.000184>3.0005 .
$$
The factor 2800 only multiplies disagreement. Discarded modified intervals are charged at 3.001 via their missing mass.

## Checks and scope

[CartGate.lean](../lean/HaarRisk/CartGate.lean) proves the finite-tree budget bound, two pruning steps, the short-loss sum, the midpoint and wall algebra, a separation inequality, the horizon, the large-window sum, and the weighted expectation and final numerical implications under their hypotheses. It does not construct the random trees or prove the Brownian estimates or (5). [bounds.py](../sim/cart/gate/bounds.py) checks the scale and probability constants by rational arithmetic, using integer square roots and positive terms of the exponential series.

From the repository root run

```sh
python3 oracle/sim/cart/gate/bounds.py
lake build HaarRisk.CartGate HaarRisk.CartSigned HaarRisk.CartWedge HaarRisk.CartMidpoint HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```
