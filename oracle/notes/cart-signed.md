# A uniform lower sum for CART using signed ancestor searches

*Brownian model. Computer-assisted paper argument awaiting review. The equal-bin comparison remains open.*

The [contact test](cart-contact.md) asks for a normalized mean of at least **3.001**. Here are first deterministic lower bounds, using the continuum search and allowing every inherited upper constraint.

| Quantity | Range | Lower bound |
|---|---|---:|
| Eight-cut mean $T(H_8)/T(1)$ | Every contact state, $32<s\le96$ | 0.2953 |
| Same | Every state at $s=33$ | 0.4634 |
| Perfect pruning, $LC(R)$ | Every real $R\ge1.5$ | 0.6028 |

The third calculation uses no short cutoff, contact limit or comparison between root lengths. It works directly from the original root. The bound is also valid after removing the common root noise. All entries use $L=2\sqrt[3]6$. There are no empirical probability inputs.

## 1. Follow the signed winner, even when CART disagrees

At a node of length $l$, use its chord residual divided by $\sqrt l$ to define $B(p)$ for $0\le p\le1$. Write
$$
 Y=2B,\quad h=2\sqrt{p(1-p)},\quad Z=Y/h,\quad
 A=l^{3/2}/4,\quad a=\sqrt{3/4}\,A,\quad D=Ah+Z .
$$
Search the middle half. Let $T=\max|D|$ and $b=l^3/12=4A^2/3$. The **auxiliary tree** always splits at the leftmost maximum of $D$. At that split the bias gain is $G=A^2h^2\in[a^2,A^2]$. The real tree continues to maximize $|D|$.

Let $P$ denote either the actual optimal cost excluding common noise, or the [budget score](cart-gate.md#1-a-lower-bound-that-can-be-averaged-along-one-branch) before normalization with full initial budget, at a node that still has a cut to spend. Write $P_l,P_r$ for the corresponding costs on the two **auxiliary** children, with one fewer cut for the finite score. Both are bounded by their biases, so $P_l+P_r\le b-G$.

Choose any cap $C\ge0$ before seeing the current split. With $N$ the squared noise at the real winner, set
$$
 Q=\begin{cases}
 \min(C,N)&\text{if the real winner is nonnegative},\\
 (C-(b-N)_+)_+&\text{if it is negative}.
 \end{cases}
$$
The pathwise inequality is
$$
 P\ \ge\ P_l+P_r+\min(0,G-C)+Q. \tag{1}
$$
Indeed in the first case both trees choose the same cut by the leftmost rule. The minimum recursion gives at least $P_l+P_r+\min(G,N)$. For the finite score, reducing a budget by $u$ reduces its payment by at most $u$, by induction since each remaining unit is distributed with shares summing to one. The two child budgets are proportional to bias, so the sum of their shortfalls is $(\min(b,N)-G)_+$. This gives the same inequality.

In the second case the real cost is at least $\min(b,N)$. Now $N\ge(a+T)^2$ and $b-N\le7A^2/12\le G$. Thus the cost can pay **both auxiliary child biases** even if CART chooses a completely different split. Its remaining payment is at least $G-(b-N)_+$. In both cases this proves (1). No sign test is used to select descendants in the auxiliary tree.

## 2. An upper restriction and an increasing event

For the moment let $B$ be an ordinary unit bridge under any additional upper restrictions of positive probability. Write $\mathbb P$ for the unrestricted law, and $\mathbb P_U$ for conditioning on the restrictions. Put
$$
 F(w)=\mathbb P(\max Y\le w),\qquad
 J(c,d)=\mathbb P(c\le Y\le d\text{ throughout the middle half}).
$$
All extrema here are on the middle half. For any increasing event $E$ of the ordinates,
$$
 \mathbb P_U(E,\max Y\le w)\le
 \frac{\mathbb P(E,\max Y\le w)}{F(w)}. \tag{2}
$$
First drop the conditional probability of reaching the extra cap, which is at most one. Under that cap, an increasing event and the decreasing restriction $U$ are negatively correlated.

For the last step, at ordered interior sites the bridge density is proportional to a product of Gaussian transition densities. Each adjacent pair contributes a positive cross term $xy/\Delta t$ to the log density. Thus the density is log-supermodular, meaning the product at the coordinatewise minimum and maximum is at least the product at the original vectors. Restriction to a coordinate box preserves this inequality. The FKG inequality gives positive association, also after imposing the upper cap. Equivalently apply finite lattice FKG to the sampled density on a bounded ordinate grid, refine the grid by Riemann sums and let the box grow. Pass to dense time grids for continuous upper tests and use inner compact intervals for strict tests on open pieces. Strict inequalities on a compact interval can be exhausted using positive margins. The increasing events used below are finite unions and intersections of tests on extrema, with null boundaries under the unconditioned bridge. This argument applies as well to bridges with arbitrary pins and linear translations. The comparison does not require the additional restrictions to be far from the path.

For $0<x\le C$, take $r\ge\sqrt x$ and constants
$$
 w\ge r+0.117A,\qquad v\ge r+2A .
$$
If $Q<x$ at a positive winner, $T\le A+r$. This forces $-v\le Y\le w$ everywhere since $h(1-h)\le0.117$. At the winner $Y>-r$. At a negative winner, failure requires
$$
 (a+T)^2\le N < b-C+x .
$$
It is impossible when $x\le C-7A^2/12$. Otherwise it suffices to allow $Y\ge-v_2$ everywhere, with $v_2\ge0.134A+\sqrt{b-C+x}$. This second failure also lies in $[-v,w]$ because $T\le\sqrt b-a<A$.

After imposing $\max Y\le w$, the event
$$
 \{\min Y\ge-v\}\cap
  \big(\{\max Y>-r\}\ \cup\ \{\min Y\ge-v_2\}\big)
$$
is increasing before the cap is applied. Omit the second alternative if negative failure is impossible. Therefore (2) gives
$$
 \mathbb P_U(Q<x)\le
 \frac{\min\{J(-v,w),\
       J(-v,w)-J(-v,-r)+J(-v_2,-r)\}}{F(w)}. \tag{3}
$$
Use zero for the final term when the alternative is omitted. This integrates the whole search, with no discretization of the maximizer.

For $l\ge6$ one can just credit $\min(G,N)$ on agreement and $G-(b-N)_+$ on disagreement. For $0<r\le1$ the event $\max Y\le-r$ guarantees a payment of at least $r^2$ either way. Indeed every $Z\le-r$, and $2a^2-b=A^2/6\ge1$. This decreasing event has probability at least $F(-r)$ under any upper restrictions by association.

## 3. Why this applies at a selected node

All ancestor tests in the auxiliary tree are **upper** restrictions. We only need the expectation of the charge at each address, without conditioning on the signs or prices of its ancestors. This distinction is essential.

Fix a finite address of the auxiliary tree. For a node $[a_0,b_0]$ at that address put a deterministic lattice core strictly inside it, leaving strips of widths between $\delta$ and $2\delta$ as in [the exterior construction](cart-gate.md#3-which-ancestors-can-still-constrain-the-path). At each fixed root and depth take the mesh small enough that the whole middle half lies strictly inside the core. Expose the exterior of each possible core. Reconstruct the proposed address by omitting the open core in every ancestor search. Reject an empty search, a wrong turn, an incorrect core assignment or an inactive address. The endpoints, length cell and cap are now fixed. If this address occurs, its ancestors' winners were all exterior. Conversely, it occurs precisely on passing the omitted upper tests, with strict comparisons on the left of a winner. Include any original upper restrictions on the core as well. The auxiliary tree never asks for the outcome of the absolute comparison to decide which node occurs.

Before imposing those tests we have an ordinary bridge between the core pins. After subtracting the node chord, the comparisons (2) and (3) apply with the **unrestricted core bridge probabilities** on the right. At a given mesh the pins need not be typical. Multiply each bound by the conditional probability of acceptance before summing. This replaces the total on the right by the expectation of the computed bounds evaluated at the **realized** node, as in [the conditional replacement argument](cart-contact.md#4-why-a-pointwise-limit-suffices). Zero acceptance probability contributes zero. Clip the bounds to $[0,1]$.

On every continuous realization, as $\delta\downarrow0$ both normalized pins tend to zero and the normalized core length tends to one. Coupling by linear time change of one unit bridge proves convergence of the unrestricted probabilities on the middle half. Constant-level extrema have no atoms there by conditioning on the two end values and using reflection. Thus the ratios converge, since $F(w)>0$. Bounded convergence proves the claimed integrated layer bounds at this address. This also works after restricting to a specified length cell because that event is exterior in the reconstruction. The result is an expectation bound on each cell, without asserting that the selected path is fresh.

To apply this to [the contact law](cart-contact.md#2-an-ordinary-integral-for-the-contact-law), start with an ordinary bridge on the entire terminal and lift both upper walls by $\epsilon>0$ when present. This has positive passage probability. The collar calculation there applies with initial gap $\epsilon$ and the lifted wall. After division by each initial gap the same integrable envelope and pointwise limit hold. The middle comparisons converge off a null set by reflection and absolute continuity for the smooth walls, with continuously distributed endpoint values. Thus the law on the searched interior converges in total variation to the contact law. The scores are bounded at fixed length, so the uniform estimates pass to the limit.

## 4. Summing the charges

The companion [integer calculation](../sim/cart/gate/signed.py) partitions lengths into cells $[i/n,(i+1)/n)$ with $n=192$. All following costs are unnormalized. Let $D_j$ be the lower values already computed for the children. For a shorter child in cell $j$, the longer lies in cell $i-j$ or $i-j-1$. Loop over $\lfloor i/4\rfloor\le j\le\lfloor i/2\rfloor$. Write
$$
 d_j=D_j+\min(D_{i-j},D_{i-j-1}),\qquad
 g_j=\frac{\max(3i^3/4,4ij(i-j))}{16n^3}.
$$
Then $g_j\le G$ by the balance condition and monotonicity of $l u(l-u)/4$ in length and shorter child length $u\le l/2$. Set
$$
 B_0=\min_j d_j,\quad B_1=\min_j(d_j+g_j),\qquad C=B_1-B_0 .
$$
The floor from the children plus $\min(0,G-C)$ is at least $B_0$, since both $d_j$ and $d_j+g_j-C$ are. Add a lower integral of $Q$ to $B_0$. In detail, subtract the tabulated value from the cost at every active address in (1). The differences from both children transfer with coefficient one. The remaining error has nonnegative expectation on each length cell by Section 3. Summing down the finite auxiliary tree therefore bounds the expected root cost.

The cap lies in $[3i^3/4,i^3]/(16n^3)$. Use 96 layers with upper endpoints
$$
 x_j=\min(C, (j/96)^2 i^3/(16n^3)).
$$
Multiply each width by the lower bound for $\Pr(Q\ge x_j)$ from (3). For the probability calculation use the untruncated layer height to enlarge the allowed $r$ and $v_2$, the cell upper bound for $A$, and the cell lower bound for $C$. For lengths at least 6 the finite calculation uses the same 96 layers up to 1 for the decreasing event in Section 2.

* For full pruning use zero below cell 4. Compute in increasing length order through cell $6n-1$. The children always lie in earlier cells. For larger roots use just the two auxiliary child costs at nodes of length at least 6. Each path then reaches a cell of length in $[1.5,6)$, where the bound divided by the cell upper length and multiplied by 3.63 is at least 0.602808. Equivalently insert the linear lower value $0.6028l/L$ above this band and sum the errors down the tree.
* For the finite score run eight updates, starting at depth zero with zero for unfinished subtrees. Pay the lower bias at lengths below the cell containing 0.67. Assign that entire cutoff cell zero at every depth. All other updates use the preceding depth. The minimum normalized value over the cells meeting $[32,96]$ is 0.295324. At length 33 it is 0.463418.

These bounds take separate worst cases for the shape of the auxiliary tree and for the upper constraints in each charge. The [mesh means](../sim/cart/gate/README.md) are much larger. A useful next calculation must retain more information about the constraints passed down the tree.

## 5. Formal scope

[CartSigned.lean](../lean/HaarRisk/CartSigned.lean) checks the change of prefix score with incoming budget, the agreement and negative-switch comparisons, the common strip inequality, the cap compensation and the probability algebra. It also proves the finite-grid negative correlation used in (2). In `grid_comparison` the lattice can be the product of the bounded ordinate grids already restricted by the cap. Coordinate projections and fixed pins preserve minimum and maximum. The edge weight is the reciprocal of twice the transition duration. Sorting two paths can only decrease their total quadratic energy, and Mathlib's FKG theorem applies to the increasing test and the complement of the inherited event.

The limiting bridge argument, selection of the random nodes, the passage from per-address bounds to a whole tree, and the spectral and integer calculation are outside the formalization. Run from the repository root with

```sh
lake build HaarRisk.CartSigned HaarRisk.CartWedge HaarRisk.CartMidpoint HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

## 6. A sharper integral using the height of the negative peak

The uniform calculation loses most of the score when replacing node payments by their worst conditional estimates. A [paired diagnostic](../sim/cart/gate/README.md#where-the-uniform-bound-loses-credit) suggests the following alternative. It keeps **only upper restrictions on the ancestors**, even when the negative peak is higher. The remaining integral has not been certified.

Write $m=\max D$, $v=-\min D$, and $n$ for the squared noise at the **signed** winner. Retain the signed children and earn the following amount at each node,
$$
 q_h=\begin{cases}
 \min(G,n) & v<m,\\
 G-(b-(a+v)^2)_+ & v>m,\\
 0 & v=m .
 \end{cases}
$$
At a negative switch use $N\ge(a+v)^2$. This is the transfer in Section 1 with no cap loss. The signed children's full-budget prefix scores plus $q_h$ are bounded above by the real full-budget prefix score. Sum down the signed tree, retaining forced tip payments. The resulting spatial mean, scaled by $L/s$, is bounded above by $H_8$ when using eight levels. One may drop payments on any subtrees, including the cell straddling 0.67 as in the diagnostic.

For $0<x\le G$ the layer $q_h\ge x$ contains two disjoint events,
$$
 \{n\ge x,\ v<m\},\qquad
 \{v>\max(m,\sqrt{b-G+x}-a)\}.
$$
In particular a cheaper score with just two tests is
$$
 q_2=\min(G,n)1_{\{v<m\}}+
       G1_{\{v>\max(m,\sqrt b-a)\}}\le q_h . \tag{4}
$$
The first test checks survival above a lower wall. The second asks whether the path ever crosses a lower wall. Both use only the current search. On disagreement, (4) asks the negative winner to pay the full stopping bias before taking credit. At length 33 the simpler score gave 3.1113 on the coarse mesh and 3.1645 on the finer one, for one pair of ancestor constraints. These estimates do not cover all states.

### Inserting (4) into a prefix integral

Here is the lower-sum construction on paper. For each depth separately reach the current split along the **signed** tree, without testing whether the real tree agrees at any ancestor. In the [prefix calculation](cart-spine.md#3-a-probability-calculation-for-a-prescribed-prefix) replace every two-sided winning band by its signed upper wall
$$
             P_I(u)-l r_I(u)^2/2 + m\,r_I(u)
$$
on the middle half. Here $r_I(u)=\sqrt{(u-a_I)(b_I-u)/l}$ in physical coordinates and $P_I$ is the chord of the noise. Keep both original endpoint constraints of the terminal interval whenever present. A lower test $v<y$ at the current node adds only the lower wall
$$
             P_I(u)-l r_I(u)^2/2 - y\,r_I(u)
$$
on that same middle half. In particular it affects only the two gaps on either side of the **last** cut. For $m\le0$ the agreement event $v<m$ is empty.

For a fixed generic prefix use unnormalized Gaussian transition masses in each intervening gap. At a touching upper endpoint divide by the starting or finishing inward gap before taking the limit. This applies at the original terminal contacts too, using [the entrance calculation](cart-contact.md#3-deriving-the-entrance-weight). Let $D_l,D_r$ be the masses of the last two gaps before the lower test and $S_l(y),S_r(y)$ their masses with survival above the lower wall. With $y=\max(m,\sqrt b-a)$ the contribution factor replacing $D_lD_r$ is
$$
 \min(G,n) S_l(m)S_r(m)
 +G\big[(D_l-S_l(y))D_r + S_l(y)(D_r-S_r(y))\big]. \tag{5}
$$
For the second test the path either crosses on the left, or survives there and crosses on the right. If $m<-y$ the signed contact itself witnesses the crossing, so use the full $D_lD_r$. Drop threshold equalities if needed for a lower sum. Otherwise $m+y>0$ gives separation between the two walls at the signed contact. Equality to a smooth lower wall away from contacts without crossing is null by local absolute continuity and reflection. For a lower bound one can always use strict crossing witnesses at interior grid sites.

In particular each difference in (5) is a **crossing mass**. It can be bounded below directly by assigning the first witnessing grid site and integrating with one strict ordinate inequality there and the opposite ordinate inequalities at all earlier witness sites. Subtracting two lower bounds for survival would be invalid. Earlier gaps need only their original upper constraints. Multiply the gap factors by
$$
            \prod_i \frac{r_{I_i}(t_i)}{2}\,dt_i\,dz_i
$$
for cut positions and standardized noises, and divide by the initial contact transition mass $T(1)$ of the terminal interval in [the contact notation](cart-contact.md#2-an-ordinary-integral-for-the-contact-law). The extra $r_{I_i}$ relative to a formula with normalized bridge probabilities is the triangular Jacobian for raw cut ordinates. The $1/2$ comes from the same two gaps at a winning cell as in the prefix calculation. The small-cell lower argument uses strict inner corridors on the ordinary gaps and the endpoint entrance densities on the outer ones. Work first on compact patches away from contacts coinciding with unrelated walls or search edges, and with strict margins for the two tests. Sum the untagged payments over addresses and multiply by $L/s$. For a forced tip at either child one can instead add its bias times $D_lD_r$ without a lower test.

[CartSigned.lean](../lean/HaarRisk/CartSigned.lean) checks the height comparison on a switch, the positive layer tests, the two-test reduction and the arithmetic for separately bounded crossing masses. The analytic kernel construction and its evaluation are outside Lean. The benefit of (5) is that the negative peak requires **no new continuous integration variable** and no lower wall passes to later searches.

## 7. A short terminal price from the absolute maximum

**Computer-assisted.** For a node of length $0<l\le1.5$ under any inherited signed upper tests $U$,
$$
         E_U K(l)\ \ge\ P(l):= b(l)\big[1-0.063(l/1.5)^{10}\big].       \tag{6}
$$
Here $K$ is the true optimal residual cost with arbitrary depth, excluding common noise. This includes the contact laws at the ends of selected intervals. No human has read this. It awaits independent AI review. The aim is to replace the prices in the [ceiling at 48](cart-propagation.md#a-ceiling-using-all-nearer-candidates) by averaging further down the actual signed tree. At the short end (6) needs no table or further pin integral.

### How much can pruning save?

At the signed children write $S_i=b_i-K_i$. By Section 6,
$$
 b-K\le S_1+S_2+\Delta_A(T),\qquad
 \Delta_A(T)=(A^2-(T-A)_+^2)_+ .
$$
Indeed at a positive winner with $s=\sqrt G$ the local saving is at most $(2sT-T^2)_+$. At a negative switch it is at most $(b-(a+T)^2)_+$, positive only for $T<A/\sqrt{12}$ and always at most $7A^2/12$. The tie has probability zero, for instance by translating $D$ by a constant on the middle half along a Cameron–Martin direction. Thus
$$
 \frac{E_U\Delta_A(T)}{A^2}
 =\int_0^1 2u\,\mathbb P_U\{T\le A(1+u)\}\,du,\qquad
 \mathbb P_U\{T\le r\}\le
 \frac{\mathbb P\{T\le r\}}{\mathbb P\{m\le r\}} .                    \tag{7}
$$
Use (2) with the curved cap $D\le r$ and increasing event $D\ge-r$ throughout the middle half. For endpoint contacts first give positive slack and pass to the [entrance law](cart-contact.md#3-deriving-the-entrance-weight). The middle half stays away from both contacts. Its path law is absolutely continuous with respect to the ordinary bridge there, by conditioning at the ends of the middle half and weighting the two outer gaps by their entrance masses. The extrema thus have no atoms, and the same holds for the tie test.

### Two explicit bounds in logit time

For $r=A(1+u)$, $0\le u\le1$, $A\le0.46$, we use
$$
 \mathbb P(T\le r)\le 1.13 r e^{-2.7/r^2},
 \qquad
 \mathbb P(m\le r)\ge 0.108+0.19 Au.                                \tag{8}
$$
In time $\log(p/(1-p))$, $Z$ has stationary Ornstein–Uhlenbeck covariance $e^{-|t-s|/2}$ over duration $H=\log 9$. By Anderson's inequality on finite grids followed by a dense limit, removing the deterministic signal raises the mass of the symmetric tube. Relative to Brownian motion integrated over its starting point, the stationary Ornstein–Uhlenbeck density on this tube is
$$
 \phi(0)\exp\left(H/4-(Z_0^2+Z_H^2)/4-\int_0^H Z_t^2\,dt/8\right)
 \le 0.4\sqrt3 .
$$
This follows by changing drift to $-Z_t/2$ up to exit and applying Itô's formula. Integrate the Dirichlet sine expansion of the Brownian kernel on $[-r,r]$ over both endpoints. The mass is
$$
 \frac{16r}{\pi^2}\sum_{j\ge1,\ j\ {\rm odd}}
             j^{-2} e^{-j^2\pi^2 H/(8r^2)} .
$$
Here $\pi^2 H/8>2.7$ and the successive ratios are below $10^{-5}$ for $r\le0.92$. This proves the first estimate.

For the second, it suffices that $Z\le x=Au$ throughout. Use the equivalent process $W(t)/\sqrt t$ for Brownian motion on $1\le t\le9$. Require $W$ below the chord from $x$ to $3x$, which lies below $x\sqrt t$. The standardized endpoints $X=W(1)$, $Y=W(9)/3$ have correlation $\rho=1/3$. Given both below $x$, the survival probability by reflection is $1-\exp[-3(x-X)(x-Y)/4]$. Completing the square gives the unconditional probability
$$
 F_c(x)=\Phi_\rho(x,x)-e^{-3x^2/8}\Phi_{-\rho}(x/2,x/2)
$$
with standard bivariate normal CDFs. Hence $F_c(0)=\arcsin(1/3)/\pi>0.108$ and
$F_c'(x)\ge\phi(x)\Phi(x/\sqrt2)>0.19$ up to $x=0.46$. For the last inequality split at $0.25$ and use $\phi(y)>0.398(1-y^2/2)$ and $\Phi(0.25/\sqrt2)>0.56$.

### Summing over the selected intervals

The logarithmic derivative in $A$ of the ratio of bounds in (8), with $u$ fixed, is
$$
 \frac{0.108}{0.108+0.19Au}+\frac{5.4}{r^2}>\frac{20}3 .
$$
Thus the integral bound at $A=l^{3/2}/4$ is at most $(l/1.5)^{10}$ times the bound at $A=0.46$. The [rational test](../sim/cart/gate/test_cut_pressure.py) splits the latter integral into 256 equal parts, using right endpoints for the numerator, left endpoints for the denominator and exact $2u\,du$ masses. Use the degree 44 Taylor lower bound for the positive exponential in the denominator and round each ratio up to units of $10^{-11}$. The sum is below $0.081015<0.082$.

Consequently $E_U\Delta_A\le0.0615 b(l)(l/1.5)^{10}$. At each split the two weights $b_i(l_i/1.5)^{10}$ together retain at most a fraction $(3/4)^{13}+(1/4)^{13}$ of the parent weight by convexity. Summing the geometric series gives (6). Indeed at each fixed address the new conditional law still has only upper constraints. We never condition the descendants on a negative test. The residual unpaid bias at depth $d$ is bounded by $(7/16)^d b(l)$, since the cubes of the two fractions sum to at most $7/16$.

### Averaging past 48

**Paper.** Use (6) on first reaching $l<1.5$ and the following local payment above it. Given the signed pin, set
$$
 d=\min\{G,n,G-(b-(a+|m|)^2)_+\},\qquad y=\max(m,\sqrt b-a).
$$
Pay $d$ unless a strict crossing $v>y$ is witnessed, in which case pay $G$. On a switch $v\ge|m|$, so this payment is always between zero and $q_h$, almost surely. Witnesses can be restricted to any chosen sites, for instance nine equally spaced sites on the middle half at lengths below 5. The payment is added to **both** signed child values regardless of its outcome. Take expectations before using (6), since it is a conditional mean bound. Every resulting subtree value is between zero and its bias by induction.

This alternative uses only the deletion part of [estimate (60)](cart-barrier.md#continuing-the-averaging-down-to-length-12). To see this, compare the local payment plus both recursively computed child values under the true current law and the law deleting remote walls. This sum is bounded by $b$ on every path. The total variation estimate applies to the entire bridge and charges at most $b$ times the deletion probability. Integrate later errors under the true signed pin laws, as in (60). At $S=72$ the normalized error is below $4\cdot10^{-17}$. At most 17 curves are needed at any internal node, since $(4/3)^{16}>1+144/1.5$. The leaves need none. This reduction awaits independent AI review. The [mesh diagnostic](../sim/cart/gate/README.md#short-terminal-price) leaves the continuous average open.

**Lean.** In [CartSigned.lean](../lean/HaarRisk/CartSigned.lean) the namespace OracleCount.Cart.Signed contains positive_saving and negative_saving for the two local inequalities, short_step for the geometric induction given the local bound, and pin_floor for the common payment. The Gaussian and numerical inequalities, selection and averaging remain outside Lean.

## 8. Integrating a crossing without a location for the negative peak

**Paper.** At any strict signed pin in the interior of the search, one pair of reflected images on each arm gives the following lower bound on the conditional mean payment of Section 7,
$$
             d+(G-d)(1-P_L P_R).                                    \tag{9}
$$
Each $P_j$ uses only normal probabilities, normal densities and elementary functions. There is no discretization of monitoring time. One can use this floor in the [location average](cart-walls.md#using-the-crossing-inside-a-location-cell). The argument awaits independent AI review. No human has read this.

Use [the arm coordinates (4)](cart-walls.md#a-single-reference-law-for-a-box-of-locations) with $m$ the signed maximum, $z$ the signed noise, $y=\max(m,\sqrt b-a)$ as in Section 7. If $m+y<0$ the pin already witnesses crossing. At equality the new upper contact and a smooth lower contact cannot both be respected on an interval of positive length. For example first increase $y$ and then use continuity from above, or use the null height boundary in the pin integral.

Let $p$ be this arm's fraction, $q=1-p$, $V=4p-1$, $k=2Ap^{3/2}$. Keep an available [quarter line](cart-propagation.md#2-two-endpoint-lines) of slope $h$ at the remote end, or take $h=\infty$. In the Brownian motion coordinates the upper test through time 1 starts in contact at time 0. The miss of the negative peak requires
$$
 -f(t)\le B(t)\le g(t),\quad
 f(t)=\frac{y\sqrt{q+Vt}+m\sqrt q}{\sqrt V}+\frac{k\sqrt V t}{1+Vt},
 \quad
 g(t)=\sqrt V t\left(\frac{m}{\sqrt{q+Vt}+\sqrt q}-\frac{k}{1+Vt}\right).
$$
For $m+y>0$, take any $H$ with $g(t)\le Ht$, and $u+Dt\ge f(t)$, for instance a tangent since $f$ is concave. Set $w=u+D+H$. The [endpoint weight](cart-walls.md#including-an-incoming-endpoint-line) is $(c-B(1))_+$ with
$$
                    c=(2h\sqrt p-z\sqrt q)/\sqrt V .
$$
Use weight 1 for $c=\infty$. Dropping other older tests and raising the roof to $Ht$ both increase the probability of missing, by [the pin comparison](cart-walls.md#the-two-comparisons) and association under the terminal weight. This weight is a function of just one ordinate, so it preserves the lattice inequality. Use common positive slacks and then the entrance limits. Replacing $f$ by its majorant further increases the probability. The two arms given the pin have independent interiors.

### The reflected terms

Write $x=H-B(1)$, $x_0=(H-c)_+$ and $W(x)=x+c-H$ on $x>x_0$, using $x_0=0,W=1$ without a line. The terminal gap under the relaxed upper test has density proportional to $xW(x)\phi(x-H)$ there by reflection at the line, starting at inward slack $\epsilon$ and dividing by $\epsilon$. A miss requires $x<w$, so use zero if $w\le x_0$. Otherwise put $s=uw$ and define
$$
 I_j=\int_{x_0}^w (x+2jw) W(x)\phi(x-H)
                         e^{-2ju(x+jw)}\,dx,\qquad
 Z=\int_{x_0}^\infty xW(x)\phi(x-H)\,dx .
$$
For $s\ge1/4$ one may use
$$
                  P=\min\big\{1,I_0/Z,\sum_{j=-N}^N I_j/Z\big\},
                            \qquad N\ge1 .                         \tag{10}
$$
To evaluate $I_j$ replace the density and exponential together by
$e^{2ju(j(u-w)-H)}\phi(x-H+2ju)$. Only the first two truncated normal moments are needed beyond mass.

Indeed the gap is now required to stay between zero and the linear width $u+(w-u)t$. Conditional on its endpoints, divide it by this width and use time $t/[u(u+(w-u)t)]$. The new process is a Brownian bridge of duration $1/s$ by direct comparison of means and covariances. One can start a gap at $\epsilon$ by adding that slack to the upper line and thus to both widths, then take the limit. Given $0<x<w$, the two-wall to one-wall survival ratio is the ratio of the two killed kernel derivatives from zero to $r=x/w$ at time $1/s$. The image expansion on $(0,1)$ divided by the half-line derivative gives
$$
       \frac1r\sum_{j\in\mathbb Z}(r+2j)e^{-2sj(r+j)} .
$$
For each $j\ge2$ the sum of terms $j,-j$ is nonpositive, since
$\log((2j+r)/(2j-r))\le 2r/(2j-r)\le4sjr$.
This proves (10) after integrating. The endpoint bound alone is always available.

For $0<s\le1/4$ take $P=10^{-6}$. Indeed the sine expansion of the numerator, using $|\sin(n\pi r)|\le n\pi r$, bounds the ratio by
$$
         \sqrt{2\pi}\pi^2 s^{-3/2}e^{s/2}
               \sum_{n\ge1} n^2 e^{-n^2\pi^2/(2s)} .
$$
Every term including its prefactor increases up to $s=1/4$. There the first exponent in magnitude exceeds 19.7, and successive ratios are at most $4e^{-3\cdot19.7}$.

### A box with almost no direct payment

**Computer-assisted.** Consider the entire box
$$
      0.49\le p\le0.51,\quad 0.97\le A\le1,\quad 0.94\le m\le1 .
$$
At these pins $z^2\le0.0036$, and (9) pays at least **$0.257 G$**, even with both lines absent. If both available quarter slopes are nonpositive it pays at least **$0.442 G$**. These are conditional payments. The frequency of this box is a separate issue. The enclosure has not had independent AI review.

On both arms use $H=0.22$, $u=1.63$, $D=0.79$, $w=2.64$. Bound the bracket in $g$ on eighths of the time interval by bounding the two terms separately. For $f$ use the tangent at $5/8$ to
$$
 \frac{\sqrt{0.51+1.04t}+\sqrt{0.51}}{\sqrt{0.96}}+
           \frac{2(0.51)^{3/2}\sqrt{1.04}\,t}{1+0.96t}.
$$
With both lines, raise each $c$ to 0.05, increasing the miss probability by the terminal likelihood ratio. Use (10) with $N=1$. The [rational check](../sim/cart/gate/test_cut_pressure.py) truncates the denominator at 6, cancels the common normal constant and uses degree 110 Taylor sums for $e^{-v}$ with $0\le v\le18$. The error is below $10^{-35}$, also before integrating the normal series on the rescaled unit interval. The translated normal endpoints have magnitude at most 6. The two linear coefficients after translation have magnitude below 10, so the three image errors together are below $10^{-24}$ by the triangle inequality, as is the denominator error. The check also verifies the small-$s$ bound. For floating-point comparisons of the whole tree see [the mesh experiment](../sim/cart/gate/README.md#conditional-crossing-at-the-signed-pin).
