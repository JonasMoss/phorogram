# Requiring the winning parent in middle-half CART

**A fixed-mesh result.** The [test on fresh paths](#test-on-fresh-paths) gives a statistical lower limit above the equal-bin benchmark of 3 at 1,024 cells per block. For continuous cuts the sign remains open. This proof draft and its simulations are by AI agents. Other AI agents checked (A), (B), the convergence argument and the search code. The contact count below has not had a separate review.

**Paper.** A finite test independent of the profile estimates. It applies separately to continuous cuts and to a mesh of $m\ge8$ cells per block with all eligible grid points competing. In the mesh version take integer window and frontier lengths and a mesh-aligned root. No human has read this.

If a tile comes from inside the tree, both endpoints were once winners of CART splits. With high probability these endpoints belong to a short list. We can require an actual winning parent, then require neighboring tiles to come from the same larger subtree. The observation window can start and end inside tiles.

Use the [block units and cutoff](cart-status.md#a-uniform-cutoff) with $a=1/8$, $c=8$, lower frontier $R\ge32$, upper frontier $H=4R$ and window $[0,T]$. Write $V=-W$. A *quadratic contact* at $x$ means that for some real $u$
$$V(x+t)-V(x)\le ut+1.82t^2\qquad(|t|\le1).$$
Check only mesh offsets in the mesh model. Equivalently there is a supporting line through the point at $x$ for the lower convex hull of $W(y)+1.82y^2$ on $[x-1,x+1]$. Find contacts in $[-H,T+H]$, using one extra block at each end.

## Four window scores

Minimize over coverings by consecutive intervals with disjoint interiors. Keep only intervals meeting the window. Each covering costs at most $8T$. If none exists use $8T$. Divide by $T$ in every case.

1. **Contacts.** Use intervals of lengths $[R/4,R]$ with both endpoints contacts. Spread $\min(8|I|,C_a(I))$ uniformly over each such interval, charging just the overlap with the window.
2. **Parents.** Additionally each interval must be a child at a winning split of a parent of length in $[R,4R]$. Both parent endpoints must also be contacts. Different tiles can use different parents.
3. **Groups.** Cover by intervals of lengths in $[H/4,H]$ with contact endpoints. Split each at a winning cut, repeating on each piece longer than $R$ until reaching tiles of length at most $R$. Require these splits to be contacts. Charge each resulting tile as in step 1. At length exactly $R$ require the initial group split, and allow either splitting or ending a tile for a descendant. In the mesh model use the leftmost winner and end descendant tiles at equality.
4. **Upper intervals.** Use the lengths and endpoint requirement of step 3 but charge each whole upper interval as in step 1. No further requirement on its internal cuts is needed.

The first three scores are nondecreasing in that order. Every lower tile in a group has a parent of length at most $4R$ by balance. The last score uses a different distribution of cost near the window boundaries.

**Proposition.** Let $Z$ be any one of these four normalized scores and $C$ the cost in the corresponding model. Put $s_j=R(9/8)^j$ and
$$
 \epsilon=4\sum_{j\ge0}\left(8(T+2H)/s_j+11\right)\exp(-2s_j^3/3125).
$$
Then
$$
 \liminf_{B\to\infty} E C([0,B])/B\ge E Z-8\epsilon. \tag{A}
$$
At $T=256$ the subtraction is less than $0.000004$ for $R=32$ and less than $10^{-68}$ for $R=64$. The summand ratios are at most $\exp(-2R^3((9/8)^3-1)/3125)$.

**Proof of the contact restriction.** With probability at least $1-\epsilon$, every interval of length $l\ge R$ meeting $[-H,T+H]$ has Brownian range at most $l^2/25$. Indeed for $s=s_j\le l<9s/8$ cover possible left endpoints by cells of width $s/8$. At most $8(T+2H)/s+11$ cells suffice, and each produces a covering interval of length $5s/4$. The probability of range at least $z$ on a segment of length $b$ is at most $4e^{-z^2/(2b)}$. The rise from the running minimum is reflected Brownian motion in law, so reflection and a union over both signs and both time orders give $8\bar\Phi(z/\sqrt b)$, which suffices. Apply this with $z=s^2/25$.

On this event take any such interval $[b,b+l]$. At fraction $p$, set $v=2\sqrt{p(1-p)}$ and $A=\sqrt3/2$. The signed score multiplied by $\sqrt l/2$ is
$$
 A l^2 v + (V(b+pl)-V(b)-p\Delta V)/v .
$$
It is positive throughout the middle half. Its maximum $M$ is at least $(A-0.0401)l^2$ by the midpoint or nearest mesh point ($ml\ge256$). Within $l/32$ of either search boundary we have $v\le\sqrt{207}/16$, so the score divided by $l^2$ is at most $A\sqrt{207}/16+0.04/A<0.825$. Thus every winner has at least a full block to spare on each side. At the winner $V+G$ is maximal, where
$$
 G=-p\Delta V+Al^2 v^2-Mv,\qquad
 G''=-8A+4M/(l^2v^3)\ge-4A-4(0.0401)>-3.64
$$
with derivatives in block coordinates. Taylor's inequality gives the contact condition with $u=-G'(x)$. In particular each child has length strictly above $l/4$.

**Proof of (A).** Grow the tree even below stops of a given pruning. Use the first nodes of length at most $H$ and the first nodes of length at most $R$. For scores 1 to 3 spread the capped lower tile costs as in step 1. For score 4 do so at the upper frontier. Total assigned mass is bounded by the pruning cost. In fact a subtree reached by the pruning pays at least its cutoff cost. A stop above the chosen frontier pays at least $4l^3\ge8l$, enough to cover all assigned descendants. This is why an early stop does not require introducing arbitrary boundaries.

For a translated window strictly more than $H$ from either root endpoint, each upper interval meeting it lies inside the translated extended window. Its endpoints were created by splits of length greater than $H$. Every intervening split down to the lower frontier has parent length greater than $R$. On the range event all these cuts are contacts and each upper interval has length strictly greater than $H/4=R$. Thus the true groups give an admissible covering, and the assigned mass inside the window is at least $TZ$. Off the event subtract $8T$. This comparison is simultaneous over prunings and over ties in the continuous model. Pack disjoint windows of length $T$ in the interior, take the infimum over prunings and use stationarity of increments. The unused length stays bounded by $2H+O(T+1)$. Division by $B$ and passage to the lower limit prove (A).

**Continuous approximation.** All constraints above are closed under uniform path convergence and convergence of endpoints and cuts, using the stated options at equality. Contact slopes are bounded by the inequalities at offsets $\pm1$. Keep the constant fallback $8T$ and allow zero overlaps at the ends for compactness. The [finite Gaussian lower sums](cart-status.md#a-finite-approximation-for-the-tiling-test) work on the enlarged window, adding the parent and group comparisons to the optimization and imposing the contact inequalities on finite offset grids of vanishing mesh including both ends. The same subsequence proof applies since the number of cuts and witnesses is bounded. This gives a deterministic sufficient test. It is not evaluated here.

**What follows from ordinary meshes.** For integer $T,R$ and the grouped test let $Z_m$ be the mesh score. Even without proving that the contact lists converge,
$$
 \liminf_{B\to\infty} E C_{\rm continuous}([0,B])/B
 \ge\limsup_{m\to\infty} E Z_m-8\epsilon. \tag{B}
$$
Indeed the finite-root window argument works with a discarded length bounded independently of $m$. Fix a real $B$ and take mesh roots $\lfloor mB\rfloor/m$ on one Brownian path. For this deterministic root [all continuum winners are unique almost surely](cart-finite.md#why-the-lower-approximation-converges). At each fixed depth the mesh winners converge by continuity, compactness and density of the moving grids. The [depth error](cart-blocks.md#the-recursive-problem) is at most $4B^3(7/16)^d$ at depth $d$ for sufficiently fine meshes. Stopping at the root gives integrable domination using the Brownian maximum on $[0,B]$. Thus the mesh root means converge. Take the upper limit in $m$ first and only then the lower limit in $B$. Neither (A) nor (B) transfers a numerical lower estimate at one fixed mesh to continuous cuts.

## How many quadratic contacts?

**Paper.** There are fewer than 7.13 per block in expectation in the continuous model. The observed mesh count was about three. This estimate is not needed for (A).

Write $K=1.82$ and restrict attention to $|t|\le h=2/5$. First impose $|u|\le M$. In a cell of length $d<h$, let $g_l,g_r$ be the gaps from the maximum of $V$ on the cell to its left and right values, each increased by $(M+Kh)d$. A contact forces the two outward motions from the cell edges to stay below lines with intercepts $g_l,g_r$ and slopes $Kh-u,Kh+u$ up to time $b=h-d$. This follows from $Kt^2\le Kh|t|$.

For each motion, given its terminal increment $z$, the least permissible slope at intercept $g$ has distribution function
$$
 (1-\exp(-2g(g+bp-z)/b))_+
$$
at $p$ by bridge reflection. Its density is at most $2g$ above $(z-g)/b$ and zero below. Conditional on the cell and the two terminal increments, the two slopes are independent. Integrating the density bounds over the triangle where their sum is at most $2Kh$ gives the upper bound
$$
 2g_lg_r\big(2Kh+(g_l+g_r-z_l-z_r)/b\big)_+^2 .
$$
The expected product of the original gaps is $d/2$. Each gap has second moment $d$ by reflection and reversal, and their difference also has second moment $d$. Divide by $d$ and take $d\downarrow0$ using Brownian scaling and Gaussian moments, then count occupied cells as in [the contact sum (C)](cart-status.md#why-a-selected-endpoint-has-a-manageable-cost) and let $M$ increase. For a standard normal $N$ the expected count per block is bounded by
$$
 E(2Kh-\sqrt{2/h}\,N)_+^2\le 4K^2h^2+2/h<7.13.
$$

## Convergence of the grouped experiment

**Paper.** For the confirmation experiment use the additional rule that the score is zero if the range over $[-H-1,T+H+1]$ exceeds $R^2/25$. Write $Y_m,Y$ for these guarded grouped scores on the mesh and in the continuum. With fixed integer $T,R$, on the same Brownian path,
$$ Y_m\longrightarrow Y\quad\text{almost surely and in mean}. $$
In particular (A) still holds with $Y$ in place of $Z$. This gives no error rate at a specified mesh.

**Local lists.** Call $x$ a possible endpoint if for one sign of $W$ its increments from $x$ are bounded above by $k|t|$ for all $|t|\le h$, for some positive integer $k$ and some positive rational $h$. For each fixed sign, $k,h$, the list is locally finite almost surely by the [one-cell argument](cart-status.md#why-a-selected-endpoint-has-a-manageable-cost), scaling the radius from one to $h$. No deterministic point belongs to a list, by Brownian oscillation. The union is countable. In any open interval one can enumerate the points inside from increments there alone, using smaller radii and compact subintervals.

Almost surely no two distinct possible endpoints have any given fixed positive separation. Isolate them in disjoint rational intervals. The local lists are independent and one misses the countably many translates of points of the other almost surely. Take the countable union over intervals. We use this for the finitely many lengths $R,H,a$ and their quarters. All quadratic contacts are possible endpoints.

**Recovering contacts.** Almost surely each contact $x$ admits a line strictly supporting $F(y)=W(y)+1.82y^2$ there, with strict inequality everywhere else in $[x-1,x+1]$. Indeed the admissible slopes form a nonempty closed bounded interval. If there is more than one slope take an interior one. If the slope $u$ is unique, minimize $F(y)-(u\pm1/n)y$ over the same interval. For slopes above $u$ the minima are strictly to the right, and for slopes below they are to the left. Neither sequence can accumulate at $x$. Nearby minimizers belong to a common finite local list, by the uniform slope bound and a common positive radius inside the interval. Taking limits gives three collinear points of $F$, one on each side of $x$ and $x$ itself.

This collinearity has probability zero. Each outer point either belongs to a local list or equals $x\pm1$. Isolate all three points in separated rational intervals, and condition on the increments within them. All candidate triples now form a countable set, including the two possible offsets from the center. The two gaps between the intervals supply independent nondegenerate Gaussian increments and the collinearity equation has nonzero coefficients on them. A countable union proves the assertion.

For a strictly supporting slope take a mesh minimizer of the tilted $F$ on $[x-1,x+1]$. It tends to $x$ and for fine meshes is a contact even when the unit neighborhood is recentered there. The two ends have strict slack by continuity. Conversely any limit of mesh contacts is a contact by compactness of slopes. No assertion that the numbers of mesh and continuous contacts agree is needed.

**Winning descendants.** Almost surely for every pair of possible endpoints the absolute CART winner is unique and strictly inside the search window. Isolate the endpoints in separated rational intervals so small that their whole search window lies inside the intervening gap. Conditional on the two sets of local increments and the total gap increment, there are countably many candidate pairs and a Brownian bridge in the gap. For each pair, oscillation excludes the two window ends and the [tent perturbation](cart-finite.md#why-the-lower-approximation-converges) in the gap excludes ties. At an interior winner one sign of the Brownian path lies locally under a smooth function touching there, by multiplying out the winning contrast inequality. Thus the winner itself is a possible endpoint. The argument iterates, without requiring independence of a selected child bridge.

**Passage to the limit.** If the continuous range check fails strictly, the mesh check eventually fails. Otherwise all meshes pass. For any fixed admissible continuous covering, replace its upper endpoints consistently by the mesh contacts just constructed. No endpoint coincides with a fixed window boundary. No length hits a threshold. The mesh cuts converge recursively by uniqueness, and the range check ensures that every required large split is a contact on the mesh. The positive cutoff and balance bound the depth, so all costs converge. This proves the upper limit inequality, including the constant fallback. For the reverse inequality a subsequence using the constant fallback costs at least the continuous minimum. Otherwise extract a converging subsequence of minimizing coverings with fixed tree shapes. Limit cuts maximize the continuous contrast and limit contacts are contacts. As before, no cutoff ambiguity remains, so the limiting cost is at least the continuous minimum. Bounded convergence finishes the proof.

## How much the parent requirement recovers

**Simulation.** On the [same Brownian paths](../sim/cart/README.md#requiring-the-winning-parent), $T=256$ and $H=4R$. The first cost column runs one tree on the window with the free cutoff. The other columns are covering tests with overhangs. Entries are costs per block. Equal bins cost 3.

| Cells per block | $R$ | Paths | Single root | Contacts | Parents | Groups | Upper intervals |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 512 | 32 | 64 | 3.246 | 2.884 | 2.954 | 3.003 | 2.983 |
| 512 | 64 | 48 | 3.277 | 2.970 | 3.028 | 3.065 | 3.043 |
| 1024 | 64 | 40 | 3.280 | 2.979 | 3.040 | 3.078 | 3.052 |
| 512 | 128 | 16 | 3.278 | 2.992 | 3.041 | 3.059 | 3.037 |

At 1024 cells the paired increase from requiring a winning parent was 0.0607 (standard error 0.0021). Keeping the parents consistent within each group added 0.0374 (0.0013). These comparisons use contact endpoints throughout. The [earlier endpoint sweep](cart-status.md#measured-gain-from-allowing-every-mesh-endpoint) forced exact window boundaries, used different scales and did not require contacts.

## Test on fresh paths

**Simulation.** The [protocol](../sim/cart/README.md#requiring-the-winning-parent) was committed at `68ca5c71` before running four new streams. For the guarded grouped score take $R=64,H=T=256,m=1024$. The mean of 384 paths was **3.06575** with standard error **0.00511**. The preselected product statistic was 3357.99, above the threshold 1000.

For independent nonnegative scores of mean at most $q$, the mean of $(\prod_{i=1}^{384} Y_i)/q^{384}$ is at most 1. Markov gives a false positive probability at most 0.001 for a value of at least 1000. The preselected null was $q=3.00001$. Inverting the same test gives the one-sided 99.9% lower limit $(\prod_i Y_i/1000)^{1/384}$, here 3.00948859. The [integer check](../sim/cart/check_ancestry.py) on the recorded scores verifies the lower limit exceeds 3.00948. Subtracting the budget from (A) leaves a **99.9% lower bound of 3.00947 for the long-root lower limit on this fixed mesh**, under the independent sampling model and assuming the computed scores are accurate. The generator is pseudorandom and the numerical searches use floating point. This statistical conclusion concerns the fixed mesh, with arbitrary finite pruning.

**Simulation.** An additional [40 paths](../sim/cart/nested.csv) used nested grids. Each row gives the mean guarded score and the mean paired change relative to 1024 cells, with standard errors in parentheses.

| Cells per block | Mean | Change |
|---:|---:|---:|
| 256 | 3.0341 (0.0174) | −0.0469 (0.0033) |
| 512 | 3.0630 (0.0168) | −0.0180 (0.0022) |
| 1024 | 3.0810 (0.0168) | 0 |
| 2048 | 3.0936 (0.0175) | +0.0126 (0.0020) |
| 4096 | 3.0999 (0.0170) | +0.0189 (0.0022) |

The direction is favorable. No monotonicity is proved. A sufficient quantitative next step for the statistical comparison on continuous cuts would be $E Y\ge E Y_{1024}-0.00947$ with a deterministic error bound. For a proof without sampling one needs a lower bound on the continuum expectation itself, for instance by enclosing the finite test in (A).

## Lean scope

**Lean.** [CartAncestry.lean](../lean/HaarRisk/CartAncestry.lean) checks the algebraic contact comparison `Ancestry.contact` from the winning inequality and height bounds. In this statement divide heights by $l^2$, use fraction offsets $d,t$ from the midpoint and winner respectively, and write $z$ for the increment of $V$ and $\Delta$ for the whole increment, both scaled. The identity $v^2=1-4d^2$ gives the needed tangent inequality directly. `Ancestry.product_test` checks the false positive bound at any fixed positive null threshold given independent measurable scores in $[0,8]$ with the assumed means. Neither declaration verifies the stochastic contact event, the tiling argument, the simulator or the mesh limit. From the repository root run `lake build HaarRisk.CartAncestry`. The two axiom reports are included in [CartCheck](../lean/CartCheck.lean).
