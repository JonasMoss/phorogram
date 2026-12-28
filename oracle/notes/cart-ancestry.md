# Requiring the winning parent in middle-half CART

**Simulation.** The [continuous-cut tests](#tests-of-the-bridge-bounds) give a 95% upper confidence bound of **0.004424** on the decrease in the expected grouped score from 1,024 cells to continuous cuts. The direct comparison gives a **99.9% lower confidence bound of 3.06258** for the continuous long-root limit inferior against 3 for equal bins. Both allow for the inconclusive first run and assume accurate independent sampling. A deterministic proof of the sign remains open. The [deterministic reduction](#deterministic-reduction-of-the-paired-mean) bounds the within-region fluctuation contribution and leaves an average of conditional prices to evaluate. A [counterexample](#why-a-bound-for-every-set-of-vertices-fails) shows why adverse regions need probability weights. A [winner recursion](#integrating-the-winning-mesh-heights) integrates the effect of earlier mesh cuts on their descendants. [Cell transitions](#integrating-out-unexposed-cells) let the bridge search leave losing cells unexposed. The [joint density](#joint-law-of-the-tilted-winners) integrates out unselected vertices during candidate discovery. The [update for a CART comparison](#updating-a-cart-comparison) accounts for both new and repeated winners. A [bound for overlapping coverings](#pricing-all-coverings-from-single-tiles) uses only conditional price distributions of individual tiles. The [selected parent calculation](#a-selected-parent-with-continuous-children) proves a strict local comparison with the first mesh split kept common. With [both first cuts free to compete](#letting-the-first-cut-move-on-a-fresh-interval), the comparison holds on 112 short fresh lengths. The [short-node bound](#short-nodes-at-adaptive-locations) controls the cost of forcing stops even at adaptively selected locations. The [signed tree](#charging-short-nodes-on-the-signed-tree) lets the direct calculation stop at 0.30 and avoid the mesh graph. The [common search radius](#a-common-radius-for-the-winner-searches) reduces this test to 15 nested winner searches per tile branch. This proof draft and its simulations are by AI agents. Other AI agents checked (A), (B), the convergence argument and the search code. The contact count below has not had a separate review.

**Paper.** A finite test independent of the profile estimates. It applies separately to continuous cuts and to a mesh of $m\ge8$ cells per block with all eligible grid points competing. In the mesh version take integer window and frontier lengths and a mesh-aligned root. No human has read this.

If a tile comes from inside the tree, both endpoints were once winners of CART splits. With high probability these endpoints belong to a short list. We can require an actual winning parent, then require neighboring tiles to come from the same larger subtree. The observation window can start and end inside tiles.

Use the [block units and cutoff](cart-status.md#a-uniform-cutoff) with $a=1/8$, $c=8$, lower frontier $R\ge32$, upper frontier $H=4R$ and window $[0,T]$. Write $V=-W$. A *quadratic contact* at $x$ means that for some real $u$
$$V(x+t)-V(x)\le ut+1.82t^2\qquad(|t|\le1).$$
Check only mesh offsets in the mesh model. Equivalently there is a supporting line through the point at $x$ for the lower convex hull of $W(y)+1.82y^2$ on $[x-1,x+1]$. Find contacts in $[-H,T+H]$, using one extra block at each end.

## Four window scores

Minimize over coverings by consecutive intervals with disjoint interiors. Keep only intervals meeting the window. Each covering costs at most $8T$. If none exists use $8T$. Divide by $T$ in every case.

1. **Contacts.** Use intervals of lengths $[R/4,R]$ with both endpoints contacts. Spread $\min(8|I|,C_a(I))$ uniformly over each such interval, charging just the overlap with the window.
2. **Parents.** Additionally each interval must be a child at a winning split of a parent of length in $[R,4R]$. Both parent endpoints must also be contacts. Different tiles can use different parents.
3. **Groups.** Cover by intervals of lengths in $[H/4,H]$ with contact endpoints. Split each at a winning cut, repeating on each piece longer than $R$ until reaching tiles of length at most $R$. Require these splits to be contacts. Charge each resulting tile as in step 1. In the continuous model at length exactly $R$ require the initial group split, and allow either splitting or ending a tile for a descendant. The mesh experiments use the leftmost winner, require initial group length **strictly above** $R$, and end descendant tiles at equality. This strict convention in [the code](../sim/cart/ancestry.cpp) also gives (A), since actual upper frontier groups have length strictly greater than $R$ on the event used there. Allowing initial mesh groups of length exactly $R$ would only decrease the mesh score and increase the paired transform in (C).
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

The direction is favorable. No monotonicity is proved. A sufficient quantitative comparison for the statistical result on continuous cuts is $E Y\ge E Y_{1024}-0.00947$ with a deterministic error bound. For a proof without sampling one needs a lower bound on the continuum expectation itself, for instance by enclosing the finite test in (A).

## A one-sided comparison with continuous cuts

**Paper.** Fix the same $R=64$, $H=T=256$ and $m=1024$. The following bounds are for the guarded grouped scores. They control a change of law and the unresolved cuts. They leave a finite expectation to estimate. AI agents checked the conditional bridge construction and the pathwise comparison independently. No human has read this.

Write $P$ for Wiener measure on $[0,770]$, placing the window at $[257,513]$. Starting with standard Brownian motion $W$, add a small deterministic arch in each cell of width $h=1/m$. In this section $A=\sqrt{12}$. At $x=ih+d$, $0\le d\le h$, put
$$
 W'(x)=W(x)+A d(h-d),\qquad S(x)=W'(x)+Ax^2.
$$
Let $Q$ be the law of $W'$. The grid is unchanged. In each cell $S-W$ is affine, so we can sample lower supporting lines for $S$ using ordinary Brownian bridges. This is useful because a large positive CART contrast is a low point of $S$. We will only need lower bounds on competing negative contrasts.

Write $M=Y_{1024}(W')=Y_{1024}(W)$. Let $X\in[0,8]$ be the finite lower estimate constructed below under $Q$. Use exact arithmetic and independent ideal variates. Put
$$
 D=X-M,\qquad F=\min(0.84D,1.20D),\qquad G=X-0.1(X-3)^2.
$$
Then
$$
 \boxed{E_P(Y-Y_{1024})\ge E_Q F-0.000128,\qquad
 E_P Y\ge E_Q G-0.007366.} \tag{C}
$$
In particular **$E_Q F>-0.009342$ suffices for a loss below 0.00947**. The second inequality gives another route to the long-root question through (A). Both inequalities hold without a limit in mesh size. The small allowances apply to the transformed scores. They do not bound the error of replacing $Y$ by $Y_{1024}$ on their own.

### Sampling the lower convex minorant in one cell

**Paper.** The following is the law used by [bridge.cpp](../sim/cart/bridge.cpp), assuming exact arithmetic and independent uniform and Gaussian draws. Given the grid, each cell is an independent bridge. The sampler draws its lower convex minorant out to a finite slope, keeping true contact points and two supporting lines. Within the cell $S-W=A((ih)^2+(2ih+h)d)$, so every vertex and supporting segment transfers by adding this affine function.

**The minimum and its time.** For a cell with values $x_0,x_1$ let $w$ be its minimum, $a=x_0-w$, $b=x_1-w$. Write $\phi_t$ for the centered normal density of variance $t$,
$$
 p_t(u,v)=\phi_t(v-u)-\phi_t(v+u),\qquad f_t(u)=u\phi_t(u)/t
 \quad(u,v>0).
$$
These are the Brownian kernel killed at zero and the first passage density to zero. Reflection gives
$$
 \Pr(w>z\mid x_0,x_1)=1-e^{-2(x_0-z)(x_1-z)/h}\quad (z<\min(x_0,x_1)).
$$
Thus draw $w=(x_0+x_1-\sqrt{(x_0-x_1)^2-2h\log U})/2$. The joint density in $w$ and the minimizing time $t$ from the left is
$$
 \frac{2 f_t(a) f_{h-t}(b)}{\phi_h(x_1-x_0)},\qquad 0<t<h.
$$
Conditional on both, the paths from the minimum outwards on the two sides, above height $w$, are independent three-dimensional Bessel bridges from zero to $a,b$ of durations $t,h-t$.

Here is a derivation that gives the conditional paths as well as the density. At fixed intermediate times the density with the path above $z$ is the product of killed kernels in the heights above $z$, divided by the free endpoint kernel. Differentiate with respect to $-z$. In each term a kernel of duration $l$ becomes
$$
 (\partial_u+\partial_v)p_l(u,v)=2 f_l(u+v)
   =2\int_0^l f_s(u)f_{l-s}(v)\,ds
$$
by the strong Markov property at a level. Boundary terms vanish since the killed kernel vanishes there. The two sides of the differentiated factor are the finite-dimensional densities of the two outgoing bridges times their normalizers. Indeed the radial kernel in dimension three is $q_l(u,v)=(v/u)p_l(u,v)$, with $q_l(0,v)=2v f_l(v)$, by integrating the Gaussian density over spheres. In a bridge the ratios telescope. The resulting mixture agrees at every finite set of times, and the two positive legs have no further zeros, so the join really is the unique minimizer.

For sampling $t$, change variables to $u=t/(h-t)$. Its density is proportional to
$$
 (1+u)u^{-3/2}\exp\left[-\frac{a^2/u+b^2u}{2h}\right].
$$
With probability $b/(a+b)$ draw $u$ from the inverse Gaussian with mean $a/b$ and shape $a^2/h$. Otherwise draw its counterpart with $a,b$ exchanged and take the reciprocal. Then $t=hu/(1+u)$. To see the normal generator in the code, put $r=ub/a$. The variable $(ab/h)(r+1/r-2)$ under the first component is a squared standard normal, and conditional on its value the smaller root $r_0$ has probability $1/(1+r_0)$ by the two Jacobians.

**One face of a leg.** Subtract the current supporting line. The remaining leg $X$ is a three-dimensional Bessel bridge from zero to height $b>0$ in time $d$. In outward coordinates,
$$
 R(s)=X(t)/t,\qquad s=1/t-1/d,
$$
is a three-dimensional Bessel process starting at $r=b/d$. Indeed $X$ is the norm of a three-dimensional Brownian bridge with fixed endpoint vector of length $b$. After division by $t$ the Gaussian mean vector is constant and the covariance in each coordinate is $\min(s,s')$.

The ultimate minimum $c$ of $R$ is uniform on $(0,r)$. Conditional on $c$, the path to this minimum is Brownian motion from $r$ stopped on first hitting $c$, followed independently by a fresh three-dimensional Bessel process from zero added to $c$. To verify this decomposition, for $0<z<r$ and observations $z_i>z$ at increasing times $s_i$ starting with $z_0=r,s_0=0$, the density with ultimate minimum above $z$ is
$$
 \frac{z_n-z}{r}\prod_{i=1}^n p_{s_i-s_{i-1}}(z_{i-1}-z,z_i-z).
$$
Indeed the radial kernel is the Brownian transform by the function $x$, so killing at $z$ multiplies each shifted killed kernel by $z_i/z_{i-1}$. Survival thereafter has probability $(z_n-z)/z_n$ by integrating that kernel and letting time tend to infinity. Differentiating with respect to $-z$ as above inserts the first passage density on the left of the minimizing time and the radial entrance law on its right, with factor $1/r$. Differentiating the prefactor gives the case when the minimum occurs after the observations. This proves the decomposition, including the uniform density.

The first hitting time is $(r-c)^2/Z^2$ for a standard normal $Z$ by reflection. Hence the next supporting slope increases by $c=rU$ and touches at outward distance
$$
 T=\frac{dZ^2}{Z^2+d(r-c)^2}.
$$
After subtracting the new slope the part on $[0,T]$ is a three-dimensional Bessel bridge from zero to zero, and the part on $[T,d]$ is independently a three-dimensional Bessel bridge from zero to $d(r-c)$. To see this, invert the postminimum radial process, obtaining a centered vector bridge on $[0,T]$. Given its duration, the preminimum first passage path above $c$ is the reversal of an outgoing Bessel bridge by the killed-kernel calculation. Inverting its vector bridge gives mean vector of length $d(r-c)(t-T)/(d-T)$ and covariance $(t-T)(d-t')/(d-T)$ for $T\le t\le t'\le d$. Taking norms proves the recursion.

**Stopping and the remaining law.** Each face is a supporting segment with both endpoints on the path. Slopes strictly increase going out from the minimum on either side. If the current cumulative slope is $s_0$ and the next would exceed $K$, retain only the event $c>z=K-s_0$, discarding the overshoot. Extrapolate at deterministic slope $K$ to the cell edge and mark the extrapolated edge value as artificial. No minimizer of a linear tilt with absolute slope at most $K$ can lie beyond that segment's starting contact. Conditional on the event, $R-z$ is a three-dimensional Bessel process started at $r-z$. Indeed division of the displayed survival density by $(r-z)/r$ gives exactly the telescoped shifted radial kernels. Inverting gives a Bessel bridge above the extrapolation, from zero to $b-zd$ in time $d$. This law uses only the threshold event. By induction, conditional on the truncated minorant the residual bridges on all the exposed segments are independent, including the two extrapolated segments.

Stopping is almost surely finite. If continued, the new ratio is
$$
 r_{\rm next}=(r-c)+\frac{Z^2}{d(r-c)}\ge 2|Z|/\sqrt h .
$$
Thus $|Z|>K\sqrt h$ followed by the next uniform draw above $1/2$ suffices. Disjoint such pairs give independent trials. Any computational limit that returns a zero score on failure only weakens a nonnegative lower bound.

If the procedure continued without truncation, it would give the full cell minorant. Slopes diverge, and the time left tends to zero since the current supporting slope times the remaining time is at most the original leg height. Conditional on the entire minorant, the paths above the chords on its faces are independent three-dimensional Bessel bridges from zero to zero (normalized Brownian excursions after scaling). Each completed face is independent of all subsequent slope and time draws given its length, by the recursion. This gives the assertion first for finitely many faces and then for all of them.

**Refinement.** Conditional on the two positive values at interior times of any of these radial bridges, the portion between them is an ordinary Brownian bridge conditioned to stay positive. The radial ratios cancel in the conditional bridge density, leaving the product of killed kernels divided by the killed endpoint kernel. Disjoint pieces are conditionally independent given the intervening radial values. Thus a piece with positive endpoints can be sampled by the minimum and time rule above with the minimum restricted to be positive. Replace $U$ in that minimum formula by $1-U_0(1-e^{-2x_0x_1/h})$ for a uniform $U_0$, now with $h$ the piece length. For a bridge from zero to $b\ge0$ over time $d$, at fraction $p$ draw the norm of a Gaussian vector with mean $(pb,0,0)$ and covariance $dp(1-p)I_3$. Use the appropriate coordinates relative to the supporting line throughout.

### Constructing the lower score

Here and below the statements about a path hold almost surely. The shifted and original laws are equivalent by the change of measure below. In particular the [uniqueness and separation argument](#convergence-of-the-grouped-experiment) still applies to $W'$. Every true group endpoint and every cut reached from them belongs to the countable local lists there. This is why we can follow a single winner when it is identified, even inside a node selected using the same path. No relevant length equals a fixed threshold.

Let $b_0$ be the minimum of $W$ over all cells and $b_1$ the maximum on the grid. Put $B=b_1+1-b_0$. Return zero if $B>64^2/25$. For a path $w$ let $b_1(w)$ be its grid maximum and define the canonical event
$$
 \mathcal E=\{ w:\sup w> b_1(w)+1\}.
$$
Unless $W'$ belongs to this event the entire path $W'$ lies in $[b_0,b_1+1]$. Work off this event until the likelihood calculation. We may always return zero on a computational guard failure, including the 50-face limit in the sampler.

**Contact list.** Take the slope cutoff $K=12$. Use the true vertices in the cells of $[1,769]$. Return zero if either grid value at indices $i+1-m,i+m$ exceeds any such vertex value of $W'$ in cell $i$ by more than 9. For a possible contact anywhere in the cell the excess is thus at most $9+Ah^2/4$, using the vertex at the minimum of $W$ there. These grid points are between $1-h$ and 1 away on either side. Hence the absolute slope $u$ in the local contact inequality
$$
 W'(x+t)-W'(x)\ge ut-1.82t^2
$$
is bounded by $(9+Ah^2/4)/(1-h)+1.82$. In the cell, subtracting the arch gives
$$
 W(x+t)-W(x)\ge (u-A(h-2d))t+(A-1.82)t^2 .
$$
The absolute linear coefficient is below 12. Thus $x$ must be a sampled vertex, by strict support and the slope truncation. Deterministic grid points are almost surely excluded. Further discard vertices failing the contact inequality for all slopes in $[-12,12]$ when tested against the grid and other sampled true vertices within one block. Keeping extra candidates is safe.

**Groups.** Use the same covering minimization as for $Y$, allowing all remaining candidates as group endpoints. For every group and descendant longer than 64, the range bound puts the actual winner on the list, by the contact argument in (A). Its displacement $d$ from the midpoint satisfies $d^2\le 2B$. Indeed, with $v=\sqrt{1-4d^2/l^2}$ and $a_0=\sqrt3/2$, compare the signed score of (A) to that at the midpoint. This gives $a_0l^2(1-v)\le 2B/a_0$, and $1-v\ge 2d^2/l^2$. All signs here are positive. Comparing the candidates within the search range and this radius therefore finds the true cut on every group that matters. Extra candidates are actual path points, so they cannot beat it. Descendants disjoint from the window need no evaluation. The shortest path over group endpoints is initialized at cost zero at each candidate on or before 257, and can end at any candidate on or after 513. The constant fallback remains available.

**Tiles.** On an interval $[a,b]$ write $l=b-a$, $t=x-a$, $g=t(l-t)$ and
$$
 u=\frac{t}{l}(W'(b)-W'(a))-(W'(x)-W'(a)),\qquad
 z(x)=\frac{u+Ag}{\sqrt g}.
$$
The winner maximizes $|z|$ on the middle half. The numerator is the chord of $S$ minus $S(x)$. Let $o\ge0$ be a witnessed lower bound on the maximum of $|z|$, using only values on the path. Bound the largest positive score from above by replacing $S$ with its lower segments. On any segment clipped to the search interval it suffices to check the ends, including the artificial heights. The numerator bound is affine and $\sqrt g$ is concave, so any nonnegative upper bound at both ends holds throughout. The same reasoning allows the lower convex hull of the bounds for a union of complete cells. The code discards an intermediate point only if it is above a chord. When the replacement is expressed in $W'$ coordinates, interpolate the two values linearly and add $A(x-x_0)(x_1-x)$ between their abscissae $x_0,x_1$.

The recursion pays zero residual at $l\le1/8$. Otherwise take the minimum of the stop cost $4l^3$ and the following split allowances. The split noise is $l(z-A\sqrt g)^2$, and $1.5l\le A\sqrt g\le Al/2$ throughout the search.

* Include $l(o+1.5l)^2$ for a negative winner, dropping both children.
* If the upper search excludes every positive winner of height at least $o$, nothing else is needed. If the upper maximum is attained at a true point and a positive winner is possible, use the split noise there and recurse on both children. Conditional on a positive win this identifies the cut by uniqueness.
* If a positive winner is possible but unresolved, include $l(o-Al/2)_+^2$, dropping both children.

These choices bound the residual from below by induction from the cutoff. Add $(W'(b)-W'(a))^2/l$ once per frontier tile, cap at $8l$, and charge only the fraction overlapping the window. The resulting minimum divided by 256 is $X$. Every true covering is represented with a cost at most its actual cost, so
$$
 X\le Y(W')+8\mathbf 1_{\mathcal E}.
$$

**Reusing observations.** A cell intersected by the search boundary may have its best upper bound at the clipping point. When a positive winner is unresolved the program can draw the gap there conditionally, then repeat the lower-segment construction on each side with slope cutoff 40 relative to the old line. Artificial endpoints at the clipping point are used on their own side only. For a different use of the conditional law, the program can take extra negative witnesses, using the norms of a single three-dimensional vector bridge at successive times above each segment. Each segment has at least one zero gap endpoint. The other endpoint vector can be fixed along the first axis by rotation symmetry.

A cell uses at most one of these refinements, chosen before seeing the extra draws in it. The new data are stored and can be reused or ignored by later searches. For example, a whole-cell query can still use the original lower segments. All these observations can therefore be realized on a single path, even when different tilings use the same cell. The thresholds for doing extra work affect only the strength of the lower bound. No assertion of a fresh Brownian law at a selected node is needed.

### Paying for the change of law

The shift $f=W'-W$ is absolutely continuous with squared Cameron–Martin norm
$$
 \sigma^2=770m\int_0^h A^2(h-2d)^2\,dd=3080/m^2.
$$
Under $Q$, the density $L=dP/dQ$ is $\exp(\sigma Z-\sigma^2/2)$ with $Z$ standard normal, by the Cameron–Martin formula. Here $\sigma Z=-\int f'\,dW$. Under $P$, bridge reflection and a union bound give $P(\mathcal E)\le770m e^{-2m}$, since the barrier is at least one above both grid endpoints of every cell. In particular $E_Q[8L\mathbf 1_{\mathcal E}]<10^{-100}$.

For the paired bound use $|D|\le8$. For every $L\ge0$,
$$
 F\le LD+8\{(0.84-L)_+ +(L-1.20)_+\}.
$$
To integrate the two errors write $k_-=(-\log 0.84-\sigma^2/2)/\sigma$ and $k_+=(\log 1.20-\sigma^2/2)/\sigma$. On the lower tail use $1-e^{-u}\le u$ for $u\ge0$. On the upper tail first factor out $L$ and integrate with density $L$, under which $Z-\sigma$ is standard normal. This gives
$$
 E_Q(0.84-L)_+\le0.84\sigma E(Z-k_-)_+,\qquad
 E_Q(L-1.20)_+\le\sigma E(Z-k_+)_+
$$
with standard normal expectations on the right. Keep the thresholds separate. We have $\sigma<0.0542$, $-\log 0.84\ge0.17432$ and $\log 1.20\ge0.18228$ by the exponential series, giving $k_-\ge3.189$ and $k_+\ge3.336$. For $k\ge a>0$, $t\ge0$, use the tangent to the log density at $t=0.54$ in the integral for the normal positive part. Indeed
$$
 (k+t)^2/2 \ge a^2/2-0.54^2/2+(a+0.54)t .
$$
Thus if $b\le a^2/2-0.54^2/2$ and $2.5ce^b\ge1$,
$$
 E(Z-k)_+=\int_0^\infty t\phi(k+t)\,dt\le\frac{c}{(a+0.54)^2}.
$$
Take $(b,c)=(4.939,0.00287)$ and $(5.418,0.00178)$ respectively, summing through degree 13 in the exponential lower bound. Even allowing $10^{-6}$ for the missed excursion, the entire subtraction is below
$$
 8\cdot0.0542\left(0.84\frac{0.00287}{3.729^2}+
 \frac{0.00178}{3.876^2}\right)+10^{-6}<0.000128.
$$
Using $D\le Y(W')-M+8\mathbf 1_{\mathcal E}$ proves the first half of (C).

For the direct bound complete the square to get
$$
 G\le LX+2.5(L-1)^2+3(1-L).
$$
Since $E_Q L=1$ and $E_Q(L-1)^2=e^{\sigma^2}-1\le\sigma^2/(1-\sigma^2)$, the expectation of the last two terms plus the missed excursion allowance is below $0.007366$ even with the same $10^{-6}$ allowance. This proves (C).

## Tests of the bridge bounds

**Simulation.** For independent ideal draws, (C) gives two tests by the same product argument as on the fixed mesh. Write $U=9.6+F$ for the paired test and $U=0.9+G$ for the direct test. Both variables are nonnegative on $0\le X,M\le8$. For an upper null threshold $q$ on the target, the recorded tests use the conservative values $b=9.60030$ or $0.9075$, respectively. We keep the prespecified tests unchanged. The null implies $E_Q U\le b+q$. For $n$ draws and product threshold $c$,
$$
 \Pr\left(\prod_i U_i\ge c(b+q)^n\right)\le1/c
 \qquad(b+q>0).
$$
Inverting gives the one-sided lower limit $((\prod_i U_i)/c)^{1/n}-b$ at confidence $1-1/c$. This uses no Gaussian approximation to the sample mean. The [protocol](../sim/cart/README.md#coupling-to-continuous-cuts) sets $q=-0.00947,c=20$ for the pair and $q=3.00001,c=1000$ for the direct comparison.

The first experiment was fixed in `3397f5fd`. Seven of the 960 paths returned zero on a numerical guard. A remaining duration such as $h-t$ can round to zero when the sampled minimum is extremely close to a cell edge. The direct statistic then vanishes, since $0.9+G(0)=0$. The paired test also failed to reach its threshold. All seven zeros are retained.

In `a04c8608`, before reaching seed 24501, we fixed a second sample of 960 paths using the same tests. It excludes the paths examined during diagnosis. When subtraction would give a nonpositive duration, the stable run uses $h/(1+u)$ in place of $h-t$, and $d^2(r-c)^2/(Z^2+d(r-c)^2)$ in place of $d-T$ for a leg. Both expressions are identical in real arithmetic to the formulas above. The samples share 560 seeds. The results are separate, with no pooling. The [recorded scores](../sim/cart/bridge.csv) include a different column for each calculation.

| Run | Zeros | Mean mesh $M$ | Mean $X$ | Mean $D$ | Mean $F$ | Mean $G$ |
|---|---:|---:|---:|---:|---:|---:|
| Original | 7 | 3.067204 | 3.083485 | 0.016280 | 0.005625 | 3.074793 |
| Stable | 0 | 3.065225 | 3.104920 | 0.039695 | 0.033321 | 3.102829 |

The paired standard error of $D$ in the stable run was 0.000561. This difference involves a lower estimate under a shifted law. The comparison with Brownian continuous cuts uses (C).

| Run | Paired product | Direct product | 95% lower limit on $E_P(Y-Y_{1024})$ | 99.9% lower limit on $E_PY$ |
|---|---:|---:|---:|---:|
| Original | 2.1745 | 0 | −0.031613 | No information |
| Stable | 69.5948 | $8.4074\cdot10^9$ | +0.002995 | 3.065451 |

**Allowing for both runs and both questions.** As a supplementary check, use product thresholds 42 and 2000. By a union bound $2/42+2/2000<0.05$. Overlap between runs is allowed. The second sample was chosen using only earlier paths outside its seed range. Conditional on that information its tests have the same error guarantees. The [exact arithmetic check](../sim/cart/check_ancestry.py) on the saved decimals gives, simultaneously at 95% confidence,
$$
 \boxed{E_P(Y_{1024}-Y)\le 0.004424 < 0.00947,\qquad E_PY\ge 3.062584.}
$$
For the direct question alone the two-run error bound is $2/2000=0.001$. By (A), with its subtraction below $10^{-68}$, this gives a **99.9% lower confidence bound of 3.06258 per block for the continuous long-root limit inferior**, including perfect hindsight pruning. This is over 2% above the equal-bin cost. The result uses no extrapolation in mesh size or starting octave.

**Scope.** These are statistical statements assuming independent ideal draws, the paper arguments and accurate numerical evaluation. Returning zero on a failed computation can only decrease either test product, since $F$ and $G$ are nondecreasing in $X$ on the score range. The generator is pseudorandom and the floating-point comparisons are not certified. No human has read this. The comparison bounds a possible **decrease in the expected grouped score**. It gives no bound on the absolute error, on every realized tree, or on the absolute difference of the two long-root risks. A deterministic proof of the requested comparison still needs, for example, a nonsampling lower bound on $E_Q F$ above $-0.009342$. A bound on $E_Q G$ above 3.007367 would settle the long-root sign directly.

## Deterministic reduction of the paired mean

**Paper.** Put $f(d)=\min(0.84d,1.20d)$, so $F=f(X-M)$ in (C). There is a comparison that integrates out the mesh fluctuations within regions of fixed decisions. It needs no sample paths. Denote the lower estimate for the bridge score on such a region by $x$ and an upper estimate for the conditional mean mesh price by $a$. The precise certificates for $x,a$ are below. For their remaining expectation write $J=E f(x-a)$. Then
$$
 E_Q F\ \ge\ J-0.00672. \tag{D}
$$
If the mesh heights at the larger splits are retained as specified below, the subtraction is **0.00318**. Thus it suffices to prove $J>-0.002622$ in the first construction or $J>-0.006162$ in the second. The latter retains more variables. The expectation $J$ is **unevaluated**. [Comparison (H)](#integrating-the-winning-mesh-heights) replaces the variance allowance by integrating the full conditional mesh price law for a chosen covering. In particular, a small fluctuation bound alone cannot settle the sign of the mean. AI agents checked the earlier localization, conditional law and gradient argument. The common radius below has not had independent review. The sharpened constants below use a further algebraic refinement. No human has read this.

### Shortening the window and the groups

Retain $[122,648]$ for group endpoints, with an extra block on either side for contact tests. Work in the original coordinates. Only use groups of lengths $(64,134]$, and on nodes longer than 64 search the candidate list within three blocks of the midpoint. Use the same tile computations and the same constant fallback, with prices always in $[0,8]$. Omit the global range guards. An empty large-node search can just discard that group. Write $X_0,M_0$ for these local scores. Keep the slope guard on the retained cells for $X_0$. Return zero for $X_0$ as soon as an initial leg accepts 12 faces or a refinement leg accepts 16. Use the same grid alignment, the same traversal order on the retained pairs and the same within-pair order of evaluating children. Either fixed child order works when used consistently. The whole comparison in (D) allows $0.0000005$ for this localization.

Here are the probability bounds. Use $h=1/1024$, $N=770/h$, and ordinary Brownian motion $W$ before adding the arches of (C). An arch has height less than $10^{-6}$. We can discard the following events.

* The bound $B$ in the construction exceeds $64^2/25$, or $W'$ exceeds the grid maximum plus 1. The range argument of (A) and bridge reflection bound the sum of probabilities by $8\bar\Phi(5.86)+N e^{-2(0.999)^2/h}$.
* The slope guard fails. At some grid witness an increment of $W$ measured backwards or forwards over at most one block must exceed 9 in the requisite direction, since $W'\ge W$. Reflection gives $4N\bar\Phi(9)$.
* An initial leg would accept 12 faces or a refinement leg 16, as bounded below. Vanishing-duration or endpoint-gap failures have probability zero in exact arithmetic.
* The [winner radius](#a-common-radius-for-the-winner-searches) fails, including its extra range test on tile lengths.

**Shorter face lists.** Let $p_n(K,d,r)$ denote the chance of accepting at least $n$ more faces on a leg with remaining slope budget $K>0$, duration $d$ and ratio $r>0$ in the [one-face recursion](#sampling-the-lower-convex-minorant-in-one-cell). For $n\ge1$,
$$
 p_n(K,d,r)\le\frac{b_n d^{(n-1)/2}}{(n-1)!}
   \min\{K^{n-1},K^n/(nr)\},\qquad
 b_n=\frac{\sqrt\pi}{2^{(n-1)/2}\Gamma(n/2)}.
$$
For $n=1$ this is the probability of $c<K$ for $c$ uniform on $(0,r)$. Conditional on $c$ put $v=r-c$, $q=1+Z^2/(dv^2)$. The next duration and ratio are $d'=d/q$, $r'=vq$. For $n\ge2$ integrate the second bound for $p_{n-1}(K-c,d',r')$ over the normal first. With $Z=\sqrt d\,v t$ and the normal density at most $1/\sqrt{2\pi}$,
$$
 E[(d')^{(n-2)/2}/r'\mid c]\le
 \frac{d^{(n-1)/2}}{\sqrt{2\pi}}\int_{\mathbb R}(1+t^2)^{-n/2}dt
 =d^{(n-1)/2} b_n/b_{n-1}.
$$
The integral follows by the beta integral. The average of $(K-c)_+^{n-1}$ is bounded by both $K^{n-1}$ and $K^n/(nr)$, proving the claim.

Use $d\le h$ and the first bound at the start of each leg, conditional on the preceding observations. There are at most $2N$ initial legs with budget 12 and $4N$ refinement legs with budget 40, since only one segment per cell can be refined and it is divided into two pieces. The sum of the probability bounds for the earlier stops is below $4\cdot10^{-10}$, using $b_1=1$, $b_2<1.254$ and $b_{n+2}=b_n/n$. This counts only failure of the shorter calculation and leaves the original definition of $X$ unchanged.

### A common radius for the winner searches

**Paper.** Put $r=2.8$. With a single small exception across the 770 blocks, **no signed winner is at distance at least $r$ from its midpoint**. This holds for the continuous search on $W'$ and for the mesh on $W$, simultaneously over all eligible starting intervals of length at most 256. It also covers the maximum signed score using the original bridge polygons, including artificial endpoints and clipped edges. The mesh statement uses mesh endpoints. We prove this without a union over the two node endpoints. This radius argument has not had independent AI review. No human has read this.

At $l<4r$ the middle half already gives the restriction. At $4r\le l\le64$ also exclude an interval with Brownian range at least 78. Each such interval fits in a segment of length 65 starting at an integer, so the probability is at most $4\cdot770\exp(-78^2/130)$. Then all real scores there are positive since $A g\ge A(3/16)(4r)^2>78+10^{-6}$. Above 64 positivity for the two actual searches follows as before from the global range guard. Thus on the retained event the radius works for absolute winners too.

**Removing the two endpoints.** Consider a right winner $x$ on $[a,b]$. Write $L=x-a$, $R=b-x$, $l=L+R$, $d=(L-R)/2\ge r$. Then $R\ge r$, $L\ge3r$ and $L\le3R$. Use grid challengers $y=x-t$ with $0<t\le r$. Put $X=\sqrt{LR}$, $Y=\sqrt{(L-t)(R+t)}$ and $1+e=Y/X$. If $N$ is the chord minus the path, the winner forces
$$
 (1+e)N_x-N_y\ge A Y(Y-X)
 \ge\sqrt3(2d-t)t .
$$
For the polygon use its ordinate in $N_x$, and the real grid ordinate in $N_y$. This works because the polygon gives an upper score at the grid point. In the expression on the left the coefficients of the increments from $x$ towards the right and from the left towards $x$ are
$$
 \alpha=\frac{t+eL}{l},\qquad \beta=\frac{t-eR}{l},\qquad
 0\le\alpha R\le t/2,\qquad 0\le\beta L\le3t/4 .
$$
Indeed $2eLR\le(L-R)t$ by squaring $1+e$. For ordinates of $W$ the entire left side is
$$
 W(y)-W(x)+\alpha(W(b)-W(x))+\beta(W(x)-W(a)).
$$

Place $x$ in a cell $[u,u+\delta]$ of width $\delta=1/64$, aligned with the grid. For a polygon point choose the cell containing its defining grid cell. Write $D$ for the Brownian range on this $\delta$-cell. In $W$ coordinates the initial polygon contains the cell minimum and has absolute slopes bounded by 12. Its ordinate is therefore at least the minimum on the larger cell minus $12h$, also at an artificial point. The arch shift is between zero and $10^{-6}$. The coefficient of the subtracted ordinate at $x$ is $1+e\le2/\sqrt3$. Consequently the previous expression with the actual shifted or polygon data is at most
$$
 W(y)-W(u)+\alpha(W(b)-W(u+\delta))+\beta(W(u)-W(a))
 +1.5D+0.014 .
$$
Indeed replace the ordinate at $x$ by the cell minimum, allowing $(2/\sqrt3)12h+(1+\alpha)10^{-6}$ for the heights. The remaining positive differences in the cell cost at most $(1+\alpha)D$ since the $\beta$ term at the minimum is nonpositive.

Take $n=\lfloor(r-\delta)/h\rfloor=2851$ and $y_i=u-ih$, $1\le i\le n$. These challengers are all eligible. Put $\mu=h(n+1)/2$, $\nu=h^2(n+1)(2n+1)/6$ and
$$
 S=\frac1n\sum_i (W(y_i)-W(u)),\qquad
 H=2r\mu-\nu .
$$
Since $ih\le t_i=x-y_i\le r$, averaging the required lower bounds gives at least $\sqrt3 H$. Introduce
$$
 M_-=\sup_{j\ge3r-\delta}\frac{W(u)-W(u-j)}{j},\qquad
 M_+=\sup_{j\ge r-\delta}\frac{W(u+\delta+j)-W(u+\delta)}{j}.
$$
Extend the Brownian motion at either end if necessary. Both suprema are nonnegative. The outside increments in the previous bound have lengths at most $L,R$ and at least $3r-\delta,r-\delta$ respectively. Since $3(\mu+\delta)/4\le\mu$, the winner requires
$$
 S+\mu M_-+\tfrac12(\mu+\delta)M_++1.5D\ge\sqrt3 H-0.014 .
$$

**Why the left slope adds no variance.** By Brownian time inversion $B_v=v(W(u)-W(u-1/v))$ is standard Brownian motion from zero and $M_-=\sup_{0\le v\le T_-}B_v$ with $T_-=(3r-\delta)^{-1}$. For these times $\operatorname{Cov}(S,B_v)=-\mu v$ since $1/v\ge nh$. Thus $S_0=S+\mu B_{T_-}$ is Gaussian independent of the entire inverted segment. We have
$$
 S+\mu M_-=S_0+\mu(M_--B_{T_-}),\qquad
 \operatorname{Var} S_0=\frac{h(n+1)(2n+1)}{6n}-\mu^2 T_- .
$$
By reversal and reflection the difference in parentheses has the law of an absolute normal of variance parameter $T_-$. Likewise $M_+$ is an absolute normal of variance parameter $(r-\delta)^{-1}$. These variables, $S_0$ and the cell range are independent by construction.

The range tail is bounded by four times that of an absolute normal with variance parameter $\delta$, as in (A). Condition on the other variables to apply this bound, then take the eight sign choices of the three absolute normals. For one cell and one orientation the probability is at most $32\bar\Phi(z)$, where
$$
 z=\frac{\sqrt3 H-0.014}{
 \sqrt{h(n+1)(2n+1)/(6n)+(\mu+\delta)^2/(4(r-\delta))+9\delta/4}} .
$$
In particular the left slope has restored exactly the variance removed from $S$. Reverse time for a left winner. The grid and arch shift have the same form in reverse.

**Computer-assisted.** The [rational check](../sim/cart/bound_ancestry.py) gives $z>8.43$. After multiplying by 16.32, the cost of $64(770/\delta)\bar\Phi(8.43)$ plus the length-65 range failures is below $10^{-9}$. This is in addition to the global guards and is included once in the allowances below.

**Why trimming preserves the computation.** Off these exceptions every eligible large split in either computation is the true winner by (A), including on the extra endpoint pairs tested for $X$. If both children are longer than 64 we can use them as separate groups, dropping any disjoint one. This has identical projected cost. Repeat until one child has length at most 64. The parent then has length at most $2(64+3)=134$, the longer child at most 70, and every grandchild at most 38. Conversely every retained covering was available originally. The extended contact tests for the retained group endpoints and cuts fit in $[121,649]$.

For $X$ we must also preserve which refinements are made. The program evaluates every overlapping pair in increasing right endpoint and, for a given right endpoint, decreasing left endpoint, even at an unreachable start. An overlapping child longer than 64 is therefore already cached. A disjoint child contributes zero without a search. A pair longer than 134 can make no new tile query. Deleting such pairs preserves the order of all other observations, up to a possible earlier face stop, including the choice between refining a cell and taking negative witnesses. Couple by attaching independent conditional random inputs to cells before the searches. This argument only compares the two computations up to their first discrepancy, so bounding guard failures in the original run suffices.

**Computer-assisted.** [Rational checks](../sim/cart/bound_ancestry.py) give $16.32$ times the sum of the bounds above less than $0.0000005$, using $\bar\Phi(z)\le0.4e^{-z^2/2}/z$ and positive partial sums for exponentials. The multiplier is the range length of $f(X-M)$. Consequently
$$
 |E_QF-E f(X_0-M_0)| < 0.0000005.
$$
The shortened calculation starts with the unconditional law of increments on 528 blocks. There is no conditioning on passing the discarded global checks.

### Conditioning in the opposite order

**Paper.** For the local calculation set the first grid height to zero by translation. Expose the *true* vertices of all the initial truncated minorants of $W$, including the minima. The artificial endpoints are then known. Do this before imposing any guards or revealing mesh ordinates. We can finish generating these shapes beyond the computational face cap and mark overflow as a zero bridge score.

**Conditional mesh law.** All free grid ordinates are independent given this information. At an interior grid point let $v_1,v_2$ be the last true heights on the two incident legs, $d_1,d_2$ the distances from them to the grid point and $a_j=v_j+K d_j$, $K=12$. Its density is proportional to
$$
 \mathbf1_{y>\max(a_1,a_2)}(y-a_1)(y-a_2)
 \exp\left(-\sum_{j=1}^2\frac{(y-v_j)^2}{2d_j}\right). \tag{E}
$$
The last grid ordinate has just one factor. Reveal it outright before using (F). In particular a mesh value is generally above both extrapolations. Fixing a mesh value at either extrapolation would change the distribution.

To prove (E), multiply the grid transition density for each cell by the conditional density of its minimum and time. The denominator cancels, leaving twice a product of two first passage densities. For an outward leg with slope $s$, remaining duration $d$ and endpoint $y$ above its current true vertex, define
$$
 H(d,s,y)=(y/d-s)_+\phi_d(y).
$$
At the minimum this is $f_d(y)$ on each side. The next slope $c$ is uniform on $(s,y/d)$ and given $c$ the next face length $t$ has density $f_{1/t-1/d}(y/d-c)/t^2$ by inversion. For $s<c<y/d$,
$$
 \frac{H(d,s,y)}{y/d-s}\,\frac{f_{1/t-1/d}(y/d-c)}{t^2}
    =\phi_t(ct) H(d-t,c,y-ct).
$$
This follows by expanding the Gaussian squares. If the slope exceeds $K$, multiplying by the probability of this event instead gives $H(d,K,y)$. Thus the joint density in minimum, time, face slopes and lengths, and grid ordinates is a product over cells of twice the completed-face factors $\phi_t(ct)$ and the two terminal factors $H$. The slope order and positive remaining durations are constraints on the revealed shapes alone. Positive terminal factors ensure all preceding endpoint inequalities by increasing slopes. Grouping the terminal factors at each grid point proves (E). Integrating those same factors gives the marginal weight of the shapes. This is also an explicit density for the remaining integral.

**Certificates.** Use product regions by restricting each free grid ordinate to an interval. Further coordinates can be revealed and held fixed, with integration over their values in the outer expectation. This preserves (E) with interval truncation in the other coordinates. Additional independent inputs for refinements and witnesses can be conditioned on as well. The following are sufficient certificates on each region.

1. A constant $x\in[0,8]$ with $x\le X_0$ throughout. Zero always works. To obtain the exact $X_0$, one can reveal the incident grid heights whenever a cell is refined or used for additional witnesses. In the other cells all the true and artificial ordinates used in positive searches are known. The slope guard and the contact test against grid ordinates can be decided by interval subdivision. Comparisons of the running negative maximum to a fixed level impose individual bounds on grid ordinates. Disjointify a failed conjunction by the first failure. Reveal any ordinate supplying a terminal price that still varies. Following the original control flow preserves both early exits and reuse. This construction can consume many coordinates.
2. Certify any fixed collection of mesh covers, allowing a specified tree of splits below each tile. Include the constant fallback 8 and the tile caps. Inside each tile a certified split may always be pruned. The large splits producing the tiles stay compulsory. Require every specified winner to beat all competitors in its search with the prescribed tie convention. Contact feasibility at a fixed index uses pairwise comparisons of the slope bounds. Each comparison is affine, as are winner comparisons after choosing the winning sign. Thus their extrema on a box suffice. One may keep only a single cover, or allow all paths in a graph of certified groups. If none can be certified use the fallback. Write $U$ for the minimum price on this fixed family, including the choice of pruning. Then $M_0\le U\le8$ pointwise, without requiring the minimizing covering or the optimal pruning to stay fixed.

For a tile of length $L$ the cost of any fixed pruning before the cap is
$$
 \sum_{[i,j]\ \mathrm{leaf}}\left(4s^3\mathbf1_{s>1/8}+
                       (Y_j-Y_i)^2/s\right),\qquad s=(j-i)h,
$$
where $Y_i$ denotes a grid ordinate here. This follows by telescoping the squared split noises with the common tile noise. If the conditional means and variances are $m_i,v_i$, replace the square by $(m_j-m_i)^2+v_j+v_i$. The moments follow from one-dimensional truncated Gaussian polynomial integrals in (E). Minimize these expected prices with the same caps, overlaps and pruning choices to obtain $a$. The order of minimization and expectation gives $EU\le a\le8$. One can compute $a$ by the ordinary pruning and covering recursions. No independent-node assumption enters this step.

Take $J$ under any such decomposition, including the true marginal weights of all regions and revealed data. A lower bound must include uncovered mass, for instance by charging $f(-8)$ there. All subsequent expectations through the proof of (D) are conditional on one region unless explicitly averaged. Arbitrarily fine boxes are possible. In particular one may reveal every ordinate. The interest of (D) lies in leaving some of them unintegrated until the moment calculation.

### A uniform bound on the conditional fluctuations

**Paper.** For any locally Lipschitz bounded function $P$ of the remaining grid ordinates with bounded gradient, the product law just obtained satisfies
$$
 \operatorname{Var}P\le\frac h{4.6} E\|\nabla P\|^2. \tag{F}
$$
This uses both neighboring legs. In a free coordinate of (E) scale to $z=(y-(a_1+a_2)/2)/\sqrt h$, with $z>|\delta|$ for $\delta=(a_1-a_2)/(2\sqrt h)$. Write $V$ for minus the log density in $z$ and $k=K\sqrt h=3/8$. For $w=z+t z^2$, $t=0.11$,
$$
 V'w'+V''w-w''\ge4.6w.
$$
Indeed the Gaussian contributions to $V'$ are $(h/d_j)(z\pm\delta)+k$, so the Gaussian part of the left side is at least $4z+6tz^2+2k+4ktz$. In the logarithmic terms the contribution for $w=z$ is $\delta((z-\delta)^{-2}-(z+\delta)^{-2})\ge0$. Each contribution from $tz^2$ is $t((z/(z\pm\delta)-1)^2-1)\ge-t$. Subtracting $w''$ and $4.6w$ leaves at least $0.154z^2-0.435z+0.31>0$.

First restrict to a compact subinterval inside the support. For centered $P$ put $g(z)=e^{V(z)}\int_{\mathrm{left}}^z P(s)e^{-V(s)}ds$, vanishing at both ends. Integration by parts gives
$$
 EP^2=E[(g'-V'g)^2]=E[(g')^2+V''g^2]\ge4.6Eg^2.
$$
For the inequality expand $E(g'-gw'/w)^2\ge0$ and use the preceding differential inequality. Also $EP^2=-E[P'g]$. Apply Cauchy–Schwarz, exhaust the interval and undo the scaling. Tensorization follows by the conditional variance inequality for independent variables. This is uniform over the interval restrictions. We use (F) only for rectangular conditioning events.

**Bounding the gradient despite optimal pruning.** Let $T=256$. On a price-minimizing mesh pruning write $p$ for each leaf slope $\Delta Y/s$. The derivative at a knot is twice the difference of its two adjacent slopes, each multiplied by the overlap fraction of its tile and divided by $T$. A missing or capped neighbor contributes zero. There are finitely many quadratic pieces, so we may bound the gradients on the active pieces almost everywhere. Ties between identical restrictions to a region give the same derivatives in the free coordinates.

At any retained split of length $d$ and left fraction $b$, the noise cost $d b(1-b)(p_L-p_R)^2$ is at most $4d^3$, since stopping there was allowed. Consequently the change from a parent slope to either child slope is at most $c$ times the sibling length, with $c=8/\sqrt3$. Summing down a branch bounds every descendant's deviation from the parent slope by $cd$.

Every final leaf has length at least $b_0=1/32$ by balance and the cutoff, so the last deviation estimate improves to $c(d-b_0)$. In an uncapped tile of length $L$ take the first nodes of length at most $r=3/7$, or earlier stops. Each piece has length $s>r/4=3/28$. If $p$ is its mean slope, then $\sum s p^2\le8L$ by the tile cap and Jensen. For a piece containing further splits the absolute end slopes are at most $|p|+c(s-b_0)$. For $1/8\le s\le3/7$,
$$
 (|p|+c(s-b_0))^2\le (28/3)s p^2+c^2 s/2.
$$
Complete the square and use $(s-b_0)^2\le(s-3/28)/2$ by convexity and the two endpoint checks. The same right side bounds $p^2$ at an earlier stop. Charge the squared jumps at the boundaries of these pieces by twice the squares of the two end slopes, including boundaries between tiles. Before multiplying by each tile's squared overlap fraction this charges at most $(128/r+2c^2)L$ to the tile.

For internal knots of a piece, a split of length $d$ creates one jump of magnitude at most $2c(d-b_0)$. The sum of $d^2$ over these splits is at most $(8/3)(r-b_0)L$. Indeed child squared lengths sum to at most $5/8$ of the parent square. Telescope over the pieces with further splits, subtracting the final leaf squares, whose sum on a piece is at least $b_0s$. Since $d-b_0\le d(1-b_0/r)$, the internal charge is at most $I(r)L$ where
$$
 I(r)=4c^2(8/3)r(1-b_0/r)^3 .
$$
The squared overlap fractions times the tile lengths sum to at most $T$. Restoring the derivative factor $2/T$ and applying (F) gives
$$
 \operatorname{Var} U\le\frac{4h}{4.6T}(128/r+2c^2+I(r))
     =\frac{19007725}{13674479616}.
$$
For the sharper version, hold fixed every tile endpoint and every specified split knot of parent length **above $1/2$** in the certified family. Then only internal jumps from splits at length at most $1/2$ enter the gradient. The geometric sum alone gives $\operatorname{Var}U\le 4hI(1/2)/(4.6T)=1875/6029312$.

**Finishing the comparison.** Since $f(d)=1.02d-0.18|d|$ is increasing,
$$
 E f(X_0-M_0)\ge E f(x-U)\ge f(x-EU)-0.18\sqrt{\operatorname{Var}U}
 \ge f(x-a)-0.18\sqrt{\operatorname{Var}U}.
$$
The middle step uses the triangle inequality and Cauchy–Schwarz. Average over regions. With the localization debit included the two subtractions are less than $0.00672$ and $0.00318$, respectively. This proves (D). The argument removes the need to integrate the minimizing mesh price itself on a certified region. It does not show that the remaining difference of conditional prices is small.

### Why a bound for every set of vertices fails

**Computer-assisted.** Let $\mathcal H$ consist of the true vertices of the initial truncated minorants on the full $[0,770]$, before revealing any free grid ordinate. There is a set of $\mathcal H$ of positive probability on which
$$
 E[F\mid\mathcal H]<-0.0135,\qquad
 E[Y(W)-M\mid\mathcal H]<-0.0113. \tag{G}
$$
Here $W$ is standard Brownian motion, $W'$ gives $X$ as in (C), and the second comparison uses the original continuous score. The example has just **one completed face on each side** of every cell minimum. The probabilities of the bridge crossings are bounded by [rational inequalities](../sim/cart/bound_ancestry.py). AI agents independently checked the argument and numerical bounds. No human has read this.

**Geometry.** Put $r=127h$. Prescribe grid values from the triangular function
$$
 P(t)=0.17\,\mathrm{dist}(t,4r\mathbb Z).
$$
Mark cells whose centers are $x_*+jr$ for $x_*=1612r+h/2$ and integers $j$ from 0 through 3072. Three consecutive groups of length $127=1024r$ starting at $x_*$ cover the window. Their midpoints and every midpoint down to spacing $r$ are marked. All bottom intervals to be split have length $2r$ and centers at odd $j$. Thus the center of each is half a cell to the right of the middle of a linear piece of $P$.

**Prescribing the minorants.** In every cell $[a,a+h]$ place the minimum at its center. Its height in $W$ is $-0.0004$ in marked cells and $P(a+h/2)-0.0002$ elsewhere. On each leg prescribe one face ending at distance $\epsilon>0$ from the cell edge. In an unmarked cell the final true vertex on each side has height $P(\text{edge})-24\epsilon$. In a marked cell the two final heights are $-0.0002$. For small $\epsilon$ the outward slopes lie strictly between $0.2$ and $0.6$. Extrapolate at slope 12 as usual.

Every grid point has at least one incident unmarked cell. Its largest extrapolation tends to its prescribed grid value from below. The terminal factor at the pinned starting point is positive. Formula (E) shows that the free mesh heights concentrate at their prescribed values as $\epsilon\downarrow0$. In detail, write $y=P(\text{edge})-12\epsilon+z$ with $z>0$. Each unmarked factor is proportional to $z\exp(-(z+12\epsilon)^2/(2\epsilon))$. Two such factors give convergence by scaling $z$ by $\sqrt\epsilon$. With one unmarked and one marked factor the marked factor is a decreasing function of $z$ for small $\epsilon$, since its Gaussian center is a fixed positive distance below the truncation. This can only improve the upper tail over a single unmarked factor. The same scaling covers the unpaired final endpoint.

Fix $\epsilon$ sufficiently small that all grid values are within $10^{-5}$ of their prescribed values with conditional probability above $1-10^{-6}$. There are finitely many cells. The bound persists on a sufficiently small open neighborhood of the prescribed data by continuity of the truncated integrals. This neighborhood in minimum, minimum time, face lengths and slopes has positive probability by the joint density in (E). We can shrink it further below, keeping every completed face shorter than $h/2$ and every terminal segment shorter than $h/1000$.

**Mesh floor.** On the grid event just described, any leaf of length above $1/8$ pays at least $1/16$ per unit in bias. A shorter leaf lying on a single linear piece has length at least $1/32$ by balance, hence absolute slope at least $0.17-64\cdot10^{-5}>0.169$. Each kink belongs to the interior of at most one leaf. The short leaves crossing kinks therefore occupy at most $(L/(2r)+1)/8$ in a tile of length $L>16$. Using the telescoping formula above gives
$$
 M\ge 0.169^2(1-1/(16r)-1/128)>0.0139.
$$
The guard passes. Taking the cap, spreading over the overlap, and allowing the fallback all preserve this floor.

**Continuous prices.** First take the exact shapes. For $W$ and $W'$ the marked centers are contacts and all prescribed midpoint splits maximize the signed score. Each is at a common minimum for the respective path. The lower supporting segments have outward slopes dominating the arch derivative and the unmarked cells are higher. Thus the signed contrast at the midpoint is $Al/2$, and away from it is at most $A\sqrt g<Al/2$. For a negative challenger to tie, its height above the endpoint chord must be at least
$$
 A g+(Al/2)\sqrt g\ge (3A/16+3/4)l^2 .
$$

Contacts and positive maximizers persist at the corresponding perturbed vertices. For contact use the strictly positive outward slopes near each center and strict quadratic slack away from it. For the signed score use the lower supporting segments, adding the arch for $W'$. On the two adjacent faces the score bound has strictly positive incoming and strictly negative outgoing derivative at the exact center. Outside neighborhoods of these centers there is strict slack on compact sets. All comparisons involve finitely many prescribed intervals. The three groups still cover the window, the tile lengths remain below 64 and the final leaf lengths below $1/8$. The split noises and tile root noises vanish at the prescribed centers. Shrink the neighborhood so that the sum of all these noises, normalized and spread over the window, is below $10^{-5}$ for each path.

**Negative challengers.** Given the grid and vertices, each segment consists of a supporting line plus the norm of a vector bridge with one zero endpoint. By the triangle inequality the height above the chord of its actual endpoint values is bounded by the norm of the centered vector bridge. For duration $d$ the probability of this norm exceeding $b$ anywhere is at most
$$
 50\exp(-2(0.96b)^2/d).
$$
Indeed at the first crossing a direction uniform on the unit sphere projects the vector to at least $0.96b$ with probability $1/50$ by the spherical cap area. In any fixed direction use ordinary bridge reflection. On all $2N$ completed faces require this norm below $0.1$, and on the $2N$ terminal segments below $0.01$. The sum of the failure probabilities is below $10^{-6}$. Together with the grid event this gives a good event of conditional probability above $1-2\cdot10^{-6}$. On it the full height range for both paths is below $0.15$, so the excursion in (C) is impossible. At lengths $l\ge4r$ the negative threshold exceeds $0.34$ before perturbation, so all these splits hold.

At each bottom node separately consider the 129 cells with indices $i=-64,\ldots,64$ relative to the central cell, oriented in the direction of increasing $P$. These cover the perturbed search. The absolute displacement from the original midpoint is bounded by $u_i=(|i|+0.51)h<0.51r$. At the prescribed length $2r$ the negative threshold is at least
$$
 A(g+r\sqrt g)\ge 3.464(2r^2-1.55u_i^2)
$$
by $r-\sqrt{r^2-u_i^2}\le0.55u_i^2/r$. The largest prescribed grid value in cell $i$ is at most $0.17(r+(i+1)h)$ in either orientation. Thus set
$$
 b_i=3.464(2r^2-1.55u_i^2)-0.17(r+(i+1)h)-0.0005>0.05 .
$$
The last subtraction covers the marked depth $0.0004$, the grid tolerance, the arches and arbitrarily small perturbations of the vertices and the negative threshold. A negative win on the good event requires exceeding $b_i$ on a completed face. Given any grid within tolerance the probability of this failure at the node intersected with the good event is at most
$$
 100\sum_{i=-64}^{64}\exp(-4(0.96 b_i)^2/h)<0.01 .
$$
The factor 100 includes both faces. This estimate needs no independence between nodes.

Stop each failed bottom node for price $4l^3<l/4$, and split the others for their noise alone. The overlap-weighted lengths of these nodes sum to 256. They are fixed given $\mathcal H$, so on the good event the additional expected normalized cost, including its event indicator, is at most $0.01/4$. Use $X\le Y(W')$ there by the pathwise comparison in (C), which holds conditionally for almost every shape in the neighborhood. On the exceptional set use $X,Y(W)\le8$, $M\ge0$. The two conditional mean differences are therefore bounded above by
$$
 10^{-5}+0.01/4+8\cdot 2\cdot10^{-6}-(1-2\cdot10^{-6})0.0139<-0.0113.
$$
Since $f(d)\le1.20d$, this proves (G).

The particular neighborhood used here has probability less than $10^{-2N}$. Indeed on the grid event each grid increment has magnitude below $0.0002$, with unconditional probability below $0.006$ independently, and the neighborhood gives that event conditional probability above $1-10^{-6}$. This illustrates why (G) rules out a uniform conditional bound but says little about the unconditional sign. A proof still needs the weights of the regions contributing to (D), including the much more typical ones.

### Integrating the winning mesh heights

**Paper.** There is an alternative to the variance allowance in (D). Keep the same product regions and lower certificate $x$ for $X_0$. We can integrate the mesh winners, including their selection effects on every descendant. The endpoints and compulsory splits need at most **6,313 additional mesh heights** plus individual threshold comparisons outside a small exceptional set. For a covering chosen at this stage, the remaining mesh price law uses at most **22 nested winner heights per branch**.

Let $J_q$ be the average defined below, with nonnegative price spacing $q$ and $q=0$ meaning exact prices. Then
$$
 E_Q F\ge J_q-0.0000005,\qquad
 0\le J_0-J_q\le1.20\cdot32q . \tag{H}
$$
Thus **$J_q>-0.0093415$** suffices. At $q=2^{-22}$ rounding uses less than $0.00000916$ of accuracy, already reflected in $J_q$. We have no sufficient lower bound on this average. AI agents checked the winner rule, price recursion and hull argument. The finite precision for contact comparisons below is a further refinement. No human has read this.

**Conditioning on one winner.** Conditional on the current information let $\mu_i$ be the independent laws of the mesh heights, starting as (E) with the current restrictions. Include revealed coordinates as point masses. In a finite contest indexed by $I$ let the bid at $i$ be $b_i(Y_i)$, with all parameters fixed. Award ties to the first index. The joint law of winner $j$ and winning ordinate $y$ is
$$
 d\mu_j(y)\prod_{i\in I\setminus\{j\}} \mu_i(D_i(j,y)),\qquad
 D_i(j,y)=\{z:b_i(z)\le b_j(y)\},
$$
using strict inequality for $i$ earlier than $j$. Conditional on the outcome, restrict each other measure to its indicated set and normalize. Other coordinates are unchanged. This follows by integrating the product measure over the winner event, first holding $Y_j=y$ fixed. The factors give the entire weight of that outcome. Omit zero-mass outcomes. If a fixed reserve bid wins, just truncate all competing laws.

All losing sets below are intervals. This permits arbitrary sequences of contests, including overlapping ones chosen from previous results. Between contests we can reveal individual heights or condition on individual threshold comparisons. Independence holds *after* the corresponding restrictions. It would generally be wrong to start a fresh grid in either child.

**Finding every contact.** On each of the 526 unit blocks of $[122,648]$ reveal its grid endpoints and take the lower hull of $Z_i=Y_i+1.82(ih)^2$. Between two known endpoints bid with the vertical distance below their chord, using reserve zero. On a positive win the winning point is a lower hull vertex by support parallel to the chord. Recurse on its two sides. On a reserve win the chord suffices and no height is revealed. Collinear triples have zero probability under the original grid law and hence conditionally almost everywhere.

Every mesh contact must occur among these vertices since its one-block test includes its whole unit block. For candidate $i$ put
$$
 s_d=(Y_{i+d}-Y_i)/(dh)+1.82dh,\qquad
 L=\max_{-1024\le d<0}s_d,\quad R=\min_{0<d\le1024}s_d.
$$
The candidate passes precisely when $L\le R$. Bracket $L$ in $[-1024,1024]$ and bisect 96 times. Each comparison $L\le a$ uses only separate height thresholds. Stop the comparison at the first violation and keep all individual outcomes, so the conditional law stays a product. For the final bracket $[u,v]$, accept if $R\ge v$, reject if $R<u$, and charge failure otherwise. Include failure if the starting bracket misses $L$. Use both extra blocks in these tests. All long searches of $M_0$ now use known heights. If any group is infeasible drop it.

For fixed $i,d$, the random part of $s_d$ is normal of standard deviation at most 32 under the original grid law. For fixed opposite offsets the slope difference is normal with variance at least two by independent increments. Thus the unconditional probability of a missed bracket or unresolved comparison is at most
$$
 (526\cdot1024+1)\{2\cdot1024\bar\Phi(31)+1024^2\,2^{-85}\}<10^{-13},
$$
using a density below $1/2$ and final width $2^{-85}$. This counts every grid candidate, irrespective of selection.

**Cost of exposing the vertices.** If $B_j$ counts faces on unit block $j$, the number of additional heights disclosed is at most $1+\sum B_j$, counting shared endpoints once. Stop with bound $f(-8)$ if the face sum exceeds $12\cdot526$. One can stop at the first excess positive bid before revealing its height. The probability is bounded *unconditionally*, integrating over earlier observations.

Indeed the $B_j$ are independent in the original law since adding an affine function leaves the hull unchanged. For an unshifted Gaussian walk of $m=1024$ steps the face count $B$ has generating function
$$
 E z^B=\prod_{i=1}^m(1+(z-1)/i).
$$
To see this, condition on the unordered increments, with all distinct subset averages almost surely. Given a permutation in cycle form, rotate each cycle to start just after the minimum of its centered partial sums. The resulting walk on that cycle lies above its chord. Concatenate by increasing average increment, obtaining exactly these cycles as faces. Cutting back into faces recovers the permutation in cycle form. The ordering is therefore uniform. Inserting the $i$th label starts a new cycle in one of $i$ equally likely positions, proving the formula.

For the quadratic shift on a unit block subtract its secant first. The squared norm of the Gaussian mean shift is at most $\int_0^1 1.82^2(2t-1)^2dt=1.82^2/3$ by Cauchy–Schwarz on each mesh step. Hence the likelihood has second moment at most $\exp(1.82^2/3)$. Apply Cauchy–Schwarz to $E z^{B_j/2}$ with $z=1.8$. Keep the first two factors of the generating function and use $H_m=\sum_{i=1}^m1/i<7.51$ on the rest. Markov gives
$$
 \Pr(\sum B_j>12\cdot526)\le
 \left[\frac{1.8\cdot1.4\exp(1.82^2/3+0.8\cdot6.01)}{1.8^{12}}\right]^{263}
 <0.81^{263}<10^{-23}.
$$
The [rational checks](../sim/cart/bound_ancestry.py) include both extra events within $0.0000005$. The height count concerns the mesh search after obtaining $x$. It places no bound on how many coordinates the bridge certificate might already have required or on the number of regions created by the tests.

**Tile laws.** Given both endpoint heights on an interval of length $l\le64$, compute the distribution of the minimum sum of leaf prices, before the tile cap and projection. The possible stop price is
$$
 c=4l^3\mathbf1_{l>1/8}+(Y_{\rm right}-Y_{\rm left})^2/l.
$$
For $q>0$ round it up to $q\lceil c/q\rceil$ at every node. At $l\le1/8$ return the point mass there. Otherwise use the middle-half mesh contest with bids
$$
 b_i(y)=\frac{|a_i+Ag_i-y|}{\sqrt{g_i}},
$$
where $a_i$ is the endpoint chord and $g_i$ is as in (C). These bids give two-sided interval restrictions. At each winner and height, the two child interiors are conditionally independent, since the common endpoint is fixed and the restrictions are individual. Convolve their price laws, take the minimum with the stop price, then integrate against the displayed winner law. This gives the claimed price distribution by induction and telescoping. The longest branch starts with at most $64\cdot1024$ steps. Each contest leaves at most $\lfloor3n/4\rfloor$ of $n$ steps in a child, reaching at most 128 in 22 iterations. This bounds the depth of the scalar integrations only.

Cap the tile price at $8L$ and project by its overlap fraction. For a given covering the tiles have disjoint interiors, so their laws convolve given the current information. Take $C_q$ to be the sum divided by 256. One can now compute the conditional expectation of $f(x-C_q)$ for that covering. For $q>0$ all price distributions after capping have finite support, including the projected prices. Inside a tile, sums can be saturated at its common cap throughout because all costs are nonnegative. Continuous winner-height integrals still have to be enclosed.

**Which covering to use.** For $J_q$ take the largest of these conditional expectations over all admissible coverings, including the fallback, and then average over the conditioning data. Use $f(-8)$ on either extra failure. Each covering bounds $M_0$ from above. Thus $f(x-C_q)\le f(X_0-M_0)$, and taking the maximum after conditional expectation preserves this bound in conditional mean. Only individual covering laws are needed, so we need no independence *between* coverings. The chosen covering can depend on every previous observation. Extra winner queries on overlapping tiles can be made before choosing, retaining all their interval restrictions. This gives a way to improve the estimate if choosing a cover early is too expensive.

For any fixed cover the rounded price is at least its actual price. Evaluating its original optimal pruning at the rounded prices increases cost by at most $32Lq$ in a tile, since each leaf has length at least $1/32$. Capping, spreading and normalizing give a total increase at most $32q$. Apply monotonicity and the Lipschitz constant of $f$, take the maximum over the same coverings with the same observations for both prices, then average and use the localization comparison. This proves (H).

The [finite check](../sim/cart/bound_ancestry.py) compares the entire exact and rounded price distributions from the recursion with exhaustive enumeration on a nine-step product example with atoms and ties. This checks the recursion on a small input only. An evaluation of (H) must integrate with the genuine weights in (E) and the law of the bridge observations. Bounding the contributions from typical initial minorants is the unresolved step.

## Integrating out unexposed cells

**Paper.** It is possible to use (H) without first drawing or integrating a complete list of minorants. To locate a set containing all bridge endpoints in the localized calculation, at most **17,884 cells out of 540,672** need their initial vertices exposed outside the exceptions below. Other cells contribute transition densities depending only on their two grid heights. This count covers discovery. Verifying contacts and computing tile prices can require further exposures. The [joint law (J)](#joint-law-of-the-tilted-winners) avoids even these full cell disclosures during discovery. The mesh bound of 6,313 in (H) concerns a different set of variables. The [affine version](#a-finite-quadrature-for-the-remaining-grid-heights) allows up to 18,000 disclosed cells at this stage and gives a positive quadrature rule.

In the construction below, let $J^{\mathrm{cell}}_q$ denote the lower estimate obtained with the indicated transition densities and the same rounded mesh prices as in (H). We allow the degree-19 approximation below. Then
$$
 E_Q F\ \ge\ J^{\mathrm{cell}}_q - 0.00000033. \tag{I}
$$
In particular **$J^{\mathrm{cell}}_q>-0.00934167$** would suffice. This expectation remains unevaluated. The small subtraction covers discarded events and a series truncation. It does not measure the loss in using a lower certificate for the bridge score or choosing the mesh covering before all its costs are known. AI agents independently checked the argument with the earlier localization, including the tolerances and numerical bounds. No human has read this.

### One cell as a transition density

Use $W$ coordinates and write $P_i$ for its initial polygon in cell $i$, including the two artificial endpoints. In cell coordinates $0\le t\le h$, let $b$ be convex. Then
$$
 P_i\ge b\quad\Longleftrightarrow\quad
 W\ge B,\qquad B(t)=\max\{b(t),b(0)-Kt,b(h)-K(h-t)\},\quad K=12.
$$
Indeed $P_i\le W$ and its slopes are bounded in absolute value by $K$. Conversely the two extra bounds on $W$, applied at the last true vertices, put the extrapolated endpoints above the demand. Between vertices use convexity of $b$. The function $B$ is convex and $K$-Lipschitz. It equals $\sup_{s\in[0,h]}(b(s)-K|s-t|)$ by maximizing over each side separately. Multiple tests in the same cell use just the maximum of their barriers. Their events are measurable from the initial polygon, so they do not alter the law of the residual bridges given that polygon.

In particular a whole cell losing a positive-score comparison at level $z\ge0$ obeys exactly such a test. On that cell the score with the polygon substituted is $(C_i-P_i)/\sqrt g$ for an affine $C_i$, since $S-W$ is affine. The demand is $C_i-z\sqrt g$. The test accounts for artificial endpoints even when the slope of the demand exceeds 12. For a simpler sufficient test, use the secant of $B$ and on failure expose the cell. This secant has slope in $[-K,K]$.

For neighboring grid heights $u,v$ define
$$
 k_B(u,v)=\phi_h(v-u)\Pr_{u,v}(W\ge B),
$$
where the probability is under the ordinary bridge. With no condition take just $\phi_h(v-u)$. For an affine $B$ use
$$
 k_B(u,v)=\phi_h(v-u)\left[1-\exp\{-2(u-B(0))_+(v-B(h))_+/h\}\right].
$$
Piecewise affine barriers use this formula on each piece, integrating over intermediate heights. If the cell is exposed instead, replace the transition density by the joint density of the vertices and edge heights from (E), including the factor 2 and both terminal factors. Keep all previous restrictions on that cell as indicators. Do not multiply by the original transition a second time. A failed test can be represented this way too, without subtracting nearly equal probabilities.

**The grid law with cells omitted.** The information at any such stage has unnormalized weight
$$
 \prod_i k_i(Y_i,Y_{i+1})\prod_j{\bf1}_{I_j}(Y_j)\,dY_j ,
$$
with fixed heights held at their given values and the first one pinned. Here $k_i$ includes any exposed density and its local constraints. This follows directly by conditioning on the original grid. Each run of hidden cells can be integrated by repeated scalar integration, propagating a function of the last grid height. In general the remaining ordinates are dependent.

To adapt (H), fix winner $j$ and value $y$, and intersect each other competing interval with $D_i(j,y)$. Integrate the two restricted products to the left and right of $j$, keeping $y$ fixed. Their product times the measure of $y$ restricted to $I_j$ gives the unnormalized winner law. Divide by the mass before the comparison for the conditional law. For a fixed ordinate use a point mass. Conditional on the outcome the left and right interiors are independent. This gives the same child convolution and covering bound as in (H), now with neighboring factors. All earlier comparisons remain in the factors. The 22 levels in (H) count winner queries along one tile branch. Evaluating each associated chain also requires integrations.

### Finding the bridge candidates

Use the localized coordinates and put $\gamma=1.86$, $D=11.02$. On each of the 1,052 deterministic half-blocks in $[122,648]$ with midpoint $c$, find the cells containing minimizers of
$$
 Z(t)-s t,\qquad Z(t)=W'(t)+\gamma(t-c)^2,\qquad |s|\le D.
$$
In $W$ coordinates, testing whether a cell stays above a given level is a convex demand with second derivative $2(A-\gamma)>0$ and absolute derivative at most $D+\gamma/2+Ah<12$. Thus the minimum is attained at a true initial vertex. Indeed interpolation between true vertices suffices, and the outward terminal slopes strictly dominate the demand. Deterministic grid points have probability zero of being minimizers. Equivalently one can work with the finite set of true vertices in the half-block.

Start with the two extreme tilts. Between distinct winning vertices try the slope of their chord. Either a lower vertex is found in between or the edge is certified. This enumerates the lower hull for the tilt range by the monotone order of minimizers. Fixed-tilt ties and collinear triples have probability zero by the joint density in (E). In this enumeration a known endpoint tie at its own chord is intentional. To integrate a step, branch on the winning cell, exposing its initial vertices if necessary, and impose the losing barrier on every other hidden cell. When the edge is certified there is no new winning cell. The thresholds then depend only on exposed data. Each branch uses positive weights and one set of constraints on each hidden cell, even if tested at several tilts.

**Why these vertices suffice for discovery.** For this argument discard increments exceeding 8.25 in the slope guard in place of 9. Their probability is at most $4N\bar\Phi(8.25)$ by the same reflection argument. The grid witnesses on both sides of any passing candidate $x$ give a slope $u$ with
$$
 |u|\le8.25/(1-h)+1.82+\epsilon,\qquad
 W'(y)-W'(x)\ge u(y-x)-1.82(y-x)^2-\epsilon|y-x|
$$
at all true vertices in its half-block, where $\epsilon=10^{-8}$. In fact the running left maximum and right minimum in the contact test can cross by at most $\epsilon$ in [bridge.cpp](../sim/cart/bridge.cpp). Take a slope between them, using their two grid bounds. This also works for an exact test with no tolerance.

Now $s=u+2\gamma(x-c)$ has $|s|<D$. If $y$ minimizes the tilted $Z$ at $s$, then
$$
 (\gamma-1.82)|y-x|^2\le\epsilon|y-x|,
 \qquad |y-x|\le 0.00000025<h/2.
$$
Hence for each enumerated vertex take its own cell and, only if within this distance of an edge, the neighboring cell there. This covers every software candidate. Expose these cells before testing which candidates actually pass against the other blocks.

**Number of tilted vertices.** For a driftless Brownian walk on a half-block sampled in $n$ equal steps let $B_n$ count lower hull faces of slope in $[-D,D]$. With $a=0.8 D/\sqrt2$, the probability that a cycle of length $j$ has such a slope is at most $p_j=\min(1,a\sqrt{j/n})$. The cycle construction of (H) gives, for $z\ge1$,
$$
 E z^{B_n}\le \exp\left((z-1)\sum_{j=1}^n p_j/j\right)
 \le \exp((z-1)\lambda),\qquad
 \lambda=2+2\log a<5.661 .
$$
Indeed expand in subsets of selected cycles. For ordered lengths $j_1,\ldots,j_k$ of total at most $n$ the expected number of ordered disjoint cycles of these lengths in a uniform permutation is $\prod_i 1/j_i$ by counting. Their averages are independent given the cycles. Divide the ordered count by $k!$ and drop the total-length constraint. The sum bound is the integral of the decreasing function $\min(1,a\sqrt t)/t$ over $(0,1]$.

The number of minimizing vertices is at most $1+B_n$. The same moment bound for the number in excess of one passes to the continuous path. For any finite list of deterministic tilts, their unique minima are limits of the corresponding walk minima by continuity. Use Fatou, then exhaust a countable dense set of tilts including the endpoints. This covers all vertices almost surely since the shifted calculation has a finite list, no three collinear, and the shifted and unshifted path laws are equivalent.

The drift $\gamma(t-c)^2+A d(h-d)$ on a half-block has squared Cameron–Martin norm below $0.145$ after subtracting the starting value. The two individual squared norms sum to $(\gamma^2/8+12h^2/2)/3$ and the cross term is nonpositive by integration on each cell. For the shifted count $V$ Cauchy–Schwarz therefore gives $E 1.3^{(V-1)/2}\le\exp((0.145+0.3\lambda)/2)$. Counts are independent over half-blocks, since they use only increments. By Markov,
$$
 \Pr\left(\sum V>8942\right)
 \le\exp\{526(0.145+0.3\lambda-7.5\log1.3)\}<10^{-27}.
$$
Stop before disclosing an excess cell and use the full failure allowance. This yields the claimed $2\cdot8942$ bound on cell exposures for discovery.

### Following the searches

**Paper.** To make the lower estimate in (I) precise, work directly on the unconditional local path law. Omit the range and slope guards and skip the face-count checks on hidden cells. Use the contact candidates above, the local traversal and caps of (D), and the mesh procedure of (H). Compare to the original pair off the joint exceptional events. In particular do not condition the chain on passing the guards. If a disclosed cell overflows, stop that history with the global lower bound $-9.6$. Its positive shifted contribution below is zero, so no density beyond the cap is required.

After discovery, any of the following operations may be used.

* For the contact test at a known vertex, choose the witness giving the largest left slope, allowing the constant $-12$. Reveal its grid height or its cell if necessary. Requiring all other left slopes to lose, and the right slopes to be at least that maximum minus the tolerance, imposes individual grid thresholds and lower demands on true cell vertices. Check the constant upper bound 12 too. The lower demands for other whole cells in $W$ coordinates are convex because $A>1.82$. Use the polygon test as a sufficient condition for passing, exposing a cell on failure to test its true vertices. If the contact fails, disjointify by the first violation. Expose partially tested cells as needed. Thus the actual surviving list and the large splits can be recovered.
* For tile searches, one always has the option to reveal all cells used in a comparison, with their prior restrictions, and follow the exact algorithm. To avoid doing so for every losing cell, a useful lower certificate is given below. A test of a hidden polygon against a supplied convex demand can always branch into pass, keeping the new barrier, and failure, disclosing the cell with the failure indicator. Decisions involving only grid thresholds retain the corresponding intervals. Before drawing any refinement or negative witness, disclose the cell and its two grid heights and keep all previously used data. The residual bridge law then applies unchanged. This rule accommodates adaptive reuse. In particular an artificial height cannot be used as a negative witness.
* A history can stop the bridge computation with any certified lower value $x$, including zero. A certificate that skips code must hold for every unexamined refinement or witness state compatible with that history. Alternatively use the exact bridge value by following every decision. Then use the mesh computation of (H) with the remaining chain. Use only one chosen covering per conditioning history, or take the best conditional expectation over coverings. Unresolved outer histories may be omitted with the full failure charge.

**A certificate insensitive to previous refinements.** On a node of length $l>1/8$ let $U\ge0$ bound all signed polygon scores from above, also on the clipped cells. For example expose the two edge cells and bound their original polygon on the clipped portion. Any refinements of them only raise this polygon. For $l<4$ and $U\le2.4$, let $N_-$ be any nonnegative lower bound on the maximum of zero and the negative scores $-z$ at eligible grid points. Otherwise use zero. The extra grid loop either reaches a witnessed absolute score at least $N_-$ or exits early in a state forcing the stop price. Put
$$
 T=4l^3,\qquad D_-(o)=l(o+1.5l)^2.
$$
If $N_->U$, the residual is at least $\min(T,D_-(N_-))$. Otherwise a bound valid even for an unresolved split is $\min(T,l(N_--Al/2)_+^2)$. This follows from the three split allowances in (C): any positive branch used must reach the witnessed height, and a negative branch costs at least as much as the unresolved allowance.

For a stronger bound, exhibit a true vertex in a complete cell of signed score $U>0$ strictly beating every other polygon candidate. Whole losing cells use the barrier test above. A strict positive maximizer cannot be removed by a hull comparison, since an omitted point above a chord is bounded by the two endpoint scores by concavity of $\sqrt g$. This holds also for the code's one-sided hull tolerance. The vertex survives every possible use of the edge cells. The witnessed score is at least $U$. When $N_-\le U$ we may therefore use
$$
 \min\{T,D_-(U),\; l(U-A\sqrt{g_*})^2+x_L+x_R\},
$$
where $g_*$ is evaluated at the exhibited vertex and $x_L,x_R$ are lower certificates for the two child residuals. If the positive branch is skipped the bound still holds. This proves the rule inductively, taking zero at the cutoff. Add the common tile noise once and apply the cap and overlap as usual. For example, one can enumerate a winning cell and use its true winner, charging zero residual at that node on the remaining outcomes. Branches claiming the same outcome must be disjointified. This certificate may be weak on searches dominated by negative scores.

### Uniform error for hidden transition densities

**Paper.** For any combined convex barrier $B$ of slopes in $[-12,12]$ the following degree-19 integral replaces $k_B$ with relative error below $1.3\cdot10^{-16}$ from below. The bound is uniform even as the endpoint gaps tend to zero. It concerns truncation only. It does not include numerical error in the integrals.

Let $L$ be the endpoint secant, $a=L-B$, and $\nu=B''$ the nonnegative curvature measure in the open cell, of total mass $\Delta\le24$. Write $\beta$ for the bridge minus its own endpoint chord. Under the ordinary bridge conditioned to stay above $L$ put $R=\int\beta\,d\nu$. For positive endpoint gaps,
$$
 \frac{k_B}{k_L}=e^{-\|a'\|_2^2/2} E[e^R\mid W\ge L].
$$
Indeed $W\ge B$ means $W+a\ge L$. Use the zero-endpoint Cameron–Martin shift and integrate by parts, with $-a''=\nu$. If an endpoint gap is nonpositive the kernel is zero, by continuity and immediate crossing of a finite-slope line at a zero gap.

Replace $e^R$ by $\sum_{j=0}^{19}R^j/j!$. The remainder lies between zero and $|R|^{20}e^{R_+}/20!$. For $\Delta>0$ use Jensen with $\nu/\Delta$ and the convex function $|x|^{20}e^{x_+}$. For each time the positive part of $\beta$ under this conditioning is dominated by $\sqrt h\,\chi_3/2$. Indeed the positive bridge above the line has the law of a radial bridge by the killed kernels in (C). It is a mixture of norms of vector bridges with fixed endpoint lengths. Subtract the interpolated endpoint lengths and use the triangle inequality. The negative part is dominated by $\sqrt h\,Z_+/2$ for a standard normal $Z$. To see this, at time $t$ and positive intermediate gap $v$, conditioning multiplies its ordinary density, up to normalization, by
$$
 (1-e^{-2uv/t})(1-e^{-2vw/(h-t)}),
$$
where $u,w$ are the positive endpoint gaps. Extended by zero below zero this is increasing, so the conditioned gap stochastically dominates the ordinary one.

With $k=24\sqrt h/2=3/8$, use $kr\le 5k^2+r^2/20$ for the positive term. Integration against the radial Gaussian density bounds the error in the ratio by
$$
 \frac{k^{20}}{20!}
 \left[21!!\ e^{5k^2}(10/9)^{23/2}+19!!/2\right]<1.3\cdot10^{-16}.
$$
For $\Delta=0$ use reflection directly. Since $k_B/k_L\ge1$, the approximating kernel is nonnegative and the same error is valid relatively. To compute a moment, expand $(\int\beta\,d\nu)^j$ as an integral over $j$ times. Sort the times, integrate the products of centered heights against successive killed heat kernels above $L$, and normalize by $k_L$. Coalesce coincident times into powers before using the kernels. This includes curvature atoms. No path discretization assumption enters this formula.

**Accounting for mass.** On each terminal history integrate the nonnegative payoff $9.6+f(x-C_q)$ with the joint, unnormalized weights, then sum and subtract 9.6 once to obtain $J^{\mathrm{cell}}_q$. Here $C_q$ is the chosen covering's rounded price. Use zero shifted payoff on discarded histories. If selecting among coverings after approximating the conditional integrals, maximize their unnormalized shifted contributions on the same conditioning data. Each one bounds the true shifted contribution from below on the retained local calculation. Do not renormalize after losing mass.

The bound for the series applies once per still-hidden cell on a terminal history, with all its tests combined. Even if intermediate approximations guide the choice of covering, evaluate the choice with these terminal weights. It must not be applied separately to signed differences of event probabilities or to a succession of conditional ratios. The product loses at most $528\cdot1024\cdot1.3\cdot10^{-16}$ in relative mass. Since the histories are disjoint and the shifted payoff is at most 16.32, the loss in the average is below $1.15\cdot10^{-9}$, independent of the number of histories. Any exact positive integral for an exposed cell may be left unchanged.

**Computer-assisted.** The [rational checker](../sim/cart/bound_ancestry.py) adds the stronger slope guard, the tilted count tail and this entire truncation allowance to the earlier localization and mesh exceptions. Their sum in score units is below $0.00000033$. Off the path exceptions every retained bridge lower certificate holds and $M_0\le C_q$ for the chosen covering. On exceptions use the range 16.32. This proves (I), even allowing the series debit separately. The checker also compares the winner recursion against exhaustive sums with a nonseparable neighboring factor. This finite example checks the transfer implementation only.

### A finite quadrature for the remaining grid heights

**Paper.** There is a version of (I) using **affine barriers only** in the final chain. Discovery and the initial change to affine barriers together need at most **18,000 exposed cells**, subject to the allowances below. A 54-point positive quadrature on each height interval of width at most $\sqrt h$ then suffices for a total score loss below $1.77\cdot10^{-13}$ from grid quadrature. The same subtraction in (I) suffices. There is no degree-19 approximation in this version. This removes the need to integrate the remaining grid heights numerically to an unspecified accuracy. It leaves the winner and exposed-cell integrals and the sum over histories open. Two AI agents checked the argument independently. No human has read this.

**Straightening after discovery.** Before any other tests, fix a successful tilted search history and, for the probability calculation, the grid. On each hidden cell in the half-blocks, the combined barrier is just one supporting line of the tilted hull in $Z$ coordinates. Indeed the envelope of the tested lines is made up of the edges between consecutive winning vertices, with the two extreme supporting lines outside them. Its knots are in disclosed cells. In $W$ coordinates its second derivative is $2(A-\gamma)$.

Tighten every such barrier to its secant. On failure disclose the original cell and keep both the original pass and the secant failure as indicators. The test depends only on the initial polygon. Given the grid and the discovery history the hidden cells are independent. For each, the probability of a failure is $1-k_L/k_B$. The preceding shift formula and Jensen give
$$
 \frac{k_B}{k_L}\le E e^{v\chi_3}\le \exp(1.6v+v^2/2),
 \qquad v=(A-\gamma)h^{3/2}.
$$
For the last inequality, under exponential tilt $v$ of the radius $r$ the derivative of the log moment generating function is $E_v r=v+2E_v(1/r)$ by integration by parts. The inverse moment decreases under positive tilt and starts at $\sqrt{2/\pi}<0.8$. Hence $1-k_L/k_B<0.000079$. If $D$ counts disclosures from these failures, Markov applied to $3^D$ gives
$$
 \Pr(D\ge117)\le \exp(2\cdot526\cdot1024\cdot0.000079)/3^{117}<10^{-18}.
$$
This is uniform in the feasible discovery history and grid. Stop on excess, otherwise at most $17884+116$ cells have been disclosed.

For every subsequent full-cell test replace the old and requested barriers by the secant through the two endpoint maxima. Its slope is still in $[-12,12]$. Passing implies both tests by convexity. On failure expose the cell with its old restrictions and the failed secant, and decide the requested test on those vertices. Thus no history needs to be dropped for a later failed secant. The 18,000 count does not apply to these later exposures. Cells with no barrier use the ordinary Gaussian transition.

**What is integrated.** At a terminal branch hold fixed the winner heights, exposed vertices and any other variables used in prices or thresholds. Leave free only grid heights restricted to individual intervals as in (H). The two terminal factors of a disclosed cell in (E) separate over its endpoints. Put each into the one-dimensional integration weight at its endpoint. The other adjacent factors are free or affine-barrier transitions. Measure heights in units of $\sqrt h$, retaining the Jacobian $\sqrt h$ per free ordinate in the unnormalized integral. Split each free interval into panels of width at most one, cutting at barrier heights and discarding the zero sides. Fixed values use singleton panels. Use a unit lattice for the initial subdivision so bounded ranges meet only finitely many panels.

For each adjoining pair discard panel pairs with maximum possible absolute difference above 12. They require an actual difference above 10. This costs at most $2\cdot528\cdot1024\bar\Phi(10)<9\cdot10^{-18}$ under the original grid law, with no charge per history. The pinned starting height now makes the remaining panel set finite. For a fixed panel sequence, apply 54-point Gaussian quadrature with the indicated nonnegative weight on each free panel. This is the Gauss–Legendre rule for a height between two hidden cells. Omit zero-mass panels. The other weights have polynomial Gaussian moments from (E). Their rules can be formed by orthogonalizing polynomials through degree 54. The sums over panels and nodes can be evaluated by successive matrix-vector products along the chain.

**One-coordinate error.** Hold the neighboring values fixed anywhere in their panels. An incident hidden edge contributes, apart from a constant, $\exp(-(y-z)^2/2)$ for neighbor $z$, times either 1 or
$$
 1-e^{-2dX},\qquad X=y-b,\qquad d=z-b' .
$$
Here $b,b'$ are the edge's barrier heights and $|b-b'|\le12/32$. Both gaps are nonnegative. There are at most two such edges at $y$. We show their product admits a polynomial of degree at most 106 with relative error at most $\eta=5\cdot10^{-21}$ on the panel. At a zero the approximation vanishes too.

In the approximation proof only, drop a reflection factor when $d\min X\ge24$, losing a factor at most $(1-e^{-48})^{-1}$ each time. Otherwise $d<15$ since $|d-X|\le12+12/32$. At the panel center $y_0$, with $X_0=y_0-b$,
$$
 (d+X_0)^2\le(12+12/32)^2+4(24+15/2)<(18-12/32)^2.
$$
Write the retained factor as $2dX\int_0^1 e^{-2dXr}\,dr$. At fixed auxiliary $r$, the coefficient of $t=y-y_0$ in the log of the exponential part for this edge is $z-y_0-2dr$, of magnitude at most $d+X_0+12/32<18$. A free or dropped edge contributes at most 12.

The result is a positive mixture of nonnegative polynomials of degree at most two times $\exp(st-at^2)$ with $|s|\le36$, $0\le a\le1$, $|t|\le1/2$. Truncate the exponential in powers of $t$ through degree 104. The sum of absolute coefficients weighted by $2^j$ is at most $e^{76}$ by multiplying the two series. The relative tail is at most $e^{76+18+1/4}/4^{105}$ since the exponential is at least $e^{-18-1/4}$. Together with the two possible dropped factors this gives the claimed $\eta$. The mixture is only used to prove the estimate. Evaluate the original transitions at the quadrature nodes.

By exactness through degree 107 and positivity, the ratio of the quadrature to the integral is between $r_0=(1-\eta)/(1+\eta)$ and $1/r_0$ for any nonzero integral. Apply this one coordinate at a time. The bound is uniform in all other heights, so it survives positive integration and summation. Multiply the quadrature by $r_0$ per free height to obtain a lower weight. It retains at least $r_0^2\ge1-4\eta$ per height. Thus the loss on shifted payoffs is bounded by $16.32\cdot528\cdot1024\cdot4\eta$. As in (I), apply this to unnormalized terminal weights only. The rule assumes exact real nodes, weights and evaluations, or outward enclosures with their own rounding allowance. The resulting lower sum for the same shifted payoff, minus 9.6, may be used as $J^{\mathrm{cell}}_q$ in (I).

**Computer-assisted.** The [checker](../sim/cart/bound_ancestry.py) verifies the allowances and encloses a continuous example with rational bounds on nodes and weights. Take a bridge over two cells with outer heights both $\sqrt h$. Use a barrier zero in the first cell, then linear from zero to $\sqrt h/4$ in the second. The probability of staying above the barrier and having middle height in $[0,\sqrt h]$ is
$$
 \frac1{\sqrt\pi}\int_0^1 e^{-(1-y)^2}(1-e^{-2y})(1-e^{-3y/2})\,dy
 \ \in\ (0.16193575152768815973,0.16193575152768815974).
$$
The checker brackets all 54 Legendre roots by integer signs and bounds their weights using $|P'_{53}|\le53^2$ on $[-1,1]$. An independent integration of the exponential series through degrees 50 and 51 gives an enclosure inside the quadrature bounds. This is a two-cell test only.

## Joint law of the tilted winners

**Paper.** Candidate discovery in (I) can retain **8,942 time-height pairs** instead of the full minorants of up to 17,884 cells. The density below sums out every unselected vertex. It also sums out the order of the supporting-line searches. In the affine version, straightening can require up to 116 additional cell disclosures. Checking actual contact membership and computing tile prices can still require more information. The same $0.00000033$ allowance suffices, including the contact tolerance. This argument has not had independent AI review. No human has read this.

### Density in chronological order

Use one half-block $[0,T]$, $T=1/2$, translating its time origin. Set $m(t)=\gamma(t-T/2)^2+A d(h-d)$ with $d$ the within-cell offset, so $Z=W+m$. Fix the starting height. Write $(t_i,z_i)_{i=1}^k$ in increasing time for the distinct minimizers of $Z(t)-s t$ over all $s\in[-D,D]$. Here $D=11.02$. Include the two ordinary endpoints at indices $0,k+1$. Construct a polygon $L$ joining the marked points, extending to the left with slope $-D$ and to the right with slope $D$. Require strictly increasing successive slopes including the extensions, and positive gaps $z_i-L(t_i)$ at the two ordinary endpoints. For $k=1$ there are only the two extensions.

For a gap $[a,b]$ of length $l$ let $u,v$ be the two heights above $L$ at its ends. A marked end has gap zero. Define
$$
 \Lambda_l(u,v)=
 \begin{cases}
  1-e^{-2uv/l}&u,v>0,\\
  2(u+v)/l&\text{one zero},\\
  2/l&\text{two zeros}.
 \end{cases}
$$
For the three cases respectively use a positive bridge, a radial bridge with one zero end, or a Brownian excursion $R$ between the gaps. These are all three-dimensional Bessel bridges. Write $j$ for the linear interpolation of $u,v$, $\bar m'=(m(b)-m(a))/l$ and put
$$
 H_{ab}(u,v)=
 \exp\left(-\tfrac12\int_a^b(m'-\bar m')^2\right)
 E\exp\left(-\int_{(a,b)}(R-j)\,dm'\right).
$$
The measure $dm'$ includes the jumps at interior grid points. For a gap with endpoint heights $z_a,z_b$ use the factor
$$
 K_{ab}=\phi_l(z_b-z_a-m(b)+m(a))\,\Lambda_l(u,v)\,H_{ab}(u,v).
$$
The joint density for this list and the final height, with respect to $dz_{k+1}\prod_{i=1}^k dt_i\,dz_i$, is
$$
 \boxed{2^{-k}\prod_{i=0}^k K_{t_i,t_{i+1}}.} \tag{J}
$$
There is no factorial. The sum of the integrals over $k\ge1$ is one. Conditional on these data the gaps are independent, with their bridge laws reweighted by the exponential inside $H$. One can include the entire grid by subdividing each gap at its grid points and integrating each inserted height against Lebesgue measure above $L$. Multiply the corresponding shorter factors with the same polygon and **keep $2^{-k}$ unchanged**. If conditioning on a given final height divide by its free Gaussian density.

**Proof.** First take driftless Brownian motion for $Z$. Apply the [density calculation for (E)](#conditioning-in-the-opposite-order) on the whole half-block with cutoff $D$. The minimum and the successive faces out to this cutoff are precisely the listed points. The sign change of the slopes identifies the minimum, with ties null. Passing from face lengths and slopes to chronological times and heights costs a factor $1/l$ for each completed face, by the triangular change of variables starting at the minimum. Each such face contributes $\phi_l(z_b-z_a)/l$. Each exterior leg contributes its ordinary Gaussian density times the free endpoint gap divided by its duration. The global factor 2 in (E) gives exactly (J) since there are $k+1$ gaps. This includes the case where the two extreme tilts choose the same vertex.

The conditional bridge descriptions follow from (C). Inserting interior heights follows from the killed heat kernel product, dividing by each vanishing endpoint gap before taking that endpoint to zero. The factors $2v/l$ and $2/l$ are the corresponding limits of the reflection factor. Equivalently use the telescoping radial kernels. To turn on the drift, on each gap write the path as its endpoint chord plus $R-j$. The log likelihood on that gap is
$$
 \bar m'(z_b-z_a)-\tfrac12\int_a^b(m')^2-\int_{(a,b)}(R-j)\,dm'.
$$
This is integration by parts with the deterministic bounded-variation derivative, applied to the continuous path. It holds with the random subdivision since the pathwise identity holds simultaneously at all endpoints. The chord term and $-l(\bar m')^2/2$ shift the Gaussian density. The remaining factors give $H$ and the conditional reweighting. All exponential moments used here are finite by the vector bridge representation and Gaussian supremum tails. The likelihood multiplies the whole joint density, including the probability that these are the selected vertices.

**Summing lists for a free endpoint.** For observables of the number of winners alone, one need not integrate a new absolute height at each vertex. For $a<b$ write
$$
 g(a,b,s)=\phi_{b-a}(s(b-a)-m(b)+m(a)) H_{ab}(0,0).
$$
Let $P(t)$ be the integral over $u>0$ of $K_{0t}/2$ with slope $-D$ and gaps $u,0$. Define $Q(t)$ by integrating $K_{tT}/2$ at slope $D$ over gaps $0,v$, $v>0$. These are scalar functions local to this formula. With $0\le r\le1$, use the nonnegative series obtained by iterating
$$
 U(t,p)=Q(t)+r\int_t^T\int_p^D g(t,b,s)U(b,s)\,ds\,db
$$
from zero. Then $E r^{k-1}=2\int_0^T P(t)U(t,-D)\,dt$. Indeed change variables from the heights, including the final one, to the two exterior gaps and the chronological face slopes. The Jacobian factors $b-a$ cancel the interior denominators. Monotone convergence sums the ordered lists. The iteration keeps just the current time and slope. Quantities involving mesh or tile prices generally require more state.

### Can the contact tolerance add vertices?

**Paper.** For exact contacts the tilted vertices already include every candidate on the guard event. For the tolerance $\epsilon=10^{-8}$ the unconditional probability that any additional candidate occurs off the guards is below $1.72\cdot10^{-10}$. This permits using just the list in (J). This bound does not condition the subsequent calculation on the absence of an error.

Write $\beta=\gamma-1.82=0.04$. For a passing point $x$ in its half-block let $p_-,p_+$ be the left and right slope bounds from the software test translated by $2\gamma(x-c)$, with $c$ the block center. Thus $p_--p_+\le\epsilon$. The grid witnesses on both sides and the 8.25 guard put both strictly inside $[-D,D]$. At a true vertex $y$ to the left or right,
$$
 Z(y)\ge Z(x)+p_{\pm}(y-x)+\beta(y-x)^2
$$
using the slope for that side. No passing point can lie outside the extreme winners: compare to the first at tilt $-D$ or the last at $D$.

Between consecutive winners at $a,b$ write $l=b-a$ and $e=Z-L$. Multiply the two inequalities at $a,b$ by $b-x,x-a$ and add. A missing candidate must satisfy
$$
 0<e(x)\le f(x),\qquad
 f(t)=\kappa(t-a)(b-t)/l,\qquad \kappa=\epsilon-\beta l .
$$
In particular $l<\delta=\epsilon/\beta=2.5\cdot10^{-7}$ and $\kappa\sqrt l<2\cdot10^{-12}$, by maximizing $l(\epsilon-\beta l)^2$ at $\delta/3$.

**One short gap.** Work under (J) before revealing any grid heights inside the gap. Its law for $e$ is the excursion law tilted by $\exp(-\int e\,dm')$. Write $E_*$ for this tilted expectation and $V$ for the total variation of $m'$ inside the gap. At most one grid point is inside, so $V\le 2(A-\gamma)\delta+2Ah<0.007$. We claim
$$
 \Pr_*(e\ge f)=
 \exp\left(-\tfrac12\int(f')^2-\int f\,dm'\right)
 E_*\exp\left(-\frac{2\kappa}l\int e\right).
$$
Here and below $e\ge f$ refers to the whole gap. For positive endpoint gaps this is the bridge translation by $-f$ applied to the positive bridge numerator, with an extra endpoint chord term in $\int(e-j)f''$. That term vanishes in the zero-endpoint limit. To justify the limit, bound $f$ on the first and last $s$ units by the line of slope $\kappa$ from that end. For a positive bridge over $l$ with both endpoints $w>0$, the unnormalized density at time $s$ of violating the initial line, while staying positive, is bounded by
$$
 \phi_s(y-w)\frac{2w}{s}\min(y,\kappa s)\ p_{l-s}(y,w),\qquad y>0.
$$
Indeed subtract the reflection factor for staying above the line from the factor for staying above zero. Use $p_{l-s}(y,w)\le C_l yw$ for $s\le l/2$ and divide by $p_l(w,w)$ of order $w^2$. The resulting probability is $O_l(\kappa(w+\sqrt s))$. The other end is identical. On compact interior intervals the radial bridges converge by the vector representation. A contact without crossing at an interior time has probability zero by local absolute continuity and Brownian oscillation at first hitting a smooth boundary. The tilted weights are uniformly integrable by the same Gaussian supremum bound. These facts give the identity and also allow the weak inequality in the missing-candidate test.

For any $t$ the ordinary excursion has $E e(t)^2\le3l/4$. Write $v=V\sqrt l$. The normalizing constant of the tilt is at least $1-v$ by $e^z\ge1+z$. Its unnormalized second moment is at most $E\exp(v\chi_3)\le \exp(1.6v+v^2/2)$ by Jensen against normalized variation and the [radial estimate](#a-finite-quadrature-for-the-remaining-grid-heights). Thus Cauchy–Schwarz gives $E_* e(t)<0.87\sqrt l$. Applying Jensen in the displayed survival identity bounds the miss probability on this gap by
$$
 \kappa^2l/6+V\kappa l/4+2\kappa\cdot0.87\sqrt l<3.5\cdot10^{-12}.
$$

**How many short gaps?** In a driftless half-block the [cycle calculation](#finding-the-bridge-candidates) restricted to faces of duration below $\delta$ gives first and second factorial moments at most $\lambda_s$ and $\lambda_s^2$, with $\lambda_s=2\cdot0.8D\sqrt\delta$. Indeed sum the bounds $0.8D\sqrt{jT/n}/j$ only for $jT/n<\delta$. In the continuous limit each strictly short face is approached by the walk hull between two fixed tilts selecting its ends. There could be extra walk vertices between, but at least one walk face is then short. Distinct gaps give disjoint such ranges. Take the countable dense tilt list as before and apply Fatou. For the shifted law, writing the likelihood as one plus a centered variable and using Cauchy–Schwarz gives mean at most
$$
 \lambda_s+\sqrt{(e^{0.145}-1)(\lambda_s+\lambda_s^2)}<49/1052.
$$
The expected count over all half-blocks is below 49. Integrating the per-gap bound proves the claim without a union over possible vertex locations.

### Using the density in the paired comparison

**Paper.** Use (J) on the 1,052 half-blocks, keeping their shared heights and inserting mesh heights only as needed. The two one-block margins have their original free law. The marked points are true initial vertices by the tilt bounds above. Ignore other possible candidates, charging the tolerance event just proved. Test the selected points against all required witnesses, including points that cannot themselves be contacts. These checks and the later tile searches can expose further data.

On subdivision at grid heights the required barrier in $W$ is $L-m$, convex with slopes strictly inside $[-12,12]$ in each cell, even at a marked point. Each subgap between marks or grid points has the single-barrier law above, allowing zero endpoint gaps. The degree-19 estimate carries over by taking the radial bridge limits. For the affine version tighten to the secant on each subgap. The same radial bound gives failure probability at most $1.6v+v^2/2$ with $v=(A-\gamma)l^{3/2}$ on a subgap of length $l$. The change from a barrier to its secant with pinned ends follows by the same bridge translation and endpoint argument as for $f$ above. Since $l\le h$, this is at most $0.000079l/h$. Conditional on all marks and the grid the tests are independent. Summing lengths gives the same exponential bound for 117 failures as before. On a successful subgap with a marked endpoint the transition separates: the free endpoint factor is its gap times $2\phi_l(\Delta W)/l$, or use $2\phi_l(\Delta W)/l$ with two marks. These are admissible one-dimensional weights or constants in the panel rule.

When a whole-cell test is added, take the maximum of its clipped demand and the previous convex barrier. If it exceeds a marked height the joint pass is impossible. Otherwise the secants through the endpoints and marks form a convex polygon of slopes in $[-12,12]$. A test of that polygon is measurable from the initial minorant by the cell equivalence. On a required disclosure replace the cell's whole factor, including $1/2$ per mark, by the full (E) density in chronological coordinates, summing over the possible indices of the marks. Require that the marked vertices realize the stated hull, and retain the history of tests, including any failed secant. Do not multiply by (J) again. This replacement follows by disintegrating the same joint law: the losing inequalities in other cells are fixed by the marked heights and times. All the original conditional witness and refinement rules now apply in the disclosed cell.

**Computer-assisted.** The [rational checks](../sim/cart/bound_ancestry.py) charge the extra event at 16.32 times its probability. The subgap estimate below covers the series version. The total allowances are below $3.28\cdot10^{-7}$ with the series and $3.27\cdot10^{-7}$ with affine panels. Thus (I) and its sufficient threshold are unchanged. The joint density here covers tilted candidate discovery. It does not yet evaluate the downstream CART price average.

## Updating a CART comparison

**Paper.** There is a version of (J) for a vertex that wins a later positive-score search. It uses at most **one new time-height pair per comparison**, across all complete cells together. A previously selected vertex can win again with positive probability, with no new integration variable. The formula includes artificial endpoints. It applies to the original polygons in the [lower certificate](#following-the-searches). Partial cells, negative witnesses and any required full disclosures still use the rules there. This argument has not had independent AI review. No human has read this.

### A density for selected vertices

In one cell use $W$ coordinates, with fixed starting height and ordinary Lebesgue measure on the final height. Consider all ordered selections of $r$ distinct true vertices of its initial polygon, in increasing time. Write $y=(t_i,w_i)_{i=1}^r$ for a selection. For each put a convex $K$-Lipschitz barrier $B=B_y$ through these marks. It may depend measurably on both endpoint heights and on the entire selection. Count the selection if $W\ge B$ and the two ordinary endpoint gaps are positive. Additional restrictions on the listed variables just give indicators.

On a gap $[a,b]$ between consecutive marks or endpoints, write $l=b-a$, let $u,v$ be the endpoint heights above $B$ and $S$ its secant. Define
$$
 K_B[a,b]=\phi_l(W(b)-W(a))\Lambda_l(u,v)
 e^{-\|(S-B)'\|_2^2/2}
 E\exp\left(\int_{(a,b)}(R-j)\,dB'\right)
$$
using the radial bridge and gap chord from (J). As in (J), this is the killed transition, divided at each marked endpoint by its gap before taking the gap to zero. This follows by translating a bridge by $S-B$ and integrating by parts. Convergence follows from the vector representation with bounded endpoint radii and Gaussian supremum tails, including on each side of a subdivision. Keep $B$ fixed in taking these limits. The density of the **expected count** with respect to $dW(h)\prod_i dt_i\,dw_i$ is
$$
 \boxed{2^{-r}\prod_{[a,b]} K_B[a,b].} \tag{K}
$$
The factors here are evaluated at $y$. In particular there is no derivative of $B_y$ with respect to $y$. When the selection is unique this is the joint weight of the selected data and the pass event. For fixed grid heights divide by the free endpoint transition.

**Proof.** A contact of $W$ with such a $B$ in the open cell must be a true vertex. Indeed $W\ge P\ge B$ by the [cell test](#one-cell-as-a-transition-density), and the radial bridges are strictly positive between vertices and on the interiors of the two terminal legs above their supporting lines. Conversely every true vertex is a strict local minimum of $W$ almost surely. At a zero end a radial bridge grows faster than any fixed linear function of time, by local absolute continuity with the three-dimensional Bessel process, Brownian time inversion and transience. Add the finite supporting slope.

At dyadic level $n$ count only selections in separate, nonadjacent dyadic intervals lying away from the two endpoints, each mark the minimum in its own interval. These counts increase to the required count by the local property and (E), which also excludes dyadic times. Conversely one can start with the minima on the stated deterministic intervals and apply the barrier test. This uses no information about the rest of the polygon. For a minimum of height $w$ with distances $s_1,s_2$ to the two interval ends and corresponding height differences $z_1,z_2>0$, the Brownian joint density contributes
$$
 \tfrac12\,(2z_1\phi_{s_1}(z_1)/s_1)(2z_2\phi_{s_2}(z_2)/s_2).
$$
This is the minimum formula in (E), including the endpoint transition. Given the minima, test $B_y$ on these two radial bridges and on all the intervening ordinary bridges.

It remains to replace the flat minimum condition near a mark by the entrance law for $B$. On either side, at distance $s$ with height difference $z$, both the flat entrance with the additional test and the entrance for $B$ alone lie between
$$
 2\phi_s(z)(z-Ks)_+/s
 \quad\text{and}\quad
 2\phi_s(z)(z+Ks)_+/s .
$$
For $B$ alone compare to the two lines of slopes $\pm K$ in the outward coordinate and use reflection before the zero-gap limit. For the flat entrance the upper bound follows by dropping the test. The lower follows by requiring the radial bridge to stay above $Kt$, of probability $(z-Ks)_+/z$ for $z>0$. For instance divide the vector bridge by time and reverse time using $1/t-1/s$. The resulting three-dimensional motion starts at distance $z/s$ and must avoid the ball of radius $K$.

For fixed distinct marks the intervening killed kernel on the rest of a gap of length $l$ is bounded by $C_{l,K}$ times a factor $(z+Ks)_+$ at each shortened end, for sufficiently small windows. Indeed on a piece of length $l/4$ from such an end require survival above the line starting at the barrier there with slope $-K$. For initial gap $d\le1$, reflection and $1-e^{-2dx/(l/4)}\le 8dx/l$ give survival at most $C_{l,K}d$ by the bounded Gaussian first moment of the positive final gap $x_+$. For $d>1$ use one. Bound the middle transition by the free Gaussian supremum. Thus the difference of the two entrance bounds integrates to at most
$$
 C_{l,K}\int 4K\phi_s(z)(z+Ks)_+\,dz=O_{l,K}(\sqrt s),
$$
and the upper entrance times the same linear factor has bounded integral. Replace each shortened end in turn. The resulting product composes to the claimed kernels by the bridge subdivision rule. The dyadic densities can be taken increasing almost everywhere because the counting measures increase. Monotone convergence now gives (K) without any separation assumption on the marks.

### New cuts and repeated cuts

Consider a positive-score search over complete cells, with reserve $c_0\ge0$ including any already known outside scores. Keep the data on which the query depends fixed. On one such cell write $a=\sqrt g>0$ and $C=C_i$ as in the cell test. Each true vertex $(t,w)$ has three possible scores
$$
 \frac{C(t)-w}{a(t)},\qquad
 \frac{C(0)-Kt-w}{a(0)},\qquad
 \frac{C(h)-K(h-t)-w}{a(h)} .
$$
The second and third represent extrapolation from that vertex. The polygon heights at the two edges are the minima of $w+Kt$ and $w+K(h-t)$ respectively, by the ordered slopes. For $c\ge0$ the three scores are at most $c$ precisely when the vertex clears the clipped demand $B_c$ of $b=C-ca$. Requiring this at every true vertex is sufficient by interpolation and the two edge tests. Hence the maximum of the reserve and all these scores is the required nonnegative maximum. Only the first label can certify a real split.

Merge $B_c$ with every earlier barrier by taking their maximum on each competing cell. Reject any update that lifts a previous mark. Keep the marks and all comparisons from the past. Use the following disjoint possibilities.

* Take the largest $c$ among the reserve and the three scores at every **old** mark. Use (K) with the updated barriers, with no new mark. This gives the whole mass at $c$.
* Otherwise choose the winning cell, a **new** mark $(t,w)$ and one of its three labels. Require its score $c$ to exceed the preceding maximum and be greatest at this mark. The updated barrier must meet it. In that gap replace $K_B[d,e]$ by
  $$
   \tfrac12 K_{\rm updated}[d,t]K_{\rm updated}[t,e]\,dt\,dw .
  $$
  Use the updated kernels on every other gap too. If integrating over $c$ instead of $w$, the absolute Jacobian is $a(t)$ for a true split and $a(0)$ or $a(h)$ for an edge.

These are unnormalized weights. Divide by the old total mass for conditional probabilities. Resolve known ties by a fixed priority. A further unlisted vertex tying the winning score is null by (E), since after fixing the proposed data it would have to lie on one of three graphs. Use the same priority for labels at one mark. The proof is (K) on the final chronological list in each cell, tagging each mark by its first selection. The comparisons determine these tags, so there is neither a factorial nor a second charge for a reused vertex. This also proves the update for adaptive comparisons as long as the remaining information in each hidden cell consists of the stated marks and barrier tests. A failed test requiring additional information still uses (E) with all previous restrictions.

For the affine version of (I), after an update test the secants through the barrier endpoints and marks, using full disclosure on failure. This keeps the terminal weights in the panel rule. The count of 116 concerns only the initial straightening after (J). No cap on later straightening failures is needed. In the series version, on a gap of length $l\le h$ replace $k=24\sqrt h/2$ by $24\sqrt l/2$ in the [degree-19 estimate](#uniform-error-for-hidden-transition-densities). The relative error is at most $1.3\cdot10^{-16}(l/h)^{10}$, also in the entrance limits. Since $(l/h)^{10}\le l/h$, summing over **any subdivision** preserves the original per-cell allowance. Apply this once on each terminal history, never on successive conditional probabilities.

### How much mass can be missed?

**Paper.** Two checks use only straight lines. Let $\phi,\Phi$ denote the standard normal density and distribution function and set
$$
 G(r)=2((1+r^2)\Phi(r)+r\phi(r)).
$$

First take the two artificial endpoints of one original cell before conditioning on the grid or any other comparisons. They use the same true vertex exactly when the minimizers at slopes $-K,K$ coincide. With $r=K\sqrt h$ this has probability
$$
 2(1+r^2)-G(r).
$$
Indeed the one-mark branch of (K) uses the two lines out of that vertex. With $f_s(x)=x\phi_s(x)/s$ for $x>0$, its mass is
$$
 2e^{-K^2h/2}\int_0^\infty\int_0^\infty e^{-K(x+y)}
 \int_0^h f_t(x) f_{h-t}(y)\,dt\,dx\,dy .
$$
The inner integral is $f_h(x+y)$ by convolution of first-passage times. Integrate in $x+y$ to obtain $2\int_r^\infty(z-r)^2\phi(z)\,dz$, giving the result.

Second take **consecutive recorded marks** in a cell under (K), distance $d$, secant slope $s$. The chance that they are adjacent in the full initial polygon is at least
$$
 \frac1{G(\sqrt{d(K^2-s^2)})}\ \ge\ \frac1{G(K\sqrt h)} .
$$
In fact adjacency is equivalent almost surely to clearing their secant. The numerator is the secant kernel, and the denominator is largest for the lowest admissible barrier, the maximum of the two lines of slopes $-K,K$ through the respective marks. Both comparisons follow by the entrance limits. Equality in the first bound holds for this wedge. More generally let the two slopes be $p<s<q$ and the pieces have lengths $\alpha,\beta$ with $\alpha+\beta=d$, $p\alpha+q\beta=sd$. Splitting at their intersection gives the wedge kernel
$$
 \int_0^\infty \frac{4x^2}{\alpha\beta}
 \phi_\alpha(x+p\alpha)\phi_\beta(x-q\beta)\,dx
 = \frac{2\phi_d(sd)}d G\left(\sqrt{d(s-p)(q-s)}\right).
$$
Indeed the product of Gaussians is $\phi_d(sd)$ times the density of a Gaussian of variance $\sigma^2=\alpha\beta/d$ and mean $(q-p)\sigma^2$. Integrate its squared positive part. The secant kernel is $2\phi_d(sd)/d$ and $G$ is increasing. This argument conditions on the recorded data and barrier history only. A separate report that the secant already failed would of course invalidate the bound.

**Computer-assisted.** For $K=12$, $h=1/1024$ the [rational check](../sim/cart/bound_ancestry.py) encloses the same-vertex probability between $0.528283899375522160$ and $0.528283899375522161$. The uniform adjacency bound exceeds $0.570461687561304989$. For a horizontal gap of length $h/2$ the extremal wedge gives adjacency probability between $0.667380301147889206$ and $0.667380301147889207$. Thus even knowing two different winning vertices in the same cell need not specify the face between them. The checker expands $e^{-r^2 t^2/2}$ for $0\le t\le1$ through alternating orders 19 and 20, both at $t=1$ and integrated over $t$, using rational bounds for $\pi$.

## Pricing all coverings from single tiles

**Paper.** There is a sufficient test using only **one tile price distribution at a time**, with at most 22 successive split levels along any tile branch, or [19 with a restricted search](#using-only-the-central-cells). The test charges for uncertainty about which covering is cheapest. It needs no joint price distribution for overlapping tiles or for a bridge tile and a mesh tile. The reduction has not had independent AI review. No human has read this.

Fix a history $\mathcal A$ after determining both contact lists and the compulsory splits above 64. Use (J), the contact tests in (I), and the mesh procedure in (H). These can be done before computing any tile residuals. Retain all previously used heights, marks, barrier restrictions and individual grid intervals. In particular disjointify any failed test using the stated observation rules. Disclose both endpoint heights of a fully revealed cell if needed. Leave the global exceptional events out of the conditioning as in (I).

There are two directed acyclic graphs. Each has the feasible groups as edges between their endpoint contacts, with zero-price connections from the source to permissible starts at or before 257 and from ends at or after 513 to the sink. Require a group to meet the window. Include a direct edge of price 8 and omit dead ends. Each group price is a sum of projected, capped tile prices divided by 256. Omit tiles outside the window. We will compute bounds
$$
 U(t)\ge\Pr(X_*\le t\mid\mathcal A),\qquad
 S(t)\ge\Pr(M_*>t\mid\mathcal A)
$$
for the two shortest path prices, with lower bridge certificates for $X_*$ and upper mesh prices for $M_*$. Define
$$
 \Psi(\mathcal A)=\int_0^8
 \big[0.84(1-U(t)-S(t))-0.36\min(U(t),S(t))\big]\,dt .
$$
Use $-9.6$ on discarded histories. For the average $J^{\rm tile}_q$ of this functional, with spacing $q\ge0$ as below,
$$
 \boxed{E_Q F\ \ge\ J^{\rm tile}_q-0.00000033.} \tag{L}
$$
In particular **$J^{\rm tile}_q>-0.00934167$** suffices. The average is unevaluated. The test can be weaker than (I) if many similar coverings compete or the paired scores are strongly correlated given $\mathcal A$.

### One bridge tile

Use the [certificate insensitive to refinements](#following-the-searches). Its distribution can be integrated recursively. On a node of length $l\le1/8$ return zero residual. Otherwise expose the two clipped cells with their original polygons, retaining previous restrictions. Take the maximum $U_+$ of zero and all signed polygon scores, using the clipped portions there and the [new or repeated winner rule](#new-cuts-and-repeated-cuts) on the complete cells. At $l<4$ and $U_+\le2.4$ compute $N_-$ by the contest of negative grid scores against zero. This uses just the single-ordinate comparisons in (H) with the chain factors of (I). Else put $N_-=0$.

Apply the three cases of the certificate with $U=U_+$. Only a strictly winning true vertex in a complete cell with $U_+>0$ and $N_-\le U_+$ needs recursion. At this point all quantities in the minimum except the two child residuals are fixed. Convolve their conditional laws, add the split noise and truncate at the two fixed alternatives. Integrate over the search outcomes. On a required full disclosure one can use the short face cap in (D), returning zero for that residual on overflow. No search in this certificate uses a refined cell or a negative bridge witness. It bounds the residual for every allowed state of those observations. It can give up substantial price on unresolved searches.

**Why the convolution is valid.** Given a true winning mark, the kernel product (K) separates at that mark even inside a cell. In a fully disclosed cell the polygon is already fixed. All other winning and losing constraints are local factors once the search results are held fixed. In particular a grid winner gives a fixed height and the losing grid thresholds are individual. The two child interiors therefore have independent remaining data given this information. Every subsequent search is at least $1/32$ from the boundary of its own node because $l>1/8$ there. Even with full clipping cells it does not need to cross the separating mark. These arguments use the original unconditional factorization with indicators for the observed events. Restarting the children with unrestricted Brownian motions would change the price law.

Round the resulting residual down to a multiple of $q$ at each internal node, leaving it exact for $q=0$. Add the tile root noise once, cap and project. Mesh tiles still use (H), rounding stops up. The longest continuous branch has at most 22 split levels since $64(3/4)^{22}\le1/8$. Every leaf in a split tree on a tile of length $L$ has length at least $1/32$, so there are at most $32L$ internal nodes. Taking a minimum is nonexpansive in the maximum norm. Induction gives a downward error at most $32Lq$ for the bridge tile before projection. Together with the mesh rounding this changes the actual paired transform of these two graph minima by at most $1.20\cdot64q$, less than $0.00001832$ for $q=2^{-22}$. Rounding is already included in (L). This estimate concerns the prices, not the possible slack in the probability bounds.

### Using only the central cells

**Paper.** In (L) one may use the [common radius](#a-common-radius-for-the-winner-searches) for **both** tile calculations without increasing the allowance. On the mesh restrict the contest to points less than 2.8 from the midpoint. For bridge nodes of length $l>4(2.8+h)$, search just the whole cells meeting that open band. These cells all lie inside the middle half. Use (K) with these cells only. There is no clipped-cell disclosure or negative grid search at such a node. The positive polygon maximum, including any ties, is unchanged outside the exceptional set. In particular a strict true winner in the reduced contest still certifies the split. For shorter lengths retain the existing rules. If a proposed bridge recursion would use a split at distance at least 2.8, one can return zero for that residual.

Use these calculations on the original unconditional history law. Dropping unneeded tests does not add constraints on the hidden cells. Each retained contest still separates at its winning point. No conditioning on the absence of distant winners is allowed. For the comparison with $X,M$ all reduced decisions agree with their full certificates off the charged events. On those events the same range bound applies. The simulator itself is unchanged.

**Computer-assisted.** From length $b_0=64$ iterate $b_{j+1}=\min(3b_j/4,b_j/2+2.8)$. The [checker](../sim/cart/bound_ancestry.py) gives $b_{19}<1/8$, $b_{16}<4(0.22)/3$ and $b_{15}<4(0.30)/3$. Thus the reduced (L) uses at most **19** successive split levels on either side. This counts the path down a tile, excluding the compulsory group splits.

### From tiles to the two tails

Conditional on $\mathcal A$, a tile price is independent of **all** subsequent prices in its graph lying beyond its right endpoint. For the bridge graph the separating contact is a mark of (K) or belongs to a disclosed polygon. For the mesh graph its grid height is fixed. Both separate the chain, including any information collected for the other graph. This requires the stated local form of the history. For example, retaining only the identity of a winner while forgetting its height generally does not work. The prices of the disjoint tiles of a group thus convolve. Compute each distinct tile law once. Write $\mu_{ij}$ for a resulting edge law in the appropriate graph.

At a sink set $U_{\rm end}(t)=\mathbf1_{t\ge0}$ and $S_{\rm end}(t)=\mathbf1_{t<0}$. In reverse topological order use
$$
 U_i(t)=\min\left(1,\sum_{i\to j}\int U_j(t-z)\,d\mu_{ij}(z)\right),
 \qquad
 S_i(t)=\min_{i\to j}\int S_j(t-z)\,d\mu_{ij}(z).
$$
The first recursion is on the bridge graph and the second on the mesh graph. Use the source values for $U,S$. Indeed a cheap bridge path requires **some** first edge with a cheap continuation. An expensive mesh minimum requires **every** first edge with its continuation to be expensive. Independence of an edge and its entire suffix gives the integrals. The union bound and the bound on an intersection by its smallest marginal give the two updates without any independence across choices. The opposite traversal after reversing all edges is valid too. Take the smaller of the two bounds for each tail at each $t$. With $q>0$ the laws have finite support given the history, so all these tail operations and the integral defining $\Psi$ are finite sums.

For any $x,m\in[0,8]$,
$$
 f(x-m)=0.84(x-m)-0.36(m-x)_+,\qquad
 (m-x)_+=\int_0^8 \mathbf1_{\{x\le t<m\}}\,dt .
$$
The intersection probability at level $t$ is bounded by $\min(U(t),S(t))$. Integration proves $\Psi\le E[f(X_*-M_*)\mid\mathcal A]$. This last pairing bound is sharp given only the two marginal laws, since opposite quantiles make the two events nested at each level. Off the charged events, $X_*\le X$ and $M_*\ge M$ by the local certificates and the compulsory splits. Apply the same range charge as (I) and (J) to obtain (L).

**Refining the conditioning.** One can integrate the graph bounds separately after observing additional data local to each interval between consecutive graph endpoints. Use the union of both graphs' endpoints to specify these intervals. For a monotonicity guarantee require that, for either graph at each separating endpoint, the extra observations divide into functions of the independent left and right data respectively. Keep the same graphs and underlying price functions. Then the refined $U,S$ average to at most the old bounds, pointwise. Indeed averaging an edge convolution separates the refined edge law from the refined continuation bound by this independence. The edge law averages to the old one. Apply induction and concavity of the minimum at each update and again when combining directions. Since $\Psi$ is convex and decreasing in the pair of bounds, its average can only increase. This gives a way to reduce both overlap and pairing losses. In the limit of fully known prices the two recursions give the exact minima.

**Using lower numerical weights.** For a fixed history with positive density, compute lower masses of a tile's price bins and divide by an upper bound on the history density, using the same reference measure. Put any missing mass at zero for the bridge or at the maximal projected price for the mesh. These laws are stochastically lower and upper respectively, so both tail bounds remain valid by monotonicity of the convolutions. In particular the [series estimate](#uniform-error-for-hidden-transition-densities) gives a history upper weight by dividing its lower weight by $1-528\cdot1024\cdot1.3\cdot10^{-16}$ when that truncation is the only approximation. For the outer integral apply the lower weight to $9.6+\Psi$ and subtract 9.6 once. This uses the original series budget once. Errors in the tile integrals themselves are paid through the missing masses, with no claim that they are small. Continuous winner integrals and other numerical errors still need enclosures.

### Finite check with overlapping coverings

**Computer-assisted.** The [checker](../sim/cart/bound_ancestry.py) tests the two graph recursions and the pairing step on two meshes. Use 12 steps of length $1/16$ with height zero at $0,4,8,12$. At the other nine sites the heights in units of $\sqrt{12}$ are independently $-1/128$ or $3/64$ with equal probabilities. Compare the full mesh to its even sites, both with middle-half absolute scores, leftmost ties, the same $1/8$ cutoff and optimal pruning. The three coverings have internal endpoints $\{4\},\{8\},\{4,8\}$. Normalize by the length $12/16$. Compute all tile laws and check the tail inequalities at every jump against all 512 assignments. In each row average over every possible value of the listed heights.

| Additional known sites | Lower bound for the mean transform |
|---|---:|
| None | $-6053/327680$ |
| $2,6,10$ | $-2821/655360$ |
| $2,6,10,1,5,9$ | $767/819200$ |
| All nine, exact | $27109/3276800$ |

This example checks the cost of forgetting dependence. It uses neither Brownian weights nor the continuous tile certificate.

## A selected parent with continuous children

**Computer-assisted.** There is a strict local comparison even after conditioning on a mesh winner and allowing the parent to undo the split. Take a fresh Brownian interval of length $2l$, $l=nh$, $h=1/1024$, for
$$
 n=132,136,\ldots,200 .
$$
Use the $1/8$ cutoff, middle-half absolute scores and perfect hindsight pruning. Grow the first split on the mesh. Let $C$ be the event that the midpoint wins. Compare the usual mesh tree with a tree that, on $C$, uses **continuous cuts in both children**. Keep the parent's original stop option. Off $C$ use the original mesh tree. Use the same $W$ for the two trees. The continuous children may use either $W$ or the arched path $W'$ of (C). Let $\Delta$ be the changed cost minus the original cost divided by $2l$, with no tile cap. The common root noise cancels. Then
$$
 E f(\Delta)>10^{-25},\qquad f(d)=\min(0.84d,1.20d).
 \tag{M}
$$
For $n=192$ the lower bound is $2.56\cdot10^{-16}$. In particular the expected cost increases, also conditionally on $C$. This uses the nonnegative probability weight of the selected histories, with no sampling. The bound is very small. It concerns changing the descendants of a common mesh root. It does not bound the effect of moving that root, the tile cap, or the minimum over coverings in (L). The numerical argument and its proof have not had independent AI review. No human has read this.

### When can a child save anything?

**Paper.** At any node of length $l>1/8$ write $T=4l^3$ and let $D=1-R/T$ be the saving as a fraction of $T$, where $R$ is its pruned residual. A witnessed absolute score $o$ forces
$$
 R\ge \min\{T,l(o-\sqrt3\,l)_+^2\}.
$$
Indeed the winning height is at least $o$, the drift $A\sqrt g$ is at most $\sqrt3\,l$, and child residuals are nonnegative. For $0\le r<1$, put $c_r=\sqrt3+2\sqrt{1-r}$. A saving $D>r$ requires all witnessed heights to be below $lc_r$.

Use the positive scores of $W'$ on every complete cell of the middle half and the negative scores at the eligible grid points. These work for both paths because $W'\ge W$ and the endpoints in (M) are grid points. With $Y$ equal to $W$ minus the child chord, necessary conditions are
$$
 \begin{split}
 Y(t)&\ge A(g-d(h-d))-lc_r\sqrt g
                &&\text{throughout the complete cells},\\
 Y(t)&\le Ag+lc_r\sqrt g &&\text{at the grid points},
 \end{split}
$$
where $g=t(l-t)$ in child coordinates and $d$ is the cell offset. The first barrier has second derivative $lc_r l^2/(4g^{3/2})\le16c_r/(3\sqrt3)<12$. Lower it to its secant minus $1.5h^2$ in each cell. Thus an **upper** saving probability needs only grid intervals and affine killed transitions. These tests need no cut location. With earlier restrictions take their intersection as in (K), including any fixed marks. No uniform small probability is asserted over all such histories.

**Use with the lower score in (L).** The same bound on $R$ holds for the [bridge calculation](../sim/cart/bridge.cpp) before global guards under the following conditions. Require $lc_r\le2.4$, $l<4$ and, writing $b$ for the slope of the endpoint chord of $W'$,
$$
 |b|+A(l/2+h)+lc_r/\sqrt3<12.
$$
Here one uses the test at level $lc_r$, with the chord of $W'$ even at nongrid endpoints. A positive violation on a complete cell gives a true witness in the polygon search. In $W$ coordinates the demand is convex with absolute derivative strictly below 12 by the displayed bound. A violation at either artificial end implies one at its supporting true vertex, by the terminal slope. A vertex discarded above a chord cannot be the only violation, by convexity in the coordinates of the hull search. More explicitly the excess of demand over polygon has a maximum at a true vertex, and any violating artificial end has strictly smaller excess than its supporting vertex. Hull deletion cannot lower the maximum excess, since in $S$ coordinates the demand is a chord minus $lc_r\sqrt g$. Hence a true violation is observed, even if the final winner is artificial.

If there is no such violation, the upper polygon scores on complete cells are at most $lc_r$. When the clipped portions also have upper scores at most 2.4, the negative grid loop runs or an early exit already forces stopping. Thus a negative grid violation gives the same price bound. For other clips one must add the probability of passing the complete-cell test but failing the clip bound, or disclose the edges and handle those outcomes separately. There are no partial cells in (M). For $|p|\le4$ as defined below, a parent slope of magnitude at most 10 guarantees the derivative condition there, since $|b|\le10+4l$. Consequently the same numerical comparison holds conditional on such a parent slope for the local bridge residuals before guards. The parent slope is independent of $p$ and both residual bridges. The assertion for true continuous cuts needs no slope restriction.

**A lower saving probability on the mesh.** For each $r$ in
$$
 0.04,\ 0.10,\ 0.18,\ 0.28,\ 0.42
$$
let $c=3.5-r$. Start with $|z_i|/l\le c$ at all eligible sites. At sites with $n-128\le i\le128$ enlarge just the positive bound to
$$
 \max\{c,A\sqrt{g_i}/l+2\sqrt{1-r}\}.
$$
Subtract the original event from the enlarged event. The winner is positive and in this central set. Both children then have zero residual by the cutoff. Since $c>\sqrt3$, the squared noise is at most $(1-r)T$. The difference of the two probabilities is therefore a lower bound on $\Pr(D\ge r)$. Both events use ordinary grid intervals.

### Preserving the parent selection

Put
$$
 p=\frac{(W(0)+W(2l))/2-W(l)}{l^2},\qquad
 \lambda=\sqrt{l^3/\pi}.
$$
The density of $p$ is $\lambda e^{-l^3p^2}$. Conditionally on $p$, measure each child inwards from the corresponding exterior end. The two processes $Y$ are independent standard Brownian bridges of duration $l$. The midpoint has signed score $(A+p)l$. Comparing against the other grid points, $C$ requires in **each** child the event $H_p$ given by
$$
 \left|Y(ls)/l^2-A s(2-s)-ps\right|\le |A+p|\sqrt{s(2-s)}
 \qquad(s=i/n,\quad n/2\le i<n).
$$
Ties are null. Write $H(p)=\Pr(H_p)$. The events increase with $p$ above $-A$ and decrease below $-A$ since $\sqrt{s(2-s)}\ge s$. This monotonicity also applies after intersection with any fixed child test above. The second child's factor $H(p)$ is essential.

In units of $T$ the parent stop price is 8 and its split price is
$$
 p^2/2+2-D_1-D_2 .
$$
For $|p|\ge4$ both prices after pruning are 8. Relative to the baseline $\min(8,p^2/2+2)$ the mesh gets credit for both savings in full when $|p|\le A$. Else use zero credit. The continuous saving from this baseline is bounded above by
$$
 \sum_{i=1}^2 (D_i-(p^2/4-3)_+)_+ .
$$
This follows from subadditivity of the positive part. If the mesh credit is $m$ and the continuous debit at most $u$, the transform of the normalized price change is at least $(T/(2l))(0.84m-1.20u)$.

**Computer-assisted.** The [integer calculation](../sim/cart/tile_integral.py) uses the following sums, omitting the common factor $\lambda$. Let $L$ lower bound one child's expected mesh credit on $C$, and $U$ upper bound one child's expected continuous debit there, both before restoring $\lambda$.

* Use the partition $-A,0,1,2,2.5,3,3.46,4$. For $L$ keep just the intervals from 0 through 3.46. On each use the left endpoint, the interval length, the second child's $H(p)$, and $e^{-l^3p^2}\ge0.9$. Sum the five mesh probability differences intersected with $H_p$, each multiplied by the increment in $r$ from its predecessor starting at zero.
* For $U$ charge $[-4,-A]$ by $H(-4)^2$ since its length is below one. Else use the right endpoint, length rounded up, $H(p)$ and density factor at most one. Integrate the tail in $r$ by left sums of 8 equal panels, or 16 for $n=200$. Use the necessary continuous test intersected with $H_p$. On the last $p$ interval the panel ending at $r'$ needs width at most $\sqrt{12+4r'}-3.46$ since the debit starts above $(p^2/4-3)_+$.
* The final lower bound is $4l^2\lambda(0.84L-1.20U)$ by symmetry. For $n=192$ the checker gives $L>1.0718\cdot10^{-13}$ and $U<4.189\cdot10^{-14}$. For an alternative conditional bound, $\Pr(C,|p|<4)/\lambda$ is at most the same upper sum of lengths times $H(p)^2$ without the child tests or panel shortening. This is below $0.002298$ there. The corresponding conditional mean transform exceeds $2.43\cdot10^{-12}$.

### Absolute error in the child integrals

**Paper.** Normalize heights by $\sqrt h$, so the steps between grid sites have variance one. Each probability is a chain integral over consecutive grid heights, with exterior free steps of positive integer duration and both outside heights zero. Divide by $\phi_n(0)$. On an edge with affine wall heights $a,b$ the factor is
$$
 \phi_1(y-x)\left(1-e^{-2(x-a)(y-b)}\right).
$$
Use 36-point Gauss–Legendre quadrature on each panel of width at most 5. This time an **absolute** error suffices. The checker verifies at most 200 variables, four panels per variable, wall gaps at most 8 and $|a-b|\le1/8$ on killed edges.

Fix the neighbors. As a function of $y$, the reflected part equals $\phi_1(y-(2a-x))$ times $e^{2(x-a)(b-a)}$. Its coefficient is at most $e^2$, also in reverse. Thus the product of the two incident factors expands into Gaussian products with total absolute coefficients below $(1+e^2)^2<81$. Each Gaussian product has prefactor at most one and precision at most 2. Its derivative of order $2m$ has absolute value at most $(2m)!/m!$ by the Gaussian characteristic function and the even moment of $N(0,2)$. For $m=36$ the Gaussian quadrature remainder for one term on one panel is therefore bounded by
$$
 e_0=\frac{5^{2m+1}(m!)^3}{(2m+1)((2m)!)^2}<2\cdot10^{-34}.
$$
Replace coordinates one at a time. After removing the incident factors the two remaining chains start at fixed endpoints. Bound each edge by its free density. An exact row has mass at most one, and a quadrature row at most $1+4e_0$ by the same derivative estimate for a single Gaussian. Their combined factor is below two. As $1/\phi_n(0)<40$, the absolute probability error is at most $200\cdot4\cdot81e_0\cdot2\cdot40<2\cdot10^{-27}$.

**Computer-assisted.** The checker rounds band edges and wall heights outwards for upper masses and inwards for lower ones, before quadrature. Square roots rounded down at 64 binary places give error below $2^{-24}$ in each boundary formula by the triangle inequality ($32l^2<2$, $|p|\le4$, the radicands are at most 12). Allow an extra unit at that scale. Rescale the [integer Legendre enclosures](#a-finite-quadrature-for-the-remaining-grid-heights) to locate each node within one unit and direct the weight rounding. Exponential arguments are rounded at 22 binary places. Two tables at spacings $2^{-8},2^{-22}$ enclose the factors by alternating orders 11 and 12 for one step and directed integer multiplication. Above 24 use zero below and the value at 24 above. The reflection subtraction reverses the bound.

All vector arithmetic uses signed 64-bit integers. Heights in units of $2^{-24}$ are bounded by $24\cdot2^{24}$, so even the squared differences with two extra units fit. The reflected products use gaps at most $8\cdot2^{24}+1$. Kernel factors are at most $2^{29}$, weights at most $2^{31}$ and the rescaled running vector at most $2^{24}$ before each multiplication. There are at most 144 terms per dot product. All discarded bits are rounded in the stated direction. Scalar normalization uses arbitrary precision integers and the bounds for $\pi$ from (I).

As a separate check, a three-step bridge from zero to zero is positive on the middle step with probability $1/6$. The Brownian time change gives the sign of a Brownian motion on $[1/2,2]$, so this follows from the last-zero arcsine law and symmetry. Truncating the two heights at 8 costs at most $2e^{-48}$ by their variances $2/3$. The two directed calculations bracket $1/6$ within $10^{-5}$.

## Letting the first cut move on a fresh interval

**Computer-assisted.** For **every integer $129\le n\le240$**, take a fresh Brownian interval $[0,l]$ with $l=nh$. Compare middle-half CART with continuous cuts to the mesh with spacing $h=1/1024$. This time each tree chooses its own first split. Keep the cutoff $1/8$, full hindsight pruning and no external price cap. Write $\Delta$ for continuous minus mesh cost per unit length. With the same $W$ on both sides, or with $W'$ on the continuous side, the [calculation](../sim/cart/tile_integral.py) gives
$$
 E f(\Delta)>4\cdot10^{-20},\qquad
 E f(\Delta)>5.63\cdot10^{-10}\quad(n=240). \tag{N}
$$
In particular the continuous cost has strictly larger mean. This includes every descendant decision. The result depends on the cutoff and on starting with a free bridge. It does not compare the two trees grown from a long root. These arguments have not had independent AI review. No human has read this.

### A two-sided survival estimate

**Paper.** Let $D$ again denote the fraction saved from $4l^3$, for the actual continuous search. A saving greater than $r$ forces the absolute scores throughout the middle half below $lc_r$ by the [witness argument](#when-can-a-child-save-anything). Thus the Brownian bridge must stay in a moving interval of width
$$
 w(t)=2lc_r\sqrt{t(l-t)}.
$$
The center is deterministic, including when the arches are used. Put $a=c_r l^{3/2}$. Then
$$
 \Pr(D>r)\le \sqrt{6/\pi}\,a\exp\left(-\frac{\pi^2\log3}{4a^2}\right).
$$

Indeed the transition operator of Brownian motion constrained to a continuous moving interval over $[u,v]$ has $L^2$ norm at most
$$
 \exp\left(-\int_u^v\frac{\pi^2}{2w(t)^2}\,dt\right).
$$
For a fixed open interval this follows by the Dirichlet sine expansion with generator $\tfrac12\partial_{xx}$. On each piece of a subdivision use an open interval containing the whole moving interval there, with arbitrarily small extra width. Compose these positive kernels extended by zero and apply the fixed-interval bound to their product. Test on nonnegative functions, which suffices by positivity. The widths converge uniformly as the mesh goes to zero, by continuity of both boundary functions. This proves the inequality for widths bounded away from zero.

Take $u=l/4$, $v=3l/4$. The integral of $1/(t(l-t))$ is $2\log(3)/l$ on this range. At each end the free density $\phi_{l/4}$ restricted to the allowed interval has squared norm at most $w(u)\phi_{l/4}(0)^2$. Apply Cauchy–Schwarz and divide by the total density $\phi_l(0)$ to obtain the stated probability.

Write $c=2+\sqrt3$ and $b=\pi^2\log(3)/(4c^2l^3)$. Since $c_r\le c-r$, one has $c_r/c\le e^{-r/c}$ and $(c/c_r)^2\ge1+2r/c$. Integrating in $r$, with the final exponential integral extended to infinity, gives
$$
 E D\le \sqrt{6/\pi}\,\frac{c^2l^{3/2}e^{-b}}{1+2b}.
$$
This analytic bound applies at any fresh length $l>1/8$. It makes no use of a particular discretization of the cut locations.

**Computer-assisted.** For the mesh use the [central winning event](#when-can-a-child-save-anything) with $c=1.47+2\sqrt{1-r}$ there. Use $r=0.1$ alone through $n=188$. Above that use $r=0.04,0.10,0.18,0.28,0.42,0.60$, with the increments as weights. Start at site $\lceil n/4\rceil$ and end at $\lfloor3n/4\rfloor$. The same absolute quadrature error applies since there are at most 200 variables and $\sqrt{2\pi n}<40$. For the continuous bound enlarge $2+\sqrt3$ to 3.7321, lower bound $\log3=2\operatorname{atanh}(1/2)$ with twelve terms and lower bound $e^b$ with its first hundred terms, rounding $b$ down. At $n=240$ the resulting mesh credit exceeds $3.027\cdot10^{-8}$ and the continuous debit is below $1.906\cdot10^{-8}$. Multiply the credit by 0.84 and subtract 1.20 times the debit, then multiply by $4l^2$. This proves (N).

The two-sided estimate requires actual continuous negative scores. For the bridge algorithm before guards, on $n=132,136,\ldots,208$ and conditional on endpoint slope of magnitude at most 11, the checker also obtains **strict positivity** using only the single killed barrier and negative grid tests of (M), with sixteen equal saving panels. This uses the unconditioned interior bridge law given the two endpoints.

## Short nodes at adaptive locations

**Computer-assisted.** In the true continuous tree one can force a stop at every node of length $l\le0.20$ for an expected increase of **less than 0.0000082** in the grouped score $Y$ at $R=64$, $T=256$. This works with all the preceding selections and the minimum over coverings. Keep the original residual convention throughout. A forced stop costs $4l^3$ for $1/8<l\le0.20$, and zero at $l\le1/8$. The tile root noise is unchanged. Simply extending the zero-price cutoff would give a different calculation.

The table bounds the expected increase for other stopping lengths $s$ as well. The long-root column bounds the limit superior of the mean increase per unit length for one continuous tree with the original $1/8$ cutoff. Both columns apply to $W$ or $W'$. The proof uses [rational arithmetic](../sim/cart/tile_integral.py). It has not had independent AI review. No human has read this.

| Force stops through $s$ | Long root | Grouped window |
|---:|---:|---:|
| 0.16 | $2.6\cdot10^{-15}$ | $4\cdot10^{-15}$ |
| 0.17 | $3.3\cdot10^{-12}$ | $5\cdot10^{-12}$ |
| 0.18 | $1.1\cdot10^{-9}$ | $1.6\cdot10^{-9}$ |
| 0.19 | $1.13\cdot10^{-7}$ | $1.7\cdot10^{-7}$ |
| 0.20 | 0.0000055 | 0.0000082 |
| 0.21 | 0.00014 | 0.00021 |
| 0.22 | 0.00216 | 0.00324 |

### Removing the unknown chord

**Paper.** The endpoints of the node can depend on the entire path. If its saving fraction exceeds $r$, then $S(t)=W(t)+At^2$ must lie close to its chord on the middle half, by the [two-sided estimate](#a-two-sided-survival-estimate). Include the deterministic arches in $S$ for $W'$. We will ask whether **any line** works on a deterministic subinterval. This avoids conditioning on the selected endpoints.

Take lengths in $(L-\delta,L]$ with $\delta=0.002$. Round the midpoint to the nearest point of $\delta\mathbb Z$. The deterministic interval of length $d=(L-\delta)/2-\delta$ centered there lies in the middle half. With $x$ measured from the rounded center put
$$
 z=(|x|-\delta/2)_+,\qquad
 w_r=(3.7321-r)L^2/2.
$$
A saving greater than $r$ requires the path on this interval to be within $w_r\sqrt{1-4z^2/L^2}$ of some affine function. Indeed the true displacement is at least $z$ and $c_r\le3.7321-r$ in (N).

Subtract the chord of $S$ on the deterministic interval. The path becomes a standard Brownian bridge plus a deterministic function vanishing at the two ends. Any feasible line now has endpoint heights in $[-w_r,w_r]$. With $\epsilon=0.04$, perturb both heights independently by up to $\epsilon w_r$. This gives at least $(2\epsilon w_r)^2$ area of feasible pairs for the enlarged strip, of half-width
$$
 w_r\big(\sqrt{1-4z^2/L^2}+\epsilon\big)
 \le u_r(1-v),\qquad
 u_r=(1+\epsilon)w_r,\qquad v=\frac{2z^2}{(1+\epsilon)L^2}.
$$

For any perturbed pair $(a,b)$ the bridge minus that line has random part given by a bridge from $-a$ to $-b$. Hence its probability of passing equals a killed transition divided by $\phi_d(b-a)$, with the deterministic function absorbed into the boundaries. The denominator is at least $\phi_d(2u_r)$. Integrate the numerator over the square $[-u_r,u_r]^2$. The operator bound in (N) applies with the two indicator functions of this interval, giving at most $2u_r e^{-b_r}$, where
$$
 k=\frac{(d-\delta)^2}{(1+\epsilon)L^2},\qquad
 b_r=\frac{\pi^2d}{8u_r^2}\left[1+(1-\delta/d)(k/3+3k^2/20)\right].
$$
Indeed use $(1-v)^{-2}\ge1+2v+3v^2$ in the exponent and integrate the two powers of $z$. Fubini and the area estimate bound the probability of feasibility at this center and length range by
$$
 P_r=\frac{2u_r\sqrt{2\pi d}}{(2\epsilon w_r)^2}\exp(2u_r^2/d-b_r).
$$
For $q=u_0/u_r\ge1+r/3.7321$,
$$
 P_r/P_0\le q e^{-b_0(q^2-1)}
 \le e^{-(2b_0-1)r/3.7321}.
$$
Use $\log q\le q-1$ and $b_0>1$. Thus the expected saving fraction charge per center is at most $P_0\,3.7321/(2b_0-1)$.

### Paying once for all the choices

Take only the first nodes along each branch where the new stop is imposed. Among those with positive saving, the intervals are disjoint and have length above $1/8$, so their rounded centers are distinct. On any one tree the price increase is at most the sum of their original savings by evaluating the old optimal pruning with those stops imposed. Capping and spreading cannot increase this charge. At level $r$ bound the count of nodes saving more than fraction $r$ by the sum of the deterministic strip indicators. The resulting bound is simultaneous over **all** feasible coverings, since it depends only on the path. It therefore bounds the difference of infima as well. No independence or count of candidate coverings enters.

For a root of length $B$ there are at most $B/\delta+2$ possible centers. For the grouped price, only tiles of length at most 64 meeting the window matter. There are at most $(256+128)/\delta+2$ centers. Sum
$$
 \frac{4L^3}{\delta}\frac{3.7321P_0}{2b_0-1}
$$
over $L=0.126,0.128,\ldots,s$, extending the first length range down to 0.124. Multiply by $1+2\delta/B$ or $1+(128+2\delta)/256$, respectively. This proves the bounds using the table's numerical checks. The checker rounds the positive decay exponents down at six decimal places and lower bounds their exponentials by the first hundred terms. It rounds each summand up before addition.

### Effect on the target

**Computer-assisted.** For a variant of (L) force stops through 0.20 on the bridge side only. Denote the new lower average by $J^{\rm stop}_q$. At earlier nodes use the original certificates with the modified child residuals. They are valid by the same induction, directly against the true grouped price with forced stops. The mesh calculation and all the history and density allowances are unchanged. Apply the change of measure in (C) to this modified comparison, then charge the grouped increase under $P$. This gives
$$
 E_P(Y-Y_{1024})\ge J^{\rm stop}_q-0.00000033-0.000128-0.0000082 .
$$
In particular **$J^{\rm stop}_q>-0.009333$** suffices for a loss below 0.00947. The direct test $E_Q G>3.007375$ with the modified bridge score also still suffices for the long-root sign, since $0.007366+0.0000082+10^{-68}<0.007375$.

This is an alternative route to the original comparison. The strip argument uses the true negative maximum. It does not bound the increase from imposing these stops on the simulator's lower score $X$ itself. The question $E_QF>-0.00917$ for the original $F$ remains open.

## Charging short nodes on the signed tree

**Computer-assisted.** For the paired comparison we can stop through **0.22** at a cost below **0.000102**, provided we also change the payment on negative wins. For the long-root sign we can stop through **0.30** at a cost below **0.000095** and keep the full bias even under $1/8$. In the second calculation we pay for the short nodes of just one tree. The [rational checker](../sim/cart/tile_integral.py) uses no sampling. This argument has not had independent AI review. No human has read this.

### Two replacements for a tile

**Paper.** Work under $P$ with the guarded groups of (A), $R=64$, $T=256$. Use $z,g,A=\sqrt{12}$ from the [bridge construction](#constructing-the-lower-score), now on $W$. Write $m=\max|z|/l$ on a node of length $l$ and $d=A\sqrt{g_*}/l\in[1.5,\sqrt3]$ at the absolute winner. Use the [signed tree](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees), which always splits at the maximum of $z$, even if CART chooses a different cut. Grow it without consulting any stopping decisions. Ties can be settled on the left. The [local list argument](#convergence-of-the-grouped-experiment) applies to signed maxima as well, by the same tent perturbation.

Change only the tile residuals. At $l>s$ use the minimum of $4l^3$ and the following payment.

* At a nonnegative absolute winner use $l^3(m-d)^2$ plus both child residuals. The two trees agree on the cut.
* At a negative winner use $l^3(m+1.5)^2$ alone. This is covered by the actual split noise. The auxiliary children are still present for counting.

For $l\le s$ pay $4l^3$ in the **full** version. In the **cutoff** version pay the same except at $l\le1/8$ where we pay zero. Let $Y_s^f,Y_s^a$ be the two resulting grouped prices with the same tile root noise, projection, cap and fallback. For $1/8<s\le1$ the bounds below give
$$
 \begin{aligned}
 E_P Y &\ge E_P Y_s^a-7.13^2\cdot1920\,D_2(s),\\
 \liminf_{B\to\infty}E_P C([0,B])/B
   &\ge E_P Y_s^f-10^{-68}-D_f(s).
 \end{aligned} \tag{O}
$$
The second line compares directly to the full Brownian cost with hindsight pruning. It gives no such estimate on the difference of the two window minima $Y_s^f-Y$.

### A charge at a selected address

Let $V=-W$. At a fixed address of the signed tree, the ancestor comparisons left to be checked inside the node are upper restrictions on $V$. We can also require that the starting interval has two contact endpoints. Raising $V$ inside the node can only make those contact tests harder at fixed endpoints.

At a fresh interval of length $l$, put $P_+=\max z/l$ and $P_-=\max(-z)/l$. For $c\ge\sqrt3$ the event $P_+\le c$ is a coordinatewise upper wall on the centered bridge of $V$. Given this wall, $P_-\le c$ is increasing and the previous checks are decreasing. By [bridge association](cart-signed.md#2-an-upper-restriction-and-an-increasing-event), the upper bound to use for $m\le c$ at a selected address is therefore
$$
 \frac{\Pr_{\rm fresh}(m\le c)}{\Pr_{\rm fresh}(P_+\le c)}
 \ \le\ 3\pi\sqrt{6/\pi}\,c\,l^{3/2}
 \exp\left(-\frac{\pi^2\log3}{4c^2 l^3}\right).
$$
Indeed first bound the probability of reaching the upper wall by one. Apply association under that wall for the remaining test. The numerator uses the [two-sided survival estimate](#a-two-sided-survival-estimate). For the denominator it suffices that the unit bridge is nonpositive throughout $[1/4,3/4]$. Writing it as $(1-p)W(p/(1-p))$ in law gives Brownian times $[1/3,3]$. The last zero arcsine law and symmetry give probability $\arcsin(1/3)/\pi\ge1/(3\pi)$.

**Meaning at a random interval.** This is a bound after integration at each address, with any nonnegative weight determined by the lengths and positions along its ancestry. It uses no conditioning on absolute wins, optimal pruning, the range guard or the choice of covering. Here are details for summing also over contact pairs.

Use the [exterior reconstruction](cart-signed.md#3-why-this-applies-at-a-selected-node) with a deterministic lattice core leaving strips of width between $\delta$ and $2\delta$. At fixed depth and bounded starting lengths bounded away from zero, all possible middle halves of the final node are inside their respective cores for small enough $\delta$. For each core expose its exterior. For contact pairs enumerate possible endpoints from the open exterior using the countable local lists. These contain every actual endpoint needed since the core lies strictly inside the final node. Count each pair only once per core. For a deterministic root simply use that root. Reconstruct the signed address omitting this open core in the ancestor searches, rejecting a wrong core assignment. All relevant lengths, endpoints and weights are now fixed. In particular one may require first passage below $s$.

The remaining acceptance tests consist of the omitted comparisons and, for a pair, existence of a supporting slope at each endpoint. All are decreasing on the core. For the contact test the exterior restricts the possible slopes, and feasibility on the core amounts to intersecting this interval with further half-lines. One can exhaust the constraints by finite dense sets, bounding slopes first by integers. Thus the association argument works also for these tests. The ratio above initially uses the unrestricted bridge between the two core pins with the given node chord. Multiply by the conditional acceptance probability and sum over candidates and cores. This gives the expectation of the ratios at the realized addresses, clipped at one. Zero acceptance probability contributes zero.

As the strips shrink, both pins converge to the node chord. By coupling to a single unit bridge the unrestricted probabilities converge to the fresh ones. The walls on the middle half are smooth and have null touching boundaries by absolute continuity under smooth shifts and reflection. The count for domination is the number of **accepted** starting pairs in the length range, with finite mean as shown below. For bounded weights this justifies bounded or dominated convergence, and truncation handles other nonnegative weights. This proves the integrated assertion without treating a selected child as a fresh bridge.

### From node charges to a rate

For the cutoff version charge just the first signed nodes at or below $s$. At $l\le1/8$ there is no debit. Otherwise the excess of the stop over the old cutoff residual is at most $4l^3$. If it exceeds $4l^3 r$, $0\le r\le1$, even the winning noise is below $4l^3(1-r)$, so $m<\sqrt3+2\sqrt{1-r}$. On the way down to this frontier a negative switch has no excess. At a positive win minimization against the common stop increases the price by at most the sum of the two child excesses, taking positive parts.

For the full version charge **every** signed node of length at most $s$, but only for its local saving. At a positive win the bias gain is $l^3d^2=4l^3-4l_L^3-4l_R^3$. Charge
$$
 l^3\big(d^2-(m-d)^2\big)_+
$$
and pass both remaining deficits to the children. At a negative win charge $l^3(4-(m+1.5)^2)_+$, enough for the whole deficit. This recursion bounds the saving of any finite real pruning, including a pruning stopping at the node. Extra signed descendants only add nonnegative charges. Both charges are at most $3l^3$. To exceed $3l^3r$ requires $m<\sqrt3+\sqrt3\sqrt{1-r}$. For a positive win use $d\le\sqrt3$, and for a negative one even a positive charge requires $m<1/2$.

Write $\gamma=2$ or $\sqrt3$ respectively, $c=\sqrt3+\gamma$, $c_r=\sqrt3+\gamma\sqrt{1-r}$ and $b=\pi^2\log3/(4c^2l^3)$. The rate per unit node length from the selected-address bound is at most
$$
 D_\gamma(l)=3\pi\sqrt{6/\pi}\,\gamma c^2 l^{7/2}e^{-b}
 \frac{1-2/b+6/b^2}{b}.
$$
Indeed integrate the bound at $c_r$ times $\gamma^2 l^2$ over $0\le r\le1$. Substitute $x=(c/c_r)^2-1$. Then $(c_r/c)\,dr/dx=(c/\gamma)\sqrt{1-r}/(1+x)^2$. Bound $(1+x)^{-2}$ by $1-2x+3x^2$, drop $\sqrt{1-r}$ and extend the polynomial integral against $e^{-bx}$ to infinity. The factor $(1-2/b+6/b^2)/b$ is decreasing in $b>0$ by its positive integral representation. Hence $D_\gamma$ increases with $l$.

The first frontier partitions the starting length. For the full version its $k$th generation of descendants also partitions that length, with nodes of length at most $(3/4)^k s$. Apply the integrated estimate address by address and sum by nonnegativity. The total per unit length is at most
$$
 D_f(s)=\frac{D_{\sqrt3}(s)}
 {1-(27/64)\exp(-37b(s)/27)},\qquad b(s)=\frac{\pi^2\log3}{48s^3}.
$$
Indeed $b$ grows by at least $64/27$ as a factor at each step, and $(3/4)^{7/2}<27/64$.

### Which trees must be paid for?

For the first line of (O) sum the cutoff debits over **all contact pairs** giving possible tiles of lengths in $[16,64]$. Use weight $|I\cap[0,T]|/(T|I|)$ per tile, since capping does not increase a positive difference. This sum dominates the increase even on the old minimizing covering. Neither an indicator of its selection nor a sign test is needed in the expectation. The contact process is stationary with [intensity below 7.13](#how-many-quadratic-contacts). Its second moment measure on these ordered pairs is the product of its intensity measures. Indeed on two small intervals more than two blocks apart the counts use disjoint Brownian increments, and such rectangles cover the required region. This also gives the integrable domination used in the core argument. Integrating the rate times the projected length gives the multiplier
$$
 \frac{7.13^2}{T}\int_{16}^{64}\int_{\mathbb R}|[x,x+l]\cap[0,T]|\,dx\,dl
 =7.13^2\cdot1920 .
$$

For the second line of (O) spread the capped full prices on the **single signed tree from the deterministic long root**, at the first frontier at or below 64. An early stop above 64 pays $4l^3\ge8l$. A negative win there pays at least $2.25l^3\ge8l$ in noise if split. Both cover all assigned descendants. At a positive split pass to the two children with their common noises intact. The sum of these noises is the parent common noise plus the split noise, by orthogonal decomposition. Inside tiles apply the full residual comparison above. Thus total assigned mass exceeds the true pruning cost by at most the sum of charges below $s$ on this one signed tree. Its expectation is at most $B D_f(s)$.

On each good window in (A), all relevant signed splits above 64 are positive and give the required contact groups. The assigned mass there covers the window minimum with the full prices. Pack windows as in (A), using the charge sum just once for the whole root and the same exceptional probability as before. This proves (O).

### Ending the calculation without finding the last winner

**Paper.** Apply (C) to the modified prices, using (L) on the bridge side with the new stops. The old allowances also bound the new negative payment from below since they use witnessed heights. An unresolved positive win may still be charged with no children. These are lower bounds directly against the modified path prices. There is no need to bound how the original simulator's output would change.

At $s<l\le4s/3$ both children must stop. Let $w$ be the maximum absolute score divided by $l$ at eligible grid points, or any smaller nonnegative witness. A lower payment for either sign is
$$
 l^3\min\{4,\ \beta+(w-\sqrt3)_+^2\}.
$$
Use $\beta=1$ in the full version. Indeed $4-d^2+(m-d)^2\ge 1+(w-\sqrt3)_+^2$ and $(m+1.5)^2$ satisfies the same bound. In the cutoff version use $\beta=0$ for $l\le1/4$, and otherwise
$$
 \beta=\min\{1,4(1-1/(8l))^3\}.
$$
If both children pay, the sum of their biases is at least $l^3$. Otherwise, for $l>1/4$ the paying child has length at least $l-1/8$. This gives the stated floor in all cases. At fixed endpoints $w\le u$ for the grid maximum imposes just one interval on each eligible ordinate. Thus its conditional distribution uses the existing chain in (I) without any winning mark. For rounded prices only finitely many thresholds are needed. These rules can be used in place of the last search, or as an extra lower bound on an unresolved search.

For the direct test keep just the bridge graph from (L), with full prices. Denote its conditional upper bound on the cheap-path probability by $U_s(t)$, and take $J^{\rm dir}_{q,s}$ to be the average of
$$
 -0.9+\int_0^8(1.6-0.2t)(1-U_s(t))\,dt .
$$
Use $-0.9$ on discarded histories. This is the layer integral for $G$ using its nonnegative derivative, so the mesh graph can be omitted. For the paired test write $J^{\rm pair}_{q,s}$ for (L) with cutoff prices on the bridge side and the unchanged mesh side. In both tests use the same history and density allowance as in (L). Localization uses the same compulsory splits and contact lists. The extra grid test is a restriction on existing ordinates. The range length of $G$ is only 6.4, below 16.32 used for the allowance, and the positive density comparisons apply after adding 0.9.

**Computer-assisted.** The following upper bounds use the contact multiplier only in the paired column. In the [checker](../sim/cart/tile_integral.py) use the same lower bounds on $\log 3$ and positive exponentials as in (N). Round $b$ down at six decimal places. Round square roots up within $2^{-64}$, using the upper $\pi$ bound in the reciprocal sign probability and the lower one in the denominator and in $b$.

| Paired $s$ | Debit | Direct $s$ | Debit |
|---:|---:|---:|---:|
| 0.20 | 0.000000132 | 0.28 | 0.000009 |
| 0.21 | 0.00000491 | 0.30 | 0.000095 |
| 0.22 | 0.000102 | 0.32 | 0.00062 |
| 0.23 | 0.00132 | 0.34 | 0.00288 |
| | | 0.36 | 0.0105 |

Combining (O), (C) and the history allowance gives the following implications.
$$
 \begin{aligned}
 J^{\rm pair}_{q,0.22}>-0.00923967
 &\ \Longrightarrow\ E_P(Y_{1024}-Y)<0.00947,\\
 J^{\rm dir}_{q,0.30}>3.007462
 &\ \Longrightarrow\ \liminf_{B\to\infty}E_P C([0,B])/B>3 .
 \end{aligned}
$$
The first subtraction is $0.000102+0.000128+0.00000033$. The second is at most $0.000095+0.007366+0.00000033+10^{-68}$. Using only grid witnesses on the last level, the bridge side needs at most **19** successive winner searches in the first test and **18** in the second, by $64(3/4)^j\le4s/3$. With [central cells only](#using-only-the-central-cells) at large nodes these counts fall to **16** and **15**, respectively, with the same subtractions. Neither mean has been enclosed. The change of negative payment is essential to the proof. In particular (O) does not improve the simultaneous forced-stop estimate for the unchanged negative branches.

**What remains.** The averages in (L) and the alternatives after (O) still need an enclosure. The tests in (M) can bound child price tails directly on short nodes. They cover only a small subset of the histories needed in (L). Use (J) for candidate discovery, (K) for the positive comparisons and (H) for the mesh. First bound the single-tile distributions given the contact and compulsory split history. If the two tail bounds lose too much to competing coverings, condition on more local data or evaluate overlapping searches jointly as in (I). The [conditional obstruction](#why-a-bound-for-every-set-of-vertices-fails) prevents a uniform answer on all shapes.

## Lean scope

**Lean.** [CartAncestry.lean](../lean/HaarRisk/CartAncestry.lean) checks the algebraic contact comparison `Ancestry.contact` from the winning inequality and height bounds. In this statement divide heights by $l^2$, use fraction offsets $d,t$ from the midpoint and winner respectively, and write $z$ for the increment of $V$ and $\Delta$ for the whole increment, both scaled. The identity $v^2=1-4d^2$ gives the needed tangent inequality directly. `Ancestry.product_test` checks the false positive bound at any fixed positive null threshold given independent measurable scores in $[0,8]$ with the assumed means. The version with arbitrary product threshold and score bound is `Ancestry.product_test_at`.

**Lean.** `Ancestry.bridge_chord` verifies the interpolation implication given the chord inequalities. `Ancestry.bridge_negative` and `Ancestry.bridge_positive` check the two noise allowances. `Ancestry.bridge_pair` and `Ancestry.bridge_direct` check the pointwise transfer inequalities with an additive pathwise error. `Ancestry.bridge_transfer` integrates such an inequality given integrability and a bound on the expected error. `Ancestry.bridge_likelihood` bounds the two likelihood tails pointwise by normal positive parts. `Ancestry.bridge_thresholds` checks the two distinct thresholds, `Ancestry.bridge_normal_tail` the normal positive-part integral, and `Ancestry.bridge_excursion` and `Ancestry.bridge_budgets` the numerical allowances, using $10^{-6}$ for the excursion term.

**Lean, conditional.** `Ancestry.bridge_pair_mean` and `Ancestry.bridge_direct_mean` combine the inequalities into the two expectation comparisons in (C), with the targets written as likelihood-weighted integrals. Both assume integrability, the pathwise comparison with an additive error, and a bound of $10^{-6}$ on the expected error after weighting. The paired version assumes the lognormal density formula with the displayed variance parameter, a standard normal law stated through integrals of continuous functions, and $|X-M|\le 8$. `Ancestry.bridge_normal_parts` derives the positive-part identities by translating and reflecting the Gaussian density. The direct version uses nonnegativity and the first two likelihood moments in addition to the common assumptions. `Ancestry.bridge_moments` derives these moments from the same lognormal formula and standard normal law.

**Lean.** `Ancestry.box_quadratic` verifies positivity of the polynomial in (F). `Ancestry.box_slope` and `Ancestry.box_boundary` check the two algebraic estimates in the gradient argument. `Ancestry.box_budgets` checks the numerical conversion to the two variance and error bounds. `Ancestry.box_minorant` gives a quadratic lower estimate for the paired transform.

**Lean, conditional.** `Ancestry.box_mean` integrates that minorant with the one-sided certificates and the variance bound as hypotheses. The derivations of (E), (F) and the gradient sum are paper arguments.

**Lean.** `Ancestry.adverse_mesh` and `Ancestry.adverse_means` verify the mesh floor arithmetic and the two final comparisons in (G) given the probability and price estimates.

**Lean.** `Ancestry.cell_support` checks the cell barrier equivalence given the polygon and chord properties. `Ancestry.wedge_near` bounds the displacement caused by the contact tolerance given the two supporting inequalities.

**Lean.** `Ancestry.panel_radius` checks the coefficient bound on an edge with a reflection factor. `Ancestry.panel_lower` checks the one-coordinate conversion from relative polynomial estimates to a lower weight. Polynomial approximation, quadrature exactness and construction of the nodes remain outside Lean.

**Lean.** `Ancestry.tilt_chord` checks the chord bound for a missing candidate and `Ancestry.tilt_gap` the scale of the resulting parabola. The joint law (J) and the probability bound use paper arguments.

**Lean.** `Ancestry.join_offers` checks the three score inequalities against the clipped demand. `Ancestry.join_wedge` verifies the Gaussian completion of the square at the intersection of the two lines. The marked density and probability formulas are paper arguments.

**Lean.** `Ancestry.cover_layers` checks the price decomposition into integrals of indicators. `Ancestry.cover_tail` checks the pointwise tail bound given the marginal and intersection inequalities. `Ancestry.cover_overlap` checks the finite weighted inequality for the overlap penalty. Conditional independence and the graph recursions are paper arguments.

**Lean.** `Ancestry.tile_witness` and `Ancestry.tile_reward` check the two normalized noise inequalities. `Ancestry.tile_prune` bounds the debit after pruning. `Ancestry.tile_pair` checks the resulting transform inequality. The Brownian integral enclosures for (M) are outside Lean.

**Lean.** `Ancestry.tube_width` bounds the enlarged half-width, `Ancestry.tube_inverse` checks the polynomial lower bound and `Ancestry.tube_tail` checks the exponential comparison used in the integral over saving fractions. The heat kernel and the simultaneous counting argument are outside Lean.

**Lean.** `Ancestry.signed_positive` and `Ancestry.signed_negative` check the last-level floor for full payments. `Ancestry.signed_debit` verifies the local pruning inequality and `Ancestry.signed_integrand` the polynomial majorant. The selected-address estimate and the summation over random tiles are paper arguments.

**Lean.** `Ancestry.radius_score` derives the challenger inequality from the score comparison and `Ancestry.radius_slopes` bounds both coefficients. Time inversion and the Gaussian calculation are paper arguments.

The Brownian laws, identification of the normal variables and density, reflection step, contact event, tiling argument, simulator and mesh limit are outside these declarations. From the repository root run `lake build HaarRisk.CartAncestry`. The axiom reports are included in [CartCheck](../lean/CartCheck.lean).
