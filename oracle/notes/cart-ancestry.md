# Requiring the winning parent in middle-half CART

**Simulation.** The [continuous-cut tests](#tests-of-the-bridge-bounds) give a 95% upper confidence bound of **0.004424** on the decrease in the expected grouped score from 1,024 cells to continuous cuts. The direct comparison gives a **99.9% lower confidence bound of 3.06258** for the continuous long-root limit inferior against 3 for equal bins. Both allow for the inconclusive first run and assume accurate independent sampling. A deterministic proof of the sign remains open. The [bridge comparison](#a-one-sided-comparison-with-continuous-cuts) isolates the expectation still needed. This proof draft and its simulations are by AI agents. Other AI agents checked (A), (B), the convergence argument and the search code. The contact count below has not had a separate review.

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
 \boxed{E_P(Y-Y_{1024})\ge E_Q F-0.00030,\qquad
 E_P Y\ge E_Q G-0.0075.} \tag{C}
$$
In particular **$E_Q F>-0.00917$ suffices for a loss below 0.00947**. The second inequality gives another route to the long-root question through (A). Both inequalities hold without a limit in mesh size. The small allowances apply to the transformed scores. They do not bound the error of replacing $Y$ by $Y_{1024}$ on their own.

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
with standard normal expectations on the right. Both $k$'s exceed $3.15$ since $\sigma<0.0542$, $-\log 0.84\ge0.16+0.16^2/2$ and $\log 1.20\ge0.2-0.2^2/2$. For $k>0$, integrate $t\phi(k+t)\le t\phi(k)e^{-kt}$ on $[0,\infty)$ to obtain $E(Z-k)_+\le\phi(k)/k^2$. Here $\phi(3.15)<0.003$, for instance by summing through degree 10 in the exponential series for $e^{4.96}$. Thus the entire allowance is at most
$$
 8(1+0.84)\,0.0542\,(0.003)/3.15^2+10^{-100}<0.00030.
$$
Using $D\le Y(W')-M+8\mathbf 1_{\mathcal E}$ proves the first half of (C).

For the direct bound complete the square to get
$$
 G\le LX+2.5(L-1)^2+3(1-L).
$$
Since $E_Q L=1$ and $E_Q(L-1)^2=e^{\sigma^2}-1\le\sigma^2/(1-\sigma^2)$, the expectation of the last two terms plus the missed excursion allowance is below $0.0075$. This proves (C).

## Tests of the bridge bounds

**Simulation.** For independent ideal draws, (C) gives two tests by the same product argument as on the fixed mesh. Write $U=9.6+F$ for the paired test and $U=0.9+G$ for the direct test. Both variables are nonnegative on $0\le X,M\le8$. For an upper null threshold $q$ on the target, take $b=9.60030$ or $0.9075$, respectively. The null implies $E_Q U\le b+q$. For $n$ draws and product threshold $c$,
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

**Scope.** These are statistical statements assuming independent ideal draws, the paper arguments and accurate numerical evaluation. Returning zero on a failed computation can only decrease either test product, since $F$ and $G$ are nondecreasing in $X$ on the score range. The generator is pseudorandom and the floating-point comparisons are not certified. No human has read this. The comparison bounds a possible **decrease in the expected grouped score**. It gives no bound on the absolute error, on every realized tree, or on the absolute difference of the two long-root risks. A deterministic proof of the requested comparison still needs, for example, a nonsampling lower bound on $E_Q F$ above $-0.00917$. A bound on $E_Q G$ above 3.00751 would settle the long-root sign directly.

## Lean scope

**Lean.** [CartAncestry.lean](../lean/HaarRisk/CartAncestry.lean) checks the algebraic contact comparison `Ancestry.contact` from the winning inequality and height bounds. In this statement divide heights by $l^2$, use fraction offsets $d,t$ from the midpoint and winner respectively, and write $z$ for the increment of $V$ and $\Delta$ for the whole increment, both scaled. The identity $v^2=1-4d^2$ gives the needed tangent inequality directly. `Ancestry.product_test` checks the false positive bound at any fixed positive null threshold given independent measurable scores in $[0,8]$ with the assumed means. The version with arbitrary product threshold and score bound is `Ancestry.product_test_at`.

**Lean.** `Ancestry.bridge_chord` verifies the interpolation implication given the chord inequalities. `Ancestry.bridge_negative` and `Ancestry.bridge_positive` check the two noise allowances. `Ancestry.bridge_pair` and `Ancestry.bridge_direct` check the pointwise transfer inequalities with an additive pathwise error. `Ancestry.bridge_transfer` integrates such an inequality given integrability and a bound on the expected error. `Ancestry.bridge_likelihood` bounds the two likelihood tails pointwise by normal positive parts. `Ancestry.bridge_thresholds` checks both 3.15 thresholds, `Ancestry.bridge_normal_tail` the normal positive-part integral, and `Ancestry.bridge_excursion` and `Ancestry.bridge_budgets` the numerical allowances, using $10^{-6}$ for the excursion term.

**Lean, conditional.** `Ancestry.bridge_pair_mean` and `Ancestry.bridge_direct_mean` combine the inequalities into the two expectation comparisons in (C), with the targets written as likelihood-weighted integrals. Both assume integrability, the pathwise comparison with an additive error, and a bound of $10^{-6}$ on the expected error after weighting. The paired version assumes the lognormal density formula with the displayed variance parameter, a standard normal law stated through integrals of continuous functions, and $|X-M|\le 8$. `Ancestry.bridge_normal_parts` derives the positive-part identities by translating and reflecting the Gaussian density. The direct version uses nonnegativity and the first two likelihood moments in addition to the common assumptions. `Ancestry.bridge_moments` derives these moments from the same lognormal formula and standard normal law.

The Brownian laws, identification of the normal variables and density, reflection step, contact event, tiling argument, simulator and mesh limit are outside these declarations. From the repository root run `lake build HaarRisk.CartAncestry`. The axiom reports are included in [CartCheck](../lean/CartCheck.lean).
